import Refine.Glaze.Proof.Pairs.Twin
/-! # One step under other keys and masks -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {α β : Type}

def repair (q : Party Y.ρ → B32) (s : State₂ Y.G) : State₂ Y.G := ((s.1.1, s.1.2.1, { s.1.2.2 with pair := q }), s.2)
/-- The set, the content and the attempt of a block that was proved. -/
def provedAt (l : Ledger Y.G) (id : B32) (b : ℕ) : Option (Finset (Party Y.ρ) × Dig × ℕ) := (l.pools id).bind fun h =>
  match h.stage b with | .proved ct k .. => some (h.set, ct, Glaze.Game.number b k) | _ => none
def maskIn (g : Y.Tables) (x : MaskAt) : Response := g (maskPoint x)
/-- What the masks of the tables g' add to a response of party i. -/
def gap (g g' : Y.Tables) (p p' : Party Y.ρ → B32) (i : Party Y.ρ) (l : Ledger Y.G) : Command (types Y.G) ⊕ In₂ Y.G → Response
  | .inr (.answer id b _) => (provedAt l id b).elim 0 fun x =>
    signed (Γ := Y.G) x.1 i fun j => maskIn g' (p' j, x.2) - maskIn g (p j, x.2)
  | _ => 0
theorem shifted_zero (y : Said₂ Y.G) : shifted 0 y = y := by
  unfold shifted; split <;> simp
theorem control_plain (k i run x l) (n : ∀ id b, x ≠ .inr (.answer id b)) : (Glaze.Game.control (Γ := Y.G) k i run x l).Calls atOp 0 := by
  rcases x with (_ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _)
  case inr.answer => exact (n _ _ rfl).elim
  all_goals
    simp only [Glaze.Game.control, Common.digest, steer, JointTest.challenges, Option.elim, op]
    spare_walk
variable {g g' : Y.Tables} {p' : Party Y.ρ → B32} {s : State₂ Y.G} (h : Twin g g' s.1.2.2.pair p') (hN : Y.ρ.N ≤ 20) (i : Party Y.ρ)
  (u : Streams.Supply (Γ := Y.G) Y.N) (os : Party Y.ρ → Option Opening) (run : ℕ)
include h hN
theorem inner_twin (sent y) (n : ∀ id b, y ≠ .inr (.answer id b)) (t k z) : ev₂ g' i u os (inner₅ i u run sent y (repair p' s) t) k z =
    (ev₂ g i u os (inner₅ i u run sent y s t) k z).map fun r => ((((r.1.1.1.1, repair p' r.1.1.1.2), r.1.1.2), r.1.2), r.2) := by
  rw [ev₂_inner, ev₂_inner, PMF.map_comp]
  exact (congrArg (PMF.map _) (ev₀_twin h i u os hN sent s.1.1 _ (control_plain _ _ _ _ _ n) ((s.1.2.2, t), 0) s.2 k z)).trans (PMF.map_comp ..)
theorem answer_twin (sent id b x) (t k z) : ev₂ g' i u os (inner₅ i u run sent (.inr (.answer id b)) (repair p' s) t) k z =
    (ev₂ g i u os (inner₅ i u run sent (.inr (.answer id b)) s t) k z).map fun r =>
      ((((match r.1.1.1.1 with | .response v => .response (v + gap g g' s.1.2.2.pair p' i s.1.2.1 (.inr (.answer id b x))) | y => y,
        repair p' r.1.1.1.2), r.1.1.2), r.1.2), r.2) := by
  rw [ev₂_inner, ev₂_inner, PMF.map_comp]
  show PMF.map _ (ev₀ g' i u os p' sent s.1.1 (Glaze.Game.control s.1.1 i run _ s.1.2.1) (rekeyed p' ((s.1.2.2, t), 0)) s.2 k z) = _
  simp only [Glaze.Game.control, gap, provedAt]
  rcases s.1.2.1.pools id with _ | q
  · simp only [ev₀_pure, PMF.pure_map]; rfl
  simp only [Option.bind_some]
  cases q.stage b
  case proved ct n c sc =>
    dsimp only
    have cs : (forMembers (Γ := Y.G) (q.set.erase i) true fun j => op (.check id (Glaze.Game.number b n, j, ct, c, sc j))).Calls atOp 0 :=
      c_members fun _ => c_call le_rfl
    have e : ev₀ g i u os s.1.2.2.pair sent s.1.1 _ ((s.1.2.2, t), 0) s.2 k z = _ :=
      ev₀_twin (p' := s.1.2.2.pair) ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ i u os hN sent s.1.1 _ cs ((s.1.2.2, t), 0) s.2 k z
    rw [ev₀_bind, ev₀_bind, ev₀_twin h i u os hN sent s.1.1 _ cs, e, PMF.bind_map, PMF.bind_map, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    simp only [Function.comp]
    split
    swap; · simp only [ev₀_pure, PMF.pure_map]; rfl
    have resp (g : Y.Tables) (p : Party Y.ρ → B32) (w r k z) : ev₀ g i u os p sent s.1.1
        (op (.respond id q.set (Glaze.Game.number b n) ct c sc)) (rekeyed p w) r k z = .pure ((((Common.modq
          ((w.1.2.drawn (id, Glaze.Game.number b n)).elim 0 (·.2.1)) + timesShare (Γ := Y.G) c (w.1.1.key.share q.set i) +
          signed (Γ := Y.G) q.set i fun j => maskIn g (p j, ct, Glaze.Game.number b n), rekeyed p w), r), k), z) := by
      rw [ev₀_op]
      simp only [Streams.operate, Draws.operate, masks, rekeyed, ev₁_map, ev₁_bind, forMembers]
      rw [ev₁_each g i u os p sent r k z _ _ (fun j => if j ∈ q.set.erase i then maskIn g (p j, ct, Glaze.Game.number b n) else 0)
        fun j => by by_cases m : j ∈ q.set.erase i <;> simp only [m, if_true, if_false] <;> rfl]
      simp only [PMF.pure_bind, ev₁_pure, PMF.pure_map, signed]
      congr 6
      exact Finset.sum_congr rfl fun j hj => by simp only [if_pos hj]
    rw [ev₀_bind, ev₀_bind, resp, resp]
    simp only [PMF.pure_bind, ev₀_pure, PMF.pure_map, Option.elim_some]
    have sum (v v' : Party Y.ρ → Response) : signed (Γ := Y.G) q.set i v' = signed (Γ := Y.G) q.set i v + signed (Γ := Y.G) q.set i fun j => v' j - v j := by
      unfold signed
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by by_cases c : i < j <;> simp only [c, if_true, if_false] <;> abel
    rw [sum (fun j => maskIn g (s.1.2.2.pair j, ct, Glaze.Game.number b n)), ← add_assoc]
    rfl
  all_goals simp only [ev₀_pure, PMF.pure_map]; rfl
theorem round_twin (id x k z) : ev₂ g' i u os (feed u.secrets (roundProg i (repair p' s) id x) 0) k z =
    (ev₂ g i u os (feed u.secrets (roundProg i s id x) 0) k z).map fun r => (((r.1.1.1, repair p' r.1.1.2), r.1.2), r.2) := by
  unfold roundProg
  show ev₂ g' i u os (feed u.secrets ((s.2 id).elim _ _) 0) k z = _
  cases s.2 id with
  | none => exact (PMF.pure_map (fun r => (((r.1.1.1, repair p' r.1.1.2), r.1.2), r.2)) (((Said₂.inner Said.refused, s), k), z)).symm
  | some r =>
    simp only [Option.elim_some]
    rw [feed_after _ _ (by exact fun _ => trivial), feed_after _ _ (by exact fun _ => trivial), ev₂_bind, ev₂_bind, ev₂_map, ev₂_map, ev₂_hash, ev₂_hash,
      PMF.pure_map, PMF.pure_map, PMF.pure_bind, PMF.pure_bind, feed_map, feed_map, ev₂_map, ev₂_map, h.plain _ rfl]
    show PMF.map _ (ev₂ g' i u os (feed u.secrets (r.next _ p' i x) 0) k z) = _
    rw [next_twin h, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun a => ?_)
    obtain ⟨⟨_ | _, _⟩, _⟩ := a <;> rfl
theorem step₂_twin (x t k z) : ev₂ g' i u os (Streams.step₂ u i run x (repair p' s) t) k z =
    (ev₂ g i u os (Streams.step₂ u i run x s t) k z).map fun r =>
      ((((shifted (gap g g' s.1.2.2.pair p' i s.1.2.1 x) r.1.1.1.1, repair p' r.1.1.1.2), r.1.1.2), r.1.2), r.2) := by
  have plain (y) (n : ∀ id b, y ≠ .inr (.answer id b)) (F F' : (Said Y.G × State₂ Y.G) × Draws.Store (Γ := Y.G) (routine Y.ρ Y.shape).draws → Said₂ Y.G)
      (hF : ∀ r, F' ((r.1.1, repair p' r.1.2), r.2) = F r) :
      ev₂ g' i u os ((fun r => ((F' r, r.1.2), r.2)) <$> inner₅ i u run (fun _ => none) y (repair p' s) t) k z =
      (ev₂ g i u os ((fun r => ((F r, r.1.2), r.2)) <$> inner₅ i u run (fun _ => none) y s t) k z).map fun r =>
        ((((shifted 0 r.1.1.1.1, repair p' r.1.1.1.2), r.1.1.2), r.1.2), r.2) := by
    rw [ev₂_map, ev₂_map, inner_twin h hN i u os run _ y n, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun a => by simp only [Function.comp, hF, shifted_zero])
  have round (id x) (e : ∀ s, outer i (.inr x) s = (roundProg i s id x).via fun y => call (R := Steps.Ans Y.G) (.inl y)) :
      ev₂ g' i u os (Streams.step₂ u i run (.inr x) (repair p' s) t) k z = (ev₂ g i u os (Streams.step₂ u i run (.inr x) s t) k z).map fun r =>
        ((((shifted 0 r.1.1.1.1, repair p' r.1.1.1.2), r.1.1.2), r.1.2), r.2) := by
    rw [step₂_round _ _ _ _ _ id _ (e _), step₂_round _ _ _ _ _ id _ (e _), ev₂_map, ev₂_map, round_twin h hN, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun a => by simp only [Function.comp, shifted_zero])
  rcases x with x | x
  · exact plain (.inl x) nofun (fun r => .inner r.1.1) (fun r => .inner r.1.1) fun _ => rfl
  cases x
  case pool1 id S B => exact plain (.inr (.join id S B)) nofun (fun r => if r.1.1 = .done then .line ((r.1.2.2 id).elim 0 (·.own)) else .inner .refused) _ fun _ => rfl
  case prove id b n x =>
    exact plain (.inr (.prove id b n x)) nofun (fun r => if r.1.1 = .refused then .inner .refused else
      .proved r.1.1 ((s.2 id).elim 0 fun p => (p.coins (Glaze.Game.number b n)).link p.lam)) _ fun _ => rfl
  case answer id b x =>
    rw [step₂_answer, step₂_answer, ev₂_map, ev₂_map, show received i (repair p' s) id b x = received i s id b x from rfl,
      answer_twin h hN i u os run _ id b x, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun a => ?_)
    obtain ⟨⟨⟨⟨y, _⟩, _⟩, _⟩, _⟩ := a
    cases y <;> rfl
  case pool7 id x =>
    have nd (s : State₂ Y.G) : Common.NoDraw (roundProg i s id (.pool7 id x)) := by
      unfold roundProg
      cases s.2 id
      · trivial
      · exact noDraw_bind (by exact fun _ => trivial) fun _ => noDraw_bind (noDraw_bind (noDraw_members _ _ _ (by exact fun _ _ => trivial))
          fun _ => trivial) fun _ => trivial
    have e := round_twin h hN i u os id (.pool7 id x) k z
    have e' : ev₂ g i u os (feed u.secrets (roundProg i s id (.pool7 id x)) 0) k z = _ :=
      round_twin (p' := s.1.2.2.pair) ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ hN i u os id (.pool7 id x) k z
    rw [feed_still _ _ (nd _), feed_still _ _ (nd _)] at e
    rw [feed_still _ _ (nd _)] at e'
    rw [step₂_ready _ _ _ _ _ _ _ (nd _), step₂_ready _ _ _ _ _ _ _ (nd _), ev₂_bind, ev₂_bind, e, e', PMF.bind_map, PMF.bind_map, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    simp only [Function.comp]
    rw [ev₂_map, ev₂_map, show repair p' (repair s.1.2.2.pair a.1.1.2) = repair p' (repair s.1.2.2.pair a.1.1.2) from rfl,
      inner_twin (s := repair s.1.2.2.pair a.1.1.2) h hN i u os run _ (.inr (.ready id)) nofun, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun a => by simp only [Function.comp, gap, shifted_zero])
  case commit id b => exact plain (.inr (.commit id b)) nofun (fun r => .inner r.1.1) (fun r => .inner r.1.1) fun _ => rfl
  case reveal id b x y => exact plain (.inr (.reveal id b x y)) nofun (fun r => .inner r.1.1) (fun r => .inner r.1.1) fun _ => rfl
  case score id b x => exact plain (.inr (.score id b x)) nofun (fun r => .inner r.1.1) (fun r => .inner r.1.1) fun _ => rfl
  all_goals exact round _ _ fun _ => rfl

end Refine.Glaze.Play
