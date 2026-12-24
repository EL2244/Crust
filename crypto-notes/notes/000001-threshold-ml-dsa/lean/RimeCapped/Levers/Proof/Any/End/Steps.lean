import RimeCapped.Levers.Proof.Any.End.Flat
import RimeCapped.Levers.Proof.Any.End.Late
import RimeCapped.Levers.Proof.End.Steps
/-! # Any T of N: the steps of the joint host, call by call -/
noncomputable section
namespace RimeCapped.Levers.Any.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro below hro_some hro_none mem_hro serve_hash Loaded ball)
open Levers.End (Tidy seekLaw fill mean_each)
open scoped ENNReal
variable {G : Sharing} {S : Source G}

/-- The armed value of a draw. -/
def toss (join : Option (Join G)) (T : Table) : PMF (Option (Out × Challenge)) := join.elim (.pure none) fun x =>
  (coin (G.ρ.g / G.ρ.k / G.ρ.M ^ #x.S.honest)).bind fun β => if β then tries (seekLaw G.ρ (ball T)) (2 ^ 19) else .pure none
def armOf (shown : Key G) (t : Vec 6 Fq) (i : Party G) (join : Option (Join G)) (o : Option (Out × Challenge)) : Option (Box.Arm G) :=
  join.bind fun x => o.map fun o => Sim.arm shown t i x (o.2 - G.ρ.fixed)
/-- The toss of a team that is not aimed. -/
def fresh (o : Option (Out × Challenge)) : Sim.Toss G := ⟨o, fun _ => false, 0⟩
/-- H as the caller sees it. -/
def look (s : Sim.State G) (y : Bytes) (T : Table) : PMF (Out × Table) := (s.written y).elim (hro y T) fun o => .pure (o, T)
/-- The rank, the pick, the written value and whether the planted value is the pick, from the challenges cs, the number i and the uniform rank n. -/
def sow (z : Aiming G) (cs : Fin G.ρ.G → Challenge) (i : Fin G.ρ.g) (n : Fin G.ρ.k) :
    Fin G.ρ.k × Option (Bytes × Challenge) × Option (Bytes × Out) × Bool :=
  let p := Levers.Sim.plant z.t.val.arm cs i
  let cs := p.elim cs fun p => update cs p.1 p.2.2
  let hit := p.bind fun p => Levers.Sim.ranked cs (z.x.rate z.k.I z.a cs) p.1
  (hit.getD n, picked z.x.rate z.x.mu z.k.I z.a cs (hit.getD n), p.map fun p => (z.y p.1, p.2.1), hit.isSome)
/-- The record of the team after the aim, for the pick q and the coins. -/
def Aiming.team (z : Aiming G) (q : Option (Bytes × Challenge)) (coins : Party G → Bool) : Team G :=
  q.elim z.t fun q => { z.t with aim := some (z.k.I, q.1), val := ⟨z.t.val.arm, coins, q.2⟩ }
namespace Joint
variable (u : Joint S)
def meet (y : Bytes) : Joint S := { u with s := { u.s with met := y :: u.s.met } }
def lose : Joint S := { u with s := { u.s with lost := true } }
def drawn (i : Party G) (ℓ : ℕ) (join : Option (Join G)) (keys : G.ρ.Keys) (k : G.ρ.Index) (τ : Sim.Toss G) (arm : Option (Box.Arm G)) :
    Joint S :=
  ⟨{ u.s with log := u.s.log.drawn (i, (u.b.books i).att) ℓ join (Row.low k) keys k τ }, u.owner, drawnBox u.b i ℓ arm k⟩
def put (n : Name G) (v : Attempt G) (b : Box.State S) : Joint S := ⟨{ u.s with log := u.s.log.put n v }, u.owner, b⟩
def aimed (n : Name G) (z : Aiming G) (t : Team G) (p : Option (Bytes × Out)) : Joint S :=
  ⟨{ u.s with
    log := { u.s.log.put n { z.v with stage := .shown } with teams := update u.s.log.teams z.m (some t), aimed := z.x.mu :: u.s.log.aimed }
    written := p.elim u.s.written fun p => update u.s.written p.1 (some p.2), met := List.ofFn z.y ++ u.s.met }, claim u.owner z.y z.m, u.b⟩
def flag (n : Name G) (v : Attempt G) (t : Team G) (y : Bytes) (β : Bool) : Joint S := ⟨{ u.s with log := u.s.log.flag n v t y β }, u.owner, u.b⟩
end Joint

theorem law_readP (s : Sim.State G) (y : Bytes) (T : Table) : lawWith hro (readP s y) T = look s y T := by
  unfold readP look
  cases s.written y
  · exact lawWith_call _ _ _
  · rfl

variable (a : Rho × Mat) (shown : Key G) (img : Vec 6 Fq → Vec 6 Fq) (u : Joint S) (T : Table)
theorem mean_step (c : Core.Call G) (φ : c.Reply × Joint S × Table → ℝ≥0∞) : mean (step a shown img c (u, T)) φ =
    mean (lawWith hro ((Sim.answer shown img c u.s).serve (below (Box.answer false S a.2)) u.b) T) fun r =>
      φ (r.1.1.1, ⟨r.1.1.2, mark c u.s u.owner, r.1.2⟩, r.2) := by
  simp only [step, under, joint, mean_map, mean_lawWith_map]
theorem serve_box (c : Box.Call G) (b : Box.State S) :
    (Sim.box c).serve (below (Box.answer false S a.2)) b = sample (Box.answer false S a.2 c b) := serve_call _ _ _
theorem serve_hash' (y : Bytes) (b : Box.State S) :
    (Sim.hash y).serve (below (Box.answer false S a.2)) b = (·, b) <$> call y := serve_call _ _ _
section
variable {α β : Type} (b : Box.State S) (φ : (β × Box.State S) × Table → ℝ≥0∞)
theorem run_box (c : Box.Call G) (f : c.Reply → Box.Player G β) :
    mean (lawWith hro ((Sim.box c >>= f).serve (below (Box.answer false S a.2)) b) T) φ = mean (Box.answer false S a.2 c b) fun r =>
      mean (lawWith hro ((f r.1).serve (below (Box.answer false S a.2)) r.2) T) φ := by
  rw [serve_seq, serve_box, mean_lawWith_sample_seq]
theorem run_hash (y : Bytes) (f : Out → Box.Player G β) :
    mean (lawWith hro ((Sim.hash y >>= f).serve (below (Box.answer false S a.2)) b) T) φ = mean (hro y T) fun r =>
      mean (lawWith hro ((f r.1).serve (below (Box.answer false S a.2)) b) r.2) φ := by
  rw [serve_seq, serve_hash', mean_lawWith_seq, mean_lawWith_map, lawWith_call]
theorem run_sample (l : PMF α) (f : α → Box.Player G β) :
    mean (lawWith hro ((sample l >>= f).serve (below (Box.answer false S a.2)) b) T) φ = mean l fun r =>
      mean (lawWith hro ((f r).serve (below (Box.answer false S a.2)) b) T) φ := mean_bind _ _ _
attribute [local irreducible] sampleInBall in
theorem run_seek (hT : Loaded T) (f : Option (Out × Challenge) → Box.Player G β) (n : ℕ) :
    mean (lawWith hro ((firstSome (Sim.seek G) n >>= f).serve (below (Box.answer false S a.2)) b) T) φ = mean (tries (seekLaw G.ρ (ball T)) n) fun r =>
      mean (lawWith hro ((f r).serve (below (Box.answer false S a.2)) b) T) φ := by
  induction n with
  | zero => exact (mean_pure _ fun r => mean (lawWith hro ((f r).serve (below (Box.answer false S a.2)) b) T) φ).symm
  | succ n ih =>
    simp only [firstSome, Sim.seek, bind_assoc, pure_bind, tries, mean_bind', seekLaw, mean_map]
    refine (run_sample a T _ _ _ _).trans (congrArg _ (funext fun o => (run_hash a T _ _ _ _).trans ?_))
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hT (take 48 o) (length_take48 o))
    rw [hro_some hv, mean_pure, show ball T o = sampleInBall v by rw [ball, hv, Option.getD_some]]
    dsimp only
    split_ifs
    · rw [Option.elim_some, Option.elim_some, pure_bind, mean_pure']
    · exact ih
attribute [local irreducible] candidate sampleInBall in
theorem run_challenges (hm : Tidy G.ρ) (hT : Loaded T) {mu : Bytes} (h64 : mu.length = 64) (I : G.ρ.Places) (x : Vec 6 ℤ)
    (new : ∀ m, T (mu ++ w1Encode (candidate I x m)) = none) (f : (Fin G.ρ.G → Challenge) → Box.Player G β) :
    mean (lawWith hro ((challenges Sim.hash mu I x >>= f).serve (below (Box.answer false S a.2)) b) T) φ = mean (unif (Fin G.ρ.G → Out)) fun os =>
      mean (lawWith hro ((f (ball T ∘ os)).serve (below (Box.answer false S a.2)) b) (fill T (fun m => mu ++ w1Encode (candidate I x m)) os)) φ := by
  have e : challenges (Sim.hash (G := G)) mu I x = (challenges call mu I x : P _).via Sim.hash := by
    simp only [challenges, via_each, via_map, challengeOf, via_bind, via_call, via_pure]
  rw [serve_seq, e, serve_hash _ _ _ call (serve_hash' a), via_self, mean_lawWith_seq, mean_lawWith_map, challenges]
  exact mean_each mu (candidate I x) h64 (hm.inj I x) T hT new fun r =>
    mean (lawWith hro ((f r.1).serve (below (Box.answer false S a.2)) b) r.2) φ
end
theorem step_pure {c : Core.Call G} {r : c.Reply × Sim.State G} (h : Sim.answer shown img c u.s = pure r) :
    step a shown img c (u, T) = .pure (r.1, ⟨r.2, mark c u.s u.owner, u.b⟩, T) :=
  ext_mean fun φ => by rw [mean_step, h, serve_pure, mean_lawWith_pure, mean_pure]
theorem step_box {c : Core.Call G} {c' : Box.Call G} {f : c'.Reply → c.Reply × Sim.State G}
    (h : Sim.answer shown img c u.s = f <$> Sim.box c') : step a shown img c (u, T) =
      (Box.answer false S a.2 c' u.b).map fun r => ((f r.1).1, ⟨(f r.1).2, mark c u.s u.owner, r.2⟩, T) :=
  ext_mean fun φ => by rw [mean_step, h, serve_map, serve_box, mean_lawWith_map, mean_lawWith_sample, mean_map]

theorem step_hash (y : Bytes) : step a shown img (.hash y) (u, T) = (look u.s y T).map fun r => (r.1, u.meet y, r.2) :=
  ext_mean fun φ => by
    rw [mean_step]
    simp only [Sim.answer, serve_map, serve_read, mean_lawWith_map, law_readP, mean_map]; rfl
theorem step_deal (rest : Vec 6 Fq) : step a shown img (.deal rest) (u, T) = .pure (if u.s.key.isSome then (none, u, T) else
    (some (img rest), { u with s := { u.s with key := some (img rest, img rest + rest) } }, T)) := by
  rw [step_pure a shown img u T rfl]; split_ifs <;> rfl
theorem step_books (i : Party G) : step a shown img (.books i) (u, T) = .pure (u.b.books i, u, T) := by
  rw [step_box a shown img u T rfl]; exact PMF.pure_map _ _
theorem step_slot (i : Party G) : step a shown img (.slot i) (u, T) = .pure ((), { u with b := (if i ∉ G.C.1 ∧ (u.b.books i).MayOpen then
    { u.b with books := update u.b.books i ((u.b.books i).opened 1), src := S.opened (i, (u.b.books i).next) u.b.src } else u.b) }, T) := by
  rw [step_box a shown img u T rfl]; exact PMF.pure_map _ _
theorem step_close (i : Party G) (ℓ : ℕ) : step a shown img (.close i ℓ) (u, T) = .pure ((), { u with b := (if ℓ ∈ (u.b.books i).slots then
    { u.b with books := update u.b.books i ((u.b.books i).closed {ℓ}), src := S.closed (i, ℓ) u.b.src } else u.b) }, T) := by
  rw [step_box a shown img u T rfl]; exact PMF.pure_map _ _
/-- The test of the simulator before a draw. -/
def Refuses (u : Joint S) (i : Party G) (ℓ : ℕ) (join : Option (Join G)) : Prop :=
  u.s.lost ∨ ¬ ((u.b.books i).MayDraw ℓ ∧ ∀ x ∈ join, u.s.log.MayJoin (i, (u.b.books i).att) x)
/-- The part of a draw after the toss. -/
def place (i : Party G) (ℓ : ℕ) (join : Option (Join G)) (keys : G.ρ.Keys) (τ : Sim.Toss G) (arm : Option (Box.Arm G)) :
    PMF (Option (G.ρ.Low × G.ρ.Keys) × Joint S × Table) :=
  if Fits u.b i ℓ arm then (unif G.ρ.Index).map fun k : G.ρ.Index => (some (Row.low k, keys), u.drawn i ℓ join keys k τ arm, T)
  else .pure (some (0, keys), u.lose, T)
theorem step_draw (hT : Loaded T) (i : Party G) (ℓ : ℕ) (join : Option (Join G)) :
    step a shown img (.draw i ℓ join) (u, T) = u.s.key.elim (.pure (none, u, T)) fun key => if Refuses u i ℓ join then .pure (none, u, T) else
      (unif G.ρ.Keys).bind fun keys => (toss join T).bind fun o => place u T i ℓ join keys (fresh o) (armOf shown key.1 i join o) := ext_mean fun φ => by
  rw [mean_step]
  obtain ⟨⟨key, s2, s3, s4, s5⟩, g, b⟩ := u
  cases key with
  | none => exact (mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm
  | some key =>
    refine (run_box a T _ _ (.books i) _).trans ((mean_pure _ _).trans ?_)
    simp only [Option.elim_some]
    by_cases h : s5 = true ∨ ¬ ((b.books i).MayDraw ℓ ∧ ∀ x ∈ join, s2.MayJoin (i, (b.books i).att) x)
    · rw [if_pos h, if_pos (c := Refuses ⟨⟨some key, s2, s3, s4, s5⟩, g, b⟩ i ℓ join) h]
      exact (mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm
    · rw [if_neg h, if_neg (c := Refuses ⟨⟨some key, s2, s3, s4, s5⟩, g, b⟩ i ℓ join) h]
      simp only [mean_bind]
      refine (run_sample a T _ _ _ _).trans (mean_congr _ fun keys _ => ?_)
      have last (o : Option (Out × Challenge)) := (run_box a T b (fun r => φ (r.1.1.1, ⟨r.1.1.2, g, r.1.2⟩, r.2)) (.draw i ℓ (armOf shown key.1 i join o))
        fun k => pure (k.join.elim (some (0, keys), (⟨some key, s2, s3, s4, true⟩ : Sim.State G)) fun k =>
          (some (low k, keys), ⟨some key, s2.drawn (i, (b.books i).att) ℓ join (low k) keys k (fresh o), s3, s4, s5⟩))).trans
        (show _ = mean (place ⟨⟨some key, s2, s3, s4, s5⟩, g, b⟩ T i ℓ join keys (fresh o) (armOf shown key.1 i join o)) φ by
          rw [box_draw, place]
          split_ifs
          · rw [mean_map, mean_map]; exact mean_congr _ fun k _ => mean_lawWith_pure _ _ _ _
          · rw [mean_pure, mean_pure]; exact mean_lawWith_pure _ _ _ _)
      rcases join with _ | x
      · exact (last none).trans (mean_pure _ fun o => mean (place _ T i ℓ none keys (fresh o) (armOf shown key.1 i none o)) φ).symm
      simp only [Option.elim_some, toss, bind_assoc, mean_bind]
      refine (run_sample a T _ _ _ _).trans (mean_congr _ fun β _ => ?_)
      cases β
      · simp only [Bool.false_eq_true, if_false, pure_bind, mean_pure]; exact last none
      · simp only [if_true]
        refine (run_seek a T _ _ hT _ _).trans (mean_congr _ fun o _ => ?_)
        cases o
        exacts [last none, last (some _)]
end RimeCapped.Levers.Any.End
