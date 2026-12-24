import Graupel.Keygen.Links.Proof.Sim.Send
import Graupel.Keygen.Links.Proof.Sim.Tools
/-! # The last store and the ideal game as hosts, with closed forms for their answers -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open Whole.Order (Takes)
open Graupel.Release (Entry)
variable {Λ : Tools} (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (v : Early)

/-- The oracles and the last store. -/
def lower : Hosting (Two (Two Oracle.Ans Stream.Ans) (Prim.Ans Λ)) (Answers × Mid Λ) := both (ro dist) (Mid.answer N C v)
abbrev Played := Bool × Whole.Run × Config (scheme F T N) × List Entry
def engine : (x : Whole.Call T N F ⊕ Names) → Played T N F → Whole.Code (Tamper.Named (Whole.Call.Ans T N F) Names x × Played T N F) :=
  (host T N C loads F).ideal N C
/-- The ideal game over the oracles. -/
def game : Hosting (Tamper.Named (Whole.Call.Ans T N F) Names) (Played T N F × Answers) := under (ro dist) (engine T N C loads F)
/-- The state of signing after i has stored p. -/
def install (g : Config (scheme F T N)) (i : Party) (p : Secrets) : Config (scheme F T N) :=
  ⟨{ g.log with pub := p.table }, update g.state i ⟨p, fun _ => .idle, fun _ => none⟩, ()⟩
variable {T N C loads F v}

/-! ## The last store -/
theorem lower_prim (x : Prim Λ) (o : Answers) (m : Mid Λ) :
    lawWith (lower N C v) (prim x) (o, m) = (Mid.answer N C v x m).map fun r => (r.1, o, r.2) := PMF.bind_pure _
theorem lower_oracles {α : Type} (p : Whole.Code α) (o : Answers) (m : Mid Λ) :
    lawWith (lower N C v) (p.via fun z => .ask (.inl z) .ret) (o, m) = (lawWith (ro dist) p o).map fun r => (r.1, r.2, m) := by
  rw [lawWith_via]
  exact (lawWith_abs (·, m) (fun x s => (PMF.bind_pure _).symm) p o).symm
/-- The answer on the tables, as a distribution. -/
def Tables.law (C : Finset Party) (x : Prim Λ) (t : Tables Λ) : PMF (x.Ans × Tables Λ) :=
  (lawWith (ro dist) (Tables.answer C x t) fun _ => none).map Prod.fst
theorem Mid.tables_eq (x : Prim Λ) (m : Mid Λ) : m.tables C x = (Tables.law C x m.t).map fun r => (r.1, { m with t := r.2 }) := by
  rw [Tables.law, PMF.map_comp]; rfl
theorem Tables.law_tag (i j e h) (t : Tables Λ) : Tables.law C (.tag i j e h) t = if j ∈ C then .pure ((t.known i j (i, j, .tag e h)).2.2, t)
    else (ro (fun _ => unif Key) (t.at i j (i, j, .tag e h)) t.tags).map fun r => (r.1, { t with tags := r.2 }) := by
  simp only [Tables.law, Tables.answer]
  split_ifs
  · exact PMF.pure_map ..
  · simp only [lawWith_map, lawWith_look, PMF.map_comp]; rfl
theorem Tables.law_test (i j e h y) (t : Tables Λ) : Tables.law C (.test i j e h y) t = if j ∈ C then (match e with
      | .vow c => (ro (fun _ => unif MoulinUnaided.Bits) (Λ.sid h.1, j, c.1) t.pads).map fun r : _ × _ => ({ t with pads := r.2 } : Tables Λ)
      | _ => PMF.pure t).map ((t.known i j (j, i, .tag e h)).2.2 = y, ·)
    else .pure (t.tags (t.at i j (j, i, .tag e h)) = some y, t) := by
  simp only [Tables.law, Tables.answer]
  split_ifs
  · cases e <;> simp only [lawWith_map, lawWith_look, PMF.map_comp, lawWith_pure, PMF.pure_map] <;> rfl
  · exact PMF.pure_map ..
theorem Tables.law_hash (x) (t : Tables Λ) : Tables.law C (.G x) t = if x.2.1 ∈ C then (ro (fun _ => unif Digest) x t.prints).bind fun a =>
      (ro (fun _ => unif MoulinUnaided.Bits) (x.1, x.2.1, a.1) t.pads).map fun b => ((a.1, b.1), { t with prints := a.2, pads := b.2 })
    else (ro (fun _ => unif Vow) x t.com).map fun r => (r.1, { t with com := r.2 }) := by
  simp only [Tables.law, Tables.answer]
  split_ifs
  · simp only [lawWith_seq, lawWith_look, PMF.map_bind, PMF.bind_map, lawWith_pure, PMF.pure_map, comp_def]; rfl
  · simp only [lawWith_map, lawWith_look, PMF.map_comp]; rfl
/-- The calls other than tags, tests and G. -/
def isOther : (Oracle ⊕ Stream) ⊕ Prim Λ → Bool | .inr (.tag ..) | .inr (.test ..) | .inr (.G _) => false | _ => true
theorem law_bare {Q σ : Type} {R : Q → Type} (h : Hosting R σ) (s : σ) (x : Prim Λ) (hx : isOther (.inr x) = false) (t : Tables Λ) :
    lawWith h (Tables.answer C x t.bare) s = (Tables.law C x t).map fun r => ((r.1, r.2.bare), s) := by
  cases x <;> cases hx
  · rw [Tables.law_tag]; simp only [Tables.answer]
    split_ifs
    · rw [PMF.pure_map]; rfl
    · simp only [lawWith_map, lawWith_look, PMF.map_comp]; rfl
  · rw [Tables.law_test]; simp only [Tables.answer]
    split_ifs
    · rename_i e _ _ _; cases e <;> simp only [lawWith_map, lawWith_look, PMF.map_comp, lawWith_pure, PMF.pure_map] <;> rfl
    · rw [PMF.pure_map]; rfl
  · rw [Tables.law_hash]; simp only [Tables.answer]
    split_ifs
    · simp only [lawWith_seq, lawWith_look, PMF.map_bind, PMF.bind_map, lawWith_pure, PMF.map_comp, comp_def]; rfl
    · simp only [lawWith_map, lawWith_look, PMF.map_comp]; rfl
/-- Channel code runs alike on the last store and on the tables of the simulator. -/
theorem running_chan {α : Type} {p : Steps Λ α} (hp : p.Calls isOther 0) (o : Answers) (m : Mid Λ) (u : Played T N F × Answers) :
    lawWith (game T N C loads F) (running T N C F p m.t.bare) u =
      (lawWith (lower N C v) p (o, m)).map fun r => ((r.1, r.2.2.t.bare), u) := by
  induction p generalizing m with
  | ret a => exact Eq.symm (PMF.pure_map _ (a, _))
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b (hp b) m)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    have hx : isOther x = false := by have := hp.1; cases e : isOther x <;> simp_all
    rcases x with z | x
    · cases hx
    have e : lawWith (game T N C loads F) (Tables.answer C x m.t.bare) u =
        (Mid.answer N C v x m).map fun r => ((r.1, r.2.t.bare), u) := by
      rw [law_bare _ _ x hx]
      cases x <;> cases hx <;> simp only [Mid.answer, Mid.tables_eq, PMF.map_comp] <;> rfl
    refine (lawWith_bind _ _ _).trans ?_
    rw [e, PMF.bind_map]
    show _ = PMF.map _ (PMF.bind (PMF.map _ _) _)
    rw [PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (by simpa [hx] using hp.2 r.1) r.2)
theorem Mid.draw_old {m : Mid Λ} {c : Read Λ} {y} (e : m.read c.x = some y) : m.draw v c = .pure (y, m) := by
  simp only [Mid.draw, Plant.planted, e, PMF.pure_map]
theorem Mid.draw_new {m : Mid Λ} {x} {n : Class} {f : n.Value ≃ Tools.Secret.Ans Λ x} (e : m.read x = none) (u : ¬ m.used n) :
    m.draw v ⟨x, some ⟨n, f⟩⟩ = .pure (f (v n), { m with read := update m.read x (some (f (v n))), used := update m.used n True }) := by
  simp only [Mid.draw, Plant.planted, e, if_neg u, PMF.pure_map]; congr!
theorem Mid.drew_new {m : Mid Λ} {i κ x n y} (e : m.read x = none) (a : ReadAt i κ x) (b : UsedAt i κ n) :
    Mid.Drew i κ m { m with read := update m.read x (some y), used := update m.used n True } := by
  refine ⟨rfl, fun z w h => ?_, fun z h => ?_, fun z h => ?_⟩
  · exact (update_of_ne (by rintro rfl; rw [e] at h; cases h) ..).trans h
  · by_cases c : z = x
    · exact .inr (c ▸ a)
    · exact .inl (by simpa only [update_of_ne c] using h)
  · by_cases c : z = n
    · exact .inr (c ▸ b)
    · exact .inl (by simpa only [update_of_ne c] using h)
/-- Once two fingerprints have met, the flag stays. -/
theorem lost_answer (x : Prim Λ) (m : Mid Λ) (l : m.lost) : ∀ r ∈ (Mid.answer N C v x m).support, r.2.lost := by
  have fix : ∀ i ι h x, ∀ m : Mid Λ, m.lost → ∀ r ∈ (m.fix N C i ι h x).support, r.lost := fun i ι h x m l r hr => by
    unfold Mid.fix at hr
    split at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact l
    · rwa [(PMF.mem_support_pure_iff ..).1 hr]
  have reveal : ∀ i ι, ∀ m : Mid Λ, m.lost → ∀ r ∈ (m.reveal N C i ι).support, r.2.lost := fun i ι m l r hr => by
    unfold Mid.reveal at hr
    split at hr
    · rwa [(PMF.mem_support_pure_iff ..).1 hr]
    split at hr
    · rwa [(PMF.mem_support_pure_iff ..).1 hr]
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact l
  have draw : ∀ c, ∀ r ∈ (m.draw v c).support, r.2.lost := fun c r hr => by
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact l
  have stream : ∀ i j x o, ∀ r ∈ (m.stream C v i j x o).support, r.2.lost := fun i j x o r hr => by
    unfold Mid.stream at hr
    split at hr
    · rwa [(PMF.mem_support_pure_iff ..).1 hr]
    · exact draw ⟨.inl _, _⟩ r hr
  intro r hr
  cases x <;> simp only [Mid.answer, Mid.tables] at hr
  case vow =>
    split at hr
    · rwa [(PMF.mem_support_pure_iff ..).1 hr]
    · obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact fix _ _ _ _ m l a ha
  case reveal =>
    split at hr
    · rwa [(PMF.mem_support_pure_iff ..).1 hr]
    · obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      split at hr
      · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact reveal _ _ m l a ha
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact reveal _ _ m l a ha
  case pad =>
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact reveal _ _ a (fix _ _ _ _ m l a ha) b hb
  all_goals obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  all_goals first | exact l | exact .inl l | exact draw ⟨.inr _, _⟩ a ha | exact stream _ _ _ _ a ha | (split at ha <;> exact stream _ _ _ _ a ha)
theorem lost_stays {α : Type} (p : Steps Λ α) {s : Answers × Mid Λ} (l : s.2.lost) :
    ∀ r ∈ (lawWith (lower N C v) p s).support, r.2.2.lost := by
  refine lawWith_inv (Inv := fun s : Answers × Mid Λ => s.2.lost) (fun x s l r hr => ?_) p l
  rcases x with z | x <;> obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exacts [l, lost_answer x _ l a ha]

/-! ## The ideal game -/
theorem engine_move (x : Move (scheme F T N)) (n s g l) : engine T N C loads F (.inl (.inl x)) (n, s, g, l) =
    (fun r => (r.1, n, r.2)) <$> if Open T N F s x then
      (fun r => (r.1, s, r.2, entries T N F g x r.1 ++ l)) <$> onOracle ((model F T N).answer x g)
    else pure (Tamper.refusal F T N x, s, g, l) := rfl
theorem engine_reply (i : Party) (x : Reply) (n s g l) : engine T N C loads F (.inl (.inr (.inr (i, x)))) (n, s, g, l) =
    (fun r => (r.1, n, r.2)) <$> if i ∉ honest N C then pure (none, s, g, l) else
      (fun | (some (.inl m), s) => (some m, s, g, l) | (some (.inr p), s) => (none, s, install T N F g i p, l)
           | (none, s) => (none, s, g, l)) <$> s.step T N C loads i x := rfl
theorem game_oracle (z : Oracle) (u : Played T N F) (o : Answers) : game T N C loads F (.inl (.inl (.oracle z))) (u, o) =
    (ro dist (.inl z) o).map fun r => (r.1, u, r.2) := by
  have : engine T N C loads F (.inl (.inl (.oracle z))) u = .ask (.inl z) fun r => .ret (r, u) := by
    obtain ⟨n, s, g, l⟩ := u
    rw [engine_move, if_pos (show Open T N F s (.oracle z) from trivial)]; rfl
  rw [game, under, this]; exact (PMF.map_bind ..).trans (by simp only [lawWith, PMF.pure_map]; rfl)
theorem game_stream (z : Stream) (u : Played T N F) (o : Answers) : game T N C loads F (.inl (.inr (.inl z))) (u, o) =
    (ro dist (.inr z) o).map fun r => (r.1, u, r.2) := by
  have : engine T N C loads F (.inl (.inr (.inl z))) u = .ask (.inr z) fun r => .ret (r, u) := rfl
  rw [game, under, this]; exact (PMF.map_bind ..).trans (by simp only [lawWith, PMF.pure_map]; rfl)
theorem running_oracles {α : Type} (p : Whole.Code α) (t : Tables Λ) (u : Played T N F) (o : Answers) :
    lawWith (game T N C loads F) (running T N C F (p.via fun z => .ask (.inl z) .ret) t) (u, o) =
      (lawWith (ro dist) p o).map fun r => ((r.1, t), u, r.2) := by
  induction p generalizing o with
  | ret a => exact Eq.symm (PMF.pure_map _ (a, _))
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b o)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    rcases z with z | z
    · show PMF.bind (game T N C loads F (.inl (.inl (.oracle z))) (u, o)) _ = PMF.map _ (PMF.bind _ _)
      rw [game_oracle, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
    · show PMF.bind (game T N C loads F (.inl (.inr (.inl z))) (u, o)) _ = PMF.map _ (PMF.bind _ _)
      rw [game_stream, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
/-- A reply to an honest party whose oracle answers are in the table. -/
theorem game_reply {i : Party} {x : Reply} {n : Bool} {s : Whole.Run} {g l o w} (hi : i ∈ honest N C) (t : Takes o (s.view i) (s.round i) x w) :
    game T N C loads F (.inl (.inr (.inr (i, x)))) ((n, s, g, l), o) =
      if ¬ s.Passes T N C loads i (s.view i) w (s.round i) then .pure (none, (n, { s with round := update s.round i 0 }, g, l), o)
      else if s.round i = 31 then .pure (none, (n, { s.note i x with round := update (s.note i x).round i 32 },
        install T N F g i ((s.note i x).secrets T N C i w), l), o)
      else (unif Padded).map fun u => let y := (s.note i x).send T N C i (s.round i + 1) w u; (some y.1, (n, y.2, g, l), o) := by
  obtain ⟨p, e, r⟩ := t.reads
  simp only [game, under, engine_reply, hi, not_true, if_false, lawWith_map, Order.step_some e, lawWith_seq,
    Order.law_of_reads r, PMF.pure_bind, Order.after]
  split_ifs <;> simp only [lawWith_pure, PMF.pure_map, lawWith_map, lawWith_sample, PMF.map_comp] <;> rfl
end Graupel.Keygen.Links
