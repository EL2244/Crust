import Pingo.Game.Inner.Directions.Lift
import Pingo.Game.Inner.Ledger.Unique

/-! # Pingo: the calls that read no direction -/
noncomputable section
namespace Pingo.Game.Direction
open Classical Function MeasureTheory
open Common Relation Ledger
open scoped ENNReal
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {e : Notes Γ}
  {s s' : St Γ} {x : Inner Γ} {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge}

/-- The ledger is legal, and a direction is recorded only after its proof. -/
structure Inv (C : Finset (Party Γ)) (l : Ledger Γ) (e : Notes Γ) : Prop where
  legal : Legal C l
  noted : ∀ i, e i ≠ none → ∃ ct L, l.place ct = some (i.1, i.2.1, L) ∧ l.Has (.prove ct i.2.2.1 i.2.2.2)
theorem Inv.cons (h : Inv C l e) (ok : l.Allows C T pick x) {a} : Inv C (⟨x, a⟩ :: l) e :=
  ⟨h.legal.cons a ok, fun i n => let ⟨ct, L, p, m⟩ := h.noted i n; ⟨ct, L, ok.place p, m.cons⟩⟩
theorem Inv.scored (h : Inv C l e) {pid b k j} (n : l.scored pid b k j = none) : e (pid, b, k, j) = none := by_contra fun q => by
  obtain ⟨ct, L, p, m⟩ := h.noted _ q
  obtain ⟨-, y, p', w, -⟩ := h.legal.backed m
  cases p.symm.trans p'; exact w n
theorem Inv.twist (h : Inv C l e) {pid b k j} (n : l.twist pid b k j = none) : e (pid, b, k, j) = none :=
  h.scored (scored_eq_none.2 fun c m => by obtain ⟨-, -, -, w, q, -⟩ := h.legal.backed m; cases n.symm.trans q)
theorem Inv.proved (h : Inv C l e) {ct k j pid b L} (ok : l.Allows C T pick (.prove ct k j)) (p : l.place ct = some (pid, b, L)) :
    e (pid, b, k, j) = none := by_contra fun q => by
  obtain ⟨ct', L', p', m⟩ := h.noted _ q
  cases place_ext p p'
  cases h.legal.bind_unique p p' ok.2.1 (h.legal.backed m).1
  exact ok.1 _ m

/-- One call in stage 6 on the lifted state, against the same call in stage 7. -/
def Moves (C : Finset (Party Γ)) (l : Ledger Γ) (x : Inner Γ) (e : Notes Γ) (s : St Γ)
    (p p' : St Γ → Common.P (x.Ans × St Γ)) : Prop := ∀ (t : Fips) (φ ψ : (x.Ans × St Γ) × Fips → ℝ≥0∞),
  (∀ a e' s' t', Inv C (⟨x, a⟩ :: l) e' → mean (cellsOf e' s') (fun v => φ ((a, s'.early v), t')) ≤ ψ ((a, s'), t')) →
  mean (cellsOf e s) (fun v => mean (lawWith fipsRo (p (s.early v)) t) φ) ≤ mean (lawWith fipsRo (p' s) t) ψ
theorem Moves.blind {p p' : St Γ → Common.P (x.Ans × St Γ)} (h : Inv C l e) (ok : l.Allows C T pick x)
    (hb : ∀ v, (∀ pid b k j, (s.early v).nonce 6 pid b k j = s.nonce 7 pid b k j) →
      p (s.early v) = (fun r => (r.1, r.2.early v)) <$> p' s)
    (hk : Ends (fun r => r.2.late = s.late) (p' s)) : Moves C l x e s p p' := fun t φ ψ H => by
  rw [mean_congr _ fun v hv => by rw [hb v fun _ _ _ _ => cells_nonce hv _, mean_lawWith_map], mean_comm]
  refine mean_mono _ fun r hr => ?_
  have q : r.1.2.cell = s.cell := funext fun i => by simp only [St.cell, hk.law t r hr]
  have := H r.1.1 e r.1.2 r.2 (h.cons ok)
  rwa [cellsOf, q] at this

/-- The calls that stages 6 and 7 pass to the true game and that read no attempt. -/
def Plain : Inner Γ → Prop
  | .read .. | .pool .. | .coins .. | .kappa .. | .list .. | .point .. | .toss .. | .content .. | .bind .. | .weights .. | .coin ..
  | .view .. | .part .. | .tryKey .. => True
  | _ => False
theorem truth_att (hx : Plain x) (s : Truth Γ) (v) :
    truth C key part l x { s with att := v } = (fun r => (r.1, { r.2 with att := v })) <$> truth C key part l x s := by
  cases x <;> first | exact hx.elim | simp only [truth, map_pure, Functor.map_map]
  case weights ct j w =>
    rcases (l.place ct).bind fun y => do pure (y.2.2, (← l.proved ct j).1, ← s.vals ct j) with _ | ⟨L, k, y, val⟩ <;> rfl
  case coin ct j x =>
    cases l.place ct <;> cases l.proved ct j <;> rfl
  case tryKey vw i x =>
    rcases (l.scene vw).bind fun y => (l.place y.ct).map (y, ·) with _ | ⟨y, _, b, L⟩
    · rfl
    · simp only [Option.elim_some]; split_ifs <;> rfl
theorem Moves.base (h : Inv C l e) (ok : l.Allows C T pick x) (hx : Plain x) :
    Moves C l x e s (base C key part l x) (base C key part l x) :=
  .blind h ok (fun v _ => by
    have := truth_att (C := C) (key := key) (part := part) (l := l) hx
      { s.toTruth with tapes := (layoutFor l x).elim s.tapes (s.at C) } fun p b k j => v (p, b, k, j)
    rw [Game.base, Game.base, Functor.map_map]
    exact (congrArg _ this).trans (Functor.map_map ..)) (Ends.map_all _ fun _ => rfl)
theorem Moves.pass (h : Inv C l e) (ok : l.Allows C T pick x) (p : Common.P x.Ans) :
    Moves C l x e s (fun s => (·, s) <$> p) (fun s => (·, s) <$> p) :=
  .blind h ok (fun _ _ => by simp only [Functor.map_map]) (Ends.map_all _ fun _ => rfl)
theorem Moves.opens {ct j last} (h : Inv C l e) (ok : l.Allows C T pick (.opens ct j last)) :
    Moves C l (.opens ct j last) e s (opens key part 6 l ct j last) (opens key part 7 l ct j last) := by
  refine .blind h ok (fun v hv => ?_) ?_ <;> unfold Game.opens <;> rcases l.place ct with _ | ⟨pid, b, L⟩
  · rfl
  · simp only [Option.elim_some, Nat.reduceLT, if_true, pure_bind, map_bind, map_pure, hv]
    cases last <;> rfl
  · exact rfl
  · simp only [Option.elim_some, Nat.reduceLT, if_true, pure_bind]
    exact Ends.seq _ fun _ => by cases last <;> exact rfl
theorem Moves.respond {vw j} (h : Inv C l e) (ok : l.Allows C T pick (.respond vw j)) :
    Moves C l (.respond vw j) e s (stage C key part 6 l (.respond vw j)) (stage C key part 7 l (.respond vw j)) := by
  refine .blind h ok (fun v hv => ?_) ?_ <;>
    simp only [stage, Game.base, truth, layoutFor, Nat.reduceLT, if_true, if_false]
  · rcases hs : l.scene vw with _ | y
    · rfl
    rcases hp : l.place y.ct with _ | ⟨pid, b, L⟩
    · simp only [Option.bind_some, hp]; rfl
    have : ((s.early v).att pid b y.k j).elim 0 (·.nonce) = s.nonce 7 pid b y.k j := hv pid b y.k j
    simp only [Option.bind_some, hp, Option.map_some, Option.elim_some, this]
    split_ifs <;> simp only [map_bind, map_pure, pure_bind] <;> rfl
  · exact Ends.elim (fun _ => rfl) fun _ _ => Ends.ite (fun _ => Ends.seq _ fun _ => rfl) fun _ => rfl
end Pingo.Game.Direction
