import Quantum.Proof.Side
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # A relay's run on fixed side tables, with the bit of a message on each call

The bit lets the proof of Bridge count the relay's own calls on paths and the other calls on branches. -/
noncomputable section
namespace Quantum.Tagged
open Classical Function Common
open scoped ENNReal
variable {Q G Z α β γ σ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type}

abbrev Bit (RG : G → Type) : G × Bool → Type := fun g => RG g.1
/-- Drops the bit from each call. -/
def untag : Prog (G × Bool) (Bit RG) β → Prog G RG β
  | .ret a => .ret a
  | .draw p k => .draw p fun c => untag (k c)
  | .ask g k => .ask g.1 fun r => untag (k r)
theorem untag_tag (b : Bool) (p : Prog G RG β) : untag (tag b p) = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem untag_bind (p : Prog (G × Bool) (Bit RG) β) (f : β → Prog (G × Bool) (Bit RG) γ) :
    untag (p.bind f) = (untag p).bind fun a => untag (f a) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem tag_bind (b : Bool) (p : Prog G RG β) (f : β → Prog G RG γ) :
    tag b (p.bind f) = (tag b p).bind fun a => tag b (f a) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem lawWith_untag (h : (x : G) → σ → PMF (RG x × σ)) (p : Prog (G × Bool) (Bit RG) β) (s : σ) :
    lawWith h (untag p) s = lawWith (R := Bit RG) (fun y => h y.1) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact congrArg (h x.1 s).bind (funext fun r => ih r.1 r.2)
theorem calls_untag {c : G → Bool} {p : Prog (G × Bool) (Bit RG) β} {n : ℕ} (h : Law.Calls (fun y => c y.1) p n) :
    Law.Calls c (untag p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- An entry of a path without its bit. -/
def drop (y : (x : G × Bool) × Bit RG x) : (x : G) × RG x := ⟨y.1.1, y.2⟩
theorem walk_untag {p : Prog (G × Bool) (Bit RG) β} {l e} (w : Walk p l e) :
    Walk (untag p) (l.map drop) (e.map Prod.fst) := by
  induction w with
  | stop p => exact .stop _
  | wait x k => exact .wait _ _
  | ask x k r l e _ ih => exact Walk.ask x.1 (fun r => untag (k r)) r _ _ ih
  | draw p k b l e hb _ ih => exact .draw _ _ b _ _ hb ih
theorem walk_of_untag {p : Prog (G × Bool) (Bit RG) β} {l e} (w : Walk (untag p) l e) :
    ∃ l' e', Walk p l' e' ∧ l = l'.map drop ∧ e = e'.map Prod.fst := by
  induction p generalizing l e with
  | ret a => cases w; exact ⟨[], none, .stop _, rfl, rfl⟩
  | draw p k ih =>
    rw [untag] at w
    cases w with
    | stop => exact ⟨[], none, .stop _, rfl, rfl⟩
    | draw _ _ b _ _ hb w => obtain ⟨l', e', w', h⟩ := ih b w; exact ⟨l', e', .draw _ _ b _ _ hb w', h⟩
  | ask x k ih =>
    rw [untag] at w
    cases w with
    | stop => exact ⟨[], none, .stop _, rfl, rfl⟩
    | wait => exact ⟨[], some x, .wait _ _, rfl, rfl⟩
    | ask _ _ r _ _ w =>
      obtain ⟨l', e', w', rfl, rfl⟩ := ih r w
      exact ⟨⟨x, r⟩ :: l', e', Walk.ask x k r _ _ w', rfl, rfl⟩
/-- Two counts add to a count of the calls that either marks. -/
theorem calls_add {c c₁ c₂ : Q → Bool} (hc : ∀ x, c x → c₁ x ∨ c₂ x) {p : Prog Q R β} {n₁ n₂ : ℕ} (h₁ : Law.Calls c₁ p n₁)
    (h₂ : Law.Calls c₂ p n₂) : Law.Calls c p (n₁ + n₂) := by
  induction p generalizing n₁ n₂ with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h₁ b hb) (h₂ b hb)
  | ask x k ih =>
    have a := h₁.1; have b := h₂.1
    have d : (c x).toNat ≤ (c₁ x).toNat + (c₂ x).toNat := by
      have := hc x; revert this; cases c x <;> cases c₁ x <;> cases c₂ x <;> simp
    exact ⟨by omega, fun r => Law.calls_mono (ih r (h₁.2 r) (h₂.2 r)) (by omega)⟩
theorem plain_fixSide {a : G → Bool} (v : (z : Z) → V z) {f : Prog (G ⊕ Z) (Two RG V) β} {k : ℕ}
    (h : Law.Plain (Sum.elim a fun _ => true) f k) : Law.Plain a (fixSide v f) k := by
  induction f generalizing k with
  | ret b => trivial
  | draw p f ih => exact h.elim
  | ask x f ih =>
    rcases x with x | z
    · exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
    · exact (ih _ (h.2.2 _)).mono (Nat.sub_le ..)
theorem plain_tag {a : G → Bool} {f : Prog G RG β} {k : ℕ} (h : Law.Plain a f k) :
    Law.Plain (fun y : G × Bool => a y.1 && !y.2) (tag false f) k := by
  induction f generalizing k with
  | ret b => trivial
  | draw p f ih => exact h.elim
  | ask x f ih => exact ⟨by simpa using h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem calls_tag_true (f : Prog G RG β) : Law.Calls (fun y : G × Bool => !y.2) (tag true f) 0 := by
  induction f with
  | ret b => trivial
  | draw p f ih => exact fun b _ => ih b
  | ask x f ih => exact ⟨le_rfl, ih⟩

variable (W : Relay R RG) (o : Q → Bool) (v : (z : W.Z) → W.V z)
/-- The relay's run on the side tables v, where a call carries the bit true if it answers a message. -/
def marks : Prog Q R α → W.σ → Prog (G × Bool) (Bit RG) α
  | .ret a, _ => .ret a
  | .draw p k, s => .draw p fun b => marks (k b) s
  | .ask x k, s => (tag (!o x) (fixSide v (W.answer x s))).bind fun r => marks (k r.1) r.2
theorem fixSide_marked (x : Q) (s : W.σ) :
    fixSide (V := W.V) v ((W.marked o).answer x s) = tag (!o x) (fixSide v (W.answer x s)) := by
  unfold Relay.marked
  dsimp only
  generalize W.answer x s = t
  induction t with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask y k ih =>
    rcases y with g | z
    · exact congrArg _ (funext ih)
    · exact ih _
theorem marks_eq (p : Prog Q R α) (s : W.σ) :
    marks W o v p s = fixSide (V := W.V) v (Prod.fst <$> p.serve (W.marked o).answer s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    have e : fixSide (V := W.V) v (Prod.fst <$> (Prog.ask x k).serve (W.marked o).answer s) =
        (fixSide (V := W.V) v ((W.marked o).answer x s)).bind fun r =>
          fixSide (V := W.V) v (Prod.fst <$> (k r.1).serve (W.marked o).answer r.2) :=
      (congrArg _ (Law.bind_assoc _ _ _)).trans (fixSide_bind _ _ _)
    refine Eq.trans ?_ e.symm
    refine Eq.trans ?_ (congrArg (fun t => Prog.bind t _) (fixSide_marked W o v x s)).symm
    exact congrArg (Prog.bind _) (funext fun r => ih r.1 r.2)
theorem untag_marks (p : Prog Q R α) (s : W.σ) :
    untag (marks W o v p s) = fixSide v (Prod.fst <$> p.serve W.answer s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    rw [Prog.serve, Law.map_eq _ (Prog.bind _ _), Law.bind_assoc, fixSide_bind, marks, untag_bind, untag_tag]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem untag_run (p : Prog Q R α) : untag ((W.marked o).run p) = W.run p := by
  have all : ∀ (s : W.σ) (T : Side W.V), untag ((W.marked o).go p s T) = W.go p s T := by
    induction p with
    | ret a => exact fun _ _ => rfl
    | draw p k ih => exact fun s T => congrArg _ (funext fun b => ih b s T)
    | ask x k ih =>
      intro s T
      refine (untag_bind _ _).trans ?_
      refine (congrArg (fun t => (untag t).bind _) (down_marked W o x s T)).trans ?_
      refine (congrArg (fun t => Prog.bind t _) (untag_tag (!o x) (down W.ν (W.answer x s) T))).trans ?_
      exact congrArg (Prog.bind _) (funext fun r => ih r.1.1 r.1.2 r.2)
  rw [Relay.run_eq, Relay.run_eq]; exact all _ _
/-- A routine as the relay serves it in the state s. -/
def served (f : Prog Q R β) (s : W.σ) : Prog G RG β := fixSide v (Prod.fst <$> f.serve W.answer s)
variable {W o} {a : G → Bool} {k : ℕ} (hW : Law.Pointwise o (Sum.elim a fun _ => true) k W.answer)
include hW
theorem plain_served {f : Prog Q R β} {j : ℕ} (h : Law.Plain o f j) (s : W.σ) : Law.Plain a (served W v f s) (j * k) := by
  obtain ⟨g, pl, e⟩ := Law.Plain.serve hW h s
  have : Prod.fst <$> f.serve W.answer s = g := by
    rw [e, Law.map_eq, Law.map_bind]
    clear e pl
    induction g with
    | ret b => rfl
    | draw p g ih => exact congrArg _ (funext ih)
    | ask x g ih => exact congrArg _ (funext ih)
  rw [served, this]; exact plain_fixSide v pl
/-- A routine keeps the relay's state, so the run goes on from that state. -/
theorem marks_bind {f : Prog Q R β} {j : ℕ} (h : Law.Plain o f j) (K : β → Prog Q R α) (s : W.σ) :
    marks W o v (f.bind K) s = (tag false (served W v f s)).bind fun b => marks W o v (K b) s := by
  induction f generalizing j with
  | ret b => rfl
  | draw p f ih => exact h.elim
  | ask x f ih =>
    obtain ⟨g, -, e⟩ := hW x s h.1
    have hx : (!o x) = false := by simpa using h.1
    change marks W o v (.ask x fun r => (f r).bind K) s = _
    rw [marks, served, Prog.serve, hx, e, Law.map_eq _ (Prog.bind _ _), Law.bind_assoc, Law.map_bind, Law.map_eq,
      fixSide_bind, fixSide_bind, tag_bind, tag_bind, Law.bind_assoc, Law.bind_assoc]
    exact congrArg _ (funext fun r => ih r (h.2.2 r))
theorem marks_each (n : ℕ) {f : Fin n → Prog Q R β} (h : ∀ i, ∃ j, Law.Plain o (f i) j) (K : (Fin n → β) → Prog Q R α)
    (s : W.σ) : marks W o v ((each n f).bind K) s =
      (each n fun i => tag false (served W v (f i) s)).bind fun b => marks W o v (K b) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨j, h0⟩ := h 0
    change marks W o v (((f 0).bind fun a => (each n fun i => f i.succ).bind fun u =>
      .ret (Fin.cons a u : Fin (n + 1) → β)).bind K) s = ((tag false (served W v (f 0) s)).bind fun a =>
      (each n fun i => tag false (served W v (f i.succ) s)).bind fun u => .ret (Fin.cons a u : Fin (n + 1) → β)).bind _
    rw [Law.bind_assoc, Law.bind_assoc, marks_bind v hW h0]
    refine congrArg _ (funext fun a => ?_)
    rw [Law.bind_assoc, Law.bind_assoc, ih fun i => h i.succ]
    rfl
end Quantum.Tagged
