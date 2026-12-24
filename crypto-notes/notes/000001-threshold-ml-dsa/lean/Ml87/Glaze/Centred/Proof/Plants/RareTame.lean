import Ml87.Glaze.Centred.Proof.Plants.Plan
-- A copy of `Glaze.Centred.Proof.Plants.RareTame` at the constants of ML-DSA-87.
/-! # Programs that avoid some calls, and programs that test a guess after a shift -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Rarely
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {Q α β ι σ : Type} {V : Q → Type} {C : Finset (Party Γ.ρ)}

/-- No path makes a call that `o` marks, and each result meets `P`. -/
def Tame {α : Type} (o : Q → Prop) (P : α → Prop) : Prog Q V α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Tame o P (k b)
  | .ask x k => ¬ o x ∧ ∀ r, Tame o P (k r)
namespace Tame
variable {o o' : Q → Prop} {P P' : α → Prop} {S : β → Prop} {p : Prog Q V α}
theorem bind {f : α → Prog Q V β} (h : Tame o P p) (hf : ∀ a, P a → Tame o S (f a)) : Tame o S (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem seq {f : α → Prog Q V β} (h : Tame o (fun _ => True) p) (hf : ∀ a, Tame o S (f a)) : Tame o S (p >>= f) := h.bind fun a _ => hf a
theorem map {f : α → β} (h : Tame o (fun a => S (f a)) p) : Tame o S (f <$> p) := h.bind fun _ a => a
theorem mono (h : Tame o P p) (i : ∀ a, P a → P' a) : Tame o P' p := bind_pure p ▸ h.bind (f := pure) i
theorem fewer (h : Tame o P p) (i : ∀ x, o' x → o x) : Tame o' P p := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact ⟨fun c => h.1 (i _ c), fun b => ih b (h.2 b)⟩
theorem all {f : α → β} (h : Tame o (fun _ => True) p) (i : ∀ a, S (f a)) : Tame o S (f <$> p) := map (h.mono fun a _ => i a)
theorem sample (l : PMF α) : Tame o (fun _ => True) (sample l : Prog Q V α) := fun _ => trivial
theorem call {x : Q} (h : ¬ o x) : Tame o (fun _ => True) (call x : Prog Q V _) := ⟨h, fun _ => trivial⟩
theorem ite {c : Prop} [Decidable c] {q : Prog Q V α} (h : c → Tame o P p) (h' : ¬ c → Tame o P q) : Tame o P (if c then p else q) := by
  split <;> [exact h ‹_›; exact h' ‹_›]
theorem elim {a : Option β} {f : β → Prog Q V α} (h : Tame o P p) (h' : ∀ b, Tame o P (f b)) : Tame o P (a.elim p f) := by cases a <;> [exact h; exact h' _]
theorem each {k : ℕ} {f : Fin k → Prog Q V α} (h : ∀ l, Tame o (fun _ => True) (f l)) : Tame o (fun _ => True) (each k f) := by
  induction k with
  | zero => trivial
  | succ k ih => exact (h 0).seq fun _ => (ih fun l => h l.succ).seq fun _ => trivial
theorem across [Fintype ι] {f : ι → Prog Q V α} (h : ∀ l, Tame o (fun _ => True) (f l)) : Tame o (fun _ => True) (across f) := map (each fun _ => h _)
theorem closed (q : Prog Empty Nil α) : Tame o (fun _ => True) (closed q : Prog Q V α) := by
  induction q with
  | ret a => trivial
  | draw _ _ ih => exact ih
  | ask x => exact x.elim
theorem serve {Q' : Type} {V' : Q' → Type} {h : (x : Q') → σ → Prog Q V (V' x × σ)} {I : σ → Prop} (hh : ∀ x s, I s → Tame o (I ·.2) (h x s)) (q : Prog Q' V' α)
    {s} (i : I s) : Tame o (I ·.2) (q.serve h s) := by
  induction q generalizing s with
  | ret a => exact i
  | draw _ _ ih => exact fun b => ih b i
  | ask x _ ih => exact (hh x s i).bind fun r j => ih r.1 j
variable {h h' : Host V σ} {I : σ → Prop} {s : σ}
/-- What the run can reach, if calls that are not marked keep `I` and give no verdict that `B` bars. -/
theorem reach {B : Bool → Prop} (t : Tame o P p) (hh : ∀ x s r, ¬ o x → I s → r ∈ (h x s).support → r.elim (¬ B ·) (I ·.2)) (i : I s) :
    ∀ r ∈ (ends h p s).support, r.elim (¬ B ·) fun r => P r.1 ∧ I r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨t, i⟩
  | draw l f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (t b) i r hb
  | ask x f ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have := hh x s y t.1 i hy
    rcases y with b | y
    · cases (PMF.mem_support_pure_iff ..).1 hb; exact this
    · exact ih y.1 (t.2 _) this r hb
/-- Hosts that agree on calls that are not marked give one run. -/
theorem same (t : Tame o P p) (e : ∀ x s, ¬ o x → I s → h x s = h' x s) (hh : ∀ x s r, ¬ o x → I s → .inr r ∈ (h x s).support → I r.2) (i : I s) :
    ends h p s = ends h' p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg _ (funext fun b => ih b (t b) i)
  | ask x f ih =>
    simp only [ends, ← e x s t.1 i]
    refine bind_congr_support _ fun r hr => ?_
    rcases r with b | r
    exacts [rfl, ih r.1 (t.2 _) (hh x s r t.1 i hr)]
end Tame

/-- The call names a shift of the key `k`. -/
def Shifts (k : Fin R) (y : Sub π Γ (Ext D R)) : Prop := ∃ w, y = .ext (.inl (.inr (k, .inl (.inr w))))
/-- The call names a shift or ends the run with the verdict true. -/
def Loud : Sub π Γ (Ext D R) → Prop | .ext (.inl (.inr (_, .inl (.inr _)))) | .stop true => True | _ => False
abbrev Quiet (P : α → Prop) (p : Code π D R α) : Prop := Tame Loud P p
theorem quiet_stop {P : α → Prop} : Quiet P (stop false : Code π D R α) := ⟨id, fun e => e.elim⟩
theorem quiet_stopIf {A : Prop} {v : Bool} (h : A → v = false) : Quiet (fun _ => True) (stopIf A v : Code π D R _) :=
  .ite (fun a => h a ▸ quiet_stop) fun _ => trivial
theorem quiet_safe (y : Chan π Γ) : Quiet (fun _ => True) (safe y : Code π D R _) := .call id
theorem quiet_fetch (i cm) (y : Use Γ.ρ) : Quiet (fun _ => True) (fetch C i cm y : Code π D R _) :=
  .ite (fun _ => quiet_safe (.use ..)) fun _ => (quiet_safe (.root ..)).seq fun _ => by cases y <;> exact quiet_safe (.pub _)
/-- Two programs that shift the key `k` and then end if `t` is that of a record in `S`, the first with the verdict true and the second with false. -/
inductive Guess {α : Type} (k : Fin R) (S : Set Record) (P : α → Prop) : Code π D R α → Code π D R α → Prop
  | halt : Guess k S P (stop false) (stop false)
  | shift (w : Pair) (f : Option (Input (signing D).scheme) → Code π D R α) : (∀ y, Quiet P (f y)) →
      Guess k S P (move k (.inr w) >>= fun y => stopIf (∃ x ∈ S, x.t = y.elim 0 (·.1.1.2)) true >>= fun _ => f y)
        (move k (.inr w) >>= fun y => stopIf (∃ x ∈ S, x.t = y.elim 0 (·.1.1.2)) false >>= fun _ => f y)
  | first {β : Type} (p : Code π D R β) (f f' : β → Code π D R α) : Quiet (fun _ => True) p → (∀ a, Guess k S P (f a) (f' a)) → Guess k S P (p >>= f) (p >>= f')
namespace Guess
variable {k : Fin R} {S : Set Record} {P : α → Prop} {P' : β → Prop} {p p' : Code π D R α}
theorem next (g : Guess k S P p p') {f : α → Code π D R β} (h : ∀ a, P a → Quiet P' (f a)) : Guess k S P' (p >>= f) (p' >>= f) := by
  induction g with
  | halt =>
    have e : (stop false >>= f : Code π D R β) = stop false := congrArg (Prog.ask _) (funext fun e : Empty => e.elim)
    rw [e]; exact halt
  | shift w g q => simp only [bind_assoc]; exact shift w _ fun y => (q y).bind h
  | first q g g' t _ ih => simp only [bind_assoc]; exact first _ _ _ t ih
theorem tame (g : Guess k S P p p') {o : Sub π Γ (Ext D R) → Prop} (i : ∀ x, o x → Loud x) (a : ∀ x, Shifts k x → ¬ o x) (b : ¬ o (.stop true)) : Tame o P p := by
  induction g with
  | halt => exact quiet_stop.fewer i
  | shift w g q => 
    have s (A : Prop) : Tame o (fun _ => True) (stopIf A true : Code π D R _) := .ite (fun _ => ⟨b, fun e => e.elim⟩) fun _ => trivial
    exact .seq (.call (a _ ⟨w, rfl⟩)) fun y => .seq (s _) fun _ => (q y).fewer i
  | first q g g' t _ ih => exact (t.fewer i).seq ih
/-- If early ends count nothing, the two programs have one value. -/
theorem zero (g : Guess k S P p p') {j} {z : Stock Γ π R₀} {u} {H : (x : Ext D R) → σ → PMF (x.Ans × σ)} (F) (s) :
    val (world C j z u H) (fun _ => 0) p F s = val (world C j z u H) (fun _ => 0) p' F s := by
  induction g generalizing s with
  | halt => rfl
  | shift w g q =>
    simp only [val_seq]
    refine congrArg (val _ _ _ · s) (funext fun r => ?_)
    unfold stopIf; split
    · simp only [stop, val_map, val_call, world, mean_pure, Sum.elim_inl]
    · rfl
  | first q g g' t _ ih => simp only [val_seq, ih]
end Guess

end Glaze.Game.Generated.Plants.Rarely
