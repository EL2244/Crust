import Ogive.Proof.Plan.ThreeHideInv
import Ogive.Proof.Shared.CallsLogic
/-! # Three signers on the box of terms: the vault reads no cell directly and writes nothing -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Logic
variable {Γ : Setting} {α : Type}

/-- The count of such calls. -/
abbrev bad : Logic (C Γ) := prog isBad
theorem spare_sec (c : Sec Γ) (h : isBad c = false := by rfl) : bad.U (sec c) 0 := of_calls (Prog.Calls.call_zero h _)
theorem spare_via (r : (z : Ora .three Γ) → C Γ z.Ans) (h : ∀ z, bad.U (r z) 0) (p : Three.Code Γ α) : bad.U (p.via r) 0 :=
  of_calls ((Prog.Calls.via (k := 0) (fun z => (h z).1.mono (Nat.zero_le _)) (Prog.Calls.none p 0)).mono (by omega))
theorem spare_run (p : Three.Code Γ α) : bad.U (run p) 0 := spare_via _ (fun _ => spare_sec _) p
theorem spare_open' (p : Three.Code Γ α) : bad.U (open' p) 0 := spare_via _ (fun _ => spare_sec _) p
theorem spare_bind {β : Type} {x : C Γ α} {f : α → C Γ β} (h : bad.U x 0) (k : ∀ y, bad.U (f y) 0) : bad.U (x >>= f) 0 := free h fun y _ => k y
theorem spare_each {n : ℕ} {x : Fin n → C Γ α} (h : ∀ i, bad.U (x i) 0) : bad.U (each n x) 0 := onEach (a := 0) h
theorem spare_ite {p : Prop} [Decidable p] {x y : C Γ α} (h : bad.U x 0) (h' : bad.U y 0) : bad.U (if p then x else y) 0 := onIte (fun _ => h) fun _ => h'
theorem flags : late.strings = false ∧ late.direct = false ∧ late.named = false ∧ late.tables = false ∧ late.keys = false ∧ late.halves = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
variable (A : Mat) (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (P : Pool Γ) (pid : Hash) (a K : ℕ)
theorem spare_oddly (y : α) : bad.U (oddly β e y) 0 := ret
theorem spare_commit : bad.U (Proof.commit late A β e i P pid a K) 0 := by
  simp only [Proof.commit, drawnOf, flags, Bool.false_eq_true, if_false, false_and]
  exact spare_bind (spare_sec _) fun _ => onElim ret fun _ _ => spare_bind (spare_each fun _ => spare_each fun _ => spare_ite (spare_run _) ret) fun _ => ret
theorem spare_open (cm sum) : bad.U (Proof.open late A β e i P pid a K cm sum) 0 := by
  simp only [Proof.open, Proof.complete, flags, Bool.false_eq_true, if_false]
  exact spare_ite (spare_bind (void (spare_each fun _ => spare_sec _)) fun _ => spare_bind (spare_run _) fun _ => spare_ite
    (spare_bind (spare_sec _) fun _ => spare_ite (umap (spare_bind (spare_sec _) fun _ => ret)) ret) (spare_oddly _ _ _)) ret
theorem spare_take (o sd) : bad.U (Proof.take β e i P pid a K o sd) 0 :=
  spare_bind (spare_each fun _ => spare_open' _) fun _ => onElim ret fun _ _ => spare_ite ret (spare_oddly _ _ _)
theorem spare_list (s t pk r places) : bad.U (Proof.list late A β e i P s t pk r places) 0 := by
  simp only [Proof.list, flags, Bool.false_eq_true, if_false]
  refine spare_bind (spare_open' _) fun _ => spare_ite (spare_ite (spare_bind (spare_sec _) fun _ => ?_) ?_) (spare_oddly _ _ _)
  · exact spare_bind ret fun _ => spare_bind ret fun _ => umap (spare_run _)
  · exact spare_bind ret fun _ => umap (spare_run _)
theorem spare_coin (d c) : bad.U (Proof.coin β e i P pid d c) 0 :=
  spare_ite (umap (spare_run _)) (spare_bind (spare_sec _) fun _ => spare_ite (spare_oddly _ _ _) ret)
theorem spare_shows (d l value) : bad.U (Proof.shows β e i P d l value) 0 :=
  spare_ite ret (spare_bind (spare_sec _) fun _ => spare_ite (spare_oddly _ _ _) ret)
variable (r : Γ.Party → Pair) (x₀ : Option Pair) (d : Hash)
theorem spare_byDigest (rq coin d₂ places noted) : bad.U (scoreByDigest late A β e i P pid r x₀ d rq coin d₂ places noted) 0 := by
  simp only [scoreByDigest, flags, Bool.false_eq_true, if_false]
  refine spare_bind ?_ fun _ => spare_bind (spare_run _) fun _ => spare_ite (spare_bind (spare_run _) fun _ => spare_bind (spare_run _) fun _ => ret) ret
  split; exacts [spare_run _, ret]
theorem spare_score (t l rq) : bad.U (Proof.score late A β e i P r x₀ t d l rq) 0 := by
  simp only [Proof.score, flags, Bool.false_eq_true, if_false]
  exact spare_bind (spare_run _) fun _ => spare_bind (spare_run _) fun _ => spare_bind (spare_open' _) fun _ =>
    spare_bind (spare_byDigest _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun _ => onElim (spare_oddly _ _ _) fun _ _ =>
      spare_bind (spare_run _) fun _ => spare_bind (spare_run _) fun _ => ret
theorem spare_halves (x c lb) : bad.U (realHalves A P pid r x₀ x c lb) 0 :=
  spare_bind (spare_run _) fun _ => spare_ite (spare_bind (spare_run _) fun _ => ret) (spare_bind (spare_sec _) fun _ => ret)
theorem spare_label (x c pb lb noted) (last : Prop) : bad.U (onLabel late A β i P pid r x₀ d x c pb lb noted last) 0 := by
  simp only [onLabel, flags, Bool.false_eq_true, if_false]
  exact spare_bind (spare_run _) fun _ => spare_ite
    (spare_bind (spare_halves _ _ _ _ _ _ _ _) fun _ => spare_bind (spare_sec _) fun _ => spare_bind (spare_open' _) fun _ => ret)
    (spare_bind (spare_halves _ _ _ _ _ _ _ _) fun _ => spare_bind (spare_sec _) fun _ => spare_bind ret fun _ => ret)
theorem spare_release (l n told) : bad.U (Proof.release late A β e i P r x₀ d l n told) 0 := by
  simp only [Proof.release, releaseByDigest, flags, Bool.false_eq_true, if_false]
  exact spare_bind (spare_run _) fun _ => onElim ret fun _ _ => spare_bind (spare_run _) fun _ => spare_bind (spare_run _) fun _ =>
    spare_ite (umap (spare_label _ _ _ _ _ _ _ _ _ _ _ _ _ _)) (spare_oddly _ _ _)
theorem spare_step (a : Rho × Mat) (x : Op Γ) : bad.U (step late a x₀ x β e) 0 := by
  cases x with
  | ora z => exact umap (spare_open' _)
  | deal rest => exact ret
  | toss pid S J named => exact umap (spare_sec _)
  | commit i pid b K => exact onElim ret fun _ _ => spare_commit _ _ _ _ _ _ _ _
  | «open» i pid b K cm sum => exact onElim ret fun _ _ => spare_open _ _ _ _ _ _ _ _ _ _
  | take i pid b K sd => simp only [step]; split; exacts [spare_take _ _ _ _ _ _ _ _ _, ret]
  | name r places => exact umap (onElim ret fun _ _ => spare_open' _)
  | list i r places => simp only [step]; split; exacts [spare_list _ _ _ _ _ _ _ _ _ _, ret]
  | coin i d c => exact onElim ret fun _ _ => spare_coin _ _ _ _ _ _ _
  | score i d rq => simp only [step]; split; exacts [spare_score _ _ _ _ _ _ _ _ _ _ _, ret]
  | release i d n told => simp only [step]; split; exacts [spare_release _ _ _ _ _ _ _ _ _ _ _, ret]
  | shows i d value => exact onElim ret fun _ _ => spare_shows _ _ _ _ _ _ _
theorem spares : Spares := fun _ a x₀ β e =>
  ⟨fun x => (spare_ite ret (spare_ite (spare_step β e x₀ a x) ret)).1.law,
    fun _ => (spare_ite ret (spare_ite ret (onElim ret fun _ _ => spare_open' _))).1.law⟩
end Ogive.Three.Proof.Hide
