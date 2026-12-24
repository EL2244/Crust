import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Rime.Mldsa87.Proof.KeyGeneration.Box
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.Shape
open Classical Function Shared.Games Shared.GamesRime Common
variable {Q α β ι : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ}
def Few (c : Q → Bool) (n : ℕ) (p : OptionT (Prog Q R) α) : Prop := Law.Calls c p.run n
variable {p q : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β}
theorem Few.mono {m : ℕ} (h : Few c n p) (l : n ≤ m) : Few c m p := Law.calls_mono h l
theorem few_then (h : Few c 0 p) (h' : ∀ a, Few c n (f a)) : Few c n (p >>= f) := by
  simpa [Few] using calls_optionBind h h'
theorem few_first (h : Few c n p) (h' : ∀ a, Few c 0 (f a)) : Few c n (p >>= f) := calls_optionBind h h'
theorem few_map {g : α → β} (h : Few c n p) : Few c n (g <$> p) := few_first (f := fun a => pure (g a)) h fun _ => trivial
theorem few_pure (a : α) : Few c n (pure a : OptionT (Prog Q R) α) := trivial
theorem few_fail : Few c n (failure : OptionT (Prog Q R) α) := trivial
theorem few_ite {b : Prop} [Decidable b] (h : b → Few c n p) (h' : ¬ b → Few c n q) : Few c n (if b then p else q) := by
  split_ifs with e; exacts [h e, h' e]
theorem few_else (h : Few c n p) (h' : Few c 0 q) : Few c n (p <|> q) :=
  calls_add (p := p.run) (m := 0) h fun | some _ => trivial | none => h'
theorem few_mk {p : Prog Q R (Option α)} (h : Law.Calls c p n) : Few c n (OptionT.mk p) := h
theorem few_lift {p : Prog Q R α} (h : Law.Calls c p n) : Few c n (OptionT.lift p) := calls_add (m := 0) h fun _ => trivial
theorem few_mapM {l : List ι} {g : ι → OptionT (Prog Q R) α} (h : ∀ i, Few c 0 (g i)) : Few c n (l.mapM g) :=
  Few.mono (by simpa [Few] using calls_optionMapM (l := l) fun i _ => h i) (Nat.zero_le n)
theorem few_forM {l : List ι} {g : ι → OptionT (Prog Q R) Unit} (h : ∀ i, Few c 0 (g i)) : Few c n (l.forM g) :=
  Few.mono (by simpa [Few] using calls_optionForM (l := l) fun i _ => h i) (Nat.zero_le n)
theorem few_discard (h : Few c n p) : Few c n (discard p) := few_map h
theorem few_once {l : List ι} (d : l.Nodup) (x : ι) {g : ι → OptionT (Prog Q R) α} (h : ∀ i, i ≠ x → Few c 0 (g i))
    (h' : Few c n (g x)) : Few c n (l.mapM g) := by
  induction l with
  | nil => exact few_pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    obtain ⟨m, d⟩ := List.nodup_cons.1 d
    by_cases e : a = x
    · subst e
      refine few_first h' fun _ => few_first ?_ fun _ => few_pure _
      simpa [Few] using calls_optionMapM (l := l) fun i hi => h i fun e => m (e ▸ hi)
    · exact few_then (h a e) fun _ => few_first (ih d) fun _ => few_pure _
theorem calls_none (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem calls_less {p : Prog Q R α} {d : Q → Bool} (h : Law.Calls c p n) (l : ∀ x, d x → c x) : Law.Calls d p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have : (d x).toNat ≤ (c x).toNat := by
      cases e : d x
      · exact Nat.zero_le _
      · rw [l x e]
    exact ⟨this.trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (by omega)⟩
theorem calls_map {p : Prog Q R α} {g : α → β} (h : Law.Calls c p n) : Law.Calls c (g <$> p) n := calls_add (m := 0) h fun _ => trivial

def Gives (P : α → Prop) (p : OptionT (Prog Q R) α) : Prop := Leaves (fun r => ∀ a ∈ r, P a) p.run
variable {P : α → Prop} {P' : β → Prop}
theorem gives_bind (h : Gives P p) (h' : ∀ a, P a → Gives P' (f a)) : Gives P' (p >>= f) :=
  leaves_bind (p := p.run) h fun | some a, u => h' a (u a rfl) | none, _ => fun _ e => nomatch e
theorem gives_true (p : OptionT (Prog Q R) α) : Gives (fun _ => True) p := by
  unfold Gives; simpa using leaves_true p.run
theorem gives_any (h' : ∀ a, Gives P' (f a)) : Gives P' (p >>= f) := gives_bind (gives_true p) fun a _ => h' a
theorem gives_pure {a : α} (h : P a) : Gives P (pure a : OptionT (Prog Q R) α) := fun _ e => by cases e; exact h
theorem gives_sure {a : α} (h : Gives P' (f a)) : Gives P' (pure a >>= f) := h
theorem gives_same {b : Prop} (h : b) : Gives (fun _ => b) p := by
  unfold Gives; simpa [h] using leaves_true p.run
theorem gives_fail : Gives P (failure : OptionT (Prog Q R) α) := fun _ e => nomatch e
theorem gives_stop : Gives P' ((failure : OptionT (Prog Q R) α) >>= f) := fun _ e => nomatch e
theorem gives_map {g : α → β} (h : ∀ a, P' (g a)) : Gives P' (g <$> p) := gives_any (f := fun a => pure (g a)) fun a => gives_pure (h a)
theorem gives_over {g : α → β} (h : Gives P p) (h' : ∀ a, P a → P' (g a)) : Gives P' (g <$> p) :=
  gives_bind (f := fun a => pure (g a)) h fun a u => gives_pure (h' a u)
theorem gives_ite {b : Prop} [Decidable b] (h : b → Gives P p) (h' : ¬ b → Gives P q) : Gives P (if b then p else q) := by
  split_ifs with e; exacts [h e, h' e]
variable {G : Setting} {T : Signer G}
theorem gives_must {b : Prop} {f : Unit → Act T β} (h : b → Gives P' (f ())) : Gives P' (must b >>= f) :=
  gives_bind (P := fun _ => b) (gives_ite (fun e => gives_pure e) fun _ => gives_fail) fun _ e => h e
end Rime.Mldsa87.Keygen.Shape
