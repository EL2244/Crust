import Ml87.Glaze.Common.KeyOnly.Proof.Join
import Ml87.Glaze.Common.Tools.Calls
-- A copy of `Common.KeyOnly.Proof.Count`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # Counts of calls -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
variable {Q Q' α β σ S : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool}

theorem spends_mono {p : Prog Q R α} {n n' : ℕ} {P P' : α → ℕ → Prop} (h : Law.Spends c p n P) (le : n ≤ n')
    (up : ∀ a m m', m ≤ m' → P a m → P' a m') : Law.Spends c p n' P' := by
  induction p generalizing n n' with
  | ret a => exact up a _ _ le h
  | draw p k ih => exact fun b hb => ih b (h b hb) le
  | ask x k ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (by omega)⟩
theorem spends_bind {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} {P : β → ℕ → Prop}
    (h : Law.Spends c p n fun a m => Law.Spends c (f a) m P) : Law.Spends c (p >>= f) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_of {p : Prog Q R α} {a : ℕ} {P : α → Prop} (h : p.Calls c a) (l : Leaves P p) (n : ℕ) :
    Law.Spends c p (a + n) fun r m => n ≤ m ∧ P r := by
  induction p generalizing a with
  | ret x => exact ⟨by omega, l⟩
  | draw p k ih => exact fun b _ => ih b (h b) (l b)
  | ask x k ih =>
    have := h.1
    exact ⟨by omega, fun r => spends_mono (ih r (h.2 r) (l r)) (by omega) fun _ _ _ e y => ⟨y.1.trans e, y.2⟩⟩
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret x => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_bind (p : Prog Q R α) {f : α → Prog Q R β} {P : β → Prop} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret x => exact h x
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_via {p : Prog Q R α} {P : α → Prop} (h : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret x => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind _ fun r => ih r (h r)
theorem spends_true {p : Prog Q R α} {a : ℕ} (h : p.Calls c a) : Law.Spends c p a fun _ _ => True :=
  spends_mono (spends_of h (leaves_true p) 0) le_rfl fun _ _ _ _ _ => trivial
theorem spends_lower {Z : Type} {V : Z → Type} {p : Prog Z V α} {n : ℕ} {P : α → ℕ → Prop}
    (h : Law.Spends (fun _ => true) p n P) : Law.Spends (onSide fun _ => true) (lower p) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_mapM {f : α → Prog Q R β} (h : ∀ a, (f a).Calls c 1) (l : List α) : (l.mapM f).Calls c l.length := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a).bind_le (fun _ => ih.bind fun _ => Prog.Calls.pure _ 0) (by simp [add_comm])
theorem calls_read (T : Table) (x : Bytes) : (read T x).Calls (fun _ => true) 1 := by
  unfold read; cases T x with
  | none => exact Prog.Calls.call_one x
  | some o => trivial

/-! ## The players -/
abbrev asks {S : Type} : Redraw.Call Bytes S → Bool := (· matches .ask _)
theorem calls_look (x : Bytes) : (look (S := S) x).Calls (onBelow asks) 1 := Prog.Calls.call_one _
variable (C : Caps)
theorem calls_looks (mu : Bytes) (l : List High) :
    ((l.take C.m).mapM fun w => (w, ·) <$> look (S := S) (mu ++ w1Encode w)).Calls (onBelow asks) C.m :=
  (calls_mapM (fun _ => (calls_look _).map) _).mono (List.length_take_le ..)
theorem calls_relay (pk : PK) (y : Ask S) (l) : (relay C pk y l).Calls (onBelow asks) ((C.m + 2) * 1) := by
  rcases y with ct | ⟨msg, p⟩
  · exact (calls_look _).map.mono (by omega)
  · refine Prog.Calls.ite ((Prog.Calls.digest calls_look pk msg).bind_le (b := C.m) (fun mu => ?_) (by omega)) trivial
    refine (Prog.Calls.call_zero rfl 0).bind_le (b := C.m) (fun r => ?_) (by omega)
    cases r with
    | none => trivial
    | some z => exact (calls_looks C ..).bind fun _ => Prog.Calls.pure _ 0
variable {F : Signer} {w : ℕ}
abbrev hashes (F : Signer) : Bytes ⊕ F.Call → Bool := Sum.isLeft
theorem weigh_look (x : Bytes) (k : ℕ) : Weigh asks k (look (S := S) x) k := ⟨rfl, le_rfl, fun _ => trivial⟩
abbrev Last (F : Signer) := Bytes × Sig → Key × F.State × List Bytes → Prog (Below F.Side) (Below.Ans F.Side) Bool
def withLast (last : Last F) : Layer Unit (Two (fun _ : Bytes => Out) F.Reply) (Bytes × Sig) Unit
    (Redraw.Call.Reply (X := Bytes) (S := List High × F.Side) Out) Bool := { toRedraw F C with last := last }
theorem profile_relaying (last : Last F) : (withLast C last).Profile (hashes F) asks fun k => k := by
  rintro (x | x) s h
  · exact ⟨look x, rfl, weigh_look x⟩
  · cases h
theorem steps_relaying (step : ∀ k x s, (F.step k x s).Calls (fun _ => true) w) (last : Last F)
    (hl : ∀ a s, Prog.Calls (onBelow asks) (last a s) 7) :
    (withLast C last).Steps (hashes F) (onBelow asks) (fun _ => True) ((C.m + 2) * w + 7) where
  first _ _ _ := trivial
  host := by
    rintro (x | x) s h -
    · exact absurd rfl h
    · exact spends_true ((Prog.Calls.serve (calls_relay C _) (step ..) _).map.mono (by omega))
  last a s _ := ((hl a s).mono (by omega)).law
/-! ## The simulators, with the length of the log as a debt -/
theorem spends_record (pk : PK) (l : Writes) (s : List Bytes × Table) (n : ℕ) :
    Law.Spends (fun _ => true) (record pk l s) (3 * l.length + s.1.length + n) fun r m => r.1.length + n ≤ m := by
  induction l generalizing s with
  | nil => show _ ≤ _; omega
  | cons e l ih =>
    refine spends_bind (spends_mono (spends_of (Prog.Calls.digest (calls_read s.2) pk e.1) (leaves_true _)
      (3 * l.length + (s.1.length + 1) + n)) (by rw [List.length_cons]; omega) fun mu m m' le y => ?_)
    exact spends_mono (ih (e.1 :: s.1, _)) (y.1.trans le) fun _ _ _ e y => y.trans e
theorem spends_simHost (sim : ∀ k x s, (F.sim k x s).Calls (fun _ => true) w ∧ Leaves (·.1.2.length ≤ w) (F.sim k x s))
    (k : Public) (x : F.Call) (s) (n : ℕ) : Law.Spends (fun _ => true) (simHost F k (.inr x) s) (4 * w + s.2.1.length + n)
      fun r m => r.2.2.1.length + n ≤ m := by
  refine spends_bind (spends_mono (spends_of (Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) (sim k x s.1).1)
    (leaves_via (sim k x s.1).2 _) (3 * w + s.2.1.length + n)) (by omega) fun r m m' le y => ?_)
  refine spends_bind (spends_mono (spends_record k.pk r.1.2 s.2 n) ?_ fun _ _ _ e y => y.trans e)
  have := y.1; have := y.2; omega
end Common.KeyOnly
