import Selection.Proof.Mqom.Hidden
/-! Averages over lists of independent sessions. -/
namespace Selection.Mqom
open Faest Faest.Enum
variable {α β γ : Type}

theorem avg_ind_shift [Enum α] [Nonempty α] (X : α → K) (sh : K → α → α) (hi : ∀ d a b, sh d a = sh d b → a = b)
    (hX : ∀ d a, X (sh d a) = X a + d) (y : K) : avg (fun a => ind (X a = y)) = 1 / 2 ^ 128 := by
  rw [← avg_const (α := K) (avg _), avg_congr fun d => (avg_inj (sh d) (hi d) _).symm, avg_comm]
  refine (avg_congr fun a => ?_).trans (avg_const _)
  simp only [hX]
  rw [(Reg.gf_add_left (X a)).ind_eq y, card_gf]; congr 1

/-- Apply `g` to entry `e`. -/
def onEntry {n : Nat} (e : Nat) (g : α → α) (v : Vector α n) : Vector α n :=
  .ofFn fun j => if j.val = e then g v[j] else v[j]

theorem onEntry_inj {n e : Nat} {g : α → α} (hg : ∀ a b, g a = g b → a = b) (v w : Vector α n)
    (h : onEntry e g v = onEntry e g w) : v = w := by
  ext j hj : 1
  have := congrArg (·[j]) h
  simp only [onEntry, Vector.getElem_ofFn, Fin.getElem_fin] at this
  split at this
  · exact hg _ _ this
  · exact this

theorem onEntry_self {n : Nat} (e : Fin n) (g : α → α) (v : Vector α n) : (onEntry e g v)[e] = g v[e] := by
  simp [onEntry]

theorem avg_vec_entry [Enum α] [Nonempty α] {n : Nat} (j : Fin n) (g : α → Rat) :
    avg (fun v : Vector α n => g v[j]) = avg g := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [avg_vec_succ]
    by_cases h : j.val < n
    · simp only [Fin.getElem_fin, Vector.getElem_push_lt h, avg_const]; exact ih ⟨j, h⟩
    · have : j.val = n := by omega
      simp only [Fin.getElem_fin, this, Vector.getElem_push_eq, avg_const]

end Selection.Mqom
