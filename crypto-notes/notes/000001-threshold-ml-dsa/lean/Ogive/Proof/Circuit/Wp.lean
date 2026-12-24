import Ogive.Proof.Circuit.Base
/-! # A logic for programs that make gates -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common
variable {α β : Type}

/-- Pieces of the random wires, values of the gates, one kit, and the gates whose equations are known to hold. -/
structure Point where (J : ℕ) (R : Fin 3 → ℕ → Bits J) (z : ℕ → Bits J) (n : Fin J) (good : ℕ → Prop)
namespace Point
variable (e : Point)
def ev (w : Wire) : ZMod 2 := w.value e.R e.z e.n
/-- The value of random wire f. -/
def x (f : ℕ) : ZMod 2 := ∑ g, e.R g f e.n
@[simp] theorem ev_zero : e.ev 0 = 0 := rfl
@[simp] theorem ev_one : e.ev 1 = 1 := rfl
@[simp] theorem ev_add (a b : Wire) : e.ev (a + b) = e.ev a + e.ev b := rfl
@[simp] theorem ev_rand (f : ℕ) : e.ev (.rand f) = e.x f := Finset.sum_apply e.n univ fun g => e.R g f
@[simp] theorem ev_only (f : ℕ) (g : Fin 3) : e.ev (.only f g) = e.R g f e.n := rfl
theorem ev_sum (l : List Wire) : e.ev l.sum = (l.map e.ev).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem gate_value (G : Gate) : G.value e.R e.z e.n = (G.map fun p => e.ev p.1 * e.ev p.2).sum := by
  induction G with
  | nil => rfl
  | cons p G ih => exact congrArg (_ + ·) ih
def Holds (C : Circuit) : Prop := ∀ t < C.size, e.good t → e.z t = Gate.value e.R e.z (C.gates.getD t [])
/-- If the values meet the gates at the end, they meet those at the start. If all new gates are good, P holds of the result and the count of random wires. -/
def Wp (x : Build α) (k : ℕ) (P : α → ℕ → Prop) : Prop := ∀ C : Circuit, C.rands = k → e.Holds (x.run C).2 →
  e.Holds C ∧ C.size ≤ (x.run C).2.size ∧ ((∀ t, C.size ≤ t → e.good t) → P (x.run C).1 (x.run C).2.rands)
namespace Wp
variable {e} {k : ℕ} {P P' : α → ℕ → Prop} {Q : β → ℕ → Prop}
theorem ret {a : α} (h : P a k) : e.Wp (pure a) k P := fun _ c H => ⟨H, le_rfl, fun _ => c ▸ h⟩
theorem mono {x : Build α} (h : e.Wp x k P) (m : ∀ a k', P a k' → P' a k') : e.Wp x k P' := fun C c H => (h C c H).imp_right (.imp_right fun a g => m _ _ (a g))
theorem bind {x : Build α} {f : α → Build β} (hx : e.Wp x k P) (hf : ∀ a k', e.Wp (f a) k' fun b k'' => P a k' → Q b k'') : e.Wp (x >>= f) k Q :=
  fun C c H => let ⟨a, l, b⟩ := hf _ _ (x.run C).2 rfl H; let ⟨a', l', b'⟩ := hx C c a
    ⟨a', l'.trans l, fun g => b (fun t ht => g t (l'.trans ht)) (b' g)⟩
theorem map {x : Build α} {f : α → β} (hx : e.Wp x k fun a => Q (f a)) : e.Wp (f <$> x) k Q := hx
theorem fresh : e.Wp Fresh k fun f k' => f = k ∧ k' = k + 1 := fun _ c H => ⟨H, le_rfl, fun _ => ⟨c, congrArg (· + 1) c⟩⟩
theorem rand : e.Wp Rand k fun w k' => e.ev w = e.x k ∧ k' = k + 1 := map (fresh.mono fun _ _ h => ⟨h.1 ▸ e.ev_rand _, h.2⟩)
theorem dot (G : Gate) : e.Wp (Dot G) k fun w k' => e.ev w = (G.map fun p => e.ev p.1 * e.ev p.2).sum ∧ k' = k := fun C c H => by
  refine ⟨fun t ht g => (H t (ht.trans (show C.size < (C.gates ++ [G]).length by simp)) g).trans ?_,
    show C.size ≤ (C.gates ++ [G]).length by simp, fun g => ⟨?_, c⟩⟩
  · exact congrArg _ (List.getD_append _ _ _ _ ht)
  · have := H C.size (show C.size < (C.gates ++ [G]).length by simp) (g _ le_rfl)
    rw [show (Dot G |>.run C).2.gates = C.gates ++ [G] from rfl, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self] at this
    exact (congrFun this e.n).trans (e.gate_value G)
theorem one (a b : Wire) : e.Wp (Dot [(a, b)]) k fun w k' => e.ev w = e.ev a * e.ev b ∧ k' = k := (dot _).mono fun _ _ h => by simpa using h
theorem fold {f : β → ℕ → Build β} (I : ℕ → β → ℕ → Prop) (top : ℕ) (h : ∀ b j k, e.Wp (f b j) k fun b' k' => j < top → I j b k → I (j + 1) b' k') :
    ∀ n s b k, e.Wp ((List.range' s n).foldlM f b) k fun b' k' => s + n ≤ top → I s b k → I (s + n) b' k'
  | 0, _, _, _ => ret fun _ h => h
  | n + 1, s, b, k => by
    rw [List.range'_succ, List.foldlM_cons]
    exact (h b s k).bind fun b' k' => (fold I top h n (s + 1) b' k').mono fun _ _ a c d i => by
      rw [← add_assoc, add_right_comm]; exact a (by omega) (c (by omega) i)
theorem each' {f : ℕ → Build α} (d : α) (w : ℕ) (P : ℕ → α → ℕ → Prop) (h : ∀ j k, e.Wp (f j) k fun a k' => k' = k + w ∧ P j a k) :
    ∀ n s k, e.Wp ((List.range' s n).mapM f) k fun l k' => k' = k + w * n ∧ l.length = n ∧ ∀ j < n, P (s + j) (l.getD j d) (k + w * j)
  | 0, _, _ => ret ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, s, k => by
    rw [List.range'_succ, List.mapM_cons]
    refine (h s k).bind fun a k' => (each' d w P h n (s + 1) k').bind fun l k'' => ret ?_
    rintro ⟨rfl, rfl, p⟩ ⟨rfl, q⟩
    refine ⟨by ring, rfl, fun j hj => ?_⟩
    cases j with
    | zero => exact q
    | succ j => convert p j (by omega) using 1 <;> first | rfl | ring
theorem each {f : ℕ → Build α} (d : α) (w : ℕ) (P : ℕ → α → ℕ → Prop) (h : ∀ j k, e.Wp (f j) k fun a k' => k' = k + w ∧ P j a k) (n k : ℕ) :
    e.Wp ((List.range n).mapM f) k fun l k' => k' = k + w * n ∧ l.length = n ∧ ∀ j < n, P j (l.getD j d) (k + w * j) := by
  simpa only [List.range_eq_range', zero_add] using each' d w P h n 0 k
end Wp
end Point

theorem at_concat_lt {p : List Wire} {w : Wire} {j : ℕ} (h : j < p.length) : At (p ++ [w]) j = At p j := List.getD_append _ _ _ _ h
theorem at_concat {p : List Wire} {w : Wire} {j : ℕ} (h : p.length = j) : At (p ++ [w]) j = w := by
  rw [At, List.getD_append_right _ _ _ _ h.le, h, Nat.sub_self]; rfl
/-- The values of all entries, when one entry joins. -/
theorem Point.concat (e : Point) {p : List Wire} {w : Wire} {j : ℕ} {v : ℕ → ZMod 2} (h : p.length = j) (a : ∀ i < j, e.ev (At p i) = v i) (b : e.ev w = v j) :
    ∀ i < j + 1, e.ev (At (p ++ [w]) i) = v i := fun i hi => by
  rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
  · rw [at_concat_lt (h ▸ hi)]; exact a i hi
  · rwa [at_concat h]
end Ogive.Wires
