import Model.Sign.SBase
set_option linter.unusedSectionVars false
namespace Sig.Accept
open Lean.Grind

attribute [local irreducible] sumTo

/-- specs/moulin-signing.md, section 7.2, Admitted: lo_j = 2^37 j. -/
def cellLo (j : Nat) : Int := 2 ^ 37 * (j : Int)
/-- specs/moulin-signing.md, section 7.2, Admitted: hi_j = min(lo_j + 2^37, P). -/
def cellHi (j : Nat) : Int := min (cellLo j + 2 ^ 37) 𝐏
def InCell (j : Nat) (r : Int) : Prop := 2 ^ 37 * (j : Int) ≤ r ∧ r < min (2 ^ 37 * ((j : Int) + 1)) 𝐏
/-- specs/moulin-signing.md, section 5.2: the one-hot bits [cell_j] = [⌊r/2^37⌋ = j]. -/
def cellBit (r : Int) (j : Nat) : Int := iv (r / 2 ^ 37 = (j : Int))
def cellOf (r : Int) : Nat := (r / 2 ^ 37).toNat
/-- specs/moulin-signing.md, section 7.2, Admitted, step 1: up = [v − lo_j]_P. -/
def admUp (v : Int) (j : Nat) : Int := (v - cellLo j) % 𝐏
/-- specs/moulin-signing.md, section 7.2, Admitted, step 1: dn = [v − hi_j + 1]_P. -/
def admDn (v : Int) (j : Nat) : Int := (v - cellHi j + 1) % 𝐏
/-- specs/moulin-signing.md, section 7.2, Admitted, step 2: admit j if W_lo ≤ dn ≤ up < W_hi. -/
def Admitted (p : ParamSet) (v : Int) (j : Nat) : Prop :=
  p.wlo ≤ admDn v j ∧ admDn v j ≤ admUp v j ∧ admUp v j < p.whi

instance (p : ParamSet) (v : Int) (j : Nat) : Decidable (Admitted p v j) := by
  unfold Admitted; infer_instance

/-- specs/moulin-signing.md, section 7.2: the accept bit is [b] = ∑_{j admitted} [cell_j]. -/
def acceptBit (p : ParamSet) (v r : Int) : Int :=
  sumTo 120 (fun j => if Admitted p v j then cellBit r j else 0)

def InWindow (p : ParamSet) (t : Int) : Prop := p.wlo ≤ t ∧ t < p.whi

def InV (p : ParamSet) (v t : Int) : Prop := 0 ≤ t ∧ t < 𝐏 ∧ Admitted p v (cellOf ((v - t) % 𝐏))

instance (p : ParamSet) (v t : Int) : Decidable (InV p v t) := by unfold InV; infer_instance

structure WindowOK (p : ParamSet) : Prop where
  lo_pos : 0 < p.wlo
  hi_le : p.whi ≤ 𝐏
  wide : p.wlo + 2 ^ 38 ≤ p.whi

theorem windowOK_of_listed {p : ParamSet} (h : Listed p) : WindowOK p := by
  rcases h with rfl | rfl | rfl | rfl <;> constructor <;> decide

theorem cellOf_cast {r : Int} (h0 : 0 ≤ r) : (cellOf r : Int) = r / 2 ^ 37 := by
  unfold cellOf; omega

theorem cells_partition :
    (∀ r : Int, 0 ≤ r → r < 𝐏 → cellOf r < 120 ∧ InCell (cellOf r) r ∧
      ∀ j : Nat, InCell j r → j = cellOf r) ∧
    (∀ (j : Nat) (r : Int), InCell j r → 0 ≤ r ∧ r < 𝐏) ∧
    (∀ j : Nat, j < 120 → InCell j (cellLo j) ∧ InCell j (cellHi j - 1)) := by
  refine ⟨fun r h0 h1 => ?_, fun j r h => ?_, fun j hj => ?_⟩
  · have := cellOf_cast h0
    refine ⟨by omega, ?_, fun j hj => ?_⟩
    · unfold InCell; omega
    · unfold InCell at hj; omega
  · unfold InCell at h; omega
  · unfold InCell cellHi cellLo; omega

theorem acceptBit_eq (p : ParamSet) (v : Int) {r : Int} (h0 : 0 ≤ r) (h1 : r < 𝐏) :
    acceptBit p v r = iv (Admitted p v (cellOf r)) := by
  have hc := cellOf_cast h0
  unfold acceptBit
  rw [sumTo_single 120 (cellOf r) _ (cells_partition.1 r h0 h1).1]
  · unfold cellBit iv; rw [if_pos hc.symm]
  · intro i _ hne
    have : ¬ (r / 2 ^ 37 = (i : Int)) := by omega
    unfold cellBit iv; rw [if_neg this]; split <;> rfl

theorem acceptBit_bit (p : ParamSet) (v : Int) {r : Int} (h0 : 0 ≤ r) (h1 : r < 𝐏) :
    acceptBit p v r = 0 ∨ acceptBit p v r = 1 := by
  rw [acceptBit_eq p v h0 h1]; unfold iv; split <;> simp

theorem acceptBit_one_iff (p : ParamSet) (v : Int) {r : Int} (h0 : 0 ≤ r) (h1 : r < 𝐏) :
    acceptBit p v r = 1 ↔ Admitted p v (cellOf r) := by
  rw [acceptBit_eq p v h0 h1]; unfold iv; split <;> simp [*]

theorem admitted_iff (p : ParamSet) (hp : 0 < p.wlo) (v : Int) {j : Nat} (hj : j < 120) :
    Admitted p v j ↔ ∀ r', InCell j r' → InWindow p ((v - r') % 𝐏) := by
  constructor
  · intro ⟨h1, h2, h3⟩ r' hr
    unfold admDn admUp cellHi cellLo at *
    unfold InCell at hr
    unfold InWindow
    omega
  · intro h
    have ha := h _ (cells_partition.2.2 j hj).1
    have hb := h _ (cells_partition.2.2 j hj).2
    have hc := h (v % 𝐏)
    unfold InWindow at ha hb hc
    unfold InCell at hc
    unfold Admitted admDn admUp
    have e : v - cellHi j + 1 = v - (cellHi j - 1) := by omega
    rw [e]
    refine ⟨hb.1, ?_, ha.2⟩
    unfold cellHi cellLo at *
    omega

theorem inV_iff_image (p : ParamSet) (v t : Int) :
    InV p v t ↔ ∃ (j : Nat) (r' : Int), j < 120 ∧ Admitted p v j ∧ InCell j r' ∧ t = (v - r') % 𝐏 := by
  constructor
  · intro ⟨h0, h1, h⟩
    have a0 : 0 ≤ (v - t) % 𝐏 := by omega
    have a1 : (v - t) % 𝐏 < 𝐏 := by omega
    have hc := cells_partition.1 _ a0 a1
    exact ⟨_, (v - t) % 𝐏, hc.1, h, hc.2.1, by omega⟩
  · intro ⟨j, r', _, ha, hr, ht⟩
    have hb := cells_partition.2.1 j r' hr
    have hc := (cells_partition.1 r' hb.1 hb.2).2.2 j hr
    have e : (v - t) % 𝐏 = r' := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [e, ← hc]; exact ha

theorem inV_window (p : ParamSet) (v t : Int) (h : InV p v t) : InWindow p t := by
  obtain ⟨j, r', _, ⟨h1, h2, h3⟩, hr, ht⟩ := (inV_iff_image p v t).1 h
  unfold admDn admUp cellHi cellLo at *
  unfold InCell at hr
  unfold InWindow
  omega

theorem accept_iff_inV (p : ParamSet) (t : Int) {r : Int} (h0 : 0 ≤ r) (h1 : r < 𝐏) :
    acceptBit p ((t + r) % 𝐏) r = 1 ↔ InV p ((t + r) % 𝐏) (t % 𝐏) := by
  rw [acceptBit_one_iff p _ h0 h1]
  have e : ((t + r) % 𝐏 - t % 𝐏) % 𝐏 = r := by omega
  unfold InV
  rw [e]
  constructor
  · intro h; exact ⟨by omega, by omega, h⟩
  · intro h; exact h.2.2

theorem inner_window_inV (p : ParamSet) (hp : WindowOK p) (v t : Int)
    (h1 : p.wlo + 2 ^ 37 - 1 ≤ t) (h2 : t ≤ p.whi - 2 ^ 37) : InV p v t := by
  have ⟨a, b, _⟩ := hp
  have a0 : 0 ≤ (v - t) % 𝐏 := by omega
  have a1 : (v - t) % 𝐏 < 𝐏 := by omega
  have hc := cells_partition.1 _ a0 a1
  refine ⟨by omega, by omega, (admitted_iff p a v hc.1).2 fun r' hr => ?_⟩
  have hr0 := hc.2.1
  generalize cellOf ((v - t) % 𝐏) = j at *
  unfold InCell at hr hr0
  unfold InWindow
  omega

theorem shift_uniform {R : Type _} [CommRing R] (m : Nat) (t : Int) (F : Int → R) :
    sumTo m (fun r => F ((t + r) % m)) = sumTo m (fun v => F v) := by
  have h := sumTo_shift m (fun i => F (i % m)) (fun i => by simp) t
  have h1 : sumTo m (fun r => F ((t + r) % m)) = sumTo m (fun i => F (((i : Int) + t) % m)) :=
    sumTo_congr (fun i _ => by rw [Int.add_comm])
  have h2 : sumTo m (fun i => F ((i : Int) % m)) = sumTo m (fun v => F v) :=
    sumTo_congr (fun i hi => by rw [Int.emod_eq_of_lt (by omega) (by omega)])
  rw [h1, h, h2]

theorem v_uniform {R : Type _} [CommRing R] (t : Int) (F : Int → R) :
    sumTo 𝐏ₙ (fun r => F ((t + r) % 𝐏)) = sumTo 𝐏ₙ (fun v => F v) :=
  shift_uniform 𝐏ₙ t F

end Sig.Accept
