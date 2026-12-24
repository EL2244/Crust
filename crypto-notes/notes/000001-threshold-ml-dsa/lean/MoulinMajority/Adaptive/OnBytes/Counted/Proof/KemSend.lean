import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemPlan
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.TopNone
/-! # The lengths of calls that are passed on -/
open Cost
noncomputable section
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
attribute [local instance] Bad.none
open Classical Shared.Games Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs (Resends bytes_ne size_split size_le_of_lt many_size)
open MoulinMajority.Counted.Programs.Resend (resends_id tag_size tagged size1 size3 size4 size6)
open MoulinMajority.Adaptive.Code (seat_size)
variable {G : Setup} {E : Library} {w : Val} {β b : ℕ} {φ ψ : Fees}

theorem sec_size [Fair G] {x : SecretCall G} (h : secCall β x w) : w.size + 91 ≤ secFee ⟨0, 2 ^ 39, 2 ^ 32, 2 ^ 30 + 32 * β⟩ x := by
  have big : big β = 2 ^ 28 + 8 * β := rfl
  have bool (b : Bool) : (code b).size ≤ 2 := by cases b <;> decide
  cases x <;> simp only [secFee]
  case ask y =>
    have := h.2.2
    rw [MoulinMajority.Counted.Programs.Resend.marked h.1 (by rw [h.2.1]; cases y <;> exact fun e => Val.noConfusion e)]; omega
  case hash | enc | wide => have := tagged h.1; have := h.2.2; omega
  case hedge => have := tagged h.1; have := h.2.1.2; have := h.2.2.2; have := size_split (w := w.snd) (.inl (h.2.1.1 ▸ bytes_ne _)); omega
  case source j =>
    obtain rfl : w = _ := h
    have := tag_size 12; have := seat_size j; change (num 12).size + (code j).size + 1 + _ ≤ _; omega
  case nonce => obtain rfl : w = _ := h; have := tag_size 13; rw [size1]; omega
  case seed => obtain rfl : w = _ := h; have := tag_size 14; rw [size1]; omega
  case pair j _ _ _ _ =>
    obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩ := h
    have := ha.2; have := hb.2; have := hc.1.2; have := hd.1.2; have := tag_size 16; have := seat_size j; rw [size6]; omega
  case outside j _ _ => obtain ⟨a, b, rfl, ha, hb⟩ := h; have := ha.2; have := hb.1.2; have := tag_size 17; have := seat_size j; rw [size4]; omega
  case run => obtain ⟨a, b, rfl, ha, hb⟩ := h; have := ha.2; have := hb.1.2; have := tag_size 18; rw [size3]; omega
  case tag => obtain ⟨a, b, rfl, ha, hb⟩ := h; have := ha.2; have := hb.1.2; have := tag_size 19; rw [size3]; omega
  case check => obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := h; have := ha.2; have := hb.1.2; have := hc.2; have := tag_size 20; rw [size4]; omega
  case commitHash _ y _ => obtain ⟨a, b, rfl, ha, hb⟩ := h; have := ha.2; have := hb.1.2; have := tag_size 21; have := bool y; rw [size4]; omega
  case onlinePad _ _ y => obtain ⟨a, b, rfl, ha, hb⟩ := h; have := ha.2; have := hb.2; have := tag_size 22; have := bool y; rw [size4]; omega
  case draws _ s =>
    obtain ⟨a, rfl, ha⟩ := h
    have : wd (2 ^ 16) ≤ 20 := by decide +kernel
    have := ha.2; have := tag_size 23; have := Small.out s; rw [size3]; omega
  case dither =>
    obtain ⟨a, b, c, rfl, ha, hb, f, -, hf, -, rfl⟩ := h
    have := ha.2; have := hb.2; have := tag_size 24; have : (num f).size ≤ 7 := size_le_of_lt (d := 6) (by omega); rw [size4]; omega
  case disclose => obtain ⟨a, b, rfl, ha, hb, -⟩ := h; have := ha.2; have := hb.2; have := tag_size 26; rw [size3]; omega
  case refused => obtain ⟨a, b, rfl, ha, hb⟩ := h; have := ha.2; have := hb.2; have := tag_size 27; rw [size3]; omega
  case fall j _ _ =>
    obtain ⟨a, b, rfl, ha, hb, -⟩ := h
    have := many_size ha; have := many_size hb; have := tag_size 28; have := seat_size j; rw [size4]; omega
theorem resends_sec [Fair G] (h : ψ.show + 2 ^ 39 ≤ φ.show) (h' : ψ.sec + 2 ^ 32 ≤ φ.sec) (h'' : ψ.ora + 2 ^ 30 + 32 * β ≤ φ.ora) :
    Resends E (secPort (G := G) β φ b) (secPort β ψ b) .id := resends_id fun x v u => by
  have := sec_size u
  cases x <;> simp only [secFee] at this ⊢
  case fall _ a c => have := Nat.mul_le_mul_left (a.length + c.length + 1) h'; rw [Nat.mul_add] at this; omega
  all_goals omega
theorem resends_ring [Fair G] (h : ψ.move + 2 ^ 29 + 8 * β ≤ φ.move) (h' : ψ.sec + 2 ^ 15 ≤ φ.sec) :
    Resends E (ringPort (G := G) β φ) (ringPort β ψ) .id := resends_id fun ⟨z, x⟩ v u => by
  have big : big β = 2 ^ 28 + 8 * β := rfl
  cases x with
  | ask key y => obtain ⟨rfl, l⟩ := u; have := tag_size 1; cases z <;> simp [size4, long, code, Val.size] at l this ⊢ <;> omega
  | enc g j => obtain ⟨rfl, -, rfl⟩ := u; have := tag_size 2; have := seat_size g; have := seat_size j; simp [size3]; omega
  | mine => obtain ⟨_, _, rfl, a, c, rfl⟩ := u; have := tag_size 3; have := a.2; have := c.2; simp [size3, long] at *; omega
  | theirs j => obtain ⟨_, _, rfl, a, c, rfl⟩ := u; have := tag_size 4; have := seat_size j; have := a.2; have := c.2; simp [size4, long] at *; omega
  | fall j => obtain ⟨rfl, rfl⟩ := u; have := tag_size 5; have := seat_size j; simp [tuple, Val.size] at *; omega
theorem resends_game {f : ℕ} : Resends E (gamePort (f + 2 ^ 15)) (gamePort f) .id :=
  fun _ v h => ⟨v, 1, rfl, h, fun _ _ => id, by have := h.2; rw [Sum.inl.inj h.1]; simp only [gamePort]; omega⟩
end MoulinMajority.Adaptive.OnBytes.Code.Solver
