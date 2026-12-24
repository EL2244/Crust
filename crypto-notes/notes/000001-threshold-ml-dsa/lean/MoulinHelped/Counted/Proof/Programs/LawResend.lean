import MoulinHelped.Counted.Proof.Programs.LawSplit
import MoulinHelped.Counted.Proof.Programs.SeatCode
open Cost
noncomputable section
namespace MoulinHelped.Counted.Programs.Resend
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {Q : Type} {R : Q → Type} {w : Val} {β : ℕ}

theorem resends_id {E : Library} {c : Cost.Rep Q} {r : (x : Q) → Cost.Rep (R x)} {o : Q → Bool} {fee f : Q → ℕ}
    (h : ∀ x v, c x v → f x + v.size + 91 ≤ fee x) : Resends E (port c r o fee) { port c r o fee with fee := f } .id :=
  fun x v u => ⟨v, 1, rfl, u, fun _ _ => id, by
    obtain ⟨_, e, a, -⟩ := u
    cases e
    have := h x v a
    change 1 + v.size + f x + 90 ≤ fee x; omega⟩
theorem tag_size (n : ℕ) (h : n < 32 := by decide) : (num n).size ≤ 6 := size_le_of_lt (d := 5) h
theorem tagged {n : ℕ} (e : w.fst = num (n + 1)) (h : n + 1 < 32 := by decide) : w.size ≤ w.snd.size + 7 := by
  have := tag_size _ h
  rw [size_split (.inl (by simp [e])), e]; omega
theorem marked (e : w.fst = num 0) (h : w.snd ≠ num 0) : w.size = w.snd.size + 2 := by rw [size_split (.inr h), e, size_num, Nat.size_zero]; omega
theorem fn_size {n : ℕ} (f : Fin n → Fin 256) : (code f).size = 8 * n + 2 := by
  change (Cost.pack _).size + 1 = _; rw [size_pack, List.length_ofFn]
theorem size1 {a : Val} : (tuple [a]).size = a.size + 2 := by simp [size_tuple]
theorem size3 {a b c : Val} : (tuple [a, b, c]).size = a.size + b.size + c.size + 4 := by simp [size_tuple]; omega
theorem size4 {a b c d : Val} : (tuple [a, b, c, d]).size = a.size + b.size + c.size + d.size + 5 := by simp [size_tuple]; omega
theorem size5 {a b c d e : Val} : (tuple [a, b, c, d, e]).size = a.size + b.size + c.size + d.size + e.size + 6 := by
  simp [size_tuple]; omega
theorem size6 {a b c d e f : Val} : (tuple [a, b, c, d, e, f]).size = a.size + b.size + c.size + d.size + e.size + f.size + 7 := by
  simp [size_tuple]; omega
theorem ora_size {z} (h : oraCall β z w) : w.size ≤ big β + 2 := by
  have := h.2.2
  rw [marked h.1 (by rw [h.2.1]; cases z <;> exact fun e => Val.noConfusion e)]; omega
theorem common_size {r : Broadcast G} (h : common β r w) : w.size ≤ 2 ^ 41 + 2 * β := by
  obtain ⟨a, b, c, d, e, f, g, i, j, rfl, ha, hb, hc, hd, he, ⟨hf, hf'⟩, hg, hi, y, p, -, hj⟩ := h
  have := ha.1.2; have := hb.1.2; have := hc.1; have := hd.1; have := hg.1
  have : e.size = 8 * 64 + 2 := he ▸ fn_size r.sid
  have : f.size ≤ 2 ^ 10 := hf ▸ range_size hf'
  have := Small.out r.fast; have := hi.1.2; have := Narrow'.out _ _ hj; clear he hf
  simp only [size_tuple, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]; omega
theorem priv_size [Fair G] {p : Private G} (h : priv p w) : w.size ≤ 2 ^ 45 + 2 ^ 41 := by
  obtain ⟨a, b, c, rfl, ha, hb, rfl, hc⟩ := h
  have := ha.2; have := hb.1.1; have := hb.2.1.1; have := set_size p.spoiled
  have : b.size = b.fst.size + b.snd.size + 1 := congrArg Val.size hb.2.2
  rw [size3]; omega
theorem privE_size [Fair G] {p : Private G} (h : privE p w) : w.size ≤ 2 ^ 45 + 2 ^ 41 := by
  obtain ⟨a, b, c, rfl, ha, hb, rfl, hc⟩ := h
  have := ha.2; have := hb.1.1; have := hb.2.1.1; have := set_size p.spoiled
  have : b.size = b.fst.size + b.snd.size + 1 := congrArg Val.size hb.2.2
  rw [size3]; omega
theorem use_size {u} (h : useCall β u w) : w.size ≤ 2 ^ 23 + β := by
  have i4 (i : Fin 4) : (code i).size ≤ 3 := size_le_of_lt (d := 2) i.isLt
  cases u with
  | block => obtain ⟨x, y, rfl, a, b⟩ := h; have := a.2; have := b.2; have := tag_size 0; rw [size3]; omega
  | commit _ i => obtain ⟨x, y, z, rfl, a, b, c⟩ := h; have := a.2; have := b.2; have := c.2; have := tag_size 1; have := i4 i; rw [size5]; omega
  | test _ i => obtain ⟨x, y, rfl, a, b⟩ := h; have := a.2; have := b.2; have := tag_size 2; have := i4 i; rw [size4]; omega
  | release _ i => obtain ⟨x, rfl, a⟩ := h; have := a.2; have := tag_size 3; have := i4 i; rw [size3]; omega
theorem move_size [Fair G] {x : Move G} (h : moveCall β x w) :
    w.size + 91 ≤ moveFee ⟨2 ^ 46 + 2 ^ 5 * β, 0, 0, 2 ^ 29 + 2 ^ 3 * β⟩ x := by
  rcases x with ⟨j, t⟩ | _ | _ | _ | z | _ | _ | _ | _ | _ | _ <;> simp only [moveFee]
  · obtain ⟨a, rfl, b⟩ := h; have := b.1.2; have := tag_size 1; have := seat_size j; rw [size3]; omega
  · obtain ⟨a, b, d, rfl, ha, hb, hd⟩ := h
    have := ha.2; have := common_size hb; have := privE_size hd; have := tag_size 2; rw [size4]; omega
  · have := tagged h.1; have := h.2.2; omega
  · obtain rfl : w = _ := h; have := tag_size 4; rw [size1]; omega
  · have := ora_size h; unfold big at this; omega
  · obtain ⟨a, b, d, rfl, ha, hb, hd⟩ := h
    have := ha.2; have := common_size hb; have := priv_size hd; have := tag_size 6; rw [size4]; omega
  · obtain ⟨a, b, d, rfl, ha, hb, hd⟩ := h
    have := ha.2; have := hb.2; have := hd.2; have := tag_size 7; rw [size4]; omega
  · obtain rfl : w = _ := h; have := tag_size 5; rw [size1]; omega
  · obtain ⟨a, b, d, e, rfl, ha, hb, hd, he⟩ := h
    have := ha.2; have := hb.2; have := hd.2; have := he.1.2; have := tag_size 28; rw [size5]; omega
  · obtain ⟨a, b, d, rfl, ha, hb, hd⟩ := h
    have := ha.2; have := common_size hb; have := hd.1.2; have := tag_size 29; rw [size4]; omega
  · obtain ⟨a, b, rfl, ha, hb⟩ := h
    have := ha.2; have := common_size hb; have := tag_size 30; rw [size3]; omega
def secBits (β : ℕ) : Fees := ⟨0, 2 ^ 38 + 2 ^ 10, 2 ^ 15, 2 ^ 29 + 2 ^ 15 + 2 ^ 4 * β⟩
theorem sec_bits [Fair G] {x : SecretCall G} : secCall β x w →
    w.size + 91 ≤ secFee (secBits β) x ∧ w.size + 91 ≤ if x matches .disclose .. then 2 ^ 39 else 2 ^ 30 + 2 ^ 5 * β := fun h => by
  have big : big β = 2 ^ 28 + 8 * β := rfl
  have bool (b : Bool) : (code b).size ≤ 2 := by cases b <;> decide
  cases x <;> simp only [Bool.false_eq_true, if_false, if_true, secFee, secBits]
  case ask y => have := h.2.2; rw [marked h.1 (by rw [h.2.1]; cases y <;> exact fun e => Val.noConfusion e)]; omega
  case hash => have := tagged h.1; have := h.2.2; omega
  case hedge =>
    have := tagged h.1; have := h.2.1.2; have := h.2.2.2; have := size_split (w := w.snd) (.inl (h.2.1.1 ▸ bytes_ne _)); omega
  case source => obtain rfl : w = _ := h; have := tag_size 12; rw [size1]; omega
  case nonce => obtain rfl : w = _ := h; have := tag_size 13; rw [size1]; omega
  case seed => obtain rfl : w = _ := h; have := tag_size 14; rw [size1]; omega
  case wideMask => obtain rfl : w = _ := h; have := tag_size 25; rw [size1]; omega
  case enc => have := tagged h.1; have := h.2.2; omega
  case pair j _ _ _ _ =>
    obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩ := h
    have := ha.2; have := hb.2; have := hc.1.2; have := hd.1.2; have := tag_size 16; have := seat_size j; rw [size6]; omega
  case outside j _ _ =>
    obtain ⟨a, b, rfl, ha, hb⟩ := h; have := ha.2; have := hb.1.2; have := tag_size 17; have := seat_size j; rw [size4]; omega
  case run => obtain ⟨a, b, rfl, ha, hb⟩ := h; have := ha.2; have := hb.1.2; have := tag_size 18; rw [size3]; omega
  case tag => obtain ⟨a, b, rfl, ha, hb⟩ := h; have := ha.2; have := hb.1.2; have := tag_size 19; rw [size3]; omega
  case check =>
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := h; have := ha.2; have := hb.1.2; have := hc.2; have := tag_size 20; rw [size4]; omega
  case commitHash _ y _ => obtain ⟨a, b, rfl, ha, hb⟩ := h; have := ha.2; have := hb.1.2; have := tag_size 21; have := bool y; rw [size4]; omega
  case onlinePad _ _ y => obtain ⟨a, b, rfl, ha, hb⟩ := h; have := ha.2; have := hb.2; have := tag_size 22; have := bool y; rw [size4]; omega
  case draws _ s => obtain ⟨a, rfl, ha⟩ := h; have := ha.2; have := tag_size 23; have := Small.out s; rw [size3]; omega
  case dither =>
    obtain ⟨a, b, c, rfl, ha, hb, f, -, hf, -, rfl⟩ := h
    have := ha.2; have := hb.2; have := tag_size 24; have : (num f).size ≤ 7 := size_le_of_lt (d := 6) (by omega); rw [size4]; omega
  case disclose => obtain ⟨a, b, rfl, ha, hb, -⟩ := h; have := ha.2; have := hb.2; have := tag_size 26; rw [size3]; omega
  case refused => obtain ⟨a, b, rfl, ha, hb⟩ := h; have := ha.2; have := hb.2; have := tag_size 27; rw [size3]; omega
theorem sec_size [Fair G] {x : SecretCall G} : secCall β x w → w.size + 91 ≤ if x matches .disclose .. then 2 ^ 39 else 2 ^ 30 + 2 ^ 5 * β :=
  fun h => (sec_bits h).2
variable (k : Kit G)
theorem resends_sec : Made (2 ^ 10) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (φ : Fees) (f : SecretCall G → ℕ),
    (∀ x, f x + (if x matches .disclose .. then 2 ^ 39 else 2 ^ 30 + 2 ^ 5 * β) ≤ secFee φ x) →
    Resends E (secPort β φ) { secPort β φ with fee := f } c :=
  ⟨.id, fun _ _ _ _ _ _ h => resends_id fun x _ u => by
    refine le_trans ?_ (h x); rw [add_assoc]; exact Nat.add_le_add_left (sec_size u) _, by decide⟩
theorem resends_ring : Made (2 ^ 10) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (φ : Fees) (f : KemCall G → ℕ),
    (∀ x, f x + 2 ^ 15 ≤ φ.move) → Resends E (ringPort φ) { ringPort φ with fee := f } c :=
  ⟨.id, fun _ _ _ _ _ _ h => resends_id fun x v u => by
    have := h x
    cases x with
    | enc j => obtain rfl : v = _ := u; have := tag_size 1; have := seat_size j; change _ + ((num 1).size + (code j).size + 1) + _ ≤ _; omega
    | dec j _ => obtain ⟨a, rfl, ha⟩ := u; have := ha.2; have := tag_size 2; have := seat_size j; rw [size3]; omega, by decide⟩
theorem resends_move : Made (2 ^ 10) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (φ : Fees) (f : Move G → ℕ),
    (∀ x, f x + moveFee ⟨2 ^ 46 + 2 ^ 5 * β, 0, 0, 2 ^ 29 + 2 ^ 3 * β⟩ x ≤ moveFee φ x) →
    Resends E (movePort β φ) { movePort β φ with fee := f } c :=
  ⟨.id, fun _ _ _ _ _ _ h => resends_id fun x _ u => by have := h x; have := move_size u; omega, by decide⟩
theorem resends_ask : Made (2 ^ 10) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (φ : Fees) (f : MoulinMajority.Reduction.Ask → ℕ),
    (∀ x, f x + 2 ^ 29 + 2 ^ 3 * β ≤ (askPort β φ).fee x) → Resends E (askPort β φ) { askPort β φ with fee := f } c :=
  ⟨.id, fun _ β _ _ φ _ h => resends_id fun x v u => by
    refine le_trans ?_ (h x)
    have : big β = 2 ^ 28 + 8 * β := rfl
    cases x with
    | hashCall y => have := u.2.2; rw [marked u.1 (u.2.1 ▸ bytes_ne _)]; omega
    | publish c rho =>
      obtain rfl : v = _ := u; have := tag_size 1; have := Small.out c; have := fn_size rho
      change _ + ((num 1).size + ((code c).size + (code rho).size + 1) + 1) + _ ≤ _; omega
    | use y => have := tagged u.1; have := use_size u.2; omega, by decide⟩
end MoulinHelped.Counted.Programs.Resend
