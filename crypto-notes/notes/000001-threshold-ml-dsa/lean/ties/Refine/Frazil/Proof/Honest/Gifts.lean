import Refine.Frazil.Proof.Honest.Made
import Refine.Frazil.Proof.Batch.Values
/-! # The gifts of a batch are shared, and places hold the values of the tables -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Batch
open frazil.profile (Profile)
open seed_engine.keys (Keys)
open seed_engine.run (Run)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (scaled)

namespace Gifts
theorem laneN_planes {m n count : ℕ} (hm : Degree m) (h1 : 1 ≤ n) (y : ℕ → GR m n) {i : ℕ} (hi : i < count) :
    laneN m n count (planes count y) i = y i := by
  rw [laneN, along_congr _ (g := ((coordsG m n (y i))[·]!)) fun c hc => by rw [planes_get y hc hi]]
  exact ((galois_holds n h1).2.2.2.2.2.2 m hm).2.1 (y i)
theorem narrow_laneN {m n w : ℕ} (h : n ≤ w) (count : ℕ) (l : List ℕ) (i : ℕ) : narrow m h (laneN m w count l i) = laneN m n count l i := by
  rw [laneN, along_map, narrow_gen, laneN]
theorem narrow_in {m n w : ℕ} (h : n ≤ w) (a : ℕ) : narrow m h (inG m w a) = inG m n a := by rw [inG, digits_map, narrow_gen, inG]
theorem held_le (p : Profile) (o : items.Order) : 17 ≤ heldAt p o (ringBits p 0) ∧ heldAt p o (ringBits p 0) ≤ 22 := by
  have := ringBits_le p
  unfold heldAt; split_ifs <;> omega
theorem both_at {p : Profile} (row : Listed p) (o : items.Order) (r : Run) (x : batch.Nonces × ℕ) {t a i : ℕ} (ht : t < tries p o x.2) (ha : a < 2)
    (hi : i < places a) : laneN (deg p) (heldAt p o (ringBits p 0)) (2816 * tries p o x.2) (both p o r x).2 (2816 * t + 1280 * a + i) =
      2 ^ a * nonce p o r (heldAt p o (ringBits p 0)) x a (places a * t + i) := by
  have := held_le p o
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · have hi : i < 1280 := hi
    rw [both, laneN_planes row.degree.1 (by omega) _ (by omega)]
    dsimp only
    rw [show (2816 * t + 1280 * 0 + i) % 2816 = i by omega, show (2816 * t + 1280 * 0 + i) / 2816 = t by omega, if_pos hi, pow_zero, one_mul]
    rfl
  · have hi : i < 1536 := hi
    rw [both, laneN_planes row.degree.1 (by omega) _ (by omega)]
    dsimp only
    rw [show (2816 * t + 1280 * 1 + i) % 2816 = 1280 + i by omega, show (2816 * t + 1280 * 1 + i) / 2816 = t by omega, if_neg (by omega),
      Nat.add_sub_cancel_left, pow_one]
    rfl
theorem lane_over (σ : Source) {m l a i count : ℕ} (hm : σ.deg = m) (d : Degree m) (hz : slotG σ.keys.terms 32 l = inG σ.deg 32 a)
    {v : List U64} {x : ℕ → ℕ → ℕ} (h : nats v = planes count fun i => σ.overG 32 l (x i)) (hi : i < count) :
    laneG m 32 count v i = σ.form (pointG m 32) (inG m 32 a) 0 fun b => x i b := by
  subst hm
  rw [lane_planes d (by omega) h hi, Source.overG, hz]
/-- Planes of forms modulo 2^32 share the sum of the pieces at each width up to 32. -/
theorem drawn_shares {aes p all k rid} (row : Listed p) (fit : Serves all.terms p) (D : Dealt all k) {s w count i : ℕ} (hs : s < p.slots.val)
    (hw : w ≤ 32) (hi : i < count) {x : ℕ → Source → ℕ → ℕ} (hx : Keyed aes all.terms.long rid (x i)) {v : ℕ → List U64}
    (hv : ∀ j < p.n.val, nats (v j) = planes count fun i => (ofBatch aes (k j) rid).overG 32 s (x i (ofBatch aes (k j) rid))) :
    Shares (pointG (deg p) w) (inG (deg p) w (slotAt p s)) p.f.val (everyone p) (fun j => laneG (deg p) w count (v j) i)
      (sumAll (ofBatch aes all rid) (x i (ofBatch aes all rid))) := by
  have a := (hx.shares fit D (apartG row hs 32) 0).map (narrow (deg p) hw)
  simp only [pointG, narrow_in] at a
  refine a.congr (fun j hj => ?_) (by simp only [Source.total, sumAll, map_sum, map_natCast, Nat.cast_sum])
  have jn := members_all hj
  obtain ⟨-, t, -⟩ := D.held j (by rw [fit.1]; exact jn)
  have hd : (ofBatch aes (k j) rid).deg = deg p := show degreeOf (k j).terms = _ by rw [t, fit.deg]
  have hz : slotG (ofBatch aes (k j) rid).keys.terms 32 s = inG (ofBatch aes (k j) rid).deg 32 (slotAt p s) := by
    show slotG (k j).terms _ s = inG (degreeOf (k j).terms) _ _
    rw [slotG, slotAt, show (k j).terms.n = p.n by rw [t, fit.1]]
    split
    · simp [inG, digits]
    · rfl
  rw [← narrow_lane hw, lane_over _ hd row.degree.1 hz (x := fun i => x i (ofBatch aes (k j) rid)) (hv j jn) hi]
theorem slot_at {l : List (alloc.vec.Vec U64)} {n s : ℕ} {f : ℕ → List ℕ} (h : l.map (nats ·.val) = (List.range n).map f) (hs : s < n) :
    nats (l[s]!).val = f s := by
  have len : l.length = n := by simpa using congrArg List.length h
  have := congrArg (·[s]?) h
  simp only [List.getElem?_map, List.getElem?_range hs, List.getElem?_eq_getElem (len ▸ hs : s < l.length), Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos l s (len ▸ hs), this]
theorem lifted_true {r : Run} {m n count i e : ℕ} {l : batch.Lift} {x : ℕ} {b : ZMod 2} (h : TrueLift r m n count i e l x b) :
    2 ^ e * lifted r m n count l i = 2 ^ e * (b.val : GR m n) := by
  obtain ⟨he, hρ, hs⟩ := h
  unfold lifted
  cases c : l.square with
  | none =>
    rw [c] at hs
    have z : (2 : GR m n) ^ (e + 1) = 0 := by
      rw [hs.1, ← map_ofNat (AdjoinRoot.of _) 2, ← map_pow, two_pow_Z, map_zero]
    simp only []
    rw [hρ, hs.2, ZMod.val_natCast]
    conv_lhs => rw [← Nat.div_add_mod x 2]
    push_cast
    linear_combination (x / 2 : ℕ) * z
  | some s =>
    rw [c] at hs
    simp only []
    generalize (l.kept.any fun u => bit (packedBits r.store.publics u) i) = v at hs ⊢
    have one := (Batch.values_holds m n).1 e x _ v he hs.1
    have bit : (x + v.toNat) % 2 = b.val := by
      rw [← ZMod.val_natCast, Nat.cast_add, hs.2, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [← bit, ← one, liftedG, liftedG]
    linear_combination (1 - 2 * (v.toNat : GR m n)) * AdjoinRoot.of _ (Ring.inverse (-1 - 2 * evenRoot n _)) * hρ
theorem number_sum (b : ℕ → ZMod 2) (w : ℕ) : Tables.number ((List.range w).map b) = ∑ e ∈ Finset.range w, 2 ^ e * (b e).val := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [Finset.sum_range_succ, ← ih, Tables.number, Tables.number, List.range_succ, List.map_append, List.map_append, Nat.ofDigits_append]
    simp
end Gifts
open Gifts

theorem giftsShared_holds : GiftsShared := by
  intro aes p all k rid o d r r₀ row fit ho D H σ f U m h
  have pub : ∀ j ∈ members U, (r j).store.publics = r₀.store.publics := fun j hj => (H j (members_all hj)).2
  have hh : 17 ≤ h ∧ h ≤ 22 := held_le p o
  have h1 : 1 ≤ h := le_trans (by norm_num) hh.1
  refine ⟨fun x z t ht a ha i hi => ?_, fun x hs => ?_, fun sh L => ?_⟩
  · intro lane under
    exact (signed_shares pub under).congr (fun j _ => by rw [both_at row o (r j) x ht ha hi, nonce, if_neg row.bare.redraws])
      (by rw [nonce, if_neg row.bare.redraws])
  · intro c z i hi y under
    have a := binary_shares (c := 0) (lifts := x.1.circle.val) pub fun e l hl => by rw [Nat.zero_add]; exact under e l (by simp [Option.mem_def.1 hl])
    have b := binary_shares (c := 0) (lifts := x.1.low.val) pub fun e l hl => by rw [Nat.zero_add]; exact under e l (by simp [Option.mem_def.1 hl])
    simp only [pow_zero, one_mul] at a b
    have s := drawn_shares (aes := aes) (rid := rid) row fit D hs (w := 22) (by omega) hi (v := fun j => ((d j).scaled.val[x.2]!).val)
      (x := fun i σ => σ.piece (m₀ p) (2 ^ 22) (4 * kitAt (p.slots.val * i + x.2)) (4 * kitAt (p.slots.val * i + x.2) + 2))
      ((keyed_value (m₀ p) _).two (keyed_value (m₀ p) _) fun a b => scaled (2 ^ 22) ((a, b) : ZMod (m₀ p) × ZMod (m₀ p))) fun j hj => by
        rw [slot_at (H j hj).1.scaled hs]
        simp only [Source.kitTurn, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
        rfl
    exact ((a.sub b).sub s).congr (fun j _ => by rw [Batch.covered, laneN_planes row.degree.1 (by omega) _ hi]) rfl
  · refine ⟨fun j y => residues 128 fun i => ((nats (sh j).gamma.val)[i]! - (((d j).attempts.val.map fun x => nats x.gamma.val)[y]!)[i]! : ZMod P),
      fun j s => planes (256 * tries p o s) fun i => -laneG m h (256 * tries p o s) ((d j).r.val[s]!).val i,
      fun j s => planes 2816 (laneG m h 2816 ((sh j).ring.val[s]!).val), fun j => rfl, fun two y hy i hi G hG => ?_, fun s hs => ⟨fun i hi => ?_, fun i hi v hv => ?_⟩⟩
    · have a := (keyed_value (rid := rid) (aes := aes) P (4 * (attemptAt y + 448) + 2 * i)).shares fit D (apartP row) 0
      refine (Shares.sub hG a).congr (fun j hj => ?_) (by simp only [Source.total, sumAll, Nat.cast_sum]; rfl)
      have drew := (H j (members_all hj)).1
      have hy' : y < (d j).attempts.val.length := drew.attempts.1 ▸ hy
      beta_reduce
      rw [residues_get _ hi, getElem!_pos (List.map _ _) y (by simpa using hy'), List.getElem_map, (drew.attempts.2 y hy').gamma,
        residues_get _ (by rwa [ifTwo, if_neg two])]
      rfl
    · have a := drawn_shares (aes := aes) (rid := rid) row fit D hs (w := h) (by omega) hi (v := fun j => ((d j).r.val[s]!).val)
        (x := fun i σ => σ.r (p.slots.val * (i / 256) + s) (i % 256)) (keyed_four _) fun j hj => slot_at (H j hj).1.r hs
      exact a.neg.congr (fun j _ => (laneN_planes row.degree.1 h1 (fun i => -laneG m h (256 * tries p o s) ((d j).r.val[s]!).val i) hi).symm) rfl
    · exact hv.congr (fun j _ => (laneN_planes row.degree.1 h1 _ hi).symm) rfl

theorem oneNonce_holds : OneNonce := by
  intro p o L r n row ho h1 a ha
  have dg := row.deg_le
  refine ⟨fun hn v hv i hi => ?_, fun hn x even t ht i hi => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hv
    rw [List.getElem_zip] at hi ⊢
    simp only [Frazil.Batch.formed, List.length_zip, List.length_map, lt_min_iff] at hs
    have same := (List.takeWhile_prefix _).getElem hs.1
    have fine := List.mem_takeWhile_imp (List.getElem_mem hs.1)
    simp only [Frazil.Batch.formed, List.getElem_map] at hi ⊢
    rw [same] at fine ⊢
    generalize (dueNonces L r)[s] = x at hi fine ⊢
    have even : ¬ OddIn r (ofNonces x.1 a) := fun ⟨e, he, odd⟩ => (by simpa using fine : ¬ OddIn r _) ⟨e, by
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      exacts [List.mem_append_left _ he, List.mem_append_right _ he], odd⟩
    let part (a : ℕ) := words (planes (places a * tries p o x.2) (nonce p o r 64 x a))
    have pa : ((Array.make 2#usize [part 0, part 1]).val[a]! : alloc.vec.Vec U64) = part a := by
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simp [Array.make]
    have tr : tries p o x.2 ≤ 128 := (inSlot_le row ..).trans ho.1
    have pl : places a ≤ 1536 := by unfold places; split <;> omega
    have big : (planes (places a * tries p o x.2) (nonce p o r 64 x a)).length < 2 ^ 32 := by
      rw [planes_length]
      have := Nat.mul_le_mul dg.2.1 (Nat.mul_le_mul pl tr); omega
    rw [pa, ← narrow_lane hn, lane_planes row.degree.1 (by omega) (nats_words big (planes_lt row.degree.1 (by omega) _)) hi, nonce, nonce,
      if_neg row.bare.redraws, if_neg row.bare.redraws, narrow_signed h1 hn _ even]
  · rw [← narrow_laneN hn, both_at row o r x ht ha hi, map_mul, map_pow, map_ofNat, nonce, nonce, if_neg row.bare.redraws, if_neg row.bare.redraws, narrow_signed h1 hn _ even]

theorem places_holds : Places := by
  intro r m n count i c lifts x b w h
  have bin : 2 ^ c * binary r m n count lifts i = 2 ^ c * (Tables.number ((List.range w).map b) : ℕ) := by
    rw [number_sum, binary, Nat.cast_sum, Finset.mul_sum, show lifts.mapIdx (fun k l => 2 ^ k * lifted r m n count l i) =
      List.ofFn fun k : Fin w => 2 ^ k.val * lifted r m n count lifts[k] i from List.ext_getElem (by simp [w]) fun j _ _ => by simp,
      List.sum_ofFn, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range fun e => (2 : GR m n) ^ c * ((2 ^ e * (b e).val : ℕ) : GR m n)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← mul_assoc, ← pow_add, Fin.getElem_fin, lifted_true (h e.val _ (List.getElem?_eq_getElem e.2)), pow_add]
    push_cast
    ring
  refine ⟨bin, fun sign y s M hs hb => ?_⟩
  rw [Batch.signed, List.dropLast_concat, List.getLast?_concat, Option.map_some, Option.getD_some, mul_sub, bin, mul_left_comm, lifted_true hs,
    show b = _ from funext hb, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  push_cast
  ring

end Refine.Frazil.Honest
