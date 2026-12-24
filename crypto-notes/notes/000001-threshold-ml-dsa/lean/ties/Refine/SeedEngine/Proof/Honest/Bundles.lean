import Refine.SeedEngine.Proof.Honest.BundlesCurve
import Refine.SeedEngine.Proof.Honest.BundlesBytes
import Refine.SeedEngine.Proof.Honest.Sending
/-! # Bundles open to the values -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bundles
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

theorem fills_bit {m planes c : ℕ} {v : Vec} (h : v.Fills m planes .Bit c) :
    v = .k v.ks ∧ v.ks.length = c ∧ ∀ y ∈ v.ks, ∃ a < 2 ^ planes, inE m a = y := by
  obtain ⟨l, rfl, a⟩ := h.bit; exact ⟨rfl, a⟩
theorem fills_residue {m planes c : ℕ} {v : Vec} (h : v.Fills m planes .Residue c) : v = .q v.qs ∧ v.qs.length = c := by
  obtain ⟨l, rfl, a⟩ := h.residue; exact ⟨rfl, a⟩
theorem bit_getD {m : ℕ} {l : List K} (hl : ∀ y ∈ l, ∃ a < 2 ^ 1, inE m a = y) (i : ℕ) : ∃ b, l.getD i 0 = bitK b := by
  by_cases c : i < l.length
  · rw [List.getD_eq_getElem _ _ c]
    obtain ⟨a, ha, e⟩ := hl _ (List.getElem_mem c)
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · exact ⟨false, by simp [← e, inE]⟩
    · exact ⟨true, by simp [← e, inE]⟩
  · exact ⟨false, by rw [List.getD_eq_default _ _ (not_lt.1 c), bitK_false]⟩
theorem map_at (m : ℕ → Bytes) {n j : ℕ} (h : j < n) : ((List.range n).map m)[j]! = m j := by simp [h]

variable {aes : Cipher} {P : Plan} {k : ℕ → keys.Keys} {r : ℕ} {g : Bytes} {x x' : ℕ → Party} {m : ℕ → Bytes} {e : ℕ → Vec}
theorem round_pos (h : Sending aes P k r g x x' m) : 1 ≤ r := by
  obtain ⟨j, hj⟩ := card_pos.1 (lt_of_lt_of_le (by norm_num) h.plain.preparers_card)
  have := (h.state j (mem_listed.2 ⟨(mem_members.1 hj).1, by simp [(mem_members.1 hj).2]⟩)).2.1
  omega
theorem message (h : Sending aes P k r g x x' m) (hr : r ≤ rounds P) {j : ℕ} (hj : j ∈ allTargets P) :
    ∃ rest, m j = bundles (k j) P (x j).mem r g ++ rest := by
  obtain ⟨y, a, -⟩ := h.round hj hr
  obtain ⟨e1, e2, e3, -⟩ := h.state j hj
  obtain ⟨-, -, -, parts, -, b, -⟩ := Party.round_ok (e1 ▸ h.plain) (by rw [e1]; omega) a
  rw [e2, e3] at b
  exact ⟨_, e1 ▸ b⟩
/-- The streams for covers depend on the set alone. -/
theorem tapes (h : Sending aes P k r g x x' m) : (∀ j < P.terms.n.val, Fit (k j) ∧ (k j).terms = P.terms ∧ (k j).me.val = j) ∧
    ∃ T : String → ℕ → Tape, ∀ j < P.terms.n.val, ∀ b < (k j).crews.val.length, ∀ label,
      coverTape (k j) b label r g = T label (nats (k j).crews.val)[b]! := by
  obtain ⟨setup, seed, a⟩ := h.keys
  obtain ⟨cover, c⟩ := a.covers
  refine ⟨fun j hj => ⟨(a.fit j hj).1, (a.fit j hj).2.1, (a.fit j hj).2.2.1⟩,
    fun label B => prf (cover B) label (setup ++ le 4 B ++ le 1 r ++ g), fun j hj b hb label => ?_⟩
  rw [← nats_length] at hb
  rw [coverTape, c j hj, (a.fit j hj).2.2.2, getElem!_pos (List.map cover _) b (by rwa [List.length_map]), List.getElem_map,
    getElem!_pos _ b hb]

/-- The packed places of a slot share their values in this slot. -/
def Packed (P : Plan) (r : ℕ) (x : ℕ → Party) (e : ℕ → Vec) : Prop := ∀ ring s, ∀ p ∈ packedIn P ring s (places P r),
  Shares P ring (step P p).count.val s (preparers P) (2 * P.terms.f.val) (fun j => masked (x j).mem.points (step P p) .none) (e p)
theorem room (h : OnFields P) (two : 1 < P.terms.slots.val) : P.terms.slots.val - 1 + 2 * P.terms.f.val ≤ P.terms.n.val - 1 ∧
    P.terms.n.val - 1 < (members (preparers P)).card := by
  obtain ⟨-, -, -, -, -, a, b⟩ := h.terms
  rw [(all_targets h two).2.2, card_range]
  omega

variable (h : Sending aes P k r g x x' m) (hr : r ≤ rounds P) (two : 1 < P.terms.slots.val) (hs : Packed P r x e) {s i : ℕ}
  (hl : s < P.terms.slots.val)
include h hr two hs hl
theorem onSlotE_eq (hi : i < bundle P r .Bit) : onSlotE P r ((allTargets P).map m) s i =
    ∑ b ∈ range (deg P), zeta (deg P) ^ b * ((packedIn P .Bit s (places P r)).flatMap fun p => (e p).ks).getD (b * bundle P r .Bit + i) 0 := by
  have pl := h.plain
  have d := pl.degree
  obtain ⟨hk, T, hT⟩ := tapes h
  obtain ⟨-, all, mem⟩ := all_targets pl two
  have lt : ∀ j ∈ members (preparers P), j < P.terms.n.val := fun j hj => mem_range.1 (mem ▸ hj)
  have one := OnCurve.packed (x := pointE (deg P)) (S := preparers P) (d := 2 * P.terms.f.val) (b := slotE P.terms)
    (z := fun t j => ∑ b ∈ range (deg P), zeta (deg P) ^ b * (slotBits P (x j).mem r t).getD (b * bundle P r .Bit + i) 0)
    (τ := fun t => ∑ b ∈ range (deg P), zeta (deg P) ^ b *
      ((packedIn P .Bit t (places P r)).flatMap fun p => (e p).ks).getD (b * bundle P r .Bit + i) 0)
    (fun t ht ne => slotsE_apart pl.terms hl ht ne.symm) hl fun t _ => OnCurve.sum _ fun b _ => (OnCurve.flat _ (fun p hp =>
      ⟨fun j hj => (fills_bit ((hs _ t p hp).2.1 j hj)).2.1.trans (fills_bit (hs _ t p hp).1).2.1.symm,
        fun a => ((hs _ t p hp).2.2 a).1⟩) _).mul_left _
  have cov := covers_curve (pointE (deg P)) (slotE P.terms) pl.preparers_lt hk hl fun B =>
    planePoint (deg P) (bundle P r .Bit) (read (T "seed-engine/cover-bits" B) 0 (deg P * bundle P r .Bit / 8)) i
  have both := ((one.mono (room pl two).1).add cov).interp (fun a ha b hb ne => apartE pl.terms (lt a ha) (lt b hb) ne) (room pl two).2
  rw [add_zero] at both
  rw [← both, onSlotE]
  refine sum_congr rfl fun j hj => ?_
  have hn := lt j hj
  obtain ⟨rest, msg⟩ := message h hr (j := j) (all ▸ List.mem_range.2 hn)
  obtain ⟨-, e1, e2⟩ := hk j hn
  rw [all, map_at m hn, msg, bundles, List.append_assoc, List.append_assoc, planePoint_planeBytes d Framed.eight_dvd hi]
  · simp only [bitPoint, coverBits, e1, e2]
    congr 2
    exact sum_congr rfl fun b hb => by rw [hT j hn b (mem_range.1 hb)]; rfl
  · simp only [bitPoint, coverBits, e1, e2]
    have pt := lies_point pl.terms hn
    refine Lies.add (.sum fun t ht => Lies.mul d (lies_prod d fun u hu => ?_) (.sum fun b _ => Lies.mul d ((Lies.zeta d).pow d _) ?_))
      (.sum fun b _ => Lies.mul d (lies_plane d ..) (Lies.mul d (lies_prod d fun u hu => ?_) (lies_prod d fun u hu => ?_)))
    · have := lies_slot pl.terms (mem_range.1 (mem_of_mem_erase hu))
      exact (lies_sub pt this).mul d (lies_inverse d (lies_sub (lies_slot pl.terms (mem_range.1 ht)) this))
    · refine lies_getD (fun y hy => ?_) _
      obtain ⟨p, hp, hy⟩ := List.mem_flatMap.1 hy
      exact (fills_bit ((hs _ t p hp).2.1 j hj)).2.2 y hy
    · exact lies_sub pt (lies_slot pl.terms (mem_range.1 hu))
    · exact lies_sub pt (lies_point pl.terms (mem_range.1 (mem_sdiff.1 hu).1))
theorem onSlotQ_eq (hi : i < bundle P r .Residue) :
    onSlotQ P r ((allTargets P).map m) s i = ((packedIn P .Residue s (places P r)).flatMap fun p => (e p).qs).getD i 0 := by
  have pl := h.plain
  obtain ⟨hk, T, hT⟩ := tapes h
  obtain ⟨-, all, mem⟩ := all_targets pl two
  have lt : ∀ j ∈ members (preparers P), j < P.terms.n.val := fun j hj => mem_range.1 (mem ▸ hj)
  have one := OnCurve.packed (x := pointQ) (S := preparers P) (d := 2 * P.terms.f.val) (b := slotQ)
    (z := fun t j => (slotResidues P (x j).mem r t).getD i 0)
    (τ := fun t => ((packedIn P .Residue t (places P r)).flatMap fun p => (e p).qs).getD i 0)
    (fun t ht ne => slotsQ_apart pl.terms hl ht ne.symm) hl fun t _ => OnCurve.flat _ (fun p hp =>
      ⟨fun j hj => (fills_residue ((hs _ t p hp).2.1 j hj)).2.trans (fills_residue (hs _ t p hp).1).2.symm,
        fun a => ((hs _ t p hp).2.2 a).2.2⟩) _
  have cov := covers_curve pointQ slotQ pl.preparers_lt hk hl fun B =>
    ((((manyBelowQ (T "seed-engine/cover-residues" B) (bundle P r .Residue) 0).elim [] (·.1)).getD i 0 : ℕ) : Fq)
  have both := ((one.mono (room pl two).1).add cov).interp (fun a ha b hb ne => apartQ pl.terms (lt a ha) (lt b hb) ne) (room pl two).2
  rw [add_zero] at both
  rw [← both, onSlotQ]
  refine sum_congr rfl fun j hj => ?_
  have hn := lt j hj
  obtain ⟨rest, msg⟩ := message h hr (j := j) (all ▸ List.mem_range.2 hn)
  obtain ⟨-, e1, e2⟩ := hk j hn
  rw [all, map_at m hn, msg, residuePoints_bundles, Option.getD_some, getElem!_pos _ i (by simpa using hi), List.getElem_map,
    List.getElem_range, ZMod.natCast_zmod_val]
  simp only [residuePoint, coverResidues, coverDraw, e1, e2]
  congr 2
  exact sum_congr rfl fun b hb => by rw [hT j hn b (mem_range.1 hb)]
end Refine.SeedEngine.Batch.Proof.Bundles

namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof Bundles
open seed_engine.program hiding Ring Unit

theorem bundlesOpen_holds : BundlesOpen := by
  intro aes P k r g x x' m e h hr hs i hi hp
  have pl := h.plain
  have h1 := round_pos h
  have packed : Packed P r x e := fun ring s p hp => by
    obtain ⟨a, b⟩ := List.mem_filter.1 hp
    obtain ⟨rfl, b'⟩ := of_decide_eq_true b
    obtain ⟨c, d, rfl⟩ := Option.map_eq_some_iff.1 b'
    rw [(pl.packed ((pl.mem_places h1 hr).1 a).1 d).1]
    exact hs p a (by simp [d])
  have mem : (places P r)[i]! ∈ places P r := by rw [getElem!_pos (places P r) i hi]; exact List.getElem_mem _
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hp
  obtain ⟨rfl, hl, two, ring⟩ := pl.packed ((pl.mem_places h1 hr).1 mem).1 hc
  have here : (places P r)[i]! ∈ packedIn P (step P (places P r)[i]!).ring (step P (places P r)[i]!).slot.val (places P r) :=
    List.mem_filter.2 ⟨mem, decide_eq_true ⟨rfl, by rw [hc]; rfl⟩⟩
  unfold unpacked
  obtain ring | ring := ring <;> rw [ring] at here
  · obtain ⟨a, b, -⟩ := fills_bit (packed _ _ _ here).1
    obtain ⟨fits, lanes⟩ := lanes_at (fun p => (e p).ks) 0 hi (fun p hp => (fills_bit (packed _ _ p hp).1).2.1) here
    have le := pl.lanes_le_bits (r := r) hl
    simp only [ring, if_true]
    rw [a]
    refine congrArg _ (List.ext_getElem (by rw [List.length_map, List.length_range', b]) fun n n1 n2 => ?_)
    rw [b] at n2
    rw [List.getElem_map, List.getElem_range', one_mul, ← List.getD_eq_getElem _ 0, ← lanes n n2]
    generalize hz : lanesIn P .Bit (step P (places P r)[i]!).slot.val ((places P r).take i) + n = z
    have lt : z < deg P * bundle P r .Bit := by omega
    have pos : 0 < bundle P r .Bit := Nat.pos_of_ne_zero fun c => by simp [c] at lt
    rw [onSlotE_eq h hr two packed hl (Nat.mod_lt _ pos), coords_bits pl.degree (fun c => bit_getD (m := deg P) (fun y hy => ?_) _)
      ((Nat.div_lt_iff_lt_mul pos).2 lt), Nat.div_add_mod']
    obtain ⟨p, hp, hy⟩ := List.mem_flatMap.1 hy
    exact (fills_bit (packed _ _ p hp).1).2.2 y hy
  · obtain ⟨a, b⟩ := fills_residue (packed _ _ _ here).1
    obtain ⟨fits, lanes⟩ := lanes_at (fun p => (e p).qs) 0 hi (fun p hp => (fills_residue (packed _ _ p hp).1).2) here
    have le := Framed.lanes_le (P := P) (r := r) (ring := .Residue) (by simp) hl
    simp only [ring, reduceCtorEq, if_false]
    rw [a]
    refine congrArg _ (List.ext_getElem (by rw [List.length_map, List.length_range', b]) fun n n1 n2 => ?_)
    rw [b] at n2
    rw [List.getElem_map, List.getElem_range', one_mul, ← List.getD_eq_getElem _ 0, ← lanes n n2,
      onSlotQ_eq h hr two packed hl (by omega)]

end Refine.SeedEngine.Batch.Proof
