import Refine.Pingo.Proof.Seeds.Bits
import Refine.Pingo.Proof.Seeds.Batch
/-! # Sums of lanes, rooms and batches -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset

theorem room_new_spec (hw : Words64) {t l} (h : Named t l) (x : Slice U8) (hx : x.length ≤ 95) (n : Usize) (hn : n.val < 2 ^ 40) :
    seeds.Room.new t x n ⦃ r => Starts r.start l (bytes x.val) ∧ r.words.length = 17 * ((n.val + 16) / 17) + 1 ⦄ := by
  unfold seeds.Room.new
  have mx := hw.max
  have e : stream.WORDS.val = 17 := by simp [stream.WORDS]
  step as ⟨a, ha⟩
  rw [e] at ha
  have : a.val ≤ n.val + 16 := ha ▸ Nat.div_le_self _ _
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step with alloc.vec.from_elem_spec _ _ c (clone_lanes _) as ⟨v, h1, h2⟩
  step with label_on h as ⟨la, hla⟩
  step with hla x hx as ⟨st, hst⟩
  simp only [stream.Four.idle, bind_tc_ok, spec_ok]
  exact ⟨hst, by rw [h2, hc, hb, ha, e, Nat.mul_comm]; rfl⟩
theorem fill_spec (hx : Laws) (r : seeds.Room) {f k c} (h : Ahead r.four f k) (hc : r.words.length = 17 * c + 1) :
    seeds.Room.fill r ⦃ r' => r'.start = r.start ∧ r'.words.length = r.words.length ∧
      Bits r'.words.val (fun l b => bitsOf (f l) (1088 * k + b)) (17 * c) ⦄ := by
  unfold seeds.Room.fill
  have e : stream.WORDS.val = 17 := by simp [stream.WORDS]
  have top : 17 * c + 1 ≤ Usize.max := hc ▸ r.words.property
  step as ⟨a, ha⟩
  have ha : a.val = c := by rw [ha, e, vec_len_val, show r.words.val.length = _ from hc]; omega
  refine spec_bind (Pₘ := fun y : stream.Four × alloc.vec.Vec Lanes => y.2.length = 17 * c + 1 ∧
    Bits y.2.val (fun l b => bitsOf (f l) (1088 * k + b)) (17 * c)) ?_ ?_
  · unfold seeds.Room.fill_loop
    refine index_loop _ (fun j (y : stream.Four × alloc.vec.Vec Lanes) => Ahead y.1 f (k + j) ∧ y.2.length = 17 * c + 1 ∧
      Bits y.2.val (fun l b => bitsOf (f l) (1088 * k + b)) (17 * j)) _ _ _ _ (by simp) ⟨h, hc, by simp [Bits]⟩ ?_ ?_
    · rintro j it it' ⟨x, v⟩ hj hn ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      simp only [seeds.Room.fill_loop.body, hn, lift, bind_tc_ok]
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step as ⟨u, hu⟩
      rw [e] at hp hu
      step as ⟨s, back, e1, e2, e3⟩
      step with next_spec hx g1 as ⟨w, y, w1, w2⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s w.to_slice (by rw [e2]; simp; omega) as ⟨s', hs'⟩
      refine ⟨_, rfl, w2, by simpa [e3] using g2, ?_⟩
      have lw : w.val.length = 17 := w.property
      have w3 := Bits.of_words w1
      show Bits (back s').val _ _
      rw [e3, vec_slice_val, hs', to_slice_val]
      have g2 : v.val.length = 17 * c + 1 := g2
      refine ⟨by rw [List.length_setSlice!]; omega, fun l hl i hi b hb => ?_⟩
      by_cases d : i < 17 * j.val
      · rw [List.getElem!_setSlice!_same _ _ _ _ (.inl (by omega))]; exact g3.2 l hl i d b hb
      · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, w3.2 l hl _ (by omega) b hb]
        dsimp only; congr 1; omega
    · rintro it it' ⟨x, v⟩ hn ⟨g1, g2, g3⟩
      simp only [seeds.Room.fill_loop.body, hn, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g2, ha ▸ g3⟩
  · rintro ⟨x, v⟩ ⟨g1, g2⟩
    exact (spec_ok _).2 ⟨rfl, g1.trans hc.symm, g2⟩
theorem start_spec (hx : Laws) (s : seeds.Seeds) (hs : Wf s) (b : seeds.Batch) (hb : Fine s b) (r : seeds.Room) {l x} (h : Starts r.start l x) :
    seeds.Seeds.start s b r ⦃ r' => r'.start = r.start ∧ r'.words = r.words ∧ Ahead r'.four (fun i => flowOf s l x (idx b i)) 0 ⦄ := by
  have inside : ∀ i ∈ b.sets.val, i.val < s.sets.length := fun i hi => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hi
    have := (hb n (by rwa [b.sets.property] at hn)).1
    rwa [idx, bang _ _ hn] at this
  refine spec_mono (hx.turn s b r fun i hi => ⟨hs.seeds ▸ inside i hi, hs.groups ▸ inside i hi⟩) fun r' h' => ⟨h'.1, h'.2.1, ?_⟩
  exact h.ahead (seed := fun i => bytes (s.seeds.val[idx b i]!).val) (group := fun i => (s.groups.val[idx b i]!).val)
    (fun i _ => by simp) h'.2.2
theorem read_spec (hx : Laws) (s : seeds.Seeds) (hs : Wf s) (b : seeds.Batch) (hb : Fine s b) (r : seeds.Room) {l x c} (h : Starts r.start l x)
    (hc : r.words.length = 17 * c + 1) : seeds.Seeds.read s b r ⦃ r' => r'.start = r.start ∧ r'.words.length = r.words.length ∧
      Bits r'.words.val (fun i => bitsOf (flowOf s l x (idx b i))) (17 * c) ⦄ := by
  unfold seeds.Seeds.read
  step with start_spec hx s hs b hb r h as ⟨r1, h1, h2, h3⟩
  refine spec_mono (fill_spec hx r1 h3 (h2 ▸ hc)) fun r2 h4 => ⟨h4.1.trans h1, h2 ▸ h4.2.1, ?_⟩
  simpa using h4.2.2

end Sd
end Refine.Pingo
