import Refine.Pingo.Statement.Seeds
import Refine.Pingo.Proof.Base
import Refine.Pingo.Proof.Stream.Starts
/-! # Four lanes of Keccak -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Fips204.Keccak (keccakP readByte xorByte xorBlock)
open Mldsa.Sponge (xorAt taken_run taken_whole)
open Four

/-- st holds the label l, the input x and the padding, so that a seed and a group complete it. -/
def Starts (st : stream.Start) (l : String) (x : Bytes) : Prop := ∀ seed group, seed.length = 32 → ∀ j,
  seeded l seed group x j = readByte ((keccakP 24)^[j / 136 + 1] (xorBlock (Mldsa.st st) (seed ++ le 8 group))) (j % 136)
theorem Four.shuffle (A : Fips204.Keccak.State) (s x : Bytes) (n : ℕ) : xorByte (xorByte (xorAt (xorAt A 0 s) 40 x) n 4) 135 128 =
    xorAt (xorByte (xorByte (xorAt A 40 x) n 4) 135 128) 0 s :=
  ((((xor_at _ _ _).trans (xor_at _ _ _)).trans (xor_byte _ _ _)).trans (xor_byte _ _ _)).unique
    ((((xor_at _ _ _).trans (xor_byte _ _ _)).trans (xor_byte _ _ _)).trans (xor_at _ _ _)) fun _ _ => by
      simp only [Nat.xor_assoc]; rw [Nat.xor_comm]; simp only [Nat.xor_assoc]
theorem Four.Labels.on {a l} (h : Labels a l) (h0 : label l ≠ []) (h1 : (label l).length < 32) (x : Slice U8) (hx : x.length ≤ 95) :
    stream.Label.on a x ⦃ st => Starts st l (bytes x.val) ⦄ := by
  refine spec_mono (on_spec a x hx) fun r hr seed group hs j => ?_
  have hh := head_length _ h0 h1
  have hx' : (bytes x.val).length ≤ 95 := by simpa using hx
  have l40 : (seed ++ le 8 group).length = 40 := by simp [hs]
  have e : closed 4 (Mldsa.cshakeHead [] (label l) ++ (seed ++ le 8 group ++ bytes x.val)) = xorBlock (Mldsa.st r) (seed ++ le 8 group) := by
    rw [closed, taken_run (by norm_num) _ _ _ (by rw [hh, List.length_append, l40]; omega), ← show Mldsa.st a = _ from h, hh,
      List.length_append, hh, List.length_append, l40, xorAt_append, l40, hr,
      show (136 + (40 + (bytes x.val).length)) % 136 = 40 + x.length by simp at hx' ⊢; omega]
    exact shuffle _ _ _ _
  rw [seeded, cshake_eq l h0, sponge_closed _ (by decide), e]
theorem label_on {t l} (h : Named t l) : stream.Label.new t ⦃ a => ∀ x : Slice U8, x.length ≤ 95 →
    stream.Label.on a x ⦃ st => Starts st l (bytes x.val) ⦄ ⦄ := spec_mono (new_spec h) fun _ ha => ha.on h.2.1 h.2.2
theorem Starts.ahead {st l x} (h : Starts st l x) {y : stream.Four} {seed : ℕ → Bytes} {group : ℕ → ℕ} (hs : ∀ i < 4, (seed i).length = 32)
    (hy : ∀ i < 4, lane y.state i = xorBlock (Mldsa.st st) (seed i ++ le 8 (group i))) :
    Ahead y (fun i => seeded l (seed i) (group i) x) 0 := fun i hi => ⟨_, h _ _ (hs i hi), hy i hi⟩
theorem next_spec (hx : Laws) {x f k} (h : Ahead x f k) :
    stream.Four.next x ⦃ w y => WordsOf w.val f (17 * k) ∧ Ahead y f (k + 1) ⦄ := by
  refine spec_mono (hx.next x) ?_
  rintro ⟨w, y⟩ ⟨h1, h2⟩
  have p := permute_spec x.state x.between
  rw [h1, spec_ok] at p
  have e : ∀ l < 4, ∃ Z, (∀ j, f l j = readByte ((keccakP 24)^[j / 136 + 1] Z) (j % 136)) ∧ lane y.state l = (keccakP 24)^[k + 1] Z :=
    fun l hl => (h l hl).imp fun Z hZ => ⟨hZ.1, by rw [Function.iterate_succ_apply', ← hZ.2]; exact p l hl⟩
  refine ⟨fun l hl n hn => ?_, e⟩
  obtain ⟨Z, hf, hZ⟩ := e l hl
  have hn' : n < 17 := by simpa using hn
  rw [read_lane _ (lane y.state l) _ n fun t ht => by
    rw [hf, hZ, show (8 * (17 * k + n) + t) / 136 = k by omega, show (8 * (17 * k + n) + t) % 136 = 8 * n + t by omega], lane_get _ _ _ (by omega)]
  rw [h2, Four.get, getElem!_pos _ n (by simp; omega), List.getElem_take, getElem!_pos _ n (by simp; omega)]
  rfl
theorem block_spec (hx : Laws) {x f k} (h : Ahead x f k) :
    stream.Four.block x ⦃ w y => w.length = 17 ∧ WordsOf w.val f (17 * k) ∧ Ahead y f (k + 1) ⦄ := by
  unfold stream.Four.block
  step with next_spec hx h as ⟨w, y, h1, h2⟩
  simp only [lift, bind_tc_ok, spec_ok]
  exact ⟨by simp, by simpa using h1, h2⟩
theorem one_spec {t l} (h : Named t l) (seed group) (x : Slice U8) :
    stream.one t seed group x ⦃ r => Gives r (seeded l (bytes seed.val) group.val (bytes x.val)) 0 ⦄ := by
  unfold stream.one
  obtain ⟨h1, h2, h3⟩ := h
  refine head (x := (show Slice U8 from t)) rfl ?_
  have hl : (show Slice U8 from t).val.length = (label l).length := by rw [← h1, bytes_length]
  refine spec_bind (Mldsa.labelled_spec _ (fun e => h2 (by rw [← h1, e]; rfl)) (by omega)) fun y hy => ?_
  simp only [lift, bind_tc_ok]
  step with Mldsa.with_spec y _ hy as ⟨y1, k1⟩
  step with Mldsa.with_spec y1 _ k1 as ⟨y2, k2⟩
  step with Mldsa.with_spec y2 _ k2 as ⟨y3, k3⟩
  refine spec_mono (Mldsa.finish_spec y3 k3) fun r hr => ?_
  rwa [h1, to_slice_val, to_slice_val, u64_to_le, List.append_assoc, List.append_assoc, ← List.append_assoc (bytes seed.val),
    ← cshake_eq l h2] at hr
theorem four_new_spec (hx : Laws) {a l} (h : Labels a l) (h0 : label l ≠ []) (h1 : (label l).length < 32) (seeds groups) (x : Slice U8)
    (hl : x.length ≤ 95) : stream.Four.new a seeds groups x ⦃ r =>
      Ahead r (fun i => seeded l (bytes (seeds.val[i]!).val) (groups.val[i]!).val (bytes x.val)) 0 ⦄ := by
  unfold stream.Four.new
  refine head rfl (spec_bind (h.on h0 h1 x hl) fun s hs => spec_mono (hx.start _ s seeds groups) fun y hy => ?_)
  exact hs.ahead (fun _ _ => by simp) hy
theorem private_spec (hx : Laws) {t l} (h : Named t l) (s) :
    stream.Four.private t s ⦃ r => Ahead r (fun i => seeded l ((bytes s.val).take 32) i ((bytes s.val).drop 32)) 0 ⦄ := by
  unfold stream.Four.private
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok]
  step as ⟨s0, back, e1, e2⟩
  step as ⟨s1, f1, f2⟩
  step as ⟨s2, g1⟩
  step with new_spec h as ⟨a, ha⟩
  step as ⟨s3, k1, k2⟩
  refine spec_mono (four_new_spec hx ha h.2.1 h.2.2 _ _ s3 (by simp at k2 ⊢; omega)) fun r hr i hi => ?_
  have := hr i hi
  have u : (back s2).val = s.val.take 32 := by
    rw [e2, back_val _ _ (by rw [g1]; simpa using f2), g1, f1]; simp [List.slice]
  have v : ((Array.repeat 4#usize (back s2)).val[i]!) = back s2 := by interval_cases i <;> rfl
  have w : ((Array.make 4#usize [0#u64, 1#u64, 2#u64, 3#u64]).val[i]!).val = i := by interval_cases i <;> rfl
  simpa only [v, w, u, k1, bytes_take, bytes_drop, to_slice_val] using this

theorem streams : Laws → Streams := fun hx _ => ⟨permute_spec, fun _ _ _ => block_spec hx, shake256_spec, fun _ _ h =>
  ⟨fun seeds groups x hl => spec_bind (new_spec h) fun _ ha => four_new_spec hx ha h.2.1 h.2.2 seeds groups x hl, private_spec hx h,
    fun x => spec_bind (new_spec h) fun _ ha => labelled_spec ha h.2.1 h.2.2 x, one_spec h⟩⟩

end Refine.Pingo
