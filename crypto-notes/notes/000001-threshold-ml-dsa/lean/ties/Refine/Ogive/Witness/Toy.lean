import Refine.Ogive.Proof.Bodies
/-! # Toy functions, and outside calls that compute them

The hash of framed inputs gives bytes 255, but on the tag of identity keys, where it repeats the last byte of its input. F gives bytes
68 for pieces, which makes them zero, and bytes 255 else. Each signature verifies. -/
noncomputable section
namespace Refine.Ogive.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
open Common hiding fixed
open Refine.Mldsa (Gives read)
set_option maxRecDepth 100000

def named : Bytes := Rime.ascii "rime/keygen/identity" ++ zeros 44
def toyRime : Rime.Tie.Fns := ⟨fun _ purpose _ _ _ => if purpose = 7 then 68 else 255, fun _ => true, fun k _ => k 0,
  fun _ _ _ _ => some fun _ => 255, fun _ _ _ _ => true, fun _ _ => 255, fun _ => true, fun _ _ => (fun _ => 255, fun _ => 255),
  fun _ _ _ => 255⟩
def toy : Fns := ⟨fun M _ => if M.take 64 = named then M.getLastD 0 else 255, toyRime, (standard toyRime).weights⟩

/-- A stream that repeats the byte b. -/
def flat (b : Fin 256) : mldsa.keccak.Stream :=
  ⟨Std.Array.repeat 25#usize ⟨BitVec.ofNat 64 (b.val * 0x0101010101010101)⟩, 8#usize, 0#usize, 0#usize⟩
theorem flat_gives (b : Fin 256) : Gives (flat b) (fun _ => b) 0 := by
  have key : ∀ b : Fin 256, ∀ m < 8, Fips204.Keccak.readByte (Mldsa.st (flat b).state) m = b := by decide +kernel
  refine ⟨⟨by simp [flat], by simp [flat], by simp [flat]⟩, by simp [flat], by simp [flat], Mldsa.st (flat b).state, 0, fun j => ?_, rfl, rfl⟩
  have : Fips204.Keccak.keccakP ((flat b).rounds).val = id := funext fun A => Fips204.Keccak.keccakP_form (n := 0) (by decide) A
  rw [this, Function.iterate_id]
  exact (key b _ (Nat.mod_lt _ (by decide))).symm
/-- A framed input keeps whether it names an identity key, and the byte that its stream repeats. -/
def framed (isNamed : Prop) (b : Fin 256) : ogive.frame.Framed :=
  ⟨{ state := Std.Array.repeat 25#usize 0#u64, rate := if isNamed then 1#usize else 0#usize, rounds := 0#usize, suffix := unbyte b,
     pos := 0#usize }⟩
/-- Calls that the crate does not reach. -/
@[reducible] def unusedA : all_live.Ext :=
  have : gauss.Ext := ⟨⟩
  ⟨fun _ _ => fail .panic, fun _ _ _ => fail .panic, fun _ _ _ _ _ => fail .panic, fun _ => fail .panic,
   fun _ _ _ => fail .panic, fun _ _ _ _ _ => fail .panic, fun _ _ _ _ => fail .panic, fun _ _ => fail .panic,
   fun _ _ => fail .panic, fun _ => fail .panic, fun _ => fail .panic, fun _ _ _ => fail .panic, fun _ => fail .panic,
   fail .panic, fun _ _ => fail .panic, fun _ => fail .panic, fun _ _ _ _ => fail .panic, fun _ _ _ => fail .panic,
   fun _ => fail .panic, fun _ _ _ _ => fail .panic, fun _ _ => fail .panic, fun _ _ _ _ => fail .panic,
   fun _ _ _ => fail .panic, fun _ _ _ _ => fail .panic⟩
@[reducible] def unusedG : nunatak.Ext :=
  ⟨fun _ _ _ _ => fail .panic, fun _ _ _ => fail .panic, fun _ _ _ => fail .panic, fun _ _ _ => fail .panic, fun _ => fail .panic,
   fun _ _ => fail .panic, fun _ _ => fail .panic, fun _ _ => fail .panic, fun _ _ _ => fail .panic, fun _ _ => fail .panic,
   fun _ _ _ => fail .panic, fun _ _ => fail .panic, fun _ _ => fail .panic, fun _ _ _ => fail .panic, fun _ _ _ => fail .panic,
   fun _ => fail .panic, fun _ _ => fail .panic, fail .panic, fail .panic, fun _ => fail .panic, fun _ _ => fail .panic,
   fun _ _ => fail .panic, fun _ _ => fail .panic, fun _ _ _ => fail .panic, fun _ _ => fail .panic, fun _ => fail .panic,
   fun _ => fail .panic, fun _ _ _ => fail .panic, fun _ _ => fail .panic, fun _ _ => fail .panic, fun _ _ => fail .panic,
   fun _ _ _ => fail .panic⟩
@[reducible] def outside : ogive.Ext :=
  have : all_live_hash.Ext := {}
  { toAllLive := { unusedA with hash_h := all_live_hash.hash.h }
    toNunatak := { unusedG with
      hash_coin_words := nunatak_hash.hash.coin_words, hash_oracle_words := nunatak_hash.hash.oracle_words }
    toRime := Rime.Tie.Witness.outside toyRime (shakes toy)
    frame_Framed_new := fun form tag =>
      let M := bytes form.val ++ bytes tag.val ++ zeros (64 - (form.length + tag.length))
      ok (framed (M = named) (toy.h M 0))
    frame_Framed_part := fun f x =>
      ok (if f.sponge.rate = 1#usize then framed True ((le 8 x.length ++ bytes x.val).getLastD 0) else f)
    frame_Framed_open := fun f => ok (flat (byte f.sponge.suffix)) }
theorem fed_toy {f M} (h : @Fed outside f M) : 64 ≤ M.length ∧ f = framed (M.take 64 = named) (toy.h M 0) := by
  induction h with
  | new form tag f hl e =>
    have l : (bytes form.val ++ bytes tag.val ++ zeros (64 - (form.length + tag.length))).length = 64 := by
      simp only [Slice.length] at hl ⊢; simp [zeros]; omega
    exact ⟨l.ge, by rw [List.take_of_length_le l.le]; exact (same_ok e).symm⟩
  | part f M x f' _ e ih =>
    obtain ⟨l, rfl⟩ := ih
    have t : (M ++ le 8 x.length ++ bytes x.val).take 64 = M.take 64 := by
      rw [List.append_assoc, List.take_append_of_le_length l]
    refine ⟨by simp; omega, (same_ok e).symm.trans ?_⟩
    by_cases n : M.take 64 = named
    · have g : (M ++ le 8 x.length ++ bytes x.val).getLastD 0 = (le 8 x.length ++ bytes x.val).getLastD 0 := by
        rw [List.append_assoc, List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ (by
          intro z; simpa using congrArg List.length z)]
      simp only [toy, t, n, framed, if_true, g]
    · simp only [toy, t, n, framed, if_false]; rw [if_neg (by decide)]
theorem computes : @Computes outside toy := by
  have : all_live_hash.Ext := {}
  refine @Computes.mk outside _ (fun _ _ _ => (spec_ok _).2 trivial) (fun _ _ _ _ => (spec_ok _).2 trivial)
    (fun f M hf => (spec_ok _).2 ?_) (Rime.Tie.Witness.outside_computes _ _) (fun a b => AllLive.Tie.Body.h_body a b)
    (fun s x m hs hm => ?_) (fun a b n _ => ?_)
  · rw [(fed_toy hf).2]; exact flat_gives _
  · refine spec_mono ((Nunatak.coin_words_spec s hs).1 m (by simpa [Nunatak.WordPoint, FirstPoint] using hm)) fun r hr => ?_
    rw [← four_words, ← Nat.zero_add (32 * m)]; exact hr.1
  · refine spec_mono (Nunatak.coins.oracleWords a b n) fun r hr => ?_
    rw [hr]; exact List.map_congr_left fun k _ => four_words _ k

/-! ## What the toy hashes give -/
def ones (n : ℕ) : Bytes := List.replicate n 255
@[simp] theorem ones_length (n : ℕ) : (ones n).length = n := by simp [ones]
@[simp] theorem zeros_length (n : ℕ) : (zeros n).length = n := by simp [zeros]
theorem read_flat (b : Fin 256) (a n : ℕ) : read (fun _ => b) a n = List.replicate n b := by simp [Mldsa.read]
theorem head_ne {s : String} (l) (h : (Rime.ascii s ++ List.replicate (64 - s.length) 0).take 20 ≠ named.take 20) (hs : s.length ≤ 64) :
    toy.h (Rime.Encoding.frame s l) = fun _ => 255 := by
  have n : (Rime.ascii s ++ List.replicate (64 - s.length) 0).length = 64 := by
    rw [List.length_append, List.length_replicate, Rime.ascii, List.length_map, String.length_toList]; omega
  funext i
  refine if_neg fun e => h ?_
  rw [Rime.Encoding.frame, List.take_append_of_le_length n.ge, List.take_of_length_le n.le] at e
  rw [e]
theorem flow_toy (form : Form) (tag : String) (l) (h : tag.length ≤ 52) : toy.flow form tag l = fun _ => 255 := by
  have n : form.head.length = 12 := by cases form <;> rfl
  refine head_ne l (fun e => ?_) (by rw [String.length_append]; omega)
  have := congrArg (·[0]?) e
  revert this
  cases form <;> simp [Form.head, Rime.ascii, named]
theorem H_toy (form : Form) (tag : String) (l n) (h : tag.length ≤ 52 := by decide) : toy.H form tag l n = ones n := by
  rw [Fns.H, flow_toy _ _ _ h, read_flat, ones]
theorem link_flow (G : Link) (tag : String) (l) (h : tag.length ≤ 52 := by decide) : G.flow toy tag l = fun _ => 255 :=
  flow_toy _ _ _ h
theorem link_H (G : Link) (tag : String) (l n) (h : tag.length ≤ 52 := by decide) : G.H toy tag l n = ones n := by
  rw [Link.H, link_flow _ _ _ h, read_flat, ones]
theorem HK_toy (tag : String) (l n) (h : (Rime.ascii ("rime/keygen/" ++ tag) ++ List.replicate (64 - ("rime/keygen/" ++ tag).length) 0).take 20 ≠
    named.take 20 := by decide) (hs : ("rime/keygen/" ++ tag).length ≤ 64 := by decide) : toy.HK tag l n = ones n := by
  rw [Fns.HK, head_ne _ h hs, read_flat, ones]
theorem HK_identity (i : Fin 256) : toy.HK "identity" [List.replicate 32 i] 32 = List.replicate 32 i := by
  have : toy.h (Rime.Encoding.frame ("rime/keygen/" ++ "identity") [List.replicate 32 i]) = fun _ => i := funext fun _ => by
    have e : Rime.Encoding.frame ("rime/keygen/" ++ "identity") [List.replicate 32 i] =
      named ++ (Rime.Encoding.le64 32 ++ List.replicate 31 i ++ [i]) := by rfl
    rw [e]
    simp only [toy]
    rw [if_pos (List.take_left' (by decide)), ← List.append_assoc, List.getLastD_concat]
  rw [Fns.HK, this, read_flat]
theorem F_toy (k) {purpose : ℕ} (c l) {n : ℕ} (h : purpose ≠ 7 := by decide) (hn : n ≤ 136 := by decide) : toy.F k purpose c l n = ones n := by
  simp only [Fns.F, Fns.block, toy, toyRime, if_neg h, List.ofFn_const, List.take_replicate, ones, min_eq_left hn]
theorem xor_ones (n : ℕ) : xor (ones n) (ones n) = zeros n := by simp [xor, ones, zeros]
theorem xor_zeros (n : ℕ) : xor (zeros n) (ones n) = ones n := by simp [xor, ones, zeros]
theorem xor_zeros' (n : ℕ) : xor (ones n) (zeros n) = ones n := by simp [xor, ones, zeros]
theorem xor_length (a b : Bytes) : (xor a b).length = min a.length b.length := by simp [xor]
theorem part_ones {n a m : ℕ} (h : a + m ≤ n) : Fips204.part (ones n) a m = ones m := by simp [Fips204.part, ones]; omega
end Refine.Ogive.Witness
