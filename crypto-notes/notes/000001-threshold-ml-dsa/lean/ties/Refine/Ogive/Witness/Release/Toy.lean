import Refine.Ogive.Witness.Call.Toy
/-! # Toy functions under which a place of three signers has a shift -/
noncomputable section
namespace Refine.Ogive.Witness.Release
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
set_option maxRecDepth 100000
open Call (frame_head)

def headOf (s : String) : Bytes := Rime.ascii s ++ List.replicate (64 - s.length) 0
def toy : Fns := ⟨fun M _ => if M.take 64 = named then M.getLastD 0 else if M.take 64 = headOf "ogive/three/shift" then 68 else 255,
  toyRime, (standard toyRime).weights⟩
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

/-- The head s gives the byte b. -/
abbrev Yields (s : String) (b : Fin 256) : Prop := headOf s ≠ named ∧ (if headOf s = headOf "ogive/three/shift" then 68 else 255) = b ∧ s.length ≤ 64
theorem h_at (s : String) (l) {b : Fin 256} (h : Yields s b) : toy.h (Rime.Encoding.frame s l) = fun _ => b := funext fun _ => by
  show (if _ = named then _ else if _ = _ then _ else _) = _
  rw [frame_head _ _ h.2.2, if_neg (by exact h.1)]; exact h.2.1
abbrev Plain (tag : String) : Prop := ∀ f ∈ [Form.three, .pairs, .slots], Yields (f.head ++ tag) 255
theorem flow_toy (form : Form) (tag : String) (l) (h : Plain tag) : toy.flow form tag l = fun _ => 255 :=
  h_at _ _ (h form (by cases form <;> simp))
theorem H_toy (form : Form) (tag : String) (l n) (h : Plain tag := by decide) : toy.H form tag l n = ones n := by
  rw [Fns.H, flow_toy _ _ _ h, read_flat, ones]
theorem link_flow (G : Link) (tag : String) (l) (h : Plain tag := by decide) : G.flow toy tag l = fun _ => 255 := flow_toy _ _ _ h
theorem link_H (G : Link) (tag : String) (l n) (h : Plain tag := by decide) : G.H toy tag l n = ones n := by
  rw [Link.H, link_flow _ _ _ h, read_flat, ones]
theorem HK_toy (tag : String) (l n) (h : Yields ("rime/keygen/" ++ tag) 255 := by decide) : toy.HK tag l n = ones n := by
  rw [Fns.HK, h_at _ _ h, read_flat, ones]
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
end Refine.Ogive.Witness.Release
