import Refine.SeedEngine.Proof.Setup.Family
/-! # The set-up: the premises can be met -/
noncomputable section
namespace Refine.SeedEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)

/-- The first n bytes, with zeros where there are fewer. -/
def cutTo (n : ℕ) (x : Bytes) : Bytes := .ofFn (fix n x)
theorem cutTo_length (n : ℕ) (x : Bytes) : (cutTo n x).length = n := List.length_ofFn
theorem cutTo_cutTo {m n : ℕ} (h : m ≤ n) (x : Bytes) : cutTo m (cutTo n x) = cutTo m x := by
  refine congrArg List.ofFn (funext fun i => ?_)
  have : i.val < n := by omega
  rw [fix, cutTo, List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]; rfl
theorem cutTo_inj {n : ℕ} (h : 0 < n) {x y : Bytes} (e : cutTo n x = cutTo n y) : x.getD 0 0 = y.getD 0 0 :=
  congrFun (List.ofFn_injective e) ⟨0, h⟩
def cutArray (N : Usize) (x : List U8) : Array U8 N := arr N (fixed N.val x)
theorem cutArray_bytes (N : Usize) (x : List U8) : bytes (cutArray N x).val = cutTo N.val (bytes x) := bytes_arr N _
theorem cutVec_bytes (N : Usize) (x : List U8) :
    bytes (⟨(cutArray N x).to_slice⟩ : alloc.vec.Vec U8).val = cutTo N.val (bytes x) := by
  rw [vec_mk_val, to_slice_val, cutArray_bytes]
attribute [local irreducible] cutTo
/-- A scheme with no secrecy: the key is the seed, the ciphertext the coins, and the secret their first 32 bytes. -/
def plainKem : Kem where
  key d := cutTo 1568 d
  encaps _ c := some (cutTo 1568 c, cutTo 32 c)
  decaps _ c := some (cutTo 32 c)
/-- The outside calls of X, with this scheme for ML-KEM. -/
@[reducible] def plainExt (X : Ext) : Ext := { X with
  ext_kem_key d := ok ⟨(cutArray 1568#usize d.val).to_slice⟩
  ext_encapsulate _ c := ok (some (⟨(cutArray 1568#usize c.val).to_slice⟩, ⟨cutArray 32#usize c.val⟩))
  ext_decapsulate _ c := ok (some ⟨cutArray 32#usize c.val⟩) }
theorem plain_serves (X : Ext) : @Kem.Serves plainKem (plainExt X) := by
  refine @Kem.Serves.mk _ (plainExt X) ⟨cutTo_length 1568, ?_⟩ (fun d => ?_) (fun k c => ?_) fun d c => ?_
  · intro k c x e
    rw [← Option.some.inj e]; exact cutTo_length 1568 c
  · exact (spec_ok _).2 (cutVec_bytes 1568#usize _)
  · exact (spec_ok _).2 (congrArg some (Prod.ext (cutVec_bytes 1568#usize _) (cutArray_bytes 32#usize _)))
  · exact (spec_ok _).2 (congrArg some (cutArray_bytes 32#usize _))
theorem plain_sound' (t : Ground) (G : t.Good) (due again : Bytes → Bytes) (hd : ∀ x, x.length = 64 → (due x).length = 64) :
    ∃ h, ∀ s, Sound plainKem { t with holders := h } (fun j => List.replicate 64 (Fin.ofNat 256 j)) s due again := by
  have key : ∀ x : Bytes, x.length = 64 → ∃ h : Array U8 64#usize, bytes h.val = x := fun x hx =>
    ⟨.from (unbytes x) (by simpa using hx), by simp⟩
  obtain ⟨h, eh⟩ := key (due (holdersOf ((List.range t.n.val).map fun l => plainKem.key (List.replicate 64 (Fin.ofNat 256 l)))))
    (hd _ (by simp [holdersOf, digest]))
  have V := G.valid
  refine ⟨h, fun s => ⟨⟨G.1, by obtain ⟨t, _ | F⟩ := t <;> exact G.2⟩, (List.nodup_range.map_on fun a ha b hb e => ?_), eh, fun j _ l _ => ⟨_, _, rfl, congrArg some (cutTo_cutTo (by omega) _)⟩⟩⟩
  have n := V.2.2.1
  have ha : a < t.n.val := List.mem_range.1 ha
  have hb : b < t.n.val := List.mem_range.1 hb
  have : Fin.ofNat 256 a = Fin.ofNat 256 b := cutTo_inj (n := 1568) (by omega) e
  have := congrArg Fin.val this
  simp only [Fin.val_ofNat] at this
  omega
theorem plain_sound (t : Ground) (s : ℕ → Bytes) (G : t.Good) :
    ∃ h, Sound plainKem { t with holders := h } (fun j => List.replicate 64 (Fin.ofNat 256 j)) s :=
  (plain_sound' t G id id fun _ => id).imp fun _ h => h s
/-- Four holders, degree 1 and two slots. -/
def four : keys.Terms := ⟨4#usize, 1#usize, Array.repeat 64#usize 0#u8, .Keccak, 2#usize⟩
theorem four_covers : Valid four ∧ covers four ≠ [] := by
  refine ⟨by simp [Valid, four], List.ne_nil_of_mem (a := 7) (List.mem_filter.2 ⟨by simp [four], decide_eq_true ⟨by simp [four], 1, by decide, ?_⟩⟩)⟩
  rw [show (members 7).erase 1 = {0, 2} by decide]
  exact ⟨by simp [four], 0, by simp [four]⟩

theorem met_holds : Met :=
  ⟨⟨by constructor <;> (intros; exact fail .panic)⟩, ⟨four, four_covers⟩, fun X =>
    ⟨plainExt X, plainKem, _, rfl, rfl, rfl, plain_serves X, fun _ => List.length_replicate, plain_sound⟩⟩

end Refine.SeedEngine.Proof.Setup
