import Refine.Nunatak.Proof.Keygen.HonestCourse
/-! # An honest run ends with shares of one key -/
noncomputable section
namespace Refine.Nunatak.Keygen.Honest
open Classical Function Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
  Nunatak.Engine.Keygen Session

variable [nunatak.Ext] {H : Hashes} (R : Runs H)
theorem exists_slice (x : Bytes) (h : x.length < 2 ^ 32) : ∃ s : Slice U8, bytes s.val = x :=
  ⟨alloc.vec.Vec.deref (.from (unbytes x) (by simp; scalar_tac)), by simp [deref_val']⟩
theorem exists_key (x : Bytes) (h : x.length = 32) : ∃ s : Std.Array U8 32#usize, bytes s.val = x :=
  ⟨arr 32#usize (fix 32 x), (bytes_arr 32#usize (fix 32 x)).trans ((ofFn_fix_take h.ge).trans (List.take_of_length_le h.le))⟩
include R
theorem digest_length (k x : Bytes) (hk : k.length = 32) (hx : x.length < 2 ^ 32) : (H.digest k x).length = 64 := by
  obtain ⟨k, rfl⟩ := exists_key k hk
  obtain ⟨x, rfl⟩ := exists_slice x hx
  obtain ⟨r, -, e⟩ := WP.spec_imp_exists (R.digest k x)
  simp [← e]
theorem publicKey_length (c : Fin 64 → Fin 256) : (H.publicKey (.ofFn c)).length = 1568 := by
  obtain ⟨r, -, e, l⟩ := WP.spec_imp_exists (R.publicKey (arr 64#usize c))
  rw [show bytes (arr 64#usize c).val = .ofFn c from bytes_arr 64#usize c] at e
  rw [← e]; simpa using l
theorem cipher_length (c : Fin 32 → Fin 256) (ek : Bytes) (l : ek.length = 1568) :
    ∀ y ∈ H.encaps ek (H.coins (.ofFn c) ek), y.1.length = 1568 := by
  obtain ⟨s, rfl⟩ := exists_slice ek (by omega)
  obtain ⟨k, -, e⟩ := WP.spec_imp_exists (R.coins (arr 32#usize c) s)
  rw [show bytes (arr 32#usize c).val = .ofFn c from bytes_arr 32#usize c] at e
  obtain ⟨r, -, a, b⟩ := WP.spec_imp_exists (R.encaps s k)
  erw [← e, ← a]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
  simpa using b z hz
variable {own : Party → Bytes}
theorem ek_bytes (i j : Party) : List.ofFn (ekOf H own i j) = H.publicKey (.ofFn (coinsOf H (own i) j).1) :=
  (ofFn_fix_take (publicKey_length R _).ge).trans (List.take_of_length_le (publicKey_length R _).le)
theorem agree (h : KemAgrees H own) : Agree H own := fun i j l => by
  obtain ⟨y, e, d⟩ := h i j l
  have n := cipher_length R _ _ (publicKey_length R _) y e
  have x : encOf H own j i = (fix 1568 y.1, read32 y.2) := by
    show (H.encaps (.ofFn (ekOf H own i j)) (H.coins _ (.ofFn (ekOf H own i j)))).elim _ _ = _
    rw [ek_bytes R, show H.encaps _ _ = some y from e]; rfl
  rw [x]
  show read32 (H.decaps _ (.ofFn (fix 1568 y.1))) = _
  rw [ofFn_fix_take n.ge, List.take_of_length_le n.le]
  exact congrArg read32 d
theorem takes (h : KemAgrees H own) (fresh) (p i : Party) : ¬ KeyRefused H (own p) i p (helloBytes H (helloOf H own fresh i)) := by
  rintro ⟨l, e⟩
  have m : p.val - i.val - 1 < 2 - i.val := by have : i.val < p.val := l; omega
  have g := blocksAt_get (helloBytes H (helloOf H own fresh i)) 32 m
  have k : blocksAt (helloBytes H (helloOf H own fresh i)) 32 (2 - i.val) = (helloOf H own fresh i).2 :=
    congrArg Prod.snd (read_hello _ (hello_length i))
  have w : (helloOf H own fresh i).2[p.val - i.val - 1]? = some (ekOf H own i p) := by
    rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases p with rfl | rfl | rfl <;>
      first | rfl | exact absurd l (by decide)
  have z := Option.some.inj (w.symm.trans (k ▸ g))
  rw [← ofFn_fix_take (by rw [List.length_drop, helloBytes_length, hello_length]; omega), ← z, ek_bytes R] at e
  obtain ⟨y, a, -⟩ := h i p l
  rw [Option.mem_def, e] at a
  cases a
omit R in
theorem pieces_total (W : Session) : let x := (W.R H 0).digit + (W.R H 1).digit + (W.R H 2).digit
    W.piece H 0 + W.piece H 1 + W.piece H 2 = (modq (keyOf x).1, modq (keyOf x).2) := by
  intro x
  rw [← pieces_sum _ _ _ (W.R H 0).dealt (W.R H 0).piece (W.R H 1).piece, ← Fin.sum_univ_three,
    show ∑ p, W.piece H p = ∑ a, W.pieceAt H a from Equiv.sum_comp W.ρ.symm (W.pieceAt H), Fin.sum_univ_three]
  show pieceC _ _ _ + (W.R H 1).piece + (W.R H 0).piece = _ + pieceC (W.d₁ H) (W.d₂ H) _
  abel
/-- **An honest run ends.** -/
theorem completes (C : Calls H) (reads : Reads H) : Completes H := by
  intro own x roles ρ fresh hr hx kem
  obtain ⟨y, e, hy⟩ := together_run C (course (ρ := ρ) (fresh := fresh) (agree R kem) reads (takes R kem fresh)) hr 9 le_rfl x
    (fun _ => alloc.vec.Vec.new U8) fun p => ⟨⟨_, hx p, rfl⟩, rfl⟩
  set W := sessionOf H own ρ fresh
  have sum := pieces_total (H := H) W
  rw [show List.replicate 3 (alloc.vec.Vec.new U8) = List.ofFn fun _ : Party => alloc.vec.Vec.new U8 from rfl, e]
  refine (WP.spec_ok _).2 ⟨y, ⟨(W.rho H, expandA (W.rho H)), keyOf _, W.piece H, fun p => str32 (W.key p)⟩, W.sid, rfl,
    (keyOf_short _).1, (keyOf_short _).2, (Fin.sum_univ_three _).trans sum, fun p => ?_⟩
  obtain ⟨st, h, sh, kept, share⟩ := hy p
  have me : st.me = p := h.facts.1
  obtain ⟨k, -, fin⟩ := h
  obtain rfl : W.share H (ρ.symm p) = sh := Option.some.inj ((fin rfl).symm.trans kept)
  have back : W.ρ (ρ.symm p) = p := ρ.apply_symm_apply p
  obtain ⟨n₁, n₂, n₃⟩ := near p
  refine ⟨⟨st, _, me, k.sid, share, rfl, ?_, fun j d => ⟨?_, by rw [k.keys j d]⟩⟩, ?_⟩
  · show _ = tOf _ _ + tOf _ _ + tOf _ _
    rw [tOf_sum, sum]; rfl
  · have : j = p + 1 ∨ j = p + 2 := (by decide : ∀ p j : Party, j ≠ p → j = p + 1 ∨ j = p + 2) p j (me ▸ d)
    simp only [Session.share, back]
    rcases this with rfl | rfl
    · rw [update_of_ne n₃.symm, update_self]
    · rw [update_self]
  · obtain ⟨e', s', g, b⟩ := share.sealOf
    have := k.got 8 (by decide) (ρ.symm (p + 1)) (.echo (W.echo H (p + 1) p) (W.hash H p)) (by
      have a : W.ρ (ρ.symm (p + 1)) = p + 1 := ρ.apply_symm_apply _
      show W.body H 8 _ _ = some _
      simp [body, a, back, n₁])
    rw [show W.ρ (ρ.symm (p + 1)) = p + 1 from ρ.apply_symm_apply _, ← me, g] at this
    obtain ⟨-, rfl⟩ := Body.echo.inj (Option.some.inj this)
    rw [b, read32_str32', me]
    exact str64_read64' (digest_length R _ _ (str32_length _) (by simp [hashBytes, label, ascii]))

end Refine.Nunatak.Keygen.Honest
