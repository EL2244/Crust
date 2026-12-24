import Refine.Nunatak.Witness.Courier
/-! # An approval serves only a party with the key and the pair keys of its maker -/
noncomputable section
namespace Refine.Nunatak.Witness
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Code Classical Function

/-- Take two values of party p whose keys differ in a pair key that p holds. On all bytes cosign at the first refuses an approval that
the second made, and leaves it as it was. Such values exist under one public key, and there the second makes an approval. No claim says that
two runs give pair keys that differ, and the test reads no piece. Under the party's own approval incoming bytes under 5 give Malformed. -/
def Foreign : Prop := Words64 →
  (∀ [nunatak.Ext] O K K' p x x' N N' st st', Tracks O K p x N st → Tracks O K' p x' N' st' → (∃ J ≠ p, K.pair J ≠ K'.pair J) →
    ∀ roles (ctx msg : Slice U8) y incoming, msg.val.length < 2 ^ 29 → nunatak.party.Party.approve x' roles ctx msg = ok (.Ok y) →
      nunatak.party.Party.cosign x y incoming ⦃ r _ y' => r = .Err .Order ∧ y' = y ⦄) ∧
  (∀ [nunatak.Ext] O K p x N st, Tracks O K p x N st → ∀ roles (ctx msg : Slice U8) y (incoming : Slice U8), msg.val.length < 2 ^ 29 →
    nunatak.party.Party.approve x roles ctx msg = ok (.Ok y) → incoming.val.length < 5 →
      nunatak.party.Party.cosign x y incoming ⦃ r _ _ => r = .Err .Malformed ⦄) ∧
  ∀ (C : Outside) O, letI := C.X O; ∃ K K' x x' y, Tracks O K 2 x noNotes ⟨[], [], [], []⟩ ∧ Tracks O K' 2 x' noNotes ⟨[], [], [], []⟩ ∧
    x.public.tr = x'.public.tr ∧ K.pair 0 ≠ K'.pair 0 ∧ nunatak.party.Party.approve x' rr (slice []) (slice []) = ok (.Ok y)

theorem twin [nunatak.Ext] O K p x N st (T : Tracks O K p x N st) roles (ctx msg : Slice U8) y (incoming : Slice U8) (short : msg.val.length < 2 ^ 29)
    (e : nunatak.party.Party.approve x roles ctx msg = ok (.Ok y)) (few : incoming.val.length < 5) :
    nunatak.party.Party.cosign x y incoming ⦃ r _ _ => r = .Err .Malformed ⦄ := by
  obtain ⟨r, e', h⟩ := WP.spec_imp_exists (calls_approve T.1.number roles ctx msg short)
  obtain rfl : r = .Ok y := Result.ok_injective (e'.symm.trans e)
  have own : Owns x y := by
    split_ifs at h
    exacts [⟨h.2.2.1, fun j _ _ => by rw [h.2.2.2.2]⟩, h.elim]
  obtain ⟨x₁, e₁, -, -, T₁⟩ := WP.spec_imp_exists (end_session_tracks T)
  obtain ⟨x₂, e₂, -⟩ := WP.spec_imp_exists (calls_forget T₁)
  have lt : Slice.len incoming < 5#usize := by scalar_tac
  rw [nunatak.party.Party.cosign, nunatak.party.Party.cosign_frame]
  simp only [made_eq, bind_tc_ok, decide_eq_true own, if_true, nunatak.party.read_items, lt, e₁, Std.uncurry_apply_pair, e₂]
  exact (WP.spec_ok _).2 rfl
theorem foreign : Foreign := fun W => by
  refine ⟨fun O K K' p x x' N N' st st' T T' ⟨J, ne, d⟩ roles ctx msg y incoming short e => ?_, twin, fun C O => ?_⟩
  · obtain ⟨r, e', h⟩ := WP.spec_imp_exists (calls_approve T'.1.number roles ctx msg short)
    obtain rfl : r = .Ok y := Result.ok_injective (e'.symm.trans e)
    have same : y.maker.pair = x'.secret.pair := by split_ifs at h; exacts [h.2.2.2.2, h.elim]
    have no : ¬ Owns x y := fun o => d (by
      rw [← (T.1.pieces J ne).2, ← (T'.1.pieces J ne).2, ← same, o.2 J J.isLt fun c => ne (Fin.ext (c.trans T.1.number))])
    obtain ⟨x₁, e₁, -, -, T₁⟩ := WP.spec_imp_exists (end_session_tracks T)
    obtain ⟨x₂, e₂, -⟩ := WP.spec_imp_exists (calls_forget T₁)
    rw [nunatak.party.Party.cosign, nunatak.party.Party.cosign_frame]
    simp only [made_eq, bind_tc_ok, decide_eq_false no, Bool.false_eq_true, if_false, e₁, Std.uncurry_apply_pair, e₂]
    exact (WP.spec_ok _).2 ⟨rfl, rfl⟩
  · letI := C.X O
    obtain ⟨K, F, A, -⟩ := keys_met
    let K' : Keys := { K with pair := fun J => K.pair (J + 1) }
    have F' : Fair K' := ⟨⟨F.1.1.comp (add_left_injective 1), fun _ => F.1.2 _⟩, F.2⟩
    obtain ⟨r, -, a, b⟩ := party_ok parties W C F O 2
    obtain ⟨r', -, a', b'⟩ := party_ok parties W C F' O 2
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (a.2 A)
    obtain ⟨x', rfl⟩ := Option.isSome_iff_exists.1 (a'.2 A)
    have T := b x rfl
    have T' := b' x' rfl
    have n := slice_val (x := []) (by simp)
    obtain ⟨z, e, h⟩ := WP.spec_imp_exists (calls_approve T'.1.number rr (slice []) (slice []) (by simp [n.2]))
    rw [if_pos (by simp [Valid, rr, n.2])] at h
    rcases z with y | _
    · exact ⟨K, K', x, x', y, T, T', (Std.Array.eq_iff _ _).2 (bytes_inj.1 (T.1.key.1.2.1.2.2.2.2.trans T'.1.key.1.2.1.2.2.2.2.symm)),
        fun c => absurd (F.1.1 c) (by decide), e⟩
    · exact h.elim

end Refine.Nunatak.Witness
