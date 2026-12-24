import Refine.NilasRoot.Witness.Control
/-!
# Lists of another threshold are passed, and not counted

Under the ideal root and identity keys that bind nothing, the adversary takes a certificate on a list of threshold `T'` through an
approver of the crate, in a game of threshold `T`. The plain verifier takes a signature under its key, and the game counts no win.
So the moves on other lists are live, and the claims protect no verifier there.
-/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Refine.Nilas Refine.Nilas.Code ShortLived.Witness
open _root_.NilasRoot (Root sharedH certContext)
open Aeneas Aeneas.Std Result Rust nilas nilas_root Classical

/-- The adversary of the second control, on a list of threshold `T'`. -/
def beside (T T' : ℕ) (row : ShortLived.Row) : Adversary (face True T row) := fun i => do
  let h ← call (R := Move.Reply) (Move.leaf (.point (.list (listOf (listBytes T')).1)))
  let r ← call (R := Move.Reply) (Move.approve (Nilas.formatted certContext (stringOf h (away i.2.1))) (slice (listBytes T')) anyTerms
    (slice (certBytes T' (away i.2.1))) 0#u64 none)
  pure (shown (listBytes T') (certBytes T' (away i.2.1)) h (away i.2.1) (r.join.getD ⟨[], 0, 0⟩)
    (← zeroSig (hashed True T row) (away i.2.1) (Nilas.formatted [] [])))
/-- On each path from a state with no failed call and no pass, the request is passed, Nilas's parties are left alone, the verifier
takes the output, and it is no win. -/
def OtherLists : Prop := ∀ (T T' : ℕ) (row : ShortLived.Row), let C := (laxCalls T row).toOutside
  2 ≤ T' → T' ≤ 128 → T' ≠ T → ∀ (t : Tables (laxly T row) none₀) i s, s.leaf.broke = false → s.passes = [] →
    ∀ r ∈ (Common.fixed t ((beside T T' row i).serve (host (face True T row) C (C.O t.nilas i.2.1) i) s)).support,
      r.2.leaf = s.leaf ∧ r.2.passes.length = 1 ∧ (listOf (bytes r.1.list.val)).1.t = T' ∧
      (∃ u, verdict (C.X (C.O t.nilas (0, 0))) (C.X (C.O t.nilas i.2.1)) (slice (PK.of (0, 0) 0).encode) r.1 = some (some u)) ∧
      ¬ wins (face True T row) C t i.2.1 r.1 r.2

set_option maxRecDepth 10000
variable {T T' : ℕ} {row : ShortLived.Row} (t : Tables (laxly T row) none₀) (a : Rho × Mat) (h2 : 2 ≤ T') (h128 : T' ≤ 128)
include h2 h128
theorem other_facts : Short (slice (certBytes T' (away a))) ∧
    @formed { toExt := (laxCalls T row).X ((laxCalls T row).O t.nilas a) } (slice (listBytes T')) anyTerms (slice (certBytes T' (away a)))
      0#u64 none = some (some (Nilas.formatted certContext (stringOf (t.nilas (.list (listOf (listBytes T')).1)) (away a)))) ∧
    ∀ h, Pass.Proper (root := signer True) ⟨Nilas.formatted certContext (stringOf h (away a)), slice (listBytes T'), slice (certBytes T' (away a)),
      anyTerms, 0#u64⟩ := by
  have big := Nilas.Witness.max_ge
  obtain ⟨el, fits, ln, key⟩ := list_facts (row := row) h2 h128
  have lc := cert_length T' (away a)
  have ec := slice_bytes (x := certBytes T' (away a)) (by omega)
  have sh : Short (slice (certBytes T' (away a))) := by unfold Nilas.Code.Short; rw [← bytes_length, ec]; omega
  have ls : (byteList (List.range' 1 T')).length = T' := by rw [byteList, List.length_map, List.length_range']
  have eS : (((certBytes T' (away a)).drop 1).take T').map Fin.val = List.range' 1 T' := by
    rw [certBytes, List.drop_succ_cons, List.drop_zero, List.take_left' ls, byteList, List.map_map]
    exact (List.map_congr_left fun j hj => Nat.mod_eq_of_lt (by have := List.mem_range'_1.1 hj; omega)).trans (List.map_id _)
  have d1 : (certBytes T' (away a)).drop (1 + T') = (PK.of (away a) 0).encode ++ .replicate (17 + T' * 4627) 0 := by
    rw [Nat.add_comm 1 T', certBytes, List.drop_succ_cons, List.drop_left' ls]
  have d2 : termsOf ((certBytes T' (away a)).drop (1 + T' + 1952)) = some (terms Nilas.Witness.plainTerms, 17) := by
    rw [← List.drop_drop, d1, List.drop_left' (encode_len _), List.replicate_add, ← Nilas.Witness.plain_bytes,
      Nilas.Witness.termsOf_plain]
  have lt : (listOf (listBytes T')).1.t = T' := fits.2.2
  have ls' : (listOf (listBytes T')).2 = 87 := fits.2.1
  have rising : (List.range' 1 T').Pairwise (· < ·) ∧ ∀ j ∈ List.range' 1 T', 1 ≤ j ∧ j ≤ T' :=
    ⟨List.pairwise_lt_range' .., fun j hj => by have := List.mem_range'_1.1 hj; omega⟩
  refine ⟨sh, ?_, fun h => ?_⟩
  swap
  · simp only [Pass.Proper, el, ec, lt, ln, eS, d1, d2, List.take_left' (encode_len _)]
    exact ⟨List.length_range', rising, _, rfl, by rw [Nilas.Witness.terms_plain]; simp [Allows, anyTerms], _, rfl, h, .inl rfl⟩
  obtain ⟨v, hv, lv⟩ : ∃ v, certOf (tester T row) a (slice (listBytes T')) (slice (certBytes T' (away a))) = some v ∧
      v.vouches.length = T' := by
    simp only [certOf, vouchedOf, el, ec, lt, ls', d2, Option.bind_some]
    rw [if_pos ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩, if_pos (by rw [lc]; rfl)]
    exact ⟨_, rfl, by simp [recast]⟩
  obtain ⟨c1, c2, -, -, -, c6, τ, hτ, c7⟩ := certOf_some _ a hv
  simp only [el, ec, lt, eS, d1, d2, List.take_left' (encode_len _), Option.mem_def, Option.some.injEq] at c1 c2 c6 hτ
  subst hτ
  dsimp only at c7
  have shaped : Shaped (atT (laxly T row) v.L.t) v := by
    rw [Shaped, c2, c7, Nilas.Witness.terms_plain, lv]
    simp only [c1, lt, ln]
    exact ⟨⟨listOf_ok fits.1.1, trivial, List.length_range', rising.1, rising.2, trivial⟩, le_rfl, Nat.zero_le _, by simp⟩
  have pass : passed (atT (laxly T row) v.L.t) (t.nilas (.list v.L)) (taken (C := laxCalls T row) t a) v =
      some (fieldsOf (t.nilas (.list v.L)) v shaped) := by
    refine (dif_pos shaped).trans (if_pos fun x hx => ?_)
    have := List.mem_range'_1.1 (c2 ▸ (List.of_mem_zip hx).1)
    exact ⟨_, c1 ▸ key x.1 this.1 (by omega), (lax_verify T row _ a _ ..).2 fun c => absurd c (by simp [setOf])⟩
  have al : Allows anyTerms (fieldsOf (t.nilas (.list v.L)) v shaped).terms (0#u64).val := by
    show Allows _ v.terms _
    rw [c7, Nilas.Witness.terms_plain]; simp [Allows, anyTerms]
  rw [formed_eq (tester T row) t a refines _ _ (el.symm ▸ fits.1) sh none nofun, hv, Option.bind_some, hashOf,
    if_pos (by rw [el]; exact ls'), pass, Option.bind_some, if_pos al, ← c1, stringOf, ← c6, ← c7]; rfl
omit h2 h128

theorem otherLists : OtherLists := fun T T' row h2 h128 ne t i s hb hs r hr => by
  have big := Nilas.Witness.max_ge
  obtain ⟨el, fits, -⟩ := list_facts (row := row) h2 h128
  obtain ⟨sh, e, proper⟩ := other_facts t i.2.1 h2 h128
  have run : Common.fixed t ((beside T T' row i).serve (host (face True T row) (laxCalls T row).toOutside
      ((laxCalls T row).O t.nilas i.2.1) i) s) =
      let h := t.nilas (.list (listOf (listBytes T')).1); let m := Nilas.formatted certContext (stringOf h (away i.2.1))
      PMF.pure (shown (listBytes T') (certBytes T' (away i.2.1)) h (away i.2.1) (zeroAt (H₀ t) (0, 0) m) (zeroAt (H₀ t) (away i.2.1) (Nilas.formatted [] [])),
        ⟨s.leaf, m :: s.held, ⟨m, slice (listBytes T'), slice (certBytes T' (away i.2.1)), anyTerms, 0#u64⟩ :: s.passes⟩) := by
    show Common.fixed t (Prog.bind (host _ _ _ i (.approve _ _ _ _ _ _) s) _) = _
    rw [host, if_pos ⟨⟨trivial, el.symm ▸ fits.1, nofun⟩, sh⟩, e]
    dsimp only
    rw [if_pos ⟨_, rfl, rfl⟩]
    rfl
  have hr := (congrArg (fun p => r ∈ PMF.support p) run).mp hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  have lt : (listOf (bytes (slice (listBytes T')).val)).1.t = T' := by rw [el]; exact fits.2.2
  refine ⟨rfl, by rw [hs]; rfl, lt, ⟨_, shown_verdict t i.2.1 _ _ _⟩, ?_⟩
  rintro (w | ⟨u, hu, w⟩ | ⟨-, pub, ep, w⟩)
  · rw [show s.leaf.broke = false from hb] at w; cases w
  · rw [hs] at hu; obtain rfl := List.mem_singleton.1 hu; exact w (proper _)
  generalize t.nilas (.list (listOf (listBytes T')).1) = h at w
  have l := string_length h (away i.2.1)
  have r1 := (zero_passes t (0, 0) (Nilas.formatted certContext (stringOf h (away i.2.1)))).1
  obtain rfl : pub = slice (PK.of (0, 0) 0).encode :=
    (Slice.eq_iff _ _).2 (bytes_inj.1 (ep.trans (slice_bytes (by rw [encode_len]; omega)).symm))
  erw [shown_verdict t i.2.1 _ _ h] at w
  have ex := slice_bytes (x := stringOf h (away i.2.1) ++ Fips204.encodeSig (zeroAt (H₀ t) (0, 0)
    (Nilas.formatted certContext (stringOf h (away i.2.1))))) (by rw [List.length_append]; omega)
  obtain ⟨-, w | ⟨-, w⟩ | ⟨-, w | ⟨f, -⟩⟩⟩ := w
  · exact w (by erw [ex]; exact List.prefix_append _ _)
  · refine w ⟨(terms Nilas.Witness.plainTerms, 17), ?_, by rw [Nilas.Witness.terms_plain]; exact ⟨le_rfl, le_rfl⟩⟩
    erw [ex]
    rw [stringOf, List.append_assoc, List.drop_left' (by simp [encode_len])]
    exact Nilas.Witness.termsOf_plain _
  · exact w (by simp [_root_.NilasRoot.Root.asked, face])
  · exact ne (lt.symm.trans f.2.2)
end Refine.NilasRoot.Code
