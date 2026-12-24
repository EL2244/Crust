import Refine.RimeWider.Proof.All
import Refine.RimeWiderBound.Statement.Calls
/-! # Rows with the mark, records, the dealer and both Loads -/
noncomputable section
namespace Refine.RimeWider.Bound
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open Rime (xorBytes)
open Keys (need_pos need_neg try_gives residual_eq)
open Desks (try_ok try_err passed_on ok_bind err_bind)

theorem OPTION_val : named.bound.OPTION = 128#u8 := by unfold named.bound.OPTION; rfl
theorem plain_mark {ρ : Row} (h : ρ ∈ nine) : ρ.mark.plain = ρ := by
  show { ρ with bound := false } = ρ
  rw [← nine_plain h]
theorem plain_nine {ρ : Row} (h : ρ ∈ rows) : ρ.plain ∈ nine := by
  obtain ⟨σ, k, b, rfl⟩ := rows_cases h
  rwa [show Row.plain { σ with bound := b } = σ from plain_mark k]
theorem forms {x : params.Row} {ρ : Row} (h : IsRow x ρ) : ∃ f ∈ [1, 2], ρ.form = f ∧ x.form.val = f + if ρ.bound then 128 else 0 := by
  rcases Rows.form_test h.listed with ⟨e, -⟩ | ⟨e, -⟩
  exacts [⟨1, by simp, e, e ▸ h.sizes.1⟩, ⟨2, by simp, e, e ▸ h.sizes.1⟩]
theorem marked_spec {x : params.Row} {ρ : Row} (h : IsRow x ρ) (hn : ρ ∈ nine) :
    ∃ y, named.bound.marked x = ok (.Ok y) ∧ IsRow y ρ.mark := by
  obtain ⟨f, hf, e, ef⟩ := forms h
  rw [nine_plain hn] at ef
  have k : (x.form ||| 128#u8).val = ρ.mark.tag := by
    show _ = ρ.form + 128
    rw [e, UScalar.val_or, ef]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> rfl
  refine ⟨{ x with form := x.form ||| 128#u8 }, ?_, nine_mark hn, ⟨k, h.sizes.2⟩, h.widths, h.session, h.estimates, h.test⟩
  have t := h.test
  unfold named.bound.marked
  rw [OPTION_val]
  rcases c : x.test with _ | _ | _
  · simp only [bind_tc_ok, uncurry_apply_pair, Rows.clone_row, lift, ← c]; rfl
  · simp only [bind_tc_ok, uncurry_apply_pair, Rows.clone_row, lift, ← c]; rfl
  · rw [c] at t; exact t.elim
theorem unmarked_spec {x : params.Row} {ρ : Row} (h : IsRow x ρ) : named.bound.unmarked x ⦃ (IsRow · ρ.plain) ⦄ := by
  obtain ⟨f, hf, e, ef⟩ := forms h
  unfold named.bound.unmarked
  simp only [Rows.clone_row, lift, bind_tc_ok, OPTION_val]
  refine (spec_ok _).2 ⟨nine_rows (plain_nine h.listed), ⟨?_, h.sizes.2⟩, h.widths, h.session, h.estimates, h.test⟩
  show (x.form &&& ~~~128#u8).val = ρ.form + 0
  rw [e, UScalar.val_and, ef]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> cases ρ.bound <;> rfl
theorem row_of {b : Bytes} {ρ : Row} (h : rowOf b = .ok ρ) : ∃ σ, Row.named ((plain b).take 5) = some σ ∧ ρ = σ.mark := by
  obtain ⟨_, -, h⟩ := Ends.bind_ok h
  generalize Row.named _ = o at h
  cases o <;> cases h
  exact ⟨_, rfl, rfl⟩
theorem named_spec' (b : Slice U8) : named.bound.named b ⦃ (Gives IsRow · (rowOf (bytes b.val))) ⦄ := by
  unfold named.bound.named rowOf
  rw [OPTION_val]
  dsimp only
  split <;> rename_i c
  · have c : b.val.length < 5 := by simpa using c
    refine (spec_ok _).2 ?_
    rcases e : Row.named ((plain (bytes b.val)).take 5) with _ | σ
    · unfold need; split <;> rfl
    · have := (tame (named_some e).1).title.1
      rw [(named_some e).2, List.length_take, show (plain (bytes b.val)).length = b.val.length by
        rw [← bytes_length]; cases bytes b.val <;> rfl] at this
      omega
  have c : 5 ≤ b.val.length := by simpa using c
  obtain ⟨b0, b1, b2, b3, b4, rest, e⟩ : ∃ b0 b1 b2 b3 b4 rest, b.val = b0 :: b1 :: b2 :: b3 :: b4 :: rest := by
    generalize b.val = l at c
    match l, c with | b0 :: b1 :: b2 :: b3 :: b4 :: rest, _ => exact ⟨_, _, _, _, _, _, rfl⟩
  have at' (k : Usize) (hk : k.val < 5) : Slice.index_usize b k = ok [b0, b1, b2, b3, b4][k.val]! := by
    obtain ⟨y, ey, q⟩ := spec_imp_exists (AllLive.Tie.slice_index b k (by omega))
    rw [ey, q, e]
    generalize k.val = n at hk
    interval_cases n <;> rfl
  rw [at' _ (by decide), at' _ (by decide), at' _ (by decide), at' _ (by decide), at' _ (by decide), e]
  simp only [bind_tc_ok]
  change (if b0 < 128#u8 then _ else b0 - 128#u8 >>= fun i3 => lift (Array.make 5#usize [i3, b1, b2, b3, b4]).to_slice >>= _) ⦃ _ ⦄
  split <;> rename_i d
  · rw [need_neg fun ⟨x, hx, k⟩ => by cases hx; rw [byte_val] at k; scalar_tac]; exact (spec_ok _).2 rfl
  rw [need_pos ⟨byte b0, rfl, by rw [byte_val]; scalar_tac⟩, ok_bind]
  step as ⟨i3, e3⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (named_spec _) fun o ho => ?_
  have : byte i3 = byte b0 - 128 := Fin.ext (by
    have : b0.val < 256 := (byte b0).isLt
    rw [Fin.sub_def, byte_val, byte_val]; show _ = (256 - 128 + b0.val) % 256; omega)
  rw [show (bytes (Array.make 5#usize [i3, b1, b2, b3, b4]).to_slice.val).take 5 =
    (plain (bytes (b0 :: b1 :: b2 :: b3 :: b4 :: rest))).take 5 by simp [plain, bytes, this, Array.make]] at ho
  generalize ez : Row.named _ = z at ho
  cases ho with
  | none => exact (spec_ok _).2 rfl
  | some hr =>
    obtain ⟨y, ey, k⟩ := marked_spec hr (named_nine ez)
    dsimp only
    rw [ey]; exact (spec_ok _).2 k
theorem relabel_spec [rime_wider.Bound] {φ : Fns} (hX : Computes φ) (s : Slice U8) {x : params.Row} {ρ : Row} (h : IsRow x ρ)
    (l : 69 ≤ s.val.length) : keygen.bound.relabel s x ⦃ y => bytes y.val = relabel φ ρ (bytes s.val) ⦄ := by
  unfold keygen.bound.relabel
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨5#usize⟩ s (by simp; omega)) ?_
  rintro ⟨t, back⟩ ⟨-, l1, b1⟩
  refine spec_bind (name_spec h) fun a ea => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ t _ (by simpa using l1)) fun s2 e2 => ?_
  have v1 : (back s2).val = a.val ++ s.val.drop 5 := by
    rw [b1 s2, e2, List.setSlice!, to_slice_val]
    simp [Nat.min_eq_left (show 5 ≤ s.val.length by omega)]
  step as ⟨i, ei⟩
  refine spec_bind (Share.slice_range_mut (back s2) 5#usize i (by simp; omega) (by rw [v1]; simp; omega)) ?_
  rintro ⟨u, back'⟩ ⟨c1, c2⟩
  refine spec_bind (digest_spec h hX) fun d ed => spec_bind (core.slice.Slice.copy_from_slice.step_spec _ u _
    (by simp only [Slice.length, c1, v1, to_slice_val, d.property]; simp; omega)) fun s5 e5 => (spec_ok _).2 ?_
  rw [c2 s5 (by simp [e5, ei]), e5, to_slice_val, v1, ei, bytes_append, bytes_append, ed, relabel, ← ea,
    show (5#usize).val = 5 from rfl, List.take_left' (by simp), show 69 = 5 + 64 from rfl, ← List.drop_drop, List.drop_left' (by simp),
    List.drop_drop, bytes_drop]

variable [rime_wider.Bound] {φ : Fns} (hX : Computes φ)
include hX
theorem read_tail (b : Slice U8) (hF : Served φ (plain (bytes b.val))) {γ δ : Type} {Q : γ → δ → Prop} {f} {k : Group → Except Why δ}
    (hc : ∀ y g, IsGroup φ y g → f (.Continue y) ⦃ (Gives Q · (k g)) ⦄) (hb : ∀ e, f (.Break (.Err e)) = ok (.Err e)) {F}
    (h1 : ∀ x, F (.Continue x) = group.Group.read_row b x >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= f)
    (h2 : ∀ e, F (.Break (.Err e)) = ok (.Err e)) : (named.bound.named b >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= F)
      ⦃ (Gives Q · (readGroup φ (bytes b.val) >>= k)) ⦄ := by
  unfold readGroup
  rw [LawfulMonad.bind_assoc]
  refine spec_bind (named_spec' b) fun r hr => ?_
  obtain ⟨x, ρ, rfl, e, hx⟩ | ⟨e, rfl, k'⟩ := hr.cases
  · obtain ⟨σ, e1, rfl⟩ := row_of e
    rw [e, try_ok, bind_tc_ok, h1, ok_bind]
    exact spec_bind (read_row_spec hX (show Fills φ σ.mark from hF σ e1) b hx) fun r hr => try_gives hr hc hb
  · rw [k', try_err, bind_tc_ok, h2]; exact (spec_ok _).2 rfl
theorem read_spec' (b : Slice U8) (hF : Served φ (plain (bytes b.val))) :
    named.bound.Group.read b ⦃ (Gives (IsGroup φ) · (readGroup φ (bytes b.val))) ⦄ := by
  unfold named.bound.Group.read
  rw [← bind_pure (readGroup φ _)]
  exact read_tail hX b hF (fun y _ h => (spec_ok (core.result.Result.Ok y)).2 h) residual_eq (fun _ => rfl) residual_eq
theorem load_spec' {y : params.Row} {ρ : Row} (h : IsRow y ρ) (hn : ρ ∈ nine) (hF : Fills φ ρ) (s : Array U8 64#usize) (i : U16)
    (record : Slice U8) (e : Values) (parcel : Slice U8) : named.bound.Signer.load y s i record e parcel
      ⦃ (Gives (IsSigner φ) · (load φ ρ.mark (bytes s.val) i.val (bytes record.val) (owned e.val) (bytes parcel.val))) ⦄ := by
  obtain ⟨z, ez, hz⟩ := marked_spec h hn
  unfold named.bound.Signer.load load
  rw [ez, bind_tc_ok, try_ok, bind_tc_ok]
  refine spec_bind (Dealer.trusted_spec hX (show Fills φ ρ.mark from hF) hz record e) fun r hr => try_gives hr ?_ residual_eq
  rintro x g ⟨hg, eg⟩
  rw [← eg]
  refine spec_bind (Keys.load_group_spec hX hg s i parcel) fun r hr => ?_
  rw [← bind_pure (need _ _ >>= _)]
  exact try_gives hr (fun _ _ h => (spec_ok _).2 (show Gives _ (.Ok _) (.ok _) from h)) residual_eq
theorem checking_spec {y : params.Row} {ρ : Row} (h : IsRow y ρ) (hn : ρ ∈ nine) (hF : Fills φ ρ) (s : Array U8 64#usize) (i : U16)
    (record : Slice U8) (e : Values) (parcel : Slice U8) (S : U64) :
    named.bound.Signer.load_checking y s i record e parcel S ⦃ (Gives (IsLimited φ [setOf S.val]) ·
      (loadChecking φ (setOf S.val) ρ.mark (bytes s.val) i.val (bytes record.val) (owned e.val) (bytes parcel.val))) ⦄ := by
  obtain ⟨z, ez, hz⟩ := marked_spec h hn
  unfold named.bound.Signer.load_checking loadChecking
  rw [ez, bind_tc_ok, try_ok, bind_tc_ok]
  refine spec_bind (Dealer.trusted_spec hX (show Fills φ ρ.mark from hF) hz record e) fun r hr => try_gives hr ?_ residual_eq
  rintro x g ⟨hg, eg⟩
  rw [← eg]
  have ⟨_, ht, hn, _⟩ := hg.row.sizes
  dsimp only
  simp only [lift, bind_tc_ok]
  generalize hl : (Array.make 1#usize [S]).to_slice = l
  have el : l.val = [S] := by rw [← hl]; rfl
  refine spec_bind (quorums_spec _ _ l i (by rw [hn]; exact (tame hg.row.listed).sizes.2.2.1)) fun b2 e2 => ?_
  replace e2 : b2 = true ↔ g.ρ.Quorum (setOf S.val) ∧ i.val ∈ setOf S.val := by
    rw [e2, ht, hn, el]; simp only [Row.Quorum, and_assoc, List.mem_singleton, forall_eq]
  split <;> rename_i c2
  swap
  · rw [need_neg (mt e2.2 c2)]; exact (spec_ok _).2 rfl
  have hq := e2.1 c2
  have hi : i.val ∈ g.ρ.parties := mem_parties.2 (Finset.mem_Icc.1 (hq.1.2 hq.2))
  rw [need_pos hq, ok_bind]
  refine spec_bind (Keys.opened_spec hX hg s i hi parcel) fun r hr => try_gives hr ?_ residual_eq
  rintro v _ ⟨lv, rfl⟩
  dsimp only
  step as ⟨k, hk⟩
  refine spec_bind (Keys.vec_to v k (by scalar_tac)) fun t ht' => ?_
  rw [show k.val = 32 * (g.ρ.held φ i.val).length by scalar_tac] at ht'
  have U := Measured.unchecked_spec hX hg i hi t (by rw [ht', List.length_take]; omega) l (by rw [el]; simpa [Holding] using hq)
  rw [ht', el] at U
  have tail (r : Result (Res party.Signer)) (er : parts.unchecked x i t l = r) {f} (hf : ∀ y, f (.Continue y) = (do
      let b ← party.Signer.checked_in { y with «only» := some (alloc.slice.Slice.into_vec l) } l
      if b then ok (.Ok { y with «only» := some (alloc.slice.Slice.into_vec l) }) else ok (.Err .Check)))
      (hb : ∀ e, f (.Break (.Err e)) = ok (.Err e)) : (r >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= f)
      ⦃ (Gives (IsLimited φ [setOf S.val]) · (expanded φ g i.val (bytes (v.val.take (32 * (g.ρ.held φ i.val).length))) >>= fun a =>
        need (KeyCheck g.ρ (a.rest φ (setOf S.val))) .check >>= fun _ => pure a)) ⦄ := by
    refine spec_bind (er ▸ U) fun r hr => try_gives hr ?_ hb
    rintro y a ⟨rfl, hy⟩
    have hw := hy (alloc.slice.Slice.into_vec l) el
    rw [hf]
    refine spec_bind (Measured.checked_in_spec hw l (by simp [el])) fun b3 e3 => ?_
    replace e3 : b3 = true ↔ KeyCheck a.g.ρ (a.rest φ (setOf S.val)) := by
      rw [e3, el]
      exact ⟨fun k => (k.1 S (by simp)).2.1, fun k => ⟨fun s hs => by
        obtain rfl := List.mem_singleton.1 hs
        exact ⟨hw.holding _ (by simp), k, fun _ => by simp⟩, by simpa using fun _ => k⟩⟩
    split <;> rename_i c3
    · rw [need_pos (e3.1 c3)]; exact (spec_ok _).2 ⟨hw, by simpa using e3.1 c3⟩
    · rw [need_neg (mt e3.2 c3)]; exact (spec_ok _).2 rfl
  have l1 : l.len = 1#usize := UScalar.eq_of_val_eq (by simp [el])
  have i0 : Slice.index_usize l 0#usize = ok S := by rw [← hl]; rfl
  by_cases c0 : x.row.family = 0#usize <;> rcases e1 : x.row.estimates with _ | _ <;>
    simp only [c0, if_true, if_false, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, ← e1] <;>
    refine tail _ ?_ (fun _ => rfl) residual_eq <;> unfold parts.unchecked <;> simp [e1, c0, l1, i0]
theorem deal_spec' {x : params.Row} {ρ : Row} (h : IsRow x ρ) (hn : ρ ∈ nine) (hF : Fills φ ρ) (e : Values) (s) : named.bound.deal x e s
    ⦃ (Gives (fun r z => Same r.1 z.1 ∧ owned r.2.val = z.2) · (deal φ ρ.mark (owned e.val) (bytes s.val))) ⦄ := by
  obtain ⟨y, ey, hy⟩ := marked_spec h hn
  unfold named.bound.deal
  rw [ey, bind_tc_ok, try_ok, bind_tc_ok]
  exact deal_spec hX (show Fills φ ρ.mark from hF) e s hy
end Refine.RimeWider.Bound
