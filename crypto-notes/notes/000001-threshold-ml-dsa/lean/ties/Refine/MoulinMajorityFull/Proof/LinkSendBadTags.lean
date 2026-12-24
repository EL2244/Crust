import Refine.MoulinMajorityFull.Proof.LinkSendReads
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup}

theorem bad_commonFits {l : Link G} {common private' : Bytes} {x : Cut G} (hx : l.cut common private' = some x) :
    CommonFits l.task l.fields common := by
  unfold Link.cut at hx
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
  obtain ⟨z1, h1, -, -, -⟩ := hx
  have := (Check.cutBy_pieces h1).2
  rw [cut_common_forms] at this
  exact this

theorem bad_privateFits {l : Link G} {common private' : Bytes} {x : Cut G} (hx : l.cut common private' = some x) :
    PrivateFits l.task l.party l.fields private' := by
  unfold Link.cut at hx
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
  obtain ⟨z1, -, z2, h2, -⟩ := hx
  have := (Check.cutBy_pieces h2).2
  rw [cut_private_forms] at this
  exact this

theorem piece_length {t : MoulinMajority.Task G} {j : Party G} {fs : List (MoulinMajority.Field G)} {private' : Bytes} (hp : PrivateFits t j fs private')
    {i : ℕ} (hi : i < fs.length) {k : ℕ} (hk : k < (fs[i].sources t j).length) :
    (pieceAt (fieldForms (privateForms t j) fs i) k (bytesOf (privateForms t j) fs i private')).length =
      (fs[i].pieceAt t j).1.size + (fs[i].pieceAt t j).2 := by
  have hff : fieldForms (privateForms t j) fs i = List.replicate (fs[i].sources t j).length (fs[i].pieceAt t j) := by
    rw [fieldForms_eq _ _ _ hi, privateForms, List.map_const']
  have hbl := bytesOf_length (privateForms t j) fs i hi private' hp
  rw [privateForms, List.map_const'] at hbl
  simp only [formsSize, List.map_replicate, List.sum_replicate, smul_eq_mul] at hbl
  rw [hff, pieceAt_replicate _ _ _ hk]
  have : (k + 1) * ((fs[i].pieceAt t j).1.size + (fs[i].pieceAt t j).2) ≤ (bytesOf (privateForms t j) fs i private').length := by
    rw [hbl]; exact Nat.mul_le_mul_right _ hk
  simp only [List.length_take, List.length_drop]
  rw [Nat.succ_mul] at this
  omega

theorem sender_place {t : MoulinMajority.Task G} (ht : t.Ok) (side : quorum.Side) (S : List (Party G)) (hsd : sideParties t side = S)
    {p : ℕ} (hp : p < (allParties t).length) {kk : ℕ} (hkk : kk < S.length) (d : Party G) (he : placeParty t p d = S[kk]) :
    p = (placesOf t side).1 + kk := by
  have hps := placesOf_parties t side
  rw [hsd] at hps
  have hb := placesOf_le_length t side
  have ha := placesOf_le t side
  have hlen : S.length = (placesOf t side).2 - (placesOf t side).1 := by
    rw [← hps]; simp [allParties] at hb ⊢; omega
  have hak : (placesOf t side).1 + kk < (allParties t).length := by omega
  have e2 : (allParties t)[(placesOf t side).1 + kk] = S[kk] := by
    simp only [← hps, allParties, List.getElem_take, List.getElem_drop]
  rw [placeParty_eq d hp, ← e2] at he
  exact ((allParties_nodup ht).getElem_inj_iff).1 he

def fieldTagName : MoulinMajority.Field G → Option String | .echo w .. => some w | .batched w _ => some w | _ => none

theorem sources_tagged {t : MoulinMajority.Task G} {f : MoulinMajority.Field G} (h : Tagged f = true) {j : Party G} :
    f.sources t j = (f.senders t).filter (j ∈ f.targets t ·) := by cases f <;> first | rfl | cases h
theorem sources_sub {t : MoulinMajority.Task G} {f : MoulinMajority.Field G} (h : Tagged f = true) {i j : Party G} (m : i ∈ f.sources t j) : i ∈ f.senders t :=
  List.mem_of_mem_filter (sources_tagged h ▸ m)

section
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem sources_le {t : MoulinMajority.Task G} (c : wire.Field) (f : MoulinMajority.Field G) (hsd : sideParties t c.from = f.senders t) (j : Party G)
    (hT : Tagged f = true) :
    (f.sources t j).length ≤ (allParties t).length := by
  have hps := placesOf_parties t c.from
  rw [hsd] at hps
  have : (f.senders t).length ≤ (allParties t).length := by
    rw [← hps]; simp [allParties]
  rw [sources_tagged hT]
  exact (List.length_filter_le _ _).trans this

theorem spot_tagOks (H : Here G) {ld : link.received.Received} {kept : Bool} {common private' : Bytes} {F : List (MoulinMajority.Field G)}
    (hld : LandedAt ld H.l.task H.l.n kept F common private')
    (hpl : (allParties H.l.task)[ld.place.val]? = some H.l.party) {x : Cut G} (hcut : CutReads x H.l.task F common)
    (hp : PrivateFits H.l.task H.l.party F private')
    (i : Usize) (hi : i.val < F.length) {f : MoulinMajority.Field G} (hfi : F[i.val] = f) (htag : Tagged f = true)
    (hfirst : ∀ i' < i.val, ∀ f', F[i']? = some f' → Listed f' = false)
    (nm : wire.Name) (hnm : fieldTagName f = some (nameOf nm))
    (sv : List Usize) (hsv : sv.map (fun p => placeParty H.l.task p.val H.l.party) = f.sources H.l.task H.l.party)
    (hsp : ∀ k < sv.length, sv[k]!.val < (allParties H.l.task).length) (E T : ℕ → Slice U8)
    (hE : ∀ k : Usize, k.val < sv.length →
      (if (f matches .echo ..) then ld.entry i sv[k.val]! else ld.direct i k) = .ok (E k.val))
    (hT : ∀ k : Usize, k.val < sv.length → ld.tag i k = .ok (T k.val))
    (k : ℕ) (hk : k < (f.sources H.l.task H.l.party).length) :
    spotTest H x ((f, (f.sources H.l.task H.l.party)[k]), pieceAt (fieldForms (privateForms H.l.task H.l.party) F i.val) k
      (bytesOf (privateForms H.l.task H.l.party) F i.val private')) = !((tagOks H nm sv E T)[k]!) := by
  have ht := hld.ok
  have hsvl : sv.length = (f.sources H.l.task H.l.party).length := by rw [← hsv, List.length_map]
  have hksv : k < sv.length := hsvl ▸ hk
  have hlen := hld.fields.length_eq
  have hci : i.val < ld.fields.val.length := hlen ▸ hi
  have hfc := hld.fields.get hci hi
  simp only [List.get_eq_getElem, hfi] at hfc
  have hsd : sideParties H.l.task (ld.fields.val[i.val]).from = f.senders H.l.task := hfc.1
  have hsmall := hld.small
  have hkmax : k ≤ Usize.max := by
    have := sources_le _ f hsd H.l.party htag
    simp only [Small] at hsmall; unfold allParties at this; omega
  set k' : Usize := Usize.ofNatCore k (by scalar_tac) with hk'
  have hk'v : k'.val = k := by simp [hk']
  have hc := hcut.fits
  have hk1 : k'.val < (F[i.val].sources H.l.task H.l.party).length := by rw [hk'v, hfi]; exact hk
  set piece := pieceAt (fieldForms (privateForms H.l.task H.l.party) F i.val) k
    (bytesOf (privateForms H.l.task H.l.party) F i.val private') with hpiece
  have hsrc : placeParty H.l.task sv[k]!.val H.l.party = (f.sources H.l.task H.l.party)[k] := by
    have := congrArg (·[k]?) hsv
    simp only [List.getElem?_map, List.getElem?_eq_getElem hksv, List.getElem?_eq_getElem hk, Option.map_some,
      Option.some.injEq] at this
    rw [getElem!_pos sv k hksv]; exact this
  obtain ⟨rT, hrT, hvT⟩ := spec_imp_exists (landed_tag_at hld hpl hp i hi (by
    rw [hfi]; cases f <;> simp_all [Tagged]) k' hk1)
  rw [hT k' (by rw [hk'v]; exact hksv), hk'v] at hrT
  simp only [Result.ok.injEq] at hrT
  subst hrT
  simp only [hk'v, hfi] at hvT
  have hpl' := piece_length hp hi (k := k) (by rw [hfi]; exact hk)
  simp only [hfi] at hpl'
  unfold tagOks
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hksv]
  simp only [Option.map_some, Option.getD_some]
  cases f with
  | echo w by' to' xf more =>
    have hsd' : sideParties H.l.task (ld.fields.val[i.val]).from = by' := by simpa [Field.senders] using hsd
    have hmem : (Field.sources H.l.task H.l.party (Field.echo w by' to' xf more))[k] ∈ by' := by
      have := List.getElem_mem hk
      exact List.mem_of_mem_filter this
    obtain ⟨kk, hkk, hkkv⟩ := List.getElem_of_mem hmem
    have hplace := sender_place ht _ by' hsd' (hsp k hksv) hkk H.l.party (hsrc.trans hkkv.symm)
    have hnd : by'.Nodup := hsd' ▸ Loops.sideParties_nodup ht _
    obtain ⟨rE, hrE, hvE⟩ := spec_imp_exists (landed_entry_at hld hc i hi (Or.inr ⟨w, by', to', xf, more, hfi⟩) kk
      (by rw [hfi]; simpa [Field.senders] using hkk) sv[k]! hplace)
    have hE' := hE k' (by rw [hk'v]; exact hksv)
    simp only [if_true, hk'v] at hE'
    rw [hE'] at hrE
    simp only [Result.ok.injEq] at hrE
    subst hrE
    have hb : x.bytes by'[kk] = pieceAt (fieldForms (·.common H.l.task) F i.val) kk (bytesOf (commonAt H.l.task) F i.val common) := by
      rw [Cut.bytes, hcut.listed _ i.val hi (by rw [hfi]; simp [ListsAt, Listed, Field.senders]) fun i' h' lt => by
        simp [ListsAt, hfirst i' lt _ (List.getElem?_eq_getElem h')], hfi]
      simp only [Field.senders, hnd.idxOf_getElem, Option.elim_some]
    rw [hkkv] at hb
    have hw : nameOf nm = w := by simpa [fieldTagName] using hnm.symm
    have hsz : (Field.piece H.l.task (Field.echo w by' to' xf more)).1.size = 0 := rfl
    rw [hsz, List.drop_zero] at hvT
    simp only [spotTest, hw, hsrc, hvE, ← hb, hvT]
    simp [eq_comm, hpiece]
  | batched w y =>
    have hE' := hE k' (by rw [hk'v]; exact hksv)
    simp only [Bool.false_eq_true, if_false] at hE'
    obtain ⟨rE, hrE, hvE⟩ := spec_imp_exists (landed_received_spec ⟨hld, no_eleven hld.fields (.inl hfc.2.2.2.2.2.2.2.2)⟩ hpl hp i hi (Or.inr (Or.inr ⟨w, y, hfi⟩)) k' hk1)
    rw [hE'] at hrE
    simp only [Result.ok.injEq] at hrE
    subst hrE
    simp only [hk'v, hfi, receivedOf] at hvE
    have hw : nameOf nm = w := by simpa [fieldTagName] using hnm.symm
    have hsub : piece.length - 32 = (Field.piece H.l.task (Field.batched w y)).1.size := by
      rw [hpiece, hpl']; rfl
    simp only [spotTest, hw, hsrc, hsub, ← hpiece, hvE, hvT]
    simp [eq_comm]
  | _ => simp [Tagged] at htag
end
end Refine.MoulinMajorityFull
