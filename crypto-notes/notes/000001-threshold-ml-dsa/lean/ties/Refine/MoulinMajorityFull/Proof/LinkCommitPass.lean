import Refine.MoulinMajorityFull.Proof.LinkCommitTags
import Refine.MoulinMajorityFull.Proof.LinkSendBad
import Refine.MoulinMajorityFull.Proof.LinkSendFourBase
import Refine.MoulinMajorityFull.Proof.WireRounds
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem commit_tags_pass (ok : G.Ok) {x L₁ : link.Link} {H H' : Here G} {s : Stage} (hx : LinkIs x H s) (hb : H.bare = false)
    (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) {W : List (Party G)} (hold : H.l.party ∈ W)
    {b : Message G} {echo : Finset (Party G)} {lists spread : Bool} {fs : alloc.vec.Vec wire.Field}
    {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {c : wire.Field} (hc1 : fs.val = [c])
    (hc2 : ∀ n kept, FieldIs H.l.task n kept c (.echo (nameOf .Committed) H.l.task.partyList W))
    (hF : Round X.toTables fs dt H b echo lists spread .commit) (hok : RoundOk H .committed b echo lists spread .commit)
    (htf : TradeFits fs H .committed .commit) (hL : LinkIs L₁ H' .committed) {ld : link.received.Received} {y : Landing G} (hout : SendOut fs ld H' y)
    (hfr : HeadFrame H H' spread y) (htp : TagsPass X.toTables H b echo lists spread .commit y)
    (hflds : { H'.l with n := y.n }.fields = (H.staged .commit).l.fields) :
    L₁.committed_tags ld x.digest = .ok true := by
  obtain ⟨kept, common, private', hld, hldf, hpl, hcut⟩ := hout
  have hFL : (H.staged .commit).l.fields = [.echo "locked" H.l.task.partyList W] := by
    obtain ⟨k', h2⟩ := hF.fields
    rw [hc1] at h2
    generalize (H.staged Step.commit).l.fields = L at h2 ⊢
    cases h2 with
    | cons hf hr =>
      cases hr
      rw [← (hc2 H.l.n k').unique hf]
      rfl
  have hfsent : (sentRun H b echo lists spread .commit).l.fields = (H.staged .commit).l.fields := rfl
  have hld' : LandedIs ld H.l.task H.l.n kept (H.staged .commit).l.fields common private' := by
    rw [hflds, hfr.t, hfr.n] at hld; exact hld
  have hcut' : (sentRun H b echo lists spread .commit).l.cut common private' = some y.x := by
    rw [hfr.bare, hb, cutAt_false] at hcut
    rw [← hcut]
    exact cut_congr (hfsent.trans hflds.symm) (by simp [sentRun, Here.staged, hfr.t]) (by simp [sentRun, Here.staged, hfr.party]) _ _
  set S := sentRun H b echo lists spread .commit with hS
  set f : MoulinMajority.Field G := .echo "locked" H.l.task.partyList W with hf
  have hSf : S.l.fields = [f] := hfsent.trans hFL
  have hpl' : (allParties S.l.task)[ld.place.val]? = some S.l.party := by
    have := hpl; rw [hfr.t, hfr.party] at this; exact this
  have hcutS : cutAt false S.l common private' = some y.x := by rw [cutAt_false]; exact hcut'
  have hldS : LandedIs ld S.l.task S.l.n kept S.l.fields common private' := by rw [hSf, ← hFL]; exact hld'
  obtain ⟨bad, hbad, hempty⟩ := htp hb
  have hnone : blameOf S echo bad = none := by
    unfold blameOf; rw [show S.l.party = H.l.party from rfl, hempty]; rfl
  have hfc := hc2 H.l.n kept
  have hto : sideParties H.l.task c.from = H.l.task.partyList := hfc.1
  have hfl : ld.field 0#usize = .ok c := by
    obtain ⟨r, hr, hr1, -⟩ := spec_imp_exists (landed_field_spec hld' 0#usize (by rw [hFL]; simp))
    rw [hr, hr1]; congr 1; simp [hldf, hc1]
  obtain ⟨hpL, hseatL⟩ := place_of hL
  have hH't : H'.l.task = H.l.task := hfr.t
  have hH's : H'.l.party = H.l.party := hfr.party
  set O := LinkMath.othersUpTo (placesOf H'.l.task c.from).1 ((placesOf H'.l.task c.from).2 - (placesOf H'.l.task c.from).1)
    L₁.place.val with hO
  have hOseats : O.map (fun q => placeParty H'.l.task q H'.l.party) = f.sources H.l.task H.l.party := by
    have e1 := testers_parties (t := H'.l.task) (hH't ▸ ht) c.from hpL H'.l.party
    rw [hseatL, hH's, hH't, hto] at e1
    rw [hO, hH't, hH's, e1]
    exact (sources_of_gets ht hfc rfl (by rw [hfc.2.2.2.2.2.2.1]; exact hold)).symm
  have hmax : (allParties H.l.task).length ≤ Usize.max := by
    have := hs; simp only [Small] at this; unfold allParties; omega
  have hOlt : ∀ q ∈ O, q < (allParties H.l.task).length := by
    intro q hq
    rw [hO, LinkMath.mem_othersUpTo] at hq
    have := placesOf_le_length H'.l.task c.from
    rw [hH't] at this hq; omega
  set sv : List Usize := O.attach.map fun q => Usize.ofNatCore q.1 (by have := hOlt q.1 q.2; scalar_tac) with hsvdef
  have hsvv : sv.map (·.val) = O := by simp [hsvdef]
  have hsvl : sv.length = O.length := by simp [hsvdef]
  have hsvk (k : ℕ) : sv[k]!.val = O[k]! := by
    by_cases hk : k < sv.length
    · rw [getElem!_pos sv k hk, getElem!_pos O k (hsvl ▸ hk)]; simp [hsvdef]
    · rw [getElem!_neg sv k hk, getElem!_neg O k (by omega)]; rfl
  have hsv : sv.map (fun p => placeParty S.l.task p.val S.l.party) = f.sources S.l.task S.l.party := by
    have e : sv.map (fun p => placeParty S.l.task p.val S.l.party) = (sv.map (·.val)).map (fun q => placeParty S.l.task q S.l.party) := by
      simp [List.map_map, Function.comp_def]
    rw [e, hsvv]
    have h2 := hOseats
    rw [hH't, hH's] at h2
    exact h2
  have hsp : ∀ k < sv.length, sv[k]!.val < (allParties S.l.task).length := fun k hk => by
    rw [hsvk]; exact hOlt _ (by rw [getElem!_pos O k (hsvl ▸ hk)]; exact List.getElem_mem _)
  have hOlen : O.length ≤ Usize.max := by
    have h1 : O.length ≤ (placesOf H'.l.task c.from).2 - (placesOf H'.l.task c.from).1 := by
      rw [hO, LinkMath.othersUpTo]; exact (List.length_filter_le _ _).trans (by simp)
    have h2 := placesOf_le_length H'.l.task c.from
    rw [hH't] at h1 h2
    omega
  have hiS : 0 < S.l.fields.length := by rw [hSf]; simp
  have hsrcl : (f.sources S.l.task S.l.party).length = sv.length := by rw [← hsv, List.length_map]
  have hS0 : S.l.fields[(0#usize).val]'(by simpa using hiS) = f := by simp [hSf]
  have hp := bad_privateFits hcut'
  have exT : ∀ k : Usize, k.val < sv.length → ∃ r, ld.tag 0#usize k = .ok r := by
    intro k hk
    obtain ⟨r, hr, -⟩ := spec_imp_exists (landed_tag_spec hldS hpl' hp 0#usize (by simpa using hiS)
      (Or.inl ⟨"locked", H.l.task.partyList, W, [], [], hS0⟩) k (by rw [hS0, hsrcl]; exact hk))
    exact ⟨r, hr⟩
  let T : ℕ → Slice U8 := fun k => if h : k < sv.length then
    Classical.choose (exT (Usize.ofNatCore k (by have := hsvl; scalar_tac)) (by simpa using h)) else (Std.Array.empty U8).to_slice
  have hT : ∀ k : Usize, k.val < sv.length → ld.tag 0#usize k = .ok (T k.val) := by
    intro k hk
    simp only [T, dif_pos hk]
    have e : Usize.ofNatCore k.val (by scalar_tac) = k := by scalar_tac
    exact (congrArg (ld.tag 0#usize) e.symm).trans (Classical.choose_spec (exT _ (by rw [e]; exact hk)))
  have hc := bad_commonFits hcut'
  have hsd : sideParties H.l.task c.from = H.l.task.partyList := hfc.1
  have hc0 : ld.fields.val[(0#usize).val]'(by rw [hldf, hc1]; simp) = c := by simp [hldf, hc1]
  have exE : ∀ k : Usize, k.val < sv.length → ∃ r, ld.entry 0#usize sv[k.val]! = .ok r ∧ bytes r.val = [] := by
    intro k hk
    have hsrc : placeParty S.l.task sv[k.val]!.val S.l.party = (f.sources S.l.task S.l.party)[k.val]'(by rw [hsrcl]; exact hk) := by
      have := congrArg (·[k.val]?) hsv
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hsrcl ▸ hk), Option.map_some,
        Option.some.injEq] at this
      rw [getElem!_pos sv k.val hk]; exact this
    have hmem : (f.sources S.l.task S.l.party)[k.val]'(by rw [hsrcl]; exact hk) ∈ H.l.task.partyList := by
      have := List.getElem_mem (l := f.sources S.l.task S.l.party) (by rw [hsrcl]; exact hk)
      exact List.mem_of_mem_filter this
    obtain ⟨kk, hkk, hkkv⟩ := List.getElem_of_mem hmem
    have hplace := sender_place ht c.from H.l.task.partyList hsd (hsp k.val hk) hkk H.l.party (hsrc.trans hkkv.symm)
    obtain ⟨r, hr, hvr⟩ := spec_imp_exists (landed_entry_spec hldS hc 0#usize (by simpa using hiS)
      (Or.inr ⟨"locked", H.l.task.partyList, W, [], [], hS0⟩) kk (by rw [hS0]; simpa [hf, Field.senders] using hkk)
      sv[k.val]! (by rw [hc0]; exact hplace))
    refine ⟨r, hr, ?_⟩
    rw [hvr]
    simp [pieceAt, fieldForms, hSf, hf, Field.common, Field.entry, Field.senders, formsSize, Form.size]
  let E : ℕ → Slice U8 := fun k => if h : k < sv.length then
    Classical.choose (exE (Usize.ofNatCore k (by
      have h3 : Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
      omega)) (by simpa using h)) else (Std.Array.empty U8).to_slice
  have hE : ∀ k : Usize, k.val < sv.length → ld.entry 0#usize sv[k.val]! = .ok (E k.val) ∧ bytes (E k.val).val = [] := by
    intro k hk
    simp only [E, dif_pos hk]
    have e : Usize.ofNatCore k.val (by scalar_tac) = k := by scalar_tac
    have := Classical.choose_spec (exE (Usize.ofNatCore k.val (by scalar_tac)) (by rw [e]; exact hk))
    simp only [e] at this
    exact this
  have hcode : codeFields S.l.fields = S.l.fields := codeFields_eq hldS.fields
  have hall := (blame_none_iff (H := S) ok hb hldS.toLandedAt hpl' (hcode ▸ cutReads_of hcutS (.inl ⟨hcode, hldS.plain⟩))
    (hcode ▸ privReads_of hcutS) 0#usize (f := f) (by rw [hSf]; simp) rfl
    (fun i' f' h _ => by
      have h2 : ([f] : List (MoulinMajority.Field G))[i']? = some f' := hSf ▸ h
      cases i' <;> simp_all)
    (fun i' hi' => by simp at hi') (echo := echo)
    (fun j hj hne => hok.echoes f (by rw [hFL]; simp) rfl j (sources_sub rfl hj) hne) wire.Name.Committed rfl sv hsv hsp E T
    (fun k hk => by simp only [hf, if_true]; exact (hE k hk).1) hT hbad).1 hnone
  have fH' : LinkFits H'.l.task := ⟨ok, hH't ▸ ht, hH't ▸ hnp, hH't ▸ hs⟩
  have hbH' : ¬ H'.bare := by rw [hfr.bare, hb]; simp
  have hkeys : ∀ q ∈ O, (H'.keys (placeParty H'.l.task q H'.l.party)).length = 64 := by
    intro q hq
    have hm : placeParty H'.l.task q H'.l.party ∈ f.sources H.l.task H.l.party := by
      rw [← hOseats]; exact List.mem_map_of_mem hq
    rw [hfr.keys]
    exact htf.keys hb f (by rw [hFL]; simp) rfl _ hm
  obtain ⟨r, hr, hrv⟩ := spec_imp_exists (link.Link.committed_tags_spec fH' hL hbH' ld x.digest c hfl T
    (fun k hk => hT k (by rw [hsvl]; exact hk)) hkeys)
  rw [hr, hrv]
  congr 1
  rw [List.all_eq_true]
  intro k hk
  rw [List.mem_range] at hk
  have hks : k < sv.length := by rw [hsvl]; exact hk
  have h1 := (List.all_eq_true.1 hall) ((tagOks S .Committed sv E T)[k]'(by simp [tagOks]; exact hks))
    (List.getElem_mem _)
  simp only [tagOks, List.getElem_map, List.getElem_range, id, decide_eq_true_eq] at h1
  have hkb : k < 2 ^ UScalarTy.Usize.numBits := by
    have h3 : Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    omega
  have hEk := (hE (Usize.ofNatCore k hkb) (by simpa using hks)).2
  simp only [Usize.ofNatCore_val_eq] at hEk
  rw [decide_eq_true_eq, ← h1, ← hsvk k, hEk]
  simp only [commitTag, tagFrom, Link.tagged, hx.digest hn, hfr.keys, hH't, hH's, nameOf]
  rfl

end Refine.MoulinMajorityFull
