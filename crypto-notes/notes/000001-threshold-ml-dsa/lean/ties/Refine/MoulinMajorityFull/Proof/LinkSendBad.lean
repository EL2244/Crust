import Refine.MoulinMajorityFull.Proof.LinkSendBadTags
open Common MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def blameOf (H : Here G) (echo : Finset (Party G)) (bad : Finset (Party G)) : Option (Party G) :=
  ((echo.erase H.l.party).filter (· ∈ bad)).min

omit X in
theorem takeWhile_first (L : List Bool) (h : L.all id = false) :
    ∃ hk : (L.takeWhile id).length < L.length, L[(L.takeWhile id).length] = false ∧
      ∀ k < (L.takeWhile id).length, L[k]! = true := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    cases a
    · exact ⟨by simp, by simp, fun k hk => by simp at hk⟩
    · simp only [List.all_cons, id, Bool.true_and] at h
      obtain ⟨hk, h1, h2⟩ := ih h
      refine ⟨by simp; omega, by simpa using h1, fun k hk' => ?_⟩
      cases k with
      | zero => rfl
      | succ k => simpa using h2 k (by simp at hk'; omega)

theorem bad_mem {H : Here G} {ld : Received} {kept : Bool}
    {common private' : Bytes} {F : List (MoulinMajority.Field G)} (hld : LandedAt ld H.l.task H.l.n kept F common private')
    (hpl : (allParties H.l.task)[ld.place.val]? = some H.l.party) {x : Cut G}
    (hcut : CutReads x H.l.task F common) (hpr : PrivReads x H.l.task H.l.party F private') (i : Usize) {f : MoulinMajority.Field G} (hfi : F[i.val]? = some f)
    (htag : Tagged f = true) (hone : ∀ i' f', F[i']? = some f' → Tagged f' = true → i' = i.val)
    (hfirst : ∀ i' < i.val, ∀ f', F[i']? = some f' → Listed f' = false)
    (nm : wire.Name) (hnm : fieldTagName f = some (nameOf nm))
    (sv : List Usize) (hsv : sv.map (fun p => placeParty H.l.task p.val H.l.party) = f.sources H.l.task H.l.party)
    (hsp : ∀ k < sv.length, sv[k]!.val < (allParties H.l.task).length)
    (E T : ℕ → Slice U8)
    (hE : ∀ k : Usize, k.val < sv.length →
      (if (f matches .echo ..) then ld.entry i sv[k.val]! else ld.direct i k) = .ok (E k.val))
    (hT : ∀ k : Usize, k.val < sv.length → ld.tag i k = .ok (T k.val))
    {bad : Finset (Party G)} (hbad : Yields X.toTables (H.spoiled x) bad) (j : Party G) :
    j ∈ bad ↔ ∃ k, ∃ hk : k < (f.sources H.l.task H.l.party).length, (f.sources H.l.task H.l.party)[k] = j ∧
      (tagOks H nm sv E T)[k]! = false := by
  obtain ⟨hi, hfi'⟩ : ∃ hi : i.val < F.length, F[i.val] = f := by
    rcases List.getElem?_eq_some_iff.1 hfi with ⟨hi, e⟩; exact ⟨hi, e⟩
  rw [spoiled_eq H x hbad, spoiled_mem H hpr.ps i.val hfi hone j]
  refine exists_congr fun k => exists_congr fun hk => and_congr_right fun _ => ?_
  rw [spot_tagOks H hld hpl hcut hpr.fits i hi hfi' htag hfirst nm hnm sv hsv hsp E T hE hT k hk]
  cases (tagOks H nm sv E T)[k]! <;> simp

omit X in
theorem source_ne_party {H : Here G} {ld : Received} {kept : Bool} {common private' : Bytes} {F : List (MoulinMajority.Field G)}
    (hld : LandedAt ld H.l.task H.l.n kept F common private') (i : ℕ) (hi : i < F.length)
    {f : MoulinMajority.Field G} (hfi : F[i] = f) (htag : Tagged f = true) {j : Party G} (hj : j ∈ f.sources H.l.task H.l.party) :
    j ≠ H.l.party := by
  have ht := hld.ok
  have hci : i < ld.fields.val.length := hld.fields.length_eq ▸ hi
  have hfc := hld.fields.get hci hi
  simp only [List.get_eq_getElem, hfi] at hfc
  simp only [sources_tagged htag, List.mem_filter, decide_eq_true_eq] at hj
  obtain ⟨-, hin⟩ := hj
  cases f with
  | echo w by' to' xf more =>
    have hto : targetParties H.l.task (ld.fields.val[i]).to = to' := hfc.2.2.2.2.2.2.1
    have hnd : to'.Nodup := hto ▸ targetParties_nodup ht _
    simp only [Field.targets] at hin
    exact fun e => ((hnd.mem_erase_iff).1 (e ▸ hin)).1 rfl
  | batched w y =>
    simp only [Field.targets] at hin
    exact fun e => (((olds_nodup' H.l.task).mem_erase_iff).1 (e ▸ hin)).1 rfl
  | _ => simp [Tagged] at htag

theorem blame_eq (_hG : G.Ok) {H : Here G} (_hb : H.bare = false) {ld : Received} {kept : Bool}
    {common private' : Bytes} {F : List (MoulinMajority.Field G)} (hld : LandedAt ld H.l.task H.l.n kept F common private')
    (hpl : (allParties H.l.task)[ld.place.val]? = some H.l.party) {x : Cut G}
    (hcut : CutReads x H.l.task F common) (hpr : PrivReads x H.l.task H.l.party F private') (i : Usize) {f : MoulinMajority.Field G} (hfi : F[i.val]? = some f)
    (htag : Tagged f = true) (hone : ∀ i' f', F[i']? = some f' → Tagged f' = true → i' = i.val)
    (hfirst : ∀ i' < i.val, ∀ f', F[i']? = some f' → Listed f' = false)
    {echo : Finset (Party G)} (hecho : ∀ j ∈ f.sources H.l.task H.l.party, j ≠ H.l.party → j ∈ echo)
    (nm : wire.Name) (hnm : fieldTagName f = some (nameOf nm))
    (sv : List Usize) (hsv : sv.map (fun p => placeParty H.l.task p.val H.l.party) = f.sources H.l.task H.l.party)
    (hsp : ∀ k < sv.length, sv[k]!.val < (allParties H.l.task).length)
    (E T : ℕ → Slice U8)
    (hE : ∀ k : Usize, k.val < sv.length →
      (if (f matches .echo ..) then ld.entry i sv[k.val]! else ld.direct i k) = .ok (E k.val))
    (hT : ∀ k : Usize, k.val < sv.length → ld.tag i k = .ok (T k.val))
    {bad : Finset (Party G)} (hbad : Yields X.toTables (H.spoiled x) bad)
    (hsorted : (f.sources H.l.task H.l.party).Pairwise (· < ·)) :
    blameOf H echo bad = if (tagOks H nm sv E T).all id then none
      else some (placeParty H.l.task sv[((tagOks H nm sv E T).takeWhile id).length]!.val H.l.party) := by
  obtain ⟨hi, hfi'⟩ : ∃ hi : i.val < F.length, F[i.val] = f := by
    rcases List.getElem?_eq_some_iff.1 hfi with ⟨hi, e⟩; exact ⟨hi, e⟩
  have hm := bad_mem hld hpl hcut hpr i hfi htag hone hfirst nm hnm sv hsv hsp E T hE hT hbad
  have hsub : bad ⊆ echo.erase H.l.party := by
    intro j hj
    obtain ⟨k, hk, rfl, -⟩ := (hm j).1 hj
    have hmem := List.getElem_mem hk
    have hne := source_ne_party hld i.val hi hfi' htag hmem
    exact Finset.mem_erase.2 ⟨hne, hecho _ hmem hne⟩
  have hlen : (tagOks H nm sv E T).length = (f.sources H.l.task H.l.party).length := by
    simp [tagOks, ← hsv]
  unfold blameOf
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
  split_ifs with hall
  ·
    show bad.min = ⊤
    rw [Finset.min_eq_top, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨k, hk, -, hf⟩ := (hm j).1 hj
    rw [List.all_eq_true] at hall
    have := hall _ (List.getElem_mem (hlen ▸ hk))
    rw [getElem!_pos _ k (hlen ▸ hk)] at hf
    simp_all
  ·
    obtain ⟨hk0, h0, hbefore⟩ := takeWhile_first _ (by simpa using hall)
    set k0 := ((tagOks H nm sv E T).takeWhile id).length
    have hk0' : k0 < (f.sources H.l.task H.l.party).length := hlen ▸ hk0
    have hsvl : k0 < sv.length := by rw [← hsv, List.length_map] at hk0'; exact hk0'
    have hseat : placeParty H.l.task sv[k0]!.val H.l.party = (f.sources H.l.task H.l.party)[k0] := by
      have := congrArg (·[k0]?) hsv
      simp only [List.getElem?_map, List.getElem?_eq_getElem hsvl, List.getElem?_eq_getElem hk0', Option.map_some,
        Option.some.injEq] at this
      rw [getElem!_pos sv k0 hsvl]; exact this
    rw [hseat]
    have hin : (f.sources H.l.task H.l.party)[k0] ∈ bad :=
      (hm _).2 ⟨k0, hk0', rfl, by rw [getElem!_pos _ k0 hk0]; exact h0⟩
    apply le_antisymm (Finset.min_le hin)
    apply Finset.le_min
    intro j hj
    obtain ⟨k, hk, rfl, hf⟩ := (hm j).1 hj
    have hkk : k0 ≤ k := by
      by_contra hlt
      have := hbefore k (by omega)
      rw [this] at hf; exact absurd hf (by simp)
    rcases Nat.lt_or_eq_of_le hkk with hlt | heq
    · exact WithTop.coe_le_coe.2 (le_of_lt (List.pairwise_iff_getElem.1 hsorted k0 k hk0' hk hlt))
    · subst heq; exact le_rfl

theorem blame_none_iff (_hG : G.Ok) {H : Here G} (_hb : H.bare = false) {ld : Received} {kept : Bool}
    {common private' : Bytes} {F : List (MoulinMajority.Field G)} (hld : LandedAt ld H.l.task H.l.n kept F common private')
    (hpl : (allParties H.l.task)[ld.place.val]? = some H.l.party) {x : Cut G}
    (hcut : CutReads x H.l.task F common) (hpr : PrivReads x H.l.task H.l.party F private') (i : Usize) {f : MoulinMajority.Field G} (hfi : F[i.val]? = some f)
    (htag : Tagged f = true) (hone : ∀ i' f', F[i']? = some f' → Tagged f' = true → i' = i.val)
    (hfirst : ∀ i' < i.val, ∀ f', F[i']? = some f' → Listed f' = false)
    {echo : Finset (Party G)} (hecho : ∀ j ∈ f.sources H.l.task H.l.party, j ≠ H.l.party → j ∈ echo)
    (nm : wire.Name) (hnm : fieldTagName f = some (nameOf nm))
    (sv : List Usize) (hsv : sv.map (fun p => placeParty H.l.task p.val H.l.party) = f.sources H.l.task H.l.party)
    (hsp : ∀ k < sv.length, sv[k]!.val < (allParties H.l.task).length)
    (E T : ℕ → Slice U8)
    (hE : ∀ k : Usize, k.val < sv.length →
      (if (f matches .echo ..) then ld.entry i sv[k.val]! else ld.direct i k) = .ok (E k.val))
    (hT : ∀ k : Usize, k.val < sv.length → ld.tag i k = .ok (T k.val))
    {bad : Finset (Party G)} (hbad : Yields X.toTables (H.spoiled x) bad) :
    blameOf H echo bad = none ↔ (tagOks H nm sv E T).all id := by
  obtain ⟨hi, hfi'⟩ : ∃ hi : i.val < F.length, F[i.val] = f := by
    rcases List.getElem?_eq_some_iff.1 hfi with ⟨hi, e⟩; exact ⟨hi, e⟩
  have hm := bad_mem hld hpl hcut hpr i hfi htag hone hfirst nm hnm sv hsv hsp E T hE hT hbad
  have hsub : bad ⊆ echo.erase H.l.party := by
    intro j hj
    obtain ⟨k, hk, rfl, -⟩ := (hm j).1 hj
    have hmem := List.getElem_mem hk
    have hne := source_ne_party hld i.val hi hfi' htag hmem
    exact Finset.mem_erase.2 ⟨hne, hecho _ hmem hne⟩
  have hlen : (tagOks H nm sv E T).length = (f.sources H.l.task H.l.party).length := by
    simp [tagOks, ← hsv]
  unfold blameOf
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
  show bad.min = ⊤ ↔ _
  rw [Finset.min_eq_top, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    by_contra hf
    simp only [id, Bool.not_eq_true] at hf
    exact h _ ((hm _).2 ⟨k, hlen ▸ hk, rfl, by rw [getElem!_pos _ k hk]; exact hf⟩)
  · intro hall j hj
    obtain ⟨k, hk, -, hf⟩ := (hm j).1 hj
    rw [List.all_eq_true] at hall
    have := hall _ (List.getElem_mem (hlen ▸ hk))
    rw [getElem!_pos _ k (hlen ▸ hk)] at hf
    simp_all

theorem blame_none (H : Here G) (x : Cut G) {common private' : Bytes} (hcut : cutAt false H.l common private' = some x)
    (hno : ∀ f ∈ H.l.fields, Tagged f = true → f.sources H.l.task H.l.party = []) (echo : Finset (Party G))
    {bad : Finset (Party G)} (hbad : Yields X.toTables (H.spoiled x) bad) : blameOf H echo bad = none := by
  have hcut' : H.l.cut common private' = some x := by rw [← cutAt_false]; exact hcut
  have hb : bad = ∅ := by
    rw [spoiled_eq H x hbad, cut_ps hcut', Finset.eq_empty_iff_forall_notMem]
    intro j hj
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hj
    obtain ⟨p, ⟨hp, hsp⟩, -⟩ := hj
    have hk : p.1 ∈ keysOf H.l.task H.l.party H.l.fields := (List.of_mem_zip hp).1
    have hT : Tagged p.1.1 = true := by
      by_contra h; simp only [Bool.not_eq_true] at h; rw [spotTest_untagged H x p h] at hsp; exact absurd hsp (by simp)
    unfold keysOf at hk
    obtain ⟨g, hg, hq⟩ := List.mem_flatMap.1 hk
    obtain ⟨j', hj', he⟩ := List.mem_map.1 hq
    rw [← he] at hT
    rw [hno g hg hT] at hj'
    simp at hj'
  have he : (echo.erase H.l.party).filter (· ∈ bad) = ∅ := by
    rw [hb]; exact Finset.filter_false_of_mem fun _ _ h => (Finset.notMem_empty _ h)
  unfold blameOf
  rw [he]
  rfl
structure RoundOkS (H : Here G) (s : Stage) (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) : Prop where
  (reply : HasReply (H.staged step))
  (tagged : ((H.staged step).l.fields.filter Tagged).length ≤ 1)
  (listed : ((H.staged step).l.fields.filter fun f => Listed f && decide (H.l.party ∈ f.senders H.l.task)).length ≤ 1)
  (echoes : ∀ f ∈ (H.staged step).l.fields, Tagged f → ∀ j ∈ f.sources H.l.task H.l.party, j ≠ H.l.party → j ∈ echo)
  (listsPass : ListsPass X.toTables H b echo lists spread step)
  (shows : (s = .shows ∧ H.bare = false) ↔
    (H.l.task.attempts ≠ 0 ∧ H.l.n ≠ 0 ∧ H.l.runBelow.isLeft ∧ step ≠ .commit ∧ H.bare = false))
theorem RoundOk.weak {H : Here G} {s b echo lists spread step} (h : RoundOk H s b echo lists spread step) :
    RoundOkS H s b echo lists spread step :=
  ⟨h.reply, h.tagged, h.listed, fun f hf ht j m => h.echoes f hf ht j (sources_sub ht m), h.listsPass,
    by have := h.shows; cases step <;> simpa using this⟩
end Refine.MoulinMajorityFull
