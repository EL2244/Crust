import Refine.MoulinMajorityFull.Proof.LinkSendBad
import Refine.MoulinMajorityFull.Proof.LinkSendFourBase
import Refine.MoulinMajorityFull.Proof.LinkSendTrade
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} [X : MoulinMajority.Rust.Ext]
theorem trade_t4 {x : link.Link} {H : Here G} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s) (hb : H.bare = false)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {b : Message G} {echo : Finset (Party G)}
    {lists spread : Bool} {step : Step} (hF : RoundC X.toTables fs dt H b echo lists spread step)
    (hok : RoundOkS H s b echo lists spread step)
    (hn : ∀ f ∈ (H.staged step).l.fields, Tagged f = true → H.l.n ≠ 0)
    (hfirst : ∀ (i : ℕ) (f : MoulinMajority.Field G), (codeFields (H.staged step).l.fields)[i]? = some f → Tagged f = true →
      ∀ i' < i, ∀ f' : MoulinMajority.Field G, (codeFields (H.staged step).l.fields)[i']? = some f' → Listed f' = false)
    (hsorted : H.l.task.attempts ≠ 0 → ∀ f ∈ (H.staged step).l.fields, Tagged f = true →
      (f.sources H.l.task H.l.party).Pairwise (· < ·))
    (hkeys : ∀ f ∈ (H.staged step).l.fields, Tagged f = true → ∀ j ∈ f.sources H.l.task H.l.party, (H.keys j).length = 64)
    {ld : link.received.Received} {kept : Bool} {common private' : Bytes}
    (hld : LandedAt ld H.l.task H.l.n kept (codeFields (H.staged step).l.fields) common private') (hfs : ld.fields = fs)
    (hpl : ld.place = x.place) {cx : Cut G} (hcut : cutAt false (sentRun H b echo lists spread step).l common private' = some cx)
    {bad : Finset (Party G)} (hbad : Yields X.toTables ((sentRun H b echo lists spread step).spoiled cx) bad)
    (l' : link.line.Line) :
    ∃ y, ({ x with line := l' } : link.Link).trade_loop2 ld 0#usize = ok y ∧
      match blameOf (sentRun H b echo lists spread step) echo bad with
      | none => y = (.Ok ld, { x with line := l' })
      | some j => y.1 = .Err (.Failed .EchoTag) ∧ y.2 = (if H.l.task.attempts ≠ 0 then
          ({ x with line := (Line.leave l' (some (le 1 (H.l.task.number j))) : link.line.Line) } : link.Link)
          else { x with line := l' }) := by
  have hc := hx.group
  have hsm : Small H.l.task := f.small
  have hcr : CutReads cx H.l.task (codeFields (H.staged step).l.fields) common := cutReads_of hcut hF.cleared
  have hpr : PrivReads cx H.l.task H.l.party (codeFields (H.staged step).l.fields) private' := privReads_of hcut
  have htag1 : ((codeFields (H.staged step).l.fields).filter Tagged).length ≤ 1 := by
    rw [filter_codeFields _ fun _ => rfl]; exact hok.tagged
  have hnamed := hF.named
  have sub : ∀ {f}, f ∈ codeFields (H.staged step).l.fields → f ∈ (H.staged step).l.fields := fun m => (codeFields_sub _).subset m
  have back : ∀ {f}, f ∈ (H.staged step).l.fields → Tagged f = true → f ∈ codeFields (H.staged step).l.fields :=
    fun m z => mem_codeFields m fun _ e => by subst e; cases z
  set FL := codeFields (H.staged step).l.fields with hFL
  have hx' : LinkIs ({ x with line := l' } : link.Link) (H.staged step) s :=
    ⟨hx.group, hx.place, hx.keys, hx.sid, hx.digest, hx.round, hx.runs, hx.erased, hx.early, hx.seeds, hx.mode, hx.showing⟩
  obtain ⟨cnt, hcnt, hcv⟩ := spec_imp_exists (landed_count_at hld)
  obtain ⟨hp, hseat⟩ : ∃ hp : x.place.val < (allParties H.l.task).length, (allParties H.l.task)[x.place.val] = H.l.party := by
    have := hx.place
    unfold partyOfPlace at this
    exact List.getElem?_eq_some_iff.1 this
  have hfield : ∀ k : Usize, (hk : k.val < FL.length) → ∃ fl, ld.field k = ok fl ∧ FieldIs H.l.task H.l.n kept fl (FL[k.val]'hk) := by
    intro k hk
    obtain ⟨fl, hfl, -, hfi⟩ := spec_imp_exists (landed_field_at hld k hk)
    exact ⟨fl, hfl, hfi⟩
  by_cases hex : ∃ i0 : ℕ, ∃ f0 : MoulinMajority.Field G, FL[i0]? = some f0 ∧ Tagged f0 = true
  · obtain ⟨i0, f0, hi0, htag0⟩ := hex
    obtain ⟨hi0l, hf0e⟩ := List.getElem?_eq_some_iff.1 hi0
    have hone : ∀ i' f', FL[i']? = some f' → Tagged f' = true → i' = i0 := by
      intro i' f' h' ht'
      obtain ⟨hl', e'⟩ := List.getElem?_eq_some_iff.1 h'
      by_contra hne
      exact filter_le_one Tagged FL htag1 i' i0 hl' hi0l hne (e' ▸ ht') (hf0e ▸ htag0)
    have hothers : ∀ k : Usize, k.val < cnt.val → k.val ≠ i0 →
        ({ x with line := l' } : link.Link).test_tags ld k = ok (.Ok (), { x with line := l' }) := by
      intro k hk hne
      have hk' : k.val < FL.length := hcv ▸ hk
      obtain ⟨fl, hfl, hfi⟩ := hfield k hk'
      refine test_tags_untagged _ ld k fl hfl ?_
      have hT : Tagged (FL[k.val]'hk') = false := by
        by_contra h
        exact hne (hone _ _ (List.getElem?_eq_getElem hk') (by simpa using h))
      rw [(tagName_of_fieldIs hfi).1, hT]; rfl
    have hi0c : i0 < cnt.val := hcv ▸ hi0l
    set i0u : Usize := Usize.ofNatCore i0 (by scalar_tac) with hi0u
    have hi0v : i0u.val = i0 := by simp [hi0u]
    obtain ⟨fl0, hfl0, hfi0⟩ := hfield i0u (by rw [hi0v]; exact hi0l)
    have hfi0' : FieldIs H.l.task H.l.n kept fl0 f0 := by
      have e : (FL[i0u.val]'(by rw [hi0v]; exact hi0l)) = f0 := by simp only [hi0v]; exact hf0e
      exact e ▸ hfi0
    have hnm0 : tagNameOf (routeOf fl0) = some fl0.name := by rw [(tagName_of_fieldIs hfi0').1, htag0]; rfl
    have hunit : ∀ k : Usize, k.val = i0 → k = i0u := fun k hk => by
      apply UScalar.eq_of_val_eq; rw [hk, hi0v]
    by_cases hget : inTarget H.l.task fl0.to x.place.val
    ·
      have hn0 : H.l.n ≠ 0 := hn f0 (sub (hf0e ▸ List.getElem_mem hi0l)) htag0
      have hgetS : H.l.party ∈ targetParties H.l.task fl0.to := by rw [← hseat]; exact (inTarget_iff f.task _ hp).1 hget
      have hsrc := sources_of_gets f.task hfi0' htag0 hgetS
      obtain ⟨rg, hrg, hrg1, hrg2⟩ := spec_imp_exists (quorum_places_spec hc hsm fl0.from)
      obtain ⟨sv, hsv, hsvv⟩ := spec_imp_exists (link.others_spec rg x.place (by rw [hrg1, hrg2]; exact placesOf_le _ _))
      have hsvs : sv.val.map (fun p => placeParty H.l.task p.val H.l.party) = f0.sources H.l.task H.l.party := by
        have e1 : sv.val.map (fun p => placeParty H.l.task p.val H.l.party) =
            (sv.val.map (·.val)).map (fun q => placeParty H.l.task q H.l.party) := by simp [List.map_map, Function.comp_def]
        rw [e1, hsvv, hrg1, hrg2, testers_parties f.task fl0.from hp H.l.party, hsrc, hseat, hfi0'.1]
      have hsvl : sv.val.length = (f0.sources H.l.task H.l.party).length := by rw [← hsvs, List.length_map]
      have hsmem : ∀ k < sv.val.length, (placesOf H.l.task fl0.from).1 ≤ sv.val[k]!.val ∧
          sv.val[k]!.val < (placesOf H.l.task fl0.from).2 ∧ sv.val[k]!.val ≠ x.place.val := by
        intro k hk
        have hm : sv.val[k]!.val ∈ sv.val.map (·.val) := by
          rw [getElem!_pos sv.val k hk]; exact List.mem_map_of_mem (List.getElem_mem hk)
        rw [hsvv, LinkMath.mem_othersUpTo, hrg1, hrg2] at hm
        have := placesOf_le H.l.task fl0.from
        exact ⟨hm.1, by omega, hm.2.2⟩
      have hsseat : ∀ k (hk : k < sv.val.length), placeParty H.l.task sv.val[k]!.val H.l.party =
          (f0.sources H.l.task H.l.party)[k]'(hsvl ▸ hk) := by
        intro k hk
        have := congrArg (·[k]?) hsvs
        simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hsvl ▸ hk), Option.map_some,
          Option.some.injEq] at this
        rw [getElem!_pos sv.val k hk]; exact this
      have hlen64 := placesOf_le_length H.l.task fl0.from
      have hs : ∀ k < sv.val.length, sv.val[k]!.val < (allParties H.l.task).length ∧ sv.val[k]!.val ≠ x.place.val ∧
          (H.keys (placeParty H.l.task sv.val[k]!.val H.l.party)).length = 64 := by
        intro k hk
        obtain ⟨a1, a2, a3⟩ := hsmem k hk
        refine ⟨by omega, a3, ?_⟩
        rw [hsseat k hk]
        exact hkeys f0 (sub (hf0e ▸ List.getElem_mem hi0l)) htag0 _ (List.getElem_mem _)
      have hcf := hcr.fits
      have hpf := hpr.fits
      have hj : (allParties H.l.task)[ld.place.val]? = some H.l.party := by rw [hpl, List.getElem?_eq_getElem hp, hseat]
      have hiu : i0u.val < FL.length := by rw [hi0v]; exact hi0l
      have hFi : FL[i0u.val]'hiu = f0 := by simp only [hi0v]; exact hf0e
      have hsl : ∀ k : Usize, k.val < sv.val.length → k.val < ((FL[i0u.val]'hiu).sources H.l.task H.l.party).length := by
        intro k hk; rw [hFi, ← hsvl]; exact hk
      have hldf : ld.fields.val[i0u.val]'(hld.fields.length_eq ▸ hiu) = fl0 := by
        obtain ⟨r, hr, hr1, -⟩ := spec_imp_exists (landed_field_at hld i0u hiu)
        rw [hfl0, ok.injEq] at hr; subst hr; exact hr1.symm
      have hside : (sideParties H.l.task fl0.from).length = (placesOf H.l.task fl0.from).2 - (placesOf H.l.task fl0.from).1 := by
        rw [← placesOf_parties]; have := placesOf_le_length H.l.task fl0.from; simp [allParties] at this ⊢; omega
      have hshape : (∃ w a b f m, (FL[i0u.val]'hiu) = .echo w a b f m) ∨ ∃ w y, (FL[i0u.val]'hiu) = .batched w y := by
        rw [hFi]
        cases f0 with
        | echo w a b f m => exact Or.inl ⟨w, a, b, f, m, rfl⟩
        | batched w y => exact Or.inr ⟨w, y, rfl⟩
        | _ => simp [Tagged] at htag0
      set Fe : Usize → Result (Slice U8) := fun k =>
        if (routeOf fl0 matches .Echo _) then ld.entry i0u sv.val[k.val]! else ld.direct i0u k with hFe
      have hE : ∀ k : Usize, k.val < sv.val.length → Fe k = ok (pickAt Fe k.val) := by
        intro k hk
        obtain ⟨e, he⟩ : ∃ e, Fe k = ok e := by
          rcases hshape with ⟨w, a, b', f', m, hw⟩ | ⟨w, y, hw⟩
          · have hk2 : fl0.kind.val = 2 := by have h := hfi0; rw [hw] at h; exact h.2.2.1
            have hr : routeOf fl0 = .Echo fl0.name := by rw [routeOf_kind hk2 (by decide)]; rfl
            simp only [hFe, hr, ↓reduceIte]
            obtain ⟨a1, a2, a3⟩ := hsmem k hk
            have hkps : sv.val[k.val]!.val - (placesOf H.l.task fl0.from).1 < ((FL[i0u.val]'hiu).senders H.l.task).length := by
              rw [hFi, ← hfi0'.1, hside]; omega
            obtain ⟨s, hs', -⟩ := spec_imp_exists (landed_entry_at hld hcf i0u hiu (Or.inr ⟨w, a, b', f', m, hw⟩)
              _ hkps sv.val[k.val]! (by rw [hldf]; omega))
            exact ⟨s, hs'⟩
          · have hk8 : fl0.kind.val = 8 := by have h := hfi0; rw [hw] at h; exact h.2.2.1
            have e8 : fl0.kind = 8#u32 := by scalar_tac
            have hr : routeOf fl0 = .Spread fl0.name := by unfold routeOf; rw [e8]; rfl
            simp only [hFe, hr, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨s, hs', -⟩ := spec_imp_exists (landed_received_spec ⟨hld, no_eleven hld.fields (.inl (by have h := hfi0; rw [hw] at h; exact h.2.2.2.2.2.2.2.2))⟩ hj hpf i0u hiu (Or.inr (Or.inr ⟨w, y, hw⟩)) k (hsl k hk))
            exact ⟨s, hs'⟩
        exact pickAt_eq Fe k he
      set Ft : Usize → Result (Slice U8) := fun k => ld.tag i0u k with hFt
      have hT : ∀ k : Usize, k.val < sv.val.length → Ft k = ok (pickAt Ft k.val) := by
        intro k hk
        obtain ⟨s, hs', -⟩ := spec_imp_exists (landed_tag_at hld hj hpf i0u hiu hshape k (hsl k hk))
        exact pickAt_eq Ft k hs'
      set Fp : ℕ → Result U8 := fun k => x.quorum.val.point sv.val[k]! with hFp
      have hP : ∀ k < sv.val.length, Fp k = ok (pickN Fp k) := by
        intro k hk
        obtain ⟨r, hr, -⟩ := spec_imp_exists (quorum_point_spec f.ok f.points hc sv.val[k]! (hs k hk).1)
        exact pickN_eq Fp k hr
      have hnm : Rust.bytes fl0.named.val = (H.staged step).l.picks := by
        subst hfs
        rw [← hldf]
        exact hnamed i0u.val _ f0 (hi0v ▸ hi0) (by cases f0 <;> first | rfl | cases htag0)
      obtain ⟨y0, hy0, hA, hB⟩ := spec_imp_exists (link.Link.test_tags_spec (x := ({ x with line := l' } : link.Link)) (H := H.staged step) f hx'
        (by simp [hb]) hn0 ld i0u fl0 hfl0 hnm (H.staged_picks step) rg hrg sv hsv (pickAt Fe) (pickAt Ft) (pickN Fp) hs hE hT hP)
      set L := tagOks (H.staged step) fl0.name sv.val (pickAt Fe) (pickAt Ft) with hL
      have hr0 : y0.1 = .Ok () → y0.2 = { x with line := l' } := by
        intro h1
        by_cases hall : L.all id = true
        · rw [hB (fun nm hnm _ => by rw [hnm0] at hnm; cases hnm; exact hall)]
        · have := (hA fl0.name hnm0 hget (by simpa using hall)).1
          rw [h1] at this; cases this
      obtain ⟨y, hy, hyv⟩ := spec_imp_exists (link.Link.trade_loop2_spec ({ x with line := l' } : link.Link) ld cnt hcnt
        i0 hothers y0.1 y0.2 (fun k hk _ => by rw [hunit k hk]; exact hy0) hr0)
      refine ⟨y, hy, ?_⟩
      rw [if_pos hi0c] at hyv
      have hfi0s : FL[i0u.val]? = some f0 := by rw [hi0v]; exact hi0
      have hone' : ∀ i' f', FL[i']? = some f' → Tagged f' = true →
          i' = i0u.val := by
        intro i' f' h' ht'; rw [hi0v]; exact hone i' f' h' ht'
      have hfirst' : ∀ i' < i0u.val, ∀ f', FL[i']? = some f' → Listed f' = false := by
        intro i' hi' f' h'; rw [hi0v] at hi'; exact hfirst i0 f0 hi0 htag0 i' hi' f' h'
      have hecho : ∀ j ∈ f0.sources H.l.task H.l.party, j ≠ H.l.party → j ∈ echo :=
        hok.echoes f0 (sub (hf0e ▸ List.getElem_mem hi0l)) htag0
      have hnmf : fieldTagName f0 = some (nameOf fl0.name) := (tagName_of_fieldIs hfi0').2 htag0
      have hEf : ∀ k : Usize, k.val < sv.val.length →
          (if (f0 matches .echo ..) then ld.entry i0u sv.val[k.val]! else ld.direct i0u k) = .ok (pickAt Fe k.val) := by
        intro k hk
        rcases hshape with ⟨w, a, b', f', m, hw⟩ | ⟨w, y, hw⟩
        · have hk2 : fl0.kind.val = 2 := by have h := hfi0; rw [hw] at h; exact h.2.2.1
          have hr : routeOf fl0 = .Echo fl0.name := by rw [routeOf_kind hk2 (by decide)]; rfl
          have h1 : Fe k = ld.entry i0u sv.val[k.val]! := by simp only [hFe, hr, ↓reduceIte]
          have e0 : f0 = .echo w a b' f' m := hFi.symm.trans hw
          rw [← h1]
          have := hE k hk
          simp only [e0]
          exact this
        · have hk8 : fl0.kind.val = 8 := by have h := hfi0; rw [hw] at h; exact h.2.2.1
          have e8 : fl0.kind = 8#u32 := by scalar_tac
          have hr : routeOf fl0 = .Spread fl0.name := by unfold routeOf; rw [e8]; rfl
          have h1 : Fe k = ld.direct i0u k := by simp only [hFe, hr, Bool.false_eq_true, ↓reduceIte]
          have e0 : f0 = .batched w y := hFi.symm.trans hw
          rw [← h1]
          have := hE k hk
          simp only [e0]
          exact this
      have hnone := blame_none_iff f.ok hb (H := sentRun H b echo lists spread step) hld hj hcr hpr i0u hfi0s htag0 hone'
        hfirst' hecho fl0.name hnmf sv.val hsvs (fun k hk => (hs k hk).1) (pickAt Fe) (pickAt Ft) hEf hT hbad
      by_cases hall : L.all id = true
      ·
        have hbl : blameOf (sentRun H b echo lists spread step) echo bad = none := hnone.2 hall
        have hy0' : y0 = (.Ok (), { x with line := l' }) := hB (fun nm hnm _ => by rw [hnm0] at hnm; cases hnm; exact hall)
        rw [hbl]
        rw [hy0'] at hyv
        simpa using hyv
      ·
        have hall' : L.all id = false := by simpa using hall
        obtain ⟨hA1, hA2⟩ := hA fl0.name hnm0 hget hall'
        obtain ⟨j, hj'⟩ : ∃ j, blameOf (sentRun H b echo lists spread step) echo bad = some j := by
          cases h : blameOf (sentRun H b echo lists spread step) echo bad with
          | none => exact absurd (hnone.1 h) hall
          | some j => exact ⟨j, rfl⟩
        rw [hj']
        rw [hA1] at hyv
        refine ⟨by rw [hyv], ?_⟩
        rw [hyv]
        show y0.2 = _
        rw [hA2]
        have hkind : (x.quorum.val.kind = .Batch ∨ x.quorum.val.kind = .Packed) ↔ H.l.task.attempts ≠ 0 := by
          rw [hc.kind]
          have ht := f.task
          cases ht' : H.l.task with
          | keygen ρ => simp [kindOf, Task.attempts]
          | batch S key K =>
            rw [ht'] at ht
            have := ht.2.2.2.1
            refine iff_of_true (by simp only [kindOf]; split <;> simp) (by simp only [Task.attempts]; omega)
          | reshare S k ρ => simp [kindOf, Task.attempts]
        by_cases htr : H.l.task.attempts ≠ 0
        · have hkb := hkind.2 htr
          have hbe := blame_eq f.ok hb (H := sentRun H b echo lists spread step) hld hj hcr hpr i0u hfi0s htag0 hone' hfirst'
            hecho fl0.name hnmf sv.val hsvs (fun k hk => (hs k hk).1) (pickAt Fe) (pickAt Ft) hEf hT hbad
            (hsorted htr f0 (sub (hf0e ▸ List.getElem_mem hi0l)) htag0)
          have hLeq : tagOks (sentRun H b echo lists spread step) fl0.name sv.val (pickAt Fe) (pickAt Ft) = L := rfl
          rw [hLeq, hj', if_neg hall] at hbe
          obtain rfl := Option.some.inj hbe
          obtain ⟨hk0, -, -⟩ := takeWhile_first L hall'
          have hLl : L.length = sv.val.length := by simp [hL, tagOks]
          set k0 := (L.takeWhile id).length with hk0d
          have hk0' : k0 < sv.val.length := hLl ▸ hk0
          obtain ⟨r, hr, hrv⟩ := spec_imp_exists (quorum_point_spec f.ok f.points hc sv.val[k0]! (hs k0 hk0').1)
          have hPk : pickN Fp k0 = r := by
            have h1 := hP k0 hk0'
            have h2 : Fp k0 = ok r := hr
            rw [h2, ok.injEq] at h1; exact h1.symm
          have hnew : H.l.task.receivers = ∅ := by
            cases ht' : H.l.task with
            | batch S key K => simp [Task.receivers]
            | keygen ρ => rw [ht'] at htr; simp [Task.attempts] at htr
            | reshare S k ρ => rw [ht'] at htr; simp [Task.attempts] at htr
          have hpt := (point_le f.ok ((allParties H.l.task)[sv.val[k0]!.val]'(hs k0 hk0').1)).2
          simp only [hkb, if_true, ne_eq, htr, not_false_eq_true]
          congr 2
          have hps : placeParty (sentRun H b echo lists spread step).l.task sv.val[k0]!.val (sentRun H b echo lists spread step).l.party =
              (allParties H.l.task)[sv.val[k0]!.val]'(hs k0 hk0').1 := placeParty_eq _ (hs k0 hk0').1
          rw [hPk, hps]
          simp only [Task.number, hnew, Finset.notMem_empty, if_false, le, List.range_one, List.map_cons, List.map_nil,
            pow_zero, Nat.div_one]
          congr 1
          refine congrArg (fun a => [a]) ?_
          apply Fin.ext
          simp only [Rust.byte, Fin.val_ofNat, ← hrv]
          omega
        · have hkb : ¬ (x.quorum.val.kind = .Batch ∨ x.quorum.val.kind = .Packed) := fun h => htr (hkind.1 h)
          simp only [hkb, if_false, htr]
    ·
      have hpass : ({ x with line := l' } : link.Link).test_tags ld i0u = ok (.Ok (), { x with line := l' }) :=
        test_tags_ungot ({ x with line := l' } : link.Link) hc hsm ld i0u fl0 hfl0 fl0.name hnm0 hget
      obtain ⟨y, hy, hyv⟩ := spec_imp_exists (link.Link.trade_loop2_spec ({ x with line := l' } : link.Link) ld cnt hcnt
        i0 hothers (.Ok ()) { x with line := l' } (fun k hk _ => by rw [hunit k hk]; exact hpass) (fun _ => rfl))
      refine ⟨y, hy, ?_⟩
      have hbl : blameOf (sentRun H b echo lists spread step) echo bad = none := by
        refine blame_none _ cx hcut (fun f1 hf1 ht1 => ?_) echo hbad
        obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem (back hf1 ht1)
        have e1 : i1 = i0 := hone i1 _ (List.getElem?_eq_getElem hi1) ht1
        subst e1
        show Field.sources H.l.task H.l.party FL[i1] = []
        rw [hf0e]
        refine sources_ungot hfi0' htag0 fun hm => hget ?_
        rw [inTarget_iff f.task _ hp, hseat]
        exact hm
      rw [hbl]
      simpa using hyv
  ·
    have hnone : ∀ k : Usize, k.val < cnt.val → ({ x with line := l' } : link.Link).test_tags ld k = ok (.Ok (), { x with line := l' }) := by
      intro k hk
      have hk' : k.val < FL.length := hcv ▸ hk
      obtain ⟨fl, hfl, hfi⟩ := hfield k hk'
      refine test_tags_untagged _ ld k fl hfl ?_
      have hT : Tagged FL[k.val] = false := by
        by_contra h
        exact hex ⟨k.val, _, List.getElem?_eq_getElem hk', by simpa using h⟩
      rw [(tagName_of_fieldIs hfi).1, hT]; rfl
    obtain ⟨y, hy, hyv⟩ := spec_imp_exists (link.Link.trade_loop2_spec ({ x with line := l' } : link.Link) ld cnt hcnt
      cnt.val (fun k hk _ => hnone k hk) (.Ok ()) { x with line := l' } (fun k hk hk' => by omega) (fun _ => rfl))
    refine ⟨y, hy, ?_⟩
    have hbl : blameOf (sentRun H b echo lists spread step) echo bad = none :=
      blame_none _ cx hcut (fun f0 hf0 ht0 => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (back hf0 ht0)
        exact absurd ⟨i, _, List.getElem?_eq_getElem hi, ht0⟩ hex) echo hbad
    rw [hbl]
    simpa using hyv
end Refine.MoulinMajorityFull
