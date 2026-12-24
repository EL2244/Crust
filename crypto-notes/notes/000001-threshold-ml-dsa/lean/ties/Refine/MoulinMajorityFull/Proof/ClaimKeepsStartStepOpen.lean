import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartStep
import Refine.MoulinMajorityFull.Proof.StartJoin
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
open Refine.MoulinMajorityFull.Msg (runW runW_bind runW_pure)
variable {G : Setup} {β : Type}

theorem encFold_kems_prefix (k : Kit G) (ch : Pick) (s : Wires G) (xs : List (Party G)) (sf : Safe G) (rg : KemState G) (f : Feed) :
    sf.kems <+: (encFold k ch s xs (sf, rg, f)).2.1.kems := by
  induction xs generalizing sf rg f with
  | nil => exact List.prefix_refl _
  | cons i xs ih =>
    simp only [encFold]
    refine List.IsPrefix.trans ?_ (ih _ _ _)
    exact List.prefix_append _ _

theorem encFold_seeds (k : Kit G) (ch : Pick) (s : Wires G) (xs : List (Party G)) (sf : Safe G) (rg : KemState G) (f : Feed) :
    (encFold k ch s xs (sf, rg, f)).2.2.1.1 = rg.1 := by
  induction xs generalizing sf rg f with
  | nil => rfl
  | cons i xs ih =>
    simp only [encFold]
    rw [ih]
    split_ifs <;> rfl

theorem encFold_ring (k : Kit G) (ch : Pick) (s : Wires G) (xs : List (Party G)) (sf : Safe G) (rg : KemState G) (f : Feed) :
    ∃ L, (encFold k ch s xs (sf, rg, f)).2.2.1.2 = rg.2 ++ L ∧ L.length = (xs.filter (· ∉ G.corrupt)).length := by
  induction xs generalizing sf rg f with
  | nil => exact ⟨[], by simp [encFold], rfl⟩
  | cons i xs ih =>
    simp only [encFold]
    by_cases hC : i ∈ G.corrupt
    · simp only [if_pos hC]
      obtain ⟨L, e, hl⟩ := ih _ rg f
      exact ⟨L, e, by simp [List.filter_cons, hC, hl]⟩
    · simp only [if_neg hC]
      obtain ⟨L, e, hl⟩ := ih _ _ _
      exact ⟨_ :: L, by rw [e, List.append_assoc]; rfl, by simp [List.filter_cons, hC, hl]⟩

theorem start_open (k : Kit G) (X : Tables) (ch : Pick) {s : OnState G} {j : Party G} {data : Bytes}
    {parts : List Bytes} {t : MoulinMajority.Task G} {keys : Party G → ℕ} (hT : testsOf X s.1.1 j data = some (parts, t, keys)) {d : Duty G}
    (hO : OpensAt k s j t keys d) (rest : Last (PrepResult G) → Run G β) (h : Host) (f : Feed)
    (hH : HostAt k (if t.attempts = 0 then 0 else 2) h j (s.1.2.2, s.2) f) (hG : G.Ok) (hf : f.u.length = 3)
    (hcalls : h.calls + 5 < 2 ^ 64)
    (hg1' : h.Gives) (hg2' : t.attempts = 0 → h.fresh.2.Gives) (hk' : ∀ i ∈ openTargets t j, k.K.key (d.hostKey i)) :
    ∃ a kk L, next X (((startRun k.K d rest).run (Here.begin j t parts)).run) ⟨[], some h, [], none, none, false⟩ =
        .wait (some a) kk L ∧ L.host = some (if t.attempts = 0 then (h.aim 0).fresh.2.fresh.2 else (h.aim 2).fresh.2) ∧
      (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).1 = some a ∧
      Grows s (joined (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).2.1) ∧
      (joined (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).2.1).1.2.2.1.runs = s.1.2.2.1.runs ++ [firstRun t j] ∧
      (∃ L, (joined (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).2.1).2.2.2 = s.2.2.2 ++ L ∧
        L.length = ((openTargets t j).filter (· ∉ G.corrupt)).length) ∧
      (joined (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).2.1).2.1.pk = s.2.1.pk := by
  have e0 : wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f =
      (let y := runW k X ch (act k (.start j data)) s.1.1 (s.1.2.2, s.2) f; (y.1.1, (y.1.2, y.2.1), y.2.2)) := rfl
  have e1 : act k (.start j data) = MoulinMajority.startRun k j data := rfl
  have e2 : runW k X ch (MoulinMajority.startRun k j data) s.1.1 (s.1.2.2, s.2) f =
      runW k X ch (openWith s.1.1 j data (openRest k s.1.1 j)) s.1.1 (s.1.2.2, s.2) f := by
    rw [opening_eq, runW_bind]
    rfl
  rw [e0, e1, e2, open_tests, hT]
  simp only
  obtain ⟨x1, x2, us, fi, rfl⟩ : ∃ x1 x2 us fi, f = ⟨x1 :: x2 :: us, fi⟩ := by
    obtain ⟨fu, fi⟩ := f
    match fu, hf with
    | x1 :: x2 :: us, _ => exact ⟨x1, x2, us, fi, rfl⟩
  obtain ⟨⟨sw, su, sz⟩, ⟨sf, rg⟩⟩ := s
  simp only at hT hO hH ⊢
  let L0 : Line := ⟨[], some h, [], none, none, false⟩
  obtain ⟨ha, ea⟩ : ∃ ha, ha = h.aim (if t.attempts = 0 then 0 else 2) := ⟨_, rfl⟩
  have ha2 : t.attempts = 0 → ha.fresh.2.aim 1 = ha.fresh.2 := fun ht => by rw [ea, if_pos ht]; exact StartAim.second h
  have hac : ha.calls = upTo (if t.attempts = 0 then 0 else 2) h.calls := by rw [ea]; exact StartAim.calls h _ (by omega)
  have hale : ha.calls ≤ h.calls + 3 := hac ▸ StartAim.up_le _ _
  have hat : ha.tape = h.tape := by rw [ea]; rfl
  have hah : ha.hedge = h.hedge := by rw [ea]; rfl
  replace hg1' : ha.Gives := by rw [ea]; exact hg1'
  replace hg2' : t.attempts = 0 → ha.fresh.2.Gives := fun ht => by rw [ea]; exact (StartAim.gives2 h _).2 (hg2' ht)
  by_cases hg1 : ha.Gives
  · let y1 : Bytes := encode [List.ofFn (ha.tape 0), ha.hedge, MoulinMajority.le 8 ha.calls]
    let L1 : Line := { L0 with host := some ha.fresh.2, made := [.fresh (some y1)] }
    have h1 : L0.fresh (if t.attempts = 0 then 0 else 2) = (some (.fresh (some y1)), L1) := by
      rw [line_fresh_host L0 h rfl rfl rfl, ← ea, fresh_some ha hg1]
      rfl
    have hkey : ∀ i ∈ openTargets t j, d.hostKey i = committeeKey sw i := hO.hostKey
    by_cases hk : ∀ i ∈ openTargets t j, k.K.key (d.hostKey i)
    · by_cases hks : t.attempts = 0 ∧ ¬ ha.fresh.2.Gives
      · obtain ⟨ht, hg2⟩ := hks
        let L2 : Line := { L1 with host := some ha.fresh.2.fresh.2, made := L1.made ++ [.fresh none] }
        have h2 : L1.fresh 1 = (some (.fresh none), L2) := by
          rw [line_fresh_host L1 ha.fresh.2 rfl rfl rfl, ha2 ht, fresh_none _ hg2]
        have hn : next X (Run.prog (startRun k.K d rest) (Here.begin j t parts)) L0 = .done (.error .source) L2 := by
          unfold startRun
          rw [next_run_bind, (setup_source2 X k.K d (Here.begin j t parts) L0 L1 L2 y1 h1 ht h2 hk).2]
        exact absurd (hg2' ht) hg2
      · have hg2 : t.attempts = 0 → ha.fresh.2.Gives := fun ht => by by_contra hn; exact hks ⟨ht, hn⟩
        let h' := ha.fresh.2
        let y2 : Bytes := encode [List.ofFn (h'.tape 0), h'.hedge, MoulinMajority.le 8 h'.calls]
        let L2 : Line := { L1 with host := some h'.fresh.2, made := L1.made ++ [.fresh (some y2)] }
        have h2 : t.attempts = 0 → L1.fresh 1 = (some (.fresh (some y2)), L2) := fun ht => by
          rw [line_fresh_host L1 h' rfl rfl rfl, show h'.aim 1 = h' from ha2 ht, fresh_some _ (hg2 ht)]
        let Lend : Line := if t.attempts = 0 then L2 else L1
        have hkw : ∀ i ∈ openTargets t j, k.K.key (committeeKey sw i) := fun i hi => by rw [← hkey i hi]; exact hk i hi
        have hw := openRest_run k X ch sw sz sf rg x1 x2 us fi j t parts keys hO.core hkw hO.pos hO.room
          (fun i hi hC => (hO.honest i hi hC).2)
        rw [hw]
        have hx1 : x1 = ha.tape 0 := by have := hH.reads 0 (by simp); rw [hat]; simpa using this
        have hx2 : x2 = ha.tape 1 := by have := hH.reads 1 (by simp); rw [hat]; simpa using this
        have hhedge : sf.hedge = (ha.hedge, ha.calls) := by rw [hah, hac]; exact hH.hedge
        have hu1 : (sourced X sf x1).u = X.source y1 := by
          simp only [sourced, Tables.source, y1]
          rw [Msg.call_g X _ label_source, hx1, hhedge]
        have hh' : h' = { ha with calls := ha.calls + 1, tape := fun n => ha.tape (n + 1), lasts := ha.lasts - 1 } := by
          show ha.fresh.2 = _
          rw [fresh_snd ha hg1, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨hp, hsu, hsn, hsh, hspk, hspr⟩ := encFold_safe k ch sw (openTargets t j) (sourced X sf x1) rg ⟨x2 :: us, fi⟩
        have hu2 : t.attempts = 0 → (sourced X (encFold k ch sw (openTargets t j) (sourced X sf x1, rg, ⟨x2 :: us, fi⟩)).2.1 x2).u = X.source y2 := by
          intro ht
          have su : ∀ (sf' : Safe G) (x : Sixty'), (sourced X sf' x).u = X.fn (.g (label "source") (encode [List.ofFn x, sf'.hedge.1, MoulinMajority.le 8 sf'.hedge.2])) := fun _ _ => rfl
          have sh : ∀ (sf' : Safe G) (x : Sixty'), (sourced X sf' x).hedge = (sf'.hedge.1, sf'.hedge.2 + 1) := fun _ _ => rfl
          rw [su, hsh, sh, hhedge]
          simp only [Tables.source, y2]
          rw [Msg.call_g X _ label_source, hh', hx2]
        let e := encFold k ch sw (openTargets t j) (sourced X sf x1, rg, ⟨x2 :: us, fi⟩)
        let sf2 : Safe G := if t.attempts = 0 then sourced X e.2.1 x2 else e.2.1
        let eL := (openTargets t j).foldl (fun (acc : List (Party G × Bytes × Coins) × ℕ) i =>
          (acc.1 ++ [(i, (k.K.enc (d.hostKey i) (fix 32 ((X.source y1).read acc.2 32))).1,
            (k.K.enc (d.hostKey i) (fix 32 ((X.source y1).read acc.2 32))).2)], acc.2 + 32)) ([], 0)
        have heL := setupFold k.K d.hostKey (X.source y1) (openTargets t j) [] 0
        have hsp : (sourced X sf x1).pos = 0 := rfl
        have hsf2u : sf2.u = if t.attempts = 0 then X.source y2 else X.source y1 := by
          by_cases ht : t.attempts = 0
          · simp only [sf2, if_pos ht]; exact hu2 ht
          · simp only [sf2, if_neg ht]; rw [hsu, hu1]
        have hsf2pos : sf2.pos = if t.attempts = 0 then 0 else eL.2 := by
          by_cases ht : t.attempts = 0
          · simp only [sf2, if_pos ht]; rfl
          · simp only [sf2, if_neg ht]; rw [hp, hsp]; simp only [eL, heL]
        let o := openOut k X ch sw sz sf rg x1 x2 us fi j t parts keys
        let H1 := setupH k.K d (Here.begin j t parts) (X.source y1) (X.source y2)
        have hnonce : o.1.nonce = H1.l.nonce := by
          show sf2.u.read sf2.pos 64 = _
          rw [hsf2u, hsf2pos]
          by_cases ht : t.attempts = 0
          · simp only [if_pos ht]; simp only [H1, setupH, Here.begin, ht, if_true]
          · simp only [if_neg ht]; simp only [H1, setupH, Here.begin, ht, if_false]; rfl
        have hS : Same o.1 H1.l := ⟨rfl, rfl, rfl, hnonce, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hk' : ∀ i ∈ openTargets t j, d.hostKey i = encKey k sw (sourced X sf x1) i := by
          intro i hi
          rw [hkey i hi]
          by_cases hC : i ∈ G.corrupt
          · simp [encKey, hC]
          · simp only [encKey, if_neg hC]; exact (hO.honest i hi hC).1
        have hL : eL.1 = (openTargets t j).mapIdx (fun c i => (i, (k.K.enc (d.hostKey i) (fix 32 ((sourced X sf x1).u.read ((sourced X sf x1).pos + 32 * c) 32))).1,
            (k.K.enc (d.hostKey i) (fix 32 ((sourced X sf x1).u.read ((sourced X sf x1).pos + 32 * c) 32))).2)) := by
          rw [hu1, hsp]; simp only [eL, heL, List.nil_append, Nat.zero_add]
        have hsa := fun j' => sent_agree k ch sw (openTargets t j) (sourced X sf x1) rg ⟨x2 :: us, fi⟩ d.hostKey hk' j'
        have hsent : ∀ j', (o.1.sent j').1 = (H1.sent j').1 := by
          intro j'
          show ((e.1.lookup j').getD ([], 0)).1 = (((eL.1.find? (·.1 = j')).map (fun x => (x.2.1, x.2.2))).getD ([], 0)).1
          rw [hL]; exact (hsa j').1
        have hseeds : o.1.seeds.map (o.2.2.1.2.1.names.getD · []) = H1.seeds := by
          show ((List.range (if j ∈ t.rounders then t.candidates else 0)).map (sf2.names.length + ·)).map
              ((seeded { sf2 with pos := sf2.pos + 64 } (if j ∈ t.rounders then t.candidates else 0)).names.getD · []) = _
          simp only [seeded, List.map_map]
          have hr : ∀ c ∈ List.range (if j ∈ t.rounders then t.candidates else 0),
              ((fun x => (sf2.names ++ (List.range (if j ∈ t.rounders then t.candidates else 0)).map
                fun c => sf2.u.read (sf2.pos + 64 + 64 * c) 64).getD x []) ∘ (sf2.names.length + ·)) c =
              sf2.u.read (sf2.pos + 64 + 64 * c) 64 := by
            intro c hc
            simp only [Function.comp, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range (List.mem_range.1 hc), Option.map_some, Option.getD_some]
          rw [List.map_congr_left hr, hsf2u, hsf2pos]
          by_cases ht : t.attempts = 0
          · simp only [if_pos ht]; simp only [H1, setupH, Here.begin, ht, if_true]; rfl
          · simp only [if_neg ht]; simp only [H1, setupH, Here.begin, ht, if_false]; rfl
        obtain ⟨a, hwm, hlm⟩ := Msg.alike_message (k := k) (X := X) (ch := ch) (w := o.2.1) (b := o.2.2.1) (f := o.2.2.2)
          (L := Lend) o.1 H1 hS rfl hsent hseeds (fun hn => absurd hn (by show (0 : ℕ) ≠ 1; decide))
          (fun _ _ _ hn => absurd hn (by show ¬ (2 ≤ 0); omega))
          (fun fd hfd _ htg => absurd htg (Msg.tags_first t fd (List.mem_append_left _ hfd))) {}
        have hLp : Lend.past = [] := by simp only [Lend]; split <;> rfl
        have hm : EndsP X (H1.message {}) Lend (.ok a) Lend := ⟨hlm, next_of_exec X _ Lend _ Lend hLp hlm⟩
        have hnl : H1.l.fields.any (fun | .echo w _ to' .. => decide (H1.l.party ∉ to' ∧ (H1.l.task.slots = 0 ∨ w = "locked")) | .toCoordinator .. => decide (H1.l.attempts ≠ 0) | _ => false) = false := by
          rw [List.any_eq_false]
          intro fd hfd
          obtain ⟨he, htold⟩ := first_fields t fd hfd
          cases fd with
          | echo n by' to' f more => exact absurd rfl (he n by' to' f more)
          | toCoordinator by' f => exact absurd rfl (htold by' f)
          | _ => simp
        have hnext := local_start X k.K d rest j t parts L0 L1 L2 y1 y2 h1 h2 hk a hm hnl

        have hj : j ∈ t.partyList ++ t.receiverList := by
          have := hO.core.2.1
          simp only [Finset.mem_sdiff, Finset.mem_union] at this
          simp only [Task.partyList, Task.receiverList, List.mem_append, Finset.mem_sort]; exact this.1
        have hsends : H1.Sends := ⟨.nonces, first_nonces t, hj⟩
        have hkems : o.2.2.1.2.1.kems = e.2.1.kems := by
          show (seeded { sf2 with pos := sf2.pos + 64 } _).kems = e.2.1.kems
          simp only [seeded, sf2]; split_ifs <;> rfl
        have hpairs : o.2.2.1.2.1.pairs = sf.pairs := by
          show (seeded { sf2 with pos := sf2.pos + 64 } _).pairs = sf.pairs
          simp only [seeded, sf2]; split_ifs <;> exact hspr
        have hnames : sf2.names = sf.names := by
          simp only [sf2]; split_ifs <;> exact hsn
        rw [if_pos hsends] at hnext
        refine ⟨a, _, _, hnext, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · by_cases ht : t.attempts = 0
          · rw [if_pos ht] at ea; rw [if_pos ht, if_pos ht, ← ea]
          · rw [if_neg ht] at ea; rw [if_neg ht, if_neg ht, ← ea]
        · show (runW k X ch (o.1.message {}) o.2.1 o.2.2.1 o.2.2.2).1.1 = _
          rw [hwm]
        · show Grows _ (joined ((runW k X ch (o.1.message {}) o.2.1 o.2.2.1 o.2.2.2).1.2,
            (runW k X ch (o.1.message {}) o.2.1 o.2.2.1 o.2.2.2).2.1))
          rw [hwm]
          refine ⟨?_, ?_, rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, hpairs, ?_, ?_⟩
          · show ((sw.links ++ [o.1]).set sw.links.length _).length = sw.links.length + 1
            simp
          · intro i l hl
            show ((sw.links ++ [o.1]).set sw.links.length _)[i]? = some l
            have hi : i < sw.links.length := (List.getElem?_eq_some_iff.1 hl).1
            rw [List.getElem?_set_ne (by omega), List.getElem?_append_left hi]; exact hl
          · intro i a' ha
            show (sz.1.runs ++ [firstRun t j])[i]? = some a'
            have hi : i < sz.1.runs.length := (List.getElem?_eq_some_iff.1 ha).1
            rw [List.getElem?_append_left hi]; exact ha
          · show sf.kems <+: o.2.2.1.2.1.kems
            rw [hkems]
            exact encFold_kems_prefix k ch sw (openTargets t j) (sourced X sf x1) rg ⟨x2 :: us, fi⟩
          · show sf.names <+: (seeded { sf2 with pos := sf2.pos + 64 } _).names
            simp only [seeded, hnames]
            exact List.prefix_append _ _
          · exact ⟨_, List.getElem?_set_self (by simp), rfl⟩
          · first
            | rfl
            | exact encFold_seeds k ch sw (openTargets t j) (sourced X sf x1) rg ⟨x2 :: us, fi⟩
            | (simp [encFold_seeds])
        · show (joined ((runW k X ch (o.1.message {}) o.2.1 o.2.2.1 o.2.2.2).1.2,
            (runW k X ch (o.1.message {}) o.2.1 o.2.2.1 o.2.2.2).2.1)).1.2.2.1.runs = _
          rw [hwm]; rfl
        · show ∃ L, (joined ((runW k X ch (o.1.message {}) o.2.1 o.2.2.1 o.2.2.2).1.2,
            (runW k X ch (o.1.message {}) o.2.1 o.2.2.1 o.2.2.2).2.1)).2.2.2 = rg.2 ++ L ∧ _
          rw [hwm]
          exact encFold_ring k ch sw (openTargets t j) (sourced X sf x1) rg ⟨x2 :: us, fi⟩
        · show (joined ((runW k X ch (o.1.message {}) o.2.1 o.2.2.1 o.2.2.2).1.2,
            (runW k X ch (o.1.message {}) o.2.1 o.2.2.1 o.2.2.2).2.1)).2.1.pk = sf.pk
          rw [hwm]
          show (seeded { sf2 with pos := sf2.pos + 64 } _).pk = sf.pk
          simp only [seeded, sf2]; split_ifs <;> exact hspk
    · exact absurd hk' hk
  · exact absurd hg1' hg1
end Refine.MoulinMajorityFull
