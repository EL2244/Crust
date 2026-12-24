import Refine.MoulinMajorityFull.Proof.JoinMsgKeys
import Refine.MoulinMajorityFull.Proof.JoinStep
import Refine.MoulinMajorityFull.Proof.JoinTakeNext
import Refine.MoulinMajorityFull.Proof.StartAim
import Refine.MoulinMajorityFull.Proof.StartJoinLocal
import Refine.MoulinMajorityFull.Proof.StartJoinSent
import Refine.MoulinMajorityFull.Proof.StartOpenLast
import Refine.MoulinMajorityFull.Proof.StartOpenRest
import Refine.MoulinMajorityFull.Proof.StartOpenTests
open Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
open Refine.MoulinMajorityFull.Msg (runW runW_bind runW_pure)
variable {G : Setup} {β : Type}

theorem line_fresh_host {pu : ℕ} (l : Line) (h : Host) (hp : l.past = []) (hs : l.stopped = false) (hh : l.host = some h) :
    l.fresh pu = (some (.fresh (h.aim pu).fresh.1),
      { l with host := some (h.aim pu).fresh.2, made := l.made ++ [.fresh (h.aim pu).fresh.1] }) := by
  obtain ⟨past, host, made, out, left, stopped⟩ := l
  simp only at hp hs hh
  subst hp hs hh
  rfl
theorem fresh_none (h : Host) (hg : ¬ h.Gives) : h.fresh.1 = none := by
  unfold Host.fresh; rw [if_neg hg]
theorem fresh_some (h : Host) (hg : h.Gives) : h.fresh.1 = some (encode [List.ofFn (h.tape 0), h.hedge, MoulinMajority.le 8 h.calls]) := by
  unfold Host.fresh; rw [if_pos hg]

theorem fresh_snd (h : Host) (hg : h.Gives) :
    h.fresh.2 = { h with calls := (h.calls + 1) % 2 ^ 64, tape := fun n => h.tape (n + 1), lasts := h.lasts - 1 } := by
  unfold Host.fresh; rw [if_pos hg]
set_option maxRecDepth 100000 in
theorem label_source : label "source" ≠ label "tie" := by decide

theorem first_fields (t : MoulinMajority.Task G) : ∀ fd ∈ t.rounds.getD 0 [], (∀ n by' to' f more, fd ≠ .echo n by' to' f more) ∧ (∀ by' f, fd ≠ .toCoordinator by' f) := by
  rcases t with ρ | ⟨S, key, ⟨K, _ | k, w⟩⟩ | ⟨S, key, ρ⟩ <;> simp [Task.rounds]
theorem first_nonces (t : MoulinMajority.Task G) : Field.nonces ∈ t.rounds.getD 0 [] := by
  rcases t with ρ | ⟨S, key, ⟨K, _ | k, w⟩⟩ | ⟨S, key, ρ⟩ <;> simp [Task.rounds]
theorem encFold_rings (k : Kit G) (ch : Pick) (s : Wires G) (xs : List (Party G)) (sf : Safe G) (rg : KemState G) (f : Feed) :
    (encFold k ch s xs (sf, rg, f)).2.2.1.1 = rg.1 := by
  induction xs generalizing sf rg f with
  | nil => rfl
  | cons i xs ih => simp only [encFold]; split_ifs <;> simp [ih]

theorem start_join (k : Kit G) (X : Tables) (ch : Pick) {s : OnState G} {j : Party G} {data : Bytes}
    {parts : List Bytes} {t : MoulinMajority.Task G} {keys : Party G → ℕ} (hT : testsOf X s.1.1 j data = some (parts, t, keys)) {d : Duty G}
    (hO : OpensAt k s j t keys d) (rest : Last (PrepResult G) → Run G β) (out : β → Option Bytes) (h : Host) (f : Feed)
    (hH : HostAt k (if t.attempts = 0 then 0 else 2) h j (s.1.2.2, s.2) f) (hG : G.Ok) (hf : f.u.length = 3)
    (hcalls : h.calls + 5 < 2 ^ 64)
    (hh : ¬ Linking.Helper t j) :
    Agree k out t.attempts h (fun s' p' => MirrorE k.K s' s.1.1.links.length p' rest) (fun _ _ _ => True)
      (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f)
      (next X (((startRun k.K d rest).run (Here.begin j t parts)).run) ⟨[], some h, [], none, none, false⟩) := by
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
  have has : ha.seed = h.seed := by rw [ea]; rfl
  have hus : us.length = 1 := by simpa using hf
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
        show Agree k out t.attempts h _ _ _ (next X (Run.prog (startRun k.K d rest) (Here.begin j t parts)) L0)
        rw [hn]
        simp [Agree]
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
        show Agree k out t.attempts h _ _ _ (next X (Run.prog (startRun k.K d rest) (Here.begin j t parts)) L0)
        rw [hnext]
        have hj : j ∈ t.partyList ++ t.receiverList := by
          have := hO.core.2.1
          simp only [Finset.mem_sdiff, Finset.mem_union] at this
          simp only [Task.partyList, Task.receiverList, List.mem_append, Finset.mem_sort]; exact this.1
        have hsends : H1.Sends := ⟨.nonces, first_nonces t, hj⟩
        refine ⟨?_, ⟨firstH k.K d j t parts (X.source y1) (X.source y2),
          fun got => Here.answer k.K false got >>= Here.onward (fun r l => early k.K (firstK t j r l)) >>= rest⟩, rfl, ?_, ?_⟩
        · show (runW k X ch (o.1.message {}) o.2.1 o.2.2.1 o.2.2.2).1.1 = _
          rw [hwm, if_pos hsends]; rfl
        · show MirrorE k.K (joined ((runW k X ch (o.1.message {}) o.2.1 o.2.2.1 o.2.2.2).1.2,
              (runW k X ch (o.1.message {}) o.2.1 o.2.2.1 o.2.2.2).2.1)) sw.links.length _ rest
          rw [hwm]
          have hlast : o.1.fields.any (fun | .echo w _ to' .. => decide (o.1.party ∉ to' ∧ (o.1.task.slots = 0 ∨ w = "locked")) | .toCoordinator .. => decide (o.1.attempts ≠ 0) | _ => false) = false := hnl
          have hOk := hO.core.1
          have hj' : j ∈ t.parties ∪ t.receivers := (Finset.mem_sdiff.1 hO.core.2.1).1
          refine ⟨{ o.1 with last := {}, isOpen := !(o.1.fields.any (fun | .echo w _ to' .. => decide (o.1.party ∉ to' ∧ (o.1.task.slots = 0 ∨ w = "locked")) | .toCoordinator .. => decide (o.1.attempts ≠ 0) | _ => false)) },
            sz.1.runs.length, firstRun t j, firstK t j, false, ?_, ?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, ?_, ?_, hOk, ?_, rfl, rfl, ?_, ?_, ?_⟩
          · show ((sw.links ++ [o.1]).set sw.links.length _)[sw.links.length]? = _
            rw [List.getElem?_set_self (by simp)]
            rfl
          · exact ⟨rfl, rfl, rfl, hnonce, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              by show (!(o.1.fields.any _)) = true; rw [hlast]; rfl, rfl, rfl⟩
          · have hkems : o.2.2.1.2.1.kems = e.2.1.kems := by
              show (seeded { sf2 with pos := sf2.pos + 64 } _).kems = e.2.1.kems
              simp only [seeded, sf2]; split_ifs <;> rfl
            have hpairs : o.2.2.1.2.1.pairs = sf.pairs := by
              show (seeded { sf2 with pos := sf2.pos + 64 } _).pairs = sf.pairs
              simp only [seeded, sf2]; split_ifs <;> exact hspr
            refine ⟨?_, hseeds, ?_, ?_, ?_, ?_⟩
            · intro j'
              show ((e.1.lookup j').getD ([], 0)).1 = (((eL.1.find? (·.1 = j')).map fun x => (x.2.1, x.2.2)).getD ([], 0)).1 ∧
                (o.2.2.1.2.1.kems.getD ((e.1.lookup j').getD ([], 0)).2 [] = List.ofFn (((eL.1.find? (·.1 = j')).map fun x => (x.2.1, x.2.2)).getD ([], 0)).2 ∨
                  (e.1.lookup j').getD ([], 0) = ([], 0) ∧ ((eL.1.find? (·.1 = j')).map fun x => (x.2.1, x.2.2)).getD ([], 0) = ([], 0))
              rw [hL, hkems]; exact hsa j'
            · intro c hc
              show c < (sf2.names ++ (List.range (if j ∈ t.rounders then t.candidates else 0)).map _).length
              have hc' : c ∈ (List.range (if j ∈ t.rounders then t.candidates else 0)).map (sf2.names.length + ·) := hc
              simp only [List.mem_map, List.mem_range] at hc'
              obtain ⟨c', hc', rfl⟩ := hc'
              simp only [List.length_append, List.length_map, List.length_range]; omega
            · intro _ c hc; exact absurd hc (Finset.notMem_empty c)
            · intro j' hj'm hne hc
              rcases hc with h0 | ⟨hs, hj'o, hmk⟩
              · exact absurd h0 (by show ¬ (1 ≤ 0); omega)
              · show o.2.2.1.2.1.pairs.getD (keys j') [] = d.keys j' ∧ keys j' < o.2.2.1.2.1.pairs.length
                rw [hpairs]; exact hO.keys j' hj'm hne hs hj'o (fun ρ hρ => hmk (by subst hρ; rfl))
            · intro h0; exact absurd h0 (by show ¬ (1 ≤ 0); omega)
          · show (sz.1.runs ++ [firstRun t j])[sz.1.runs.length]? = _
            simp
          · exact ⟨rfl, rfl, rfl, rfl, ⟨({}, {}), rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨(by show 0 < 18; omega), fun _ => rfl⟩⟩
          · intro _ r lst ν; exact firstK_const t j _ _ _ _
          · intro r lst
            exact ⟨noLast_first t j hOk hj' hh r lst, passAt_first hG t j hOk hj' r lst⟩
          · show (!_) = true; rw [hlast]; rfl
          · intro hr
            show t.candidates ≤ ((List.range (if j ∈ t.rounders then t.candidates else 0)).map _).length
            rw [List.length_map, List.length_range, if_pos (show j ∈ t.rounders from hr)]
          · exact hj
          · intro _ j' hj'
            have hkems : o.2.2.1.2.1.kems = e.2.1.kems := by
              show (seeded { sf2 with pos := sf2.pos + 64 } _).kems = e.2.1.kems
              simp only [seeded, sf2]; split_ifs <;> rfl
            show o.2.2.1.2.1.kems.getD ((e.1.lookup j').getD ([], 0)).2 [] =
              List.ofFn (((eL.1.find? (·.1 = j')).map fun x => (x.2.1, x.2.2)).getD ([], 0)).2
            rw [hL, hkems]
            exact sent_agree_in k ch sw (openTargets t j) (sourced X sf x1) rg ⟨x2 :: us, fi⟩ d.hostKey hk' j' hj'
        · show HostIs k (Lend.host.getD h) j (runW k X ch (o.1.message {}) o.2.1 o.2.2.1 o.2.2.2).2.1
            (runW k X ch (o.1.message {}) o.2.1 o.2.2.1 o.2.2.2).2.2
          rw [hwm]
          have hrings : o.2.2.1.2.2.1 = rg.1 := encFold_rings k ch sw (openTargets t j) (sourced X sf x1) rg ⟨x2 :: us, fi⟩
          have hhedge2 : o.2.2.1.2.1.hedge = sf2.hedge := rfl
          have hfeed : o.2.2.2 = if t.attempts = 0 then ⟨us, e.2.2.2.i⟩ else e.2.2.2 := rfl
          have heu : e.2.2.2.u = x2 :: us := encFold_u k ch sw (openTargets t j) (sourced X sf x1) rg ⟨x2 :: us, fi⟩
          by_cases ht : t.attempts = 0
          · have hL2 : Lend.host.getD h = h'.fresh.2 := by simp only [Lend, if_pos ht]; rfl
            rw [hL2, fresh_snd h' (hg2 ht), hh']
            refine ⟨(has.trans hH.seed).trans (by rw [hrings]), ⟨?_, fun h3 => ?_⟩, ?_⟩
            · rw [hhedge2]; simp only [sf2, if_pos ht]
              show e.2.1.hedge.1 = ha.hedge
              rw [hsh]; show sf.hedge.1 = _
              rw [hhedge]
            · rw [hfeed, if_pos ht] at h3
              exact absurd (hus.symm.trans h3) (by decide)
            · rw [hfeed, if_pos ht]
              intro n hn
              have := hH.reads (n + 2) (by simp at hn ⊢; omega)
              rw [← hat] at this
              simpa using this
          · have hL1 : Lend.host.getD h = h' := by simp only [Lend, if_neg ht]; rfl
            rw [hL1, hh']
            refine ⟨(has.trans hH.seed).trans (by rw [hrings]), ⟨?_, fun h3 => ?_⟩, ?_⟩
            · rw [hhedge2]; simp only [sf2, if_neg ht]
              rw [hsh]; show sf.hedge.1 = _
              rw [hhedge]
            · rw [hfeed, if_neg ht, heu, List.length_cons, hus] at h3
              exact absurd h3 (by decide)
            · rw [hfeed, if_neg ht]
              intro n hn
              rw [heu] at hn ⊢
              have := hH.reads (n + 1) (by simp at hn ⊢; omega)
              rw [← hat] at this
              simpa using this
    · obtain ⟨i0, hi0, hn0⟩ : ∃ i ∈ openTargets t j, ¬ k.K.key (d.hostKey i) := by push Not at hk; exact hk
      have hn : next X (Run.prog (startRun k.K d rest) (Here.begin j t parts)) L0 = .done (.error .fail) L1 := by
        unfold startRun
        rw [next_run_bind, (setup_fail X k.K d (Here.begin j t parts) L0 L1 y1 h1 ⟨i0, hi0, hn0⟩).2]
      show Agree k out t.attempts h _ _ _ (next X (Run.prog (startRun k.K d rest) (Here.begin j t parts)) L0)
      rw [hn]
      simp only [Agree]
      left
      exact openRest_fail k X ch sw sz sf rg x1 (x2 :: us) fi j t parts keys hO.core ⟨i0, hi0, by rwa [← hkey i0 hi0]⟩
        hO.pos hO.room (fun i hi hC => (hO.honest i hi hC).2)
  · have h1 : L0.fresh (if t.attempts = 0 then 0 else 2) = (some (.fresh none), { L0 with host := some ha.fresh.2, made := [.fresh none] }) := by
      rw [line_fresh_host L0 h rfl rfl rfl, ← ea, fresh_none ha hg1]
      rfl
    have hn : next X (Run.prog (startRun k.K d rest) (Here.begin j t parts)) L0 =
        .done (.error .source) { L0 with host := some ha.fresh.2, made := [.fresh none] } := by
      unfold startRun
      rw [next_run_bind, (setup_source X k.K d (Here.begin j t parts) L0 _ h1).2]
    show Agree k out t.attempts h _ _ _ (next X (Run.prog (startRun k.K d rest) (Here.begin j t parts)) L0)
    rw [hn]
    simp [Agree]
end Refine.MoulinMajorityFull
