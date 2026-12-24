import Refine.MoulinMajorityFull.Proof.LinkK1Decs
import Refine.MoulinMajorityFull.Proof.LinkShow
open MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def keyedCtx (H : Here G) : Bytes :=
  if H.l.task.receivers = ∅ then H.l.parts.getD 3 [] else List.ofFn (X.hashOf "task" H.l.parts)
def keyedPairAt (H : Here G) (y : Bytes) (j : Party G) (ct : Bytes) (k : Coins) : Bytes :=
  let c := if H.l.task.number H.l.party < H.l.task.number j then [(H.sent j).1, ct] else [ct, (H.sent j).1]
  xor64 (X.prfOf (List.ofFn (H.sent j).2) "pair" ([H.l.task.part H.l.party, H.l.task.part j, y] ++ c))
    (X.prfOf (List.ofFn k) "pair" ([H.l.task.part j, H.l.task.part H.l.party, y] ++ c))
def keyedKeysAt (H : Here G) (y : Bytes) (x : Cut G) (ks : List Coins) (j : Party G) : Bytes :=
  ((List.zipWith (fun (e : (MoulinMajority.Field G × Party G) × Bytes) k => (e.1.2, keyedPairAt H y e.1.2 e.2 k)) x.ps ks).lookup j).getD
    (H.keys j)
def keyedKeys (H : Here G) (x : Cut G) (ks : List Coins) : Party G → Bytes := keyedKeysAt H (keyedCtx H) x ks
def keyedRuns (H : Here G) (keys : Party G → Bytes) (j : Party G) : Bytes :=
  (((H.l.task.partners H.l.party).map fun j =>
    (j, (X.prfOf (keys j) "run" (H.l.sid :: (H.l.ends j).map H.l.task.part)).read 0 64)).lookup j).getD []

theorem k1_keyed_ends (K : Kem) (H : Here G) (x : Cut G) (l : Line) (hct : ∀ p ∈ x.ps, K.ct p.2)
    (hdecs : DecsOk l (x.ps.map (·.2))) :
    EndsP X.toTables (H.keyed K x) l
      (.ok { H with keys := keyedKeys H x (decsFold l (x.ps.map (·.2))).1,
                    runs := keyedRuns H (keyedKeys H x (decsFold l (x.ps.map (·.2))).1) })
      (decsFold l (x.ps.map (·.2))).2 := by
  unfold Here.keyed keyedKeys
  suffices rest : ∀ y, keyedCtx H = y → EndsP X.toTables (do
      let got ← x.ps.mapM fun ((_, j), ct) => do
        need (K.ct ct)
        let c := if H.l.task.number H.l.party < H.l.task.number j then [(H.sent j).1, ct] else [ct, (H.sent j).1]
        let u ← prfAt (List.ofFn (H.sent j).2) "pair" ([H.l.task.part H.l.party, H.l.task.part j, y] ++ c)
        let v ← prfAt (List.ofFn (← query (.dec ct))) "pair" ([H.l.task.part j, H.l.task.part H.l.party, y] ++ c)
        pure (j, xor64 u v)
      let keys (j : Party G) := (got.lookup j).getD (H.keys j)
      let runs ← (H.l.task.partners H.l.party).mapM fun j =>
        (j, ·.read 0 64) <$> prfAt (keys j) "run" (H.l.sid :: (H.l.ends j).map H.l.task.part)
      pure { H with keys := keys, runs := fun j => (runs.lookup j).getD [] }) l
      (.ok { H with keys := keyedKeysAt H (keyedCtx H) x (decsFold l (x.ps.map (·.2))).1,
                    runs := keyedRuns H (keyedKeysAt H (keyedCtx H) x (decsFold l (x.ps.map (·.2))).1) })
      (decsFold l (x.ps.map (·.2))).2 by
    dsimp only
    split_ifs with hnew
    · exact endsP_bind_ok (endsP_pure _ _) (rest _ (by simp [keyedCtx, hnew]))
    · exact endsP_bind_ok (endsP_map (endsP_query (ends_fn _ _)) _) (rest _ (by simp [keyedCtx, hnew, Tables.hashOf]))
  intro y hy
  rw [hy]
  refine endsP_bind_ok (endsP_mapM_decs _ (·.2)
    (fun (e : (MoulinMajority.Field G × Party G) × Bytes) k => (e.1.2, keyedPairAt H y e.1.2 e.2 k)) x.ps ?_ l hdecs) ?_
  · rintro ⟨⟨f, j⟩, ct⟩ he l k l' hd
    have hn := endsP_need (X := X.toTables) (K.ct ct) Halt.fail l
    rw [if_pos (hct _ he)] at hn
    refine endsP_bind_ok hn ?_
    refine endsP_bind_ok (endsP_query (ends_fn _ _)) ?_
    refine endsP_bind_ok (endsP_query (ends_dec hd)) ?_
    refine endsP_bind_ok (endsP_query (ends_fn _ _)) ?_
    exact endsP_pure _ _
  · refine endsP_bind_ok (endsP_mapM_quiet _ _ _ _ fun j _ l => endsP_map (endsP_query (ends_fn _ _)) _) ?_
    exact endsP_pure _ _

omit X in
theorem hands_first (t : MoulinMajority.Task G) (old new) : t.receives 0 old new = old := by
  unfold Task.receives
  split
  · rfl
  · funext b j x
    refine if_neg fun h => ?_
    have : place t b 2 = place t b 1 := by cases b <;> simp [place, gives, Finset.sum_range_succ]
    simp only [Nat.zero_add] at h
    omega
def tailOf (H : Here G) (y : Landing G) (ks : List Coins) : Here G :=
  let H1 : Here G := { H with keys := keyedKeys H y.x ks, runs := keyedRuns H (keyedKeys H y.x ks) }
  let named := ((H1.l.task.partyList ++ H1.l.task.receiverList).erase H1.l.party).map fun j => (j, arcOf H1 j H1.l.party j, arcOf H1 j j H1.l.party)
  let tk : ℕ := (fit G.point H1.l.task.parties H1.l.task.f y.r.list).elim 0 fun z =>
    (List.range H1.l.live).countP fun n => (z 0 n).1 = 1
  { H1 with l := { H1.l with taken := tk }, streams := fun j => named.lookup j, past := y.r :: H1.past }

theorem k1_takeTail_ends (K : Kem) (y : Landing G) (H : Here G) (l : Line) (hn : y.n = 0) (hb : H.bare = false)
    (hct : ∀ p ∈ y.x.ps, K.ct p.2) (hdecs : DecsOk l (y.x.ps.map (·.2))) :
    EndsR X.toTables (Here.takeTail K y) H l (.ok ((y.r, y.lst), tailOf H y (decsFold l (y.x.ps.map (·.2))).1))
      (decsFold l (y.x.ps.map (·.2))).2 := by
  unfold Here.takeTail
  refine endsR_bind_ok (endsR_get H l) ?_
  simp only [hn, hb, true_and, if_true]
  refine endsR_bind_ok (endsR_lift (k1_keyed_ends K H y.x l hct hdecs)) ?_
  refine endsR_bind_ok (endsR_lift (endsP_mapM_quiet _ _ _ _ fun j _ l' =>
    endsP_seq (endsP_map (Here.arc_gives _ _ _ _ l') _) (Here.arc_gives _ _ _ _ l'))) ?_
  simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 22 by decide, false_and, if_false]
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_set _ _ _) ?_
  rw [hands_first]
  exact endsR_pure _ _ _

theorem k1_keyed_stop (K : Kem) (H : Here G) (x : Cut G) (l : Line) (hct : ∀ p ∈ x.ps, K.ct p.2)
    (hdecs : ¬ DecsOk l (x.ps.map (·.2))) :
    ∃ l'', exec X.toTables (H.keyed K x).run l = (.stop, l'') ∧ l''.out = l.out := by
  unfold Here.keyed
  suffices rest : ∀ y, ∃ l'', exec X.toTables (do
      let got ← x.ps.mapM fun ((_, j), ct) => do
        need (K.ct ct)
        let c := if H.l.task.number H.l.party < H.l.task.number j then [(H.sent j).1, ct] else [ct, (H.sent j).1]
        let u ← prfAt (List.ofFn (H.sent j).2) "pair" ([H.l.task.part H.l.party, H.l.task.part j, y] ++ c)
        let v ← prfAt (List.ofFn (← query (.dec ct))) "pair" ([H.l.task.part j, H.l.task.part H.l.party, y] ++ c)
        pure (j, xor64 u v)
      let keys (j : Party G) := (got.lookup j).getD (H.keys j)
      let runs ← (H.l.task.partners H.l.party).mapM fun j =>
        (j, ·.read 0 64) <$> prfAt (keys j) "run" (H.l.sid :: (H.l.ends j).map H.l.task.part)
      pure { H with keys := keys, runs := fun j => (runs.lookup j).getD [] } : Prg (Here G)).run l = (.stop, l'') ∧
        l''.out = l.out by
    dsimp only
    split_ifs with hnew
    · obtain ⟨l'', e, h⟩ := rest (H.l.parts.getD 3 [])
      refine ⟨l'', ?_, h⟩
      rw [exec_prg_bind, (endsP_pure (X := X.toTables) (H.l.parts.getD 3 []) l).1]
      exact e
    · obtain ⟨l'', e, h⟩ := rest (List.ofFn (X.hashOf "task" H.l.parts))
      refine ⟨l'', ?_, h⟩
      have hh : EndsP X.toTables (hashAt "task" H.l.parts) l (.ok (List.ofFn (X.hashOf "task" H.l.parts))) l :=
        endsP_map (endsP_query (ends_fn _ _)) _
      rw [exec_prg_bind, hh.1]
      exact e
  intro y
  obtain ⟨l'', e, h⟩ := exec_mapM_decs_stop (X := X) (fun (e : (MoulinMajority.Field G × Party G) × Bytes) => (do
      need (K.ct e.2)
      let c := if H.l.task.number H.l.party < H.l.task.number e.1.2 then [(H.sent e.1.2).1, e.2] else [e.2, (H.sent e.1.2).1]
      let u ← prfAt (List.ofFn (H.sent e.1.2).2) "pair" ([H.l.task.part H.l.party, H.l.task.part e.1.2, y] ++ c)
      let v ← prfAt (List.ofFn (← query (.dec e.2))) "pair" ([H.l.task.part e.1.2, H.l.task.part H.l.party, y] ++ c)
      pure (e.1.2, xor64 u v) : Prg (Party G × Bytes))) (·.2) (fun e k => (e.1.2, keyedPairAt H y e.1.2 e.2 k)) x.ps
    (fun ⟨⟨f, j⟩, ct⟩ he l k l' hd => by
      have hn := endsP_need (X := X.toTables) (K.ct ct) Halt.fail l
      rw [if_pos (hct _ he)] at hn
      refine endsP_bind_ok hn ?_
      refine endsP_bind_ok (endsP_query (ends_fn _ _)) ?_
      refine endsP_bind_ok (endsP_query (ends_dec hd)) ?_
      refine endsP_bind_ok (endsP_query (ends_fn _ _)) ?_
      exact endsP_pure _ _)
    (fun ⟨⟨f, j⟩, ct⟩ he l hno => by
      have hn := endsP_need (X := X.toTables) (K.ct ct) Halt.fail l
      rw [if_pos (hct _ he)] at hn
      rw [exec_prg_bind, hn.1]
      simp only
      unfold prfAt
      rw [exec_prg_bind, (endsP_query (X := X.toTables) (ends_fn _ _)).1]
      simp only
      rw [exec_prg_bind]
      have hq : exec X.toTables (query (Query.dec ct) : Prg _).run l = (.stop, (Line.dec X.toTables l ct).2) := by
        show exec X.toTables (Except.ok <$> call (Query.dec ct)) l = _
        rw [exec_map]
        simp only [call, exec]
        rcases hd : Line.dec X.toTables l ct with ⟨_ | ⟨_ | _ | _ | _ | _ | k⟩, l'⟩ <;>
          first | rfl | exact absurd ⟨k, l', hd⟩ hno
      rw [hq])
    l hdecs
  refine ⟨l'', ?_, h⟩
  rw [exec_prg_bind]
  erw [e]

end Refine.MoulinMajorityFull
