import MoulinMajority.Adaptive.Proof.LightPatchCoins
/-! # The light simulator: the patch at a fall reads and moves draws within its session alone -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {w : World G} {owed : Owed G} {V : SessionId G → Table G} {I : SessionId G}

theorem named_fill {a : PrepRun G} {i : Party G} (m : i ∈ seats a.transcript.task) : (fillRun owed V a).own.1.named i = a.own.1.named i := by
  simp only [fillRun]
  cases e : a.transcript.sid with
  | none => simp
  | some I => simp [rid_task e, m]
/-- Run a names the streams that it shares with the parties of D. -/
def freeze [Bad] (w : World G) (D : Finset (Party G)) (a : PrepRun G) : PrepRun G :=
  let named (i : Party G) := if a.transcript.past ≠ [] ∧ (i ∈ D ∨ a.party ∈ D) then some ((w.own a).streams i) else a.own.1.named i
  { a with own := ({ a.own.1 with named := named }, a.own.2) }
theorem views_frozen (F D : Finset (Party G)) (d : Transcript G) : Views d.task
    (((fill owed V w).frozen F D).sessionView Task.plan d).own ((w.frozen F D).sessionView Task.plan d).own := by
  let _ := Bad.of F
  intro j hj
  have e (w : World G) : (w.frozen F D).peerRun d j = (w.peerRun d j).map (freeze w D) := List.find?_map ..
  simp only [World.sessionView, e, peer_fill]
  cases q : w.peerRun d j with
  | none => exact ⟨fun _ _ => rfl, rfl, rfl⟩
  | some b =>
    have p := List.find?_some q
    simp only [decide_eq_true_eq] at p
    obtain ⟨I, u⟩ := Option.isSome_iff_exists.1 p.2.1
    have t : b.transcript.task = d.task := (rid_task u).symm.trans (rid_task (p.2.2 ▸ u : d.sid = some I))
    refine ⟨fun i hi => ?_, rfl, rfl⟩
    have n := (own_near owed V w (a := b) (by rw [t, p.1]; exact hj)).keys i (t ▸ hi)
    have m : (fillRun owed V b).own.1.named i = b.own.1.named i := named_fill (t ▸ hi)
    simp only [Option.map_some, Option.elim, freeze, n, m]
    rfl
theorem keys_put (k : ℕ) (ω : Draw G) : keys (w.put k ω) = keys w := by
  simp only [keys, World.put, List.map_reverse, List.map_map]
  congr 1
  refine List.ext_getElem (by simp) fun m h h' => ?_
  simp only [List.getElem_map, List.getElem_zipIdx, comp]
  split_ifs <;> rfl
theorem key_at {k m : ℕ} (e : (keys w)[k]? = some I) (h : m < w.tables.length) (q : m + k + 1 = w.tables.length) : w.tables[m].1 = I := by
  rw [keys, List.getElem?_map, List.getElem?_reverse (by omega), show w.tables.length - 1 - k = m by omega, List.getElem?_eq_getElem h] at e
  exact Option.some.inj e
theorem key_of_index {k : ℕ} {d : Transcript G} (e : (keys w)[k]? = some I) (q : w.index d = some k) : d.sid = some I := by
  obtain ⟨J, u, v⟩ := Option.bind_eq_some_iff.1 q
  obtain ⟨h, x, -⟩ := List.idxOf?_eq_some_iff.1 v
  rw [u, ← x]
  exact (List.getElem?_eq_getElem h).symm.trans e
theorem put_fill {k : ℕ} (e : (keys w)[k]? = some I) (T : Table G) {x x' : Party G → Fin 64 → Pair} (h : ∀ i ∈ seats I.1, x' i = x i) :
    (fill owed V w).put k (pick (seats I.1) T (V I), x') = fill owed V (w.put k (T, x)) := by
  have e₁ : ((fill owed V w).put k (pick (seats I.1) T (V I), x')).runs = (fill owed V (w.put k (T, x))).runs := by
    simp only [World.put, index_fill]
    simp only [fill, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp only [comp]
    by_cases c : a.party ∈ a.transcript.task.rounders ∧ w.index a.transcript = some k ∧ 2 ≤ a.transcript.past.length ∧ a.transcript.task.attempts ≠ 0
    · have m : a.party ∈ seats I.1 := rid_task (key_of_index e c.2.1) ▸ seat_old (old_of_rounder c.1)
      rw [if_pos c]; erw [if_pos c]
      simp only [Draw.dith, fillRun, h _ m]
    · rw [if_neg c]; erw [if_neg c]
  have e₂ : ((fill owed V w).put k (pick (seats I.1) T (V I), x')).tables = (fill owed V (w.put k (T, x))).tables := by
    refine List.ext_getElem (by simp [World.put, fill]) fun m l l' => ?_
    have lt : m < w.tables.length := by simpa [World.put, fill] using l
    simp only [World.put, fill, List.getElem_map, List.getElem_zipIdx, List.length_map, zero_add]
    split_ifs with q
    · rw [key_at e lt q]; rfl
    · rfl
  show World.mk _ _ _ _ = World.mk _ _ _ _
  congr 1
theorem set_fill {K : List (SessionId G)} {k : ℕ} (e : K[k]? = some I) (U : Ghost G) (l : List (Coins G)) (c : Coins G) :
    (fillCoins K U l).set k (merge (seats I.1) c (U I)) = fillCoins K U (l.set k c) := by
  refine List.ext_getElem (by simp [fillCoins]) fun m h h' => ?_
  simp only [fillCoins, List.getElem_set, List.getElem_mapIdx]
  split_ifs with q
  · subst q; rw [e]; rfl
  · rfl

section
variable (D : Finset (Party G)) (j : Party G) (no : ℕ) (x : Stand G × Notes G)
/-- The patch of session number no, once its record, its draws and a run with a result are found. -/
def patchWith (y : Moved G) (c : Coins G) (a : PrepRun G) (κ : PrepResult G) : Stand G × Notes G :=
  let c' := Patch.coins D j ((x.1.w.frozen x.1.fallen D).sessionView Task.plan a.transcript) a.transcript κ y c
  ({ x.1 with
      w := x.1.w.put y.k (c'.T, fun i => if i ∈ D then c.dith i else c'.dith i)
      s := { x.1.s with runs := x.1.s.runs.map fun b : OnlineRun G =>
        if b.own.1 = no then { b with own := (no, Patch.handOver D j a.transcript.task y c b.party b.own.2) } else b } },
    { x.2 with coins := x.2.coins.set y.k c' })
theorem patch_bind : Stand.patchAt D j x no = (x.1.w.committed[no]?.bind fun J => x.2.moved[no]?.bind fun y => x.2.coins[y.k]?.bind fun c =>
    (x.1.w.runs.find? fun a : PrepRun G => a.transcript.sid = some J.1 ∧ a.result.isSome).bind fun a => a.result.bind fun κ =>
      if G.committee j = a.transcript.task.committee ∧ a.transcript.task.receivers = ∅ then some (patchWith D j no x y c a κ) else none).getD x := by
  simp only [Stand.patchAt, World.rewrite_eq, Option.bind_eq_bind, guard]
  congr 1
  refine congrArg _ (funext fun J => congrArg _ (funext fun y => congrArg _ (funext fun c => congrArg _ (funext fun a => congrArg _ (funext fun κ => ?_)))))
  split_ifs <;> rfl
end

/-- The state after the patch of session number no. -/
def Kept.patched (k : Kept G) (D : Finset (Party G)) (j : Party G) (no : ℕ) : Kept G :=
  { k with z := (Stand.patchAt D j (k.z, k.n) no).1, n := (Stand.patchAt D j (k.z, k.n) no).2 }
theorem patch_full (_ : G.Fit) {k : Kept G} (i : Inv k) (D : Finset (Party G)) (j : Party G) (no : ℕ) (U : Ghost G) :
    Stand.patchAt D j (full k U) no = full (k.patched D j no) U := by
  rw [Kept.patched, patch_bind, patch_bind]
  have e₁ : (full k U).1.w.committed = k.z.w.committed := rfl
  have e₂ : (full k U).2.moved = k.n.moved := rfl
  have e₃ (J : SessionId G) : ((full k U).1.w.runs.find? fun a : PrepRun G => a.transcript.sid = some J ∧ a.result.isSome) =
      (k.z.w.runs.find? fun a : PrepRun G => a.transcript.sid = some J ∧ a.result.isSome).map (fillRun k.owed U.tables) := List.find?_map ..
  simp only [e₁, e₂, e₃]
  rcases hJ : k.z.w.committed[no]? with _ | J
  · rfl
  rcases hy : k.n.moved[no]? with _ | y
  · rfl
  have key := (i.moved no J y hJ hy).1
  have e₄ : (full k U).2.coins[y.k]? = _ := fillCoins_get _ U k.n.coins y.k key
  simp only [Option.bind_some, e₄]
  rcases k.n.coins[y.k]? with _ | c
  · rfl
  rcases ha : k.z.w.runs.find? fun a : PrepRun G => a.transcript.sid = some J.1 ∧ a.result.isSome with _ | a
  · rfl
  have p := List.find?_some ha
  simp only [decide_eq_true_eq] at p
  have t := rid_task p.1
  simp only [Option.map_some, Option.bind_some, show (fillRun k.owed U.tables a).result = a.result from rfl,
    show (fillRun k.owed U.tables a).transcript = a.transcript from rfl]
  rcases a.result with _ | κ
  · rfl
  simp only [Option.bind_some]
  split_ifs
  swap
  · rfl
  simp only [Option.getD_some, patchWith, show (fillRun k.owed U.tables a).transcript = a.transcript from rfl]
  have m := coins_merge (D := D) (j := j) (κ := κ) (views_frozen (w := k.z.w) (owed := k.owed) (V := U.tables) k.z.fallen D a.transcript) y c (U J.1)
  have o (p : Party G) (z : OutputShares) := handOver_merge (D := D) (j := j) (t := a.transcript.task) y c (U J.1) p z
  rw [← t] at m o
  refine Prod.ext ?_ ?_
  · show Stand.mk _ _ _ _ = Stand.mk _ _ _ _
    congr 1
    · erw [m]
      exact put_fill key _ fun i hi => by simp only [merge, if_pos hi]
    · simp only [← t, o]; rfl
  · show Notes.mk _ _ = Notes.mk _ _
    congr 1
    erw [m, keys_put]
    exact set_fill key ..
theorem patch_stays {k : Kept G} (i : Inv k) (D : Finset (Party G)) (j : Party G) (no : ℕ) : Stays k (keys k.z.w) (k.patched D j no) := by
  have all (o : Option (Stand G × Notes G)) (h : ∀ u, o = some u → Sane u.1.w u.2 k.owed ∧ keys u.1.w = keys k.z.w) :
      Sane (o.getD (k.z, k.n)).1.w (o.getD (k.z, k.n)).2 k.owed ∧ keys (o.getD (k.z, k.n)).1.w = keys k.z.w := by
    cases o; exacts [⟨i, rfl⟩, h _ rfl]
  suffices h : Sane (k.patched D j no).z.w (k.patched D j no).n k.owed ∧ keys (k.patched D j no).z.w = keys k.z.w from ⟨h.1, h.2, rfl, rfl⟩
  simp only [Kept.patched, patch_bind]
  refine all _ fun u hu => ?_
  simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hu
  obtain ⟨J, -, y, -, c, -, a, -, κ, -, -, rfl⟩ := hu
  simp only [patchWith]
  generalize (_, fun i => if i ∈ D then c.dith i else _) = ω
  refine ⟨⟨fun n b hb => ?_, ?_, i.passed, ?_, fun q hq => ?_⟩, keys_put ..⟩
  · rw [keys_put]
    simp only [World.put, List.getElem?_map, Option.map_eq_some_iff] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    have g := i.runs n b hb
    split_ifs
    exacts [⟨g.ok, g.seat, g.flow, g.named⟩, g]
  · simp only [World.put, List.length_set, List.length_map, List.length_zipIdx]; exact i.count
  · rw [keys_put]; exact i.moved
  · obtain ⟨b, hb, x⟩ := i.noted q hq
    refine ⟨_, List.mem_map_of_mem hb, ?_⟩
    split_ifs
    exacts [x, x]
end MoulinMajority.Adaptive.Light
