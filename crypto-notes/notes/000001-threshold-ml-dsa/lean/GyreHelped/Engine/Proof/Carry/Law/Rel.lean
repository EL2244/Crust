import GyreHelped.Engine.Proof.Carry.Law.Merge
/-! # The middle game's state beside the bare layer's

`Rel` relates the bare layer's state and the table of the private oracles in the middle game to those against the bare layer: the
same keys, count and nonces; each nonce under the planted run, with the signers of its name; and the one table of the middle game
merges the simulator's values and the bare layer's (`Merge`). This file couples the reads of one value: a value of the simulator
under no name or a name of its own (`own_cpl`), and a pad or a value of `G` that the bare layer reads under a name that was handed
off (`pad1_cpl` to `pad3_cpl` and `seed_cpl`). -/
noncomputable section
namespace GyreHelped.Engine.MidLaw
open Classical Function Common
open GyreHelped.Layer (padAt oracleAt NonceRec)

variable {p : Setup} {L : Layer.LockField}

/-- The bare layer's state. -/
abbrev BSt (p : Setup) (L : Layer.LockField) := Bare.State (Name p) L p.N
/-- An honest signer has taken the label. -/
def Taken (s : State p L) (lab : Label p) : Prop := ∃ y ∈ s.takes, y.2.1 = lab
/-- The name is the simulator's own: its label was taken, and it was not handed off. -/
def Own (s : State p L) (b : BSt p L) (a : Name p) : Prop := Taken s a.1 ∧ b.nonces a = none
/-- The name was handed off. -/
def Lent (b : BSt p L) (a : Name p) : Prop := b.nonces a ≠ none
/-- A read of the simulator's own: under no name, or under a name whose label was taken and whose run is not the planted one. -/
def Free (g : ℕ) (s : State p L) (o : Oracle p L) : Prop :=
  ∀ a, nameOf o = some a → Taken s a.1 ∧ s.born[g]? ≠ some a.1.rid.run

/-- The middle game's bare state and table `m`, with the simulator's table of `G` `cm`, beside those against the bare layer. -/
structure Rel (g : ℕ) (s : State p L) (cm : GCache p L) (m : BSt p L × OTab p L) (cb : GCache p L) (b : BSt p L × OTab p L) :
    Prop where
  keys : m.1.K = b.1.K
  count : m.1.count = b.1.count
  nonces : m.1.nonces = b.1.nonces
  signers : ∀ a r, b.1.nonces a = some r → r.S = a.1.req.signers ∧ s.born[g]? = some a.1.rid.run
  merge : Merge (Lent b.1) (Own s b.1) (simTab cb b.2) (bareTab b.1) m.2
  cached : ∀ y, cb y = none → b.2 (.g y) = none
  mine : ∀ y v, cm y = some v → m.2 (.g y) = some v

variable {g : ℕ} {s : State p L} {cm cb : GCache p L} {bm bb : BSt p L} {Tm Tb : OTab p L}

theorem mine_update {o : Oracle p L} (h : ∀ y v, cm y = some v → Tm (.g y) = some v) (hT : Tm o = none) (w : o.Reply) :
    ∀ y v, cm y = some v → update Tm o (some w) (.g y) = some v := fun y v hy => by
  rw [update_of_ne fun e => by subst e; rw [h y v hy] at hT; cases hT]
  exact h y v hy

namespace Rel
/-- The relation lasts as the runs that count and the takes grow. -/
theorem grow (R : Rel g s cm (bm, Tm) cb (bb, Tb)) {s' : State p L} (hb : s.born <+: s'.born) (ht : s.takes <+: s'.takes) :
    Rel g s' cm (bm, Tm) cb (bb, Tb) := by
  refine { R with
    signers := fun a r h => ⟨(R.signers a r h).1, ?_⟩
    merge := R.merge.mono (fun _ h => h) fun a ⟨⟨y, hy, e⟩, h⟩ => ⟨⟨y, ht.subset hy, e⟩, h⟩ }
  have := (R.signers a r h).2
  obtain ⟨t, e⟩ := hb
  rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1]
  exact this
/-- The middle game's table of `G` is emptied. -/
theorem clear (R : Rel g s cm (bm, Tm) cb (bb, Tb)) : Rel g s (fun _ => none) (bm, Tm) cb (bb, Tb) :=
  { R with mine := fun _ _ h => by cases h }
theorem not_lent (R : Rel g s cm (bm, Tm) cb (bb, Tb)) {o : Oracle p L} (ho : Free g s o) (a : Name p) (ha : nameOf o = some a) :
    bb.nonces a = none := by
  by_contra h
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 h
  exact (ho a ha).2 (R.signers a r hr).2
theorem read_sim (R : Rel g s cm (bm, Tm) cb (bb, Tb)) {o : Oracle p L} (ho : Free g s o) : Tm o = simTab cb Tb o :=
  R.merge.read_sim fun a ha hl => hl (R.not_lent ho a ha)
theorem own (R : Rel g s cm (bm, Tm) cb (bb, Tb)) {o : Oracle p L} (ho : Free g s o) (a : Name p) (ha : nameOf o = some a) :
    Own s bb a := ⟨(ho a ha).1, R.not_lent ho a ha⟩
theorem read_bare (R : Rel g s cm (bm, Tm) cb (bb, Tb)) {o : Oracle p L} {a : Name p} (ha : nameOf o = some a) (hl : Lent bb a) :
    Tm o = bareTab bb o := R.merge.read_bare ha fun h => hl h.2
/-- A nonce that was handed off moves on, with the same signers. -/
theorem nonce (R : Rel g s cm (bm, Tm) cb (bb, Tb)) {a : Name p} {r r' : NonceRec L p.N} (hr : bb.nonces a = some r)
    (hS : r'.S = r.S) {i i' : DecidableEq (Name p)} :
    Rel g s cm ({ bm with nonces := @update _ _ i bb.nonces a (some r') }, Tm) cb
      ({ bb with nonces := @update _ _ i' bb.nonces a (some r') }, Tb) := by
  have hi : i = i' := Subsingleton.elim _ _
  subst hi
  have hn : ∀ a', @update _ _ i bb.nonces a (some r') a' = none ↔ bb.nonces a' = none := fun a' => by
    by_cases e : a' = a
    · subst e; simp [hr]
    · rw [update_of_ne e]
  refine ⟨R.keys, R.count, rfl, fun a' r'' h => ?_, R.merge.mono (fun a' h => (hn a').not.2 h) fun a' h => ⟨h.1, (hn a').2 h.2⟩,
    R.cached, R.mine⟩
  by_cases e : a' = a
  · subst e
    simp only [update_self, Option.some.injEq] at h
    subst h
    exact hS ▸ R.signers a' r hr
  · exact R.signers a' r'' ((update_of_ne e ..).symm.trans h)
/-- A hand-off under a name whose label was not taken, in the planted run, to the signers of the name. -/
theorem handoff (R : Rel g s cm (bm, Tm) cb (bb, Tb)) {a : Name p} {r : NonceRec L p.N} (ht : ¬ Taken s a.1)
    (hS : r.S = a.1.req.signers) (hb : s.born[g]? = some a.1.rid.run) {i i' : DecidableEq (Name p)} :
    Rel g s cm ({ bm with count := bb.count + 1, nonces := @update _ _ i bb.nonces a (some r) }, Tm) cb
      ({ bb with count := bb.count + 1, nonces := @update _ _ i' bb.nonces a (some r) }, Tb) := by
  have hi : i = i' := Subsingleton.elim _ _
  subst hi
  refine ⟨R.keys, rfl, rfl, fun a' r'' h => ?_, R.merge.mono (fun a' h => ?_) fun a' h => ⟨h.1, ?_⟩, R.cached, R.mine⟩
  · by_cases e : a' = a
    · subst e
      simp only [update_self, Option.some.injEq] at h
      subst h
      exact ⟨hS, hb⟩
    · exact R.signers a' r'' ((update_of_ne e ..).symm.trans h)
  · by_cases e : a' = a
    · subst e; simp [Lent]
    · exact fun h' => h ((update_of_ne e ..).symm.trans h')
  · exact (update_of_ne (fun e : a' = a => ht (e ▸ h.1)) ..).trans h.2
end Rel

/-- A read of a private oracle other than `G` that is the simulator's own. -/
theorem own_cpl (R : Rel g s cm (bm, Tm) cb (bb, Tb)) {o : Oracle p L} (hg : ∀ y, o ≠ .g y) (ho : Free g s o) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Rel g s cm (bm, r.2) cb (bb, r'.2)) (tab p L (.inr o) Tm) (tab p L (.inr o) Tb) := by
  have e : Tm o = Tb o := (R.read_sim ho).trans (simTab_other _ _ hg)
  cases h : Tb o with
  | some v => rw [tab_some h, tab_some (e.trans h)]; exact Cpl.pure ⟨rfl, R⟩
  | none =>
    rw [tab_none h, tab_none (e.trans h)]
    refine Cpl.same_map _ fun v => ⟨rfl, { R with merge := ?_, cached := fun y hy => ?_, mine := mine_update R.mine (e.trans h) v }⟩
    · show Merge _ _ (simTab cb (update Tb o (some v))) _ _
      rw [simTab_update _ _ hg]
      exact R.merge.put_sim (R.own ho) v
    · exact (update_of_ne (hg y).symm ..).trans (R.cached y hy)

/-- A read of the bare layer under a name that was handed off: the middle game reads the one table, and the bare layer a cell of
its own state. -/
theorem lent_cpl (R : Rel g s cm (bm, Tm) cb (bb, Tb)) {o : Oracle p L} {a : Name p} (ha : nameOf o = some a) (hl : Lent bb a)
    {β : Type} (new : β → BSt p L) (c : Act p L Empty (fun _ => Unit) (o.Reply × β))
    (hsome : ∀ v, bareTab bb o = some v → ∃ x, c = pure (v, x) ∧ new x = bb)
    (hnone : bareTab bb o = none → ∃ f : o.Reply → β, c = (sample (Oracle.law o) >>= fun v => pure (v, f v)) ∧ ∀ v,
      (new (f v)).K = bb.K ∧ (new (f v)).count = bb.count ∧ (new (f v)).nonces = bb.nonces ∧
      bareTab (new (f v)) = update (bareTab bb) o (some v)) :
    Cpl (fun r r' => r.1 = r'.1.1 ∧ Rel g s cm (bm, r.2) cb (new r'.1.2, r'.2))
      (lawWith (tab p L) (ask o : Act p L Empty (fun _ => Unit) o.Reply) Tm) (lawWith (tab p L) c Tb) := by
  have e := R.read_bare ha hl
  rw [law_ask]
  cases h : bareTab bb o with
  | some v =>
    obtain ⟨x, rfl, hx⟩ := hsome v h
    rw [tab_some (e.trans h)]
    exact Cpl.pure ⟨rfl, hx.symm ▸ R⟩
  | none =>
    obtain ⟨f, rfl, hf⟩ := hnone h
    rw [tab_none (e.trans h)]
    refine Cpl.same_map (Oracle.law o) (f' := fun v => ((v, f v), Tb)) fun v => ⟨rfl, ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hf v
    refine ⟨R.keys.trans h1.symm, R.count.trans h2.symm, R.nonces.trans h3.symm, fun a' r hr => R.signers a' r (h3 ▸ hr), ?_,
      R.cached, mine_update R.mine (e.trans h) v⟩
    have m := R.merge.put_bare ha hl (e.trans h) v
    show Merge (Lent (new (f v))) (Own s (new (f v))) _ (bareTab (new (f v))) _
    rw [h4]
    exact m.mono (fun a' h' => by unfold Lent; rwa [h3]) fun a' h' => ⟨h'.1, h3 ▸ h'.2⟩

section Cells
variable (R : Rel g s cm (bm, Tm) cb (bb, Tb)) {r : NonceRec L p.N}
include R
theorem pad1_cpl {d : Bare.D1 (Name p)} (hr : bb.nonces d.1 = some r) :
    Cpl (fun y y' => y.1 = y'.1.1 ∧ Rel g s cm (bm, y.2) cb ({ bb with pads1 := y'.1.2 }, y'.2))
      (lawWith (tab p L) (ask (.pad1 d) : Act p L Empty (fun _ => Unit) _) Tm)
      (lawWith (tab p L) (padAt (r.S \ p.Cs) bb.pads1 d) Tb) := by
  refine lent_cpl R (o := .pad1 d) rfl (by simp [Lent, hr]) (fun x => { bb with pads1 := x }) _ (fun v h => ?_) fun h => ?_
  · exact ⟨bb.pads1, by simp only [padAt, show bb.pads1 d = some v from h], rfl⟩
  · refine ⟨fun v => @update _ _ (fun a b => propDecidable (a = b)) bb.pads1 d (some v), ?_,
      fun v => ⟨rfl, rfl, rfl, bareTab_pads1 bb d v⟩⟩
    simp only [padAt, show bb.pads1 d = none from h, (R.signers _ r hr).1]
    rfl
theorem pad2_cpl {d : Bare.D2 (Name p)} (hr : bb.nonces d.1 = some r) :
    Cpl (fun y y' => y.1 = y'.1.1 ∧ Rel g s cm (bm, y.2) cb ({ bb with pads2 := y'.1.2 }, y'.2))
      (lawWith (tab p L) (ask (.pad2 d) : Act p L Empty (fun _ => Unit) _) Tm)
      (lawWith (tab p L) (padAt (r.S \ p.Cs) bb.pads2 d) Tb) := by
  refine lent_cpl R (o := .pad2 d) rfl (by simp [Lent, hr]) (fun x => { bb with pads2 := x }) _ (fun v h => ?_) fun h => ?_
  · exact ⟨bb.pads2, by simp only [padAt, show bb.pads2 d = some v from h], rfl⟩
  · refine ⟨fun v => @update _ _ (fun a b => propDecidable (a = b)) bb.pads2 d (some v), ?_,
      fun v => ⟨rfl, rfl, rfl, bareTab_pads2 bb d v⟩⟩
    simp only [padAt, show bb.pads2 d = none from h, (R.signers _ r hr).1]
    rfl
theorem pad3_cpl {d : Bare.D3 (Name p)} (hr : bb.nonces d.1 = some r) :
    Cpl (fun y y' => y.1 = y'.1.1 ∧ Rel g s cm (bm, y.2) cb ({ bb with pads3 := y'.1.2 }, y'.2))
      (lawWith (tab p L) (ask (.pad3 d) : Act p L Empty (fun _ => Unit) _) Tm)
      (lawWith (tab p L) (padAt (r.S \ p.Cs) bb.pads3 d) Tb) := by
  refine lent_cpl R (o := .pad3 d) rfl (by simp [Lent, hr]) (fun x => { bb with pads3 := x }) _ (fun v h => ?_) fun h => ?_
  · exact ⟨bb.pads3, by simp only [padAt, show bb.pads3 d = some v from h], rfl⟩
  · refine ⟨fun v => @update _ _ (fun a b => propDecidable (a = b)) bb.pads3 d (some v), ?_,
      fun v => ⟨rfl, rfl, rfl, bareTab_pads3 bb d v⟩⟩
    simp only [padAt, show bb.pads3 d = none from h, (R.signers _ r hr).1]
    rfl
theorem seed_cpl {y : GIn p L} (hr : bb.nonces y.1.1 = some r) :
    Cpl (fun z z' => z.1 = z'.1.1 ∧ Rel g s cm (bm, z.2) cb ({ bb with table := z'.1.2 }, z'.2))
      (lawWith (tab p L) (ask (.g y) : Act p L Empty (fun _ => Unit) _) Tm)
      (lawWith (tab p L) (oracleAt bb.table y) Tb) := by
  refine lent_cpl R (o := .g y) rfl (by simp [Lent, hr]) (fun x => { bb with table := x }) _ (fun v h => ?_) fun h => ?_
  · exact ⟨bb.table, by simp only [oracleAt, show bb.table y = some v from h], rfl⟩
  · refine ⟨fun v => @update _ _ (fun a b => propDecidable (a = b)) bb.table y (some v), ?_,
      fun v => ⟨rfl, rfl, rfl, bareTab_table bb y v⟩⟩
    simp only [oracleAt, show bb.table y = none from h]
    rfl
end Cells
end GyreHelped.Engine.MidLaw
