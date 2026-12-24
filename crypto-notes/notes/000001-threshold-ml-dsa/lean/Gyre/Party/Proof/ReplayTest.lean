import Gyre.Party.Proof.ReplaySim
/-! # Naming: a member and its replay at the test -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {y z : Member} {own : List Fq} {g got : List Bytes} {D : List ℕ}
  {bad : List ℕ} {b test rep : Bytes} {v : Member} {me : Option Identity}

variable (O H E) in
/-- The program with which a member begins, if no key has failed. -/
def first (y : Member) (own : List Fq) (g : List Bytes) (D : List ℕ) (b : Bytes) : Plan Fq :=
  ((List.range D.length).mapM fun k => if D.getD k 0 = y.me then some own else
    y.batch.receive O (D.getD k 0) y.me ((y.signedHeader D b k).take y.batch.headerLen) (y.parcel D b k) (g.getD k [])).elim .stop
    fun v => y.task.program H E ((y.batch.len - 16) * (D.length - y.batch.f)) y.s1 (tape D v y.batch.f)
theorem begin_eq (req) : y.begin O H E Ends me own g false D b req =
    y.enter O E Ends me req ⟨D, g, y.task.firstView O E y.batch D.length b, .stop, false, 0, .none⟩ (first O H E y own g D b) := rfl
theorem parcel_twin (t : Alter y z) : z.parcel D b = y.parcel D b := by funext k; unfold Member.parcel Member.parcelAt; rw [t.batch, t.me]
theorem mapM_congr' {α β : Type} {f f' : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = f' a) → l.mapM f = l.mapM f'
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, List.mapM_cons, h a (by simp), mapM_congr' fun x hx => h x (by simp [hx])]
theorem first_twin (t : Alter y z) (h : Agree D y.me g got) : Pre (y.task.kind = .reshare) (first O H E y own g D b) (first O H E z own got D b) := by
  unfold first Member.signedHeader
  rw [parcel_twin t, t.batch, t.me, t.task, mapM_congr' (f' := fun k => if D.getD k 0 = y.me then some own else
    y.batch.receive O (D.getD k 0) y.me ((cut b (1 + D.length + k * (y.batch.headerLen + sigBytes)) (y.batch.headerLen + sigBytes)).take
      y.batch.headerLen) (y.parcel D b k) (got.getD k [])) fun k hk => by
    split
    · rfl
    · rw [h.2.2.2 k (List.mem_range.1 hk) ‹_›]]
  generalize List.mapM (m := Option) _ _ = o
  cases o
  exacts [trivial, pre_program ..]
theorem begin_twin (t : Alter y z) (hz : z.last = true) (h : Agree D y.me g got) {req : Request} (hq : req.active.Nodup) :
    Both (y.task.kind = .reshare) (y.begin O H E Ends me own g false D b req).2 (z.begin O H E Ends none own got false D b req).2 ∧
      (y.last = true → (z.begin O H E Ends none own got false D b req).1 = (y.begin O H E Ends me own g false D b req).1) :=
  enter_twin t hz me none hq _ (first_twin t h) ⟨rfl, h, by rw [t.task, t.batch], ⟨rfl, rfl⟩, rfl, rfl⟩
variable (O H E) in
/-- The member waits for answers, and its replay has begun. -/
def Waiting (bad : List ℕ) (y z : Member) (got : List Bytes) (D : List ℕ) (test : Bytes) : Prop := Alter y z ∧ ∃ own g missing,
  y.phase = .objected own g missing false test ∧ parties test 0 y.batch.listed = some D ∧ g.length = D.length ∧ got.length = D.length ∧
  (∀ j ∈ missing, j ∈ D ∧ j ∈ bad) ∧ (∀ k < D.length, D.getD k 0 ≠ y.me → D.getD k 0 ∉ missing → g.getD k [] = got.getD k []) ∧
  z.phase = .running ⟨D, got, z.task.firstView O E z.batch D.length test, first O H E z own got D test, false, 0, .none⟩ ∧
  tagOf (first O H E z own got D test) ∈ [0, 2, 8]
theorem wellFormed_some {h req} (e : y.wellFormed O h b = some (D, req)) : parties b 0 y.batch.listed = some D ∧ req.active.Nodup ∧ y.me ∈ D ∧
    (y.task.kind = .sign → y.task.fit ((y.batch.len - 16) * (D.length - y.batch.f)) ≠ 0) ∧
    ∀ k < D.length, D.getD k 0 ≠ y.me → (y.parcel D b k).length = y.batch.parcelLen (D.getD k 0) y.me := by
  unfold Member.wellFormed at e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨D', e1, req', e2, e3⟩ := e
  split at e3 <;> cases e3
  rename_i c
  exact ⟨e1, request_nodup e2, c.2.1, c.2.2.1, fun k hk ne => by have := (c.2.2.2 k hk).1; rw [if_neg ne] at this; exact this.2.2.1⟩
theorem enter_begins {req r P} (h : tagOf P ∈ [0, 2, 8]) :
    Alter z (z.enter O E Ends none req r P).2 ∧ (z.enter O E Ends none req r P).2.phase = .running { r with plan := P } := by
  cases P <;> simp [tagOf] at h <;> exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
theorem first_congr (t : Alter y z) (h : z.s1 = y.s1) : first O H E z own g D b = first O H E y own g D b := by
  unfold first Member.signedHeader; rw [parcel_twin t, t.batch, t.me, t.task, h]
theorem enter_s1 {req} (P : Plan Fq) : ∀ r, (z.enter O E Ends me req r P).2.s1 = z.s1 := by
  induction P with
  | coin k ih => exact fun r => ih _ _
  | lock k ih => exact fun r => ih _
  | tell v k => intro r; unfold Member.enter; split <;> rfl
  | _ => exact fun r => rfl
/-- The key that the member reads from the parcel of dealer number `k`. -/
def keyAt (O : Oracles) (y : Member) (D : List ℕ) (b : Bytes) (k : ℕ) : Option Bytes :=
  y.batch.unseal O ((y.me, D.getD k 0) ∈ y.batch.objections) (D.getD k 0) y.me
    (if (y.me, D.getD k 0) ∈ y.batch.objections then y.spareSeed else O.linkKemSeed y.link) ((y.parcel D b k).take sealBytes)
    (cut (y.parcel D b k) sealBytes 64)
theorem test_take (t : Alter y z) (hz : z.last = true) {h} (e1 : y.phase = .dealt h own []) (e2 : z.phase = .dealt h own got)
    (hD : parties b 0 y.batch.listed = some D) (hg : got.length = D.length)
    (tag : ∀ n, (y.task.kind = .sign → y.task.fit n ≠ 0) → ∀ s τ, tagOf (y.task.program H E n s τ) ∈ [0, 2])
    (keys : ∀ k < D.length, D.getD k 0 ≠ y.me → (y.parcel D b k).length = y.batch.parcelLen (D.getD k 0) y.me →
      (∀ key ∈ keyAt O y D b k, key = got.getD k []) ∧ ((y.me, D.getD k 0) ∈ y.batch.objections ∨ D.getD k 0 ∉ bad → keyAt O y D b k ≠ none))
    (e : y.handle O H E Ends me 2 b = .ok (rep, v)) : ∃ rep' v', z.handle O H E Ends none 2 b = .ok (rep', v') ∧
      (Both (y.task.kind = .reshare) v v' ∧ (y.last = true → rep' = rep) ∨ Waiting O H E bad v v' got D b ∧ rep.head? = some 11) := by
  simp only [Member.handle, e1, e2] at e ⊢
  have wf : z.wellFormed O h b = y.wellFormed O h b := by
    unfold Member.wellFormed Member.signedHeader Member.parcelAt; rw [t.batch, t.me, t.task]; simp only [parcel_twin t]
  unfold Member.test at e ⊢
  rw [wf]
  cases w : y.wellFormed O h b with
  | none => rw [w] at e; cases e
  | some p =>
  obtain ⟨D', req⟩ := p
  obtain ⟨w1, w2, w3, w4, w5⟩ := wellFormed_some w
  obtain rfl : D' = D := Option.some.inj (w1.symm.trans hD)
  have nd : D'.Nodup := (parties_some hD).2.2.2.1.imp ne_of_lt
  rw [w] at e
  simp only [hg, if_true, List.length_nil, if_neg (List.length_pos_of_mem w3).ne] at e ⊢
  refine ⟨(z.begin O H E Ends none own got false D' b req).1, (z.begin O H E Ends none own got false D' b req).2, rfl, ?_⟩
  cases me with
  | none => cases e
  | some id =>
  dsimp only at e
  generalize hk : (D'.mapIdx fun k i => if i = y.me then some (zeros 32) else y.batch.unseal O _ i y.me _ _ _) = keys' at e
  have kl : keys'.length = D'.length := by rw [← hk, List.length_mapIdx]
  have ka (k) (hk' : k < D'.length) (ne : D'.getD k 0 ≠ y.me) : keys'.getD k none = keyAt O y D' b k := by
    rw [← hk, List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_mapIdx, keyAt]
    rw [List.getD_eq_getElem _ _ hk'] at ne ⊢
    rw [if_neg ne]
  have km (k) (hk' : k < D'.length) : (D'.getD k 0, keys'.getD k none) ∈ D'.zip keys' := by
    rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ (kl ▸ hk')]
    exact List.mem_iff_getElem.2 ⟨k, by simp [kl, hk'], by simp⟩
  have nf : decide (∃ a ∈ D'.zip keys', a.2 = none ∧ (y.me, a.1) ∈ y.batch.objections) = false := decide_eq_false fun ⟨a, ha, a1, a2⟩ => by
    obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.1 ha
    have hk'' : k < D'.length := by simp at hk'; omega
    simp only [List.getElem_zip] at a1 a2
    rw [← List.getD_eq_getElem _ 0] at a2
    rw [← List.getD_eq_getElem _ none] at a1
    by_cases ne : D'.getD k 0 = y.me
    · rw [← hk, List.getD_eq_getElem _ _ (by simpa using hk''), List.getElem_mapIdx, if_pos (by rwa [← List.getD_eq_getElem _ 0])] at a1
      cases a1
    · exact (keys k hk'' ne (w5 k hk'' ne)).2 (.inl a2) (ka k hk'' ne ▸ a1)
  have agree (k) (hk' : k < D'.length) (ne : D'.getD k 0 ≠ y.me) (nm : D'.getD k 0 ∉
      ((D'.zip keys').filter fun a => a.2 = none ∧ ¬ (y.me, a.1) ∈ y.batch.objections).map (·.1)) :
      (keys'.map (·.getD (zeros 32))).getD k [] = got.getD k [] := by
    obtain ⟨k1, k2⟩ := keys k hk' ne (w5 k hk' ne)
    rw [List.getD_eq_getElem _ _ (by simpa [kl] using hk'), List.getElem_map, ← List.getD_eq_getElem _ none, ka k hk' ne]
    cases q : keyAt O y D' b k with
    | some key => exact k1 key q
    | none => exact absurd (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨km k hk', decide_eq_true ⟨(ka k hk' ne).trans q, fun s => k2 (.inl s) q⟩⟩, rfl⟩) nm
  rw [nf] at e
  split at e <;> rename_i c
  · have := begin_twin (O := O) (H := H) (E := E) (Ends := Ends) (me := some id) (own := own) (b := b) t hz
      ⟨nd, by simp [kl], hg, fun k hk ne => agree k hk ne (by rw [c]; nofun)⟩ w2
    rw [show y.begin O H E Ends (some id) own _ false D' b req = (rep, v) from Except.ok.inj e] at this
    exact .inl this
  · cases e
    have tg : tagOf (first O H E z own got D' b) ∈ [0, 2, 8] := by
      unfold first
      generalize List.mapM (m := Option) _ _ = o
      cases o
      · simp [tagOf]
      · have := tag _ w4; rw [← t.task, ← t.batch] at this
        exact List.mem_append_left [8] (this ..)
    obtain ⟨t2, ph⟩ := enter_begins (O := O) (E := E) (Ends := Ends) (z := z) (req := req)
      (r := ⟨D', got, z.task.firstView O E z.batch D'.length b, .stop, false, 0, .none⟩) tg
    have fc := first_congr (O := O) (H := H) (E := E) (own := own) (g := got) (D := D') (b := b) t2 (enter_s1 ..)
    rw [begin_eq]
    refine .inr ⟨⟨⟨t2.task.trans t.task, t2.me.trans t.me, t2.seed.trans t.seed, t2.batch.trans t.batch⟩, own, _, _, rfl, hD, by simp [kl], hg,
      fun j hj => ?_, agree, by rw [ph, fc, t2.task, t2.batch], by rw [fc]; exact tg⟩, rfl⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
    obtain ⟨ha, hn⟩ := List.mem_filter.1 ha
    refine ⟨(List.of_mem_zip ha).1, by_contra fun nb => ?_⟩
    obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.1 ha
    have hk'' : k < D'.length := by simp at hk'; omega
    replace hn := (of_decide_eq_true hn).1
    simp only [List.getElem_zip] at hn nb
    rw [← List.getD_eq_getElem _ 0] at nb
    rw [← List.getD_eq_getElem _ none] at hn
    by_cases ne : D'.getD k 0 = y.me
    · rw [← hk, List.getD_eq_getElem _ _ (by simpa using hk''), List.getElem_mapIdx, if_pos (by rwa [← List.getD_eq_getElem _ 0])] at hn
      cases hn
    · exact (keys k hk'' ne (w5 k hk'' ne)).2 (.inr nb) (ka k hk'' ne ▸ hn)
theorem wait_take (h : Waiting O H E bad y z got D test) (hz : z.last = true) {kind}
    (keys : kind = 12 → ∀ l req, parties b 0 y.batch.listed = some l → request b (1 + l.length * (1 + sealBytes)) D y.batch.f = some req →
      ∀ j ∈ l, j ∈ D ∧ j ∈ bad → y.batch.unseal O true j y.me y.spareSeed (cut b (1 + l.length + l.idxOf j * sealBytes) sealBytes)
        (cut (y.parcel D test (D.idxOf j)) sealBytes 64) = some (got.getD (D.idxOf j) []))
    (e : y.handle O H E Ends me kind b = .ok (rep, v)) : ∃ rep' v', z.handle O H E Ends none kind b = .ok (rep', v') ∧
      (Both (y.task.kind = .reshare) v v' ∨ Waiting O H E bad v v' got D test) ∧ (y.last = true → rep' = rep) := by
  obtain ⟨t, own, g, missing, e1, hD, g1, g2, g3, g4, e2, tg⟩ := id h
  unfold Member.handle at e
  rw [e1] at e
  split at e <;> rename_i q <;> try cases q
  · obtain ⟨rfl, a⟩ := answer_twin t e
    exact ⟨_, _, by simp only [Member.handle, e2, Member.run]; simpa using a, .inr h, fun _ => rfl⟩
  swap; · cases e
  unfold Member.answered at e
  cases p : parties b 0 y.batch.listed with
  | none => rw [p] at e; cases e
  | some l =>
  rw [p, hD] at e
  cases r : request b (1 + l.length * (1 + sealBytes)) D y.batch.f with
  | none => simp only [r] at e; cases e
  | some req =>
  simp only [r, bind, Except.bind] at e
  split at e; · cases e
  obtain rfl : l = missing := by simp_all
  replace keys := fun j hj => keys rfl l req p r j hj (g3 j hj)
  have nd : D.Nodup := (parties_some hD).2.2.2.1.imp ne_of_lt
  rw [show decide (false = true ∨ ∃ i ∈ l, _ = none) = false from decide_eq_false fun c => c.elim nofun fun ⟨j, hj, c⟩ => by
    rw [keys j hj] at c; cases c] at e
  generalize hg : List.mapIdx _ g = g' at e
  have ag : Agree D y.me g' got := ⟨nd, by rw [← hg, List.length_mapIdx, g1], g2, fun k hk ne => by
    rw [← hg, List.getD_eq_getElem _ _ (by simpa [g1] using hk), List.getElem_mapIdx]
    split <;> rename_i c
    · rw [keys _ c, Option.getD_some, List.getD_eq_getElem _ _ hk, nd.idxOf_getElem]
    · rw [← List.getD_eq_getElem _ []]; exact g4 k hk ne c⟩
  have := begin_twin (O := O) (H := H) (E := E) (Ends := Ends) (me := me) (own := own) (b := test) t hz ag (request_nodup r)
  rw [show y.begin O H E Ends me own g' false D test req = (rep, v) from Except.ok.inj e, begin_eq] at this
  simp only [Member.handle, e2, Member.run, t.batch, p, r, Bool.false_eq_true, false_and, if_false]
  rw [t.batch] at this e2
  generalize first O H E z own got D test = Q at this tg e2
  cases Q <;> simp [tagOf] at tg
  · exact ⟨_, _, rfl, .inl (by simpa only [Member.enter, Member.at', ← e2] using this.1), this.2⟩
  · exact ⟨_, _, rfl, .inl this.1, this.2⟩
  · exact ⟨_, _, rfl, .inl (by simpa only [Member.enter, Member.at', ← e2] using this.1), this.2⟩
end Gyre.Party.Naming
