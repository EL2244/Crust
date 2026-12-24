import Pingo.Game.Wire.Logic
import Pingo.Game.Wire.Step.Mid
import Pingo.Game.Wire.Step.CoinsPool
import Pingo.Game.Wire.Step.RootsAdd

/-! # Pingo: what holds inside a step of a pool -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- What holds inside a step of run `n` at the place `j` of `Y`, apart from the tables, the stage and vault of this run, and the resources. -/
structure Apart (X : Ctx Γ) (h : Ghost Γ) (c : Config (scheme Γ)) (n : ℕ) (Y : Layout Γ) (j : Place Γ) (u : Stage Γ)
    (s : Mir Γ) (L : Rec Γ) : Prop where
  shut : Shut X.C s
  names : Names X.g X.C X.p.key s L h
  pool : (s.book.desk (Y.S j)).pool n = some ⟨Y, j, u⟩
  runs : ∀ i n' r, (s.book.desk i).pool n' = some r → i ∉ X.C ∧ r.L.S r.j = i ∧ s.book.begun i n' ∧ 0 < r.L.blocks.val * r.L.size ∧
    ((i, n') ≠ (Y.S j, n) → StageOk X.g s L h n' r.L r.j r.stage)
  approved : ∀ i n r, (s.book.desk i).approved n = some r → s.book.begun i n ∧ r.2.1.length < 256
  pub : c.log.pub = X.p
  state : ∀ i ∉ X.C, (c.state i).pub = X.p ∧ (c.state i).part = X.part i ∧ (c.state i).desk = s.book.desk i ∧
    ∀ n', (i, n') ≠ (Y.S j, n) → VaultOk s ((s.book.desk i).pool n') ((c.state i).vault n')
  corrupt : ∀ i, c.log.Corrupt i ↔ i ∈ X.C
  begun : ∀ i n, s.book.begun i n ↔ ∃ t, c.log.Started i n t
  signed : ∀ i n r, (s.book.desk i).approved n = some r → c.log.Started i n (.sign ⟨holding X.p, r.1, r.2, none⟩)
  silent : ∀ i n y, ¬ c.log.Noted i n y
/-- The same with the tables. -/
structure Amid (X : Ctx Γ) (h : Ghost Γ) (c : Config (scheme Γ)) (n : ℕ) (Y : Layout Γ) (j : Place Γ) (u : Stage Γ)
    (s : Mir Γ) (L : Rec Γ) : Prop extends Apart X h c n Y j u s L where
  fine : ¬ s.truth.bad
  tabs : Tabs X.g X.C X.p.key s L
/-- The resources of the real game, as the mirror holds them. -/
def Mir.ideal (s : Mir Γ) : Ideal Γ := ⟨s.truth.tapes, s.truth.fair, s.book.started, s.book.passed⟩
theorem Quiet.ideal {C} {s s' : Mir Γ} {L L'} (q : Quiet C s L s' L') : s'.ideal = s.ideal := by rw [Mir.ideal, q.book, q.truth]; rfl
theorem Quiet.desk_eq {C} {s s' : Mir Γ} {L L'} (q : Quiet C s L s' L') : s'.book.desk = s.book.desk := by rw [q.book]
/-- The real game after a step on the message `y`. -/
def afterPool (c : Config (scheme Γ)) (n : ℕ) (Y : Layout Γ) (j : Place Γ) (y : In Γ) (out : Option (Said Γ)) (u : Stage Γ) (v : Vault Γ)
    (w : Ideal Γ) : Config (scheme Γ) := stepped c (Y.S j) n (.inr y) out ((c.state (Y.S j)).desk.after n Y j u) v w
theorem Mir.stepped_restage (s : Mir Γ) (i n y Y j u) : s.stepped i n (.inr y) ((s.book.desk i).after n Y j u) = s.restage i n Y j u := by
  simp [Mir.stepped, Mir.restage]
/-- The ghost with the digest and coins that the signer took. -/
def Ghost.hold (h : Ghost Γ) (pid : Dig) (j : Place Γ) (y : Dig × Coins) : Ghost Γ :=
  { h with held := fun p j' => if (p, j') = (pid, j) then some y else h.held p j' }

theorem StageOk.moved {g} {s : Mir Γ} {L h n Y j u i n' Y' j' u'} (H : StageOk g s L h n Y j u) (q : ∀ x, u' ≠ .named x) :
    StageOk g (s.restage i n' Y' j' u') L h n Y j u := by
  cases u
  · refine ⟨H.1, fun i n r e q' => ?_⟩
    rw [Mir.restage_pool] at e; split_ifs at e
    · cases e; exact (q _ q').elim
    · exact H.2 i n r e q'
  · exact H
  · obtain ⟨a1, a2, a3, a4, a5, a6, H⟩ := H
    exact ⟨a1, a2, a3, a4, a5, a6, fun b hb => ⟨(H b hb).1.restage, (H b hb).2⟩⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, H⟩ := H
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun b hb => ⟨(H b hb).1.restage, (H b hb).2⟩⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, H⟩ := H
    exact ⟨a1, a2, a3, a4, a5, a6, a7, fun b hb => (H b hb).restage⟩
  · trivial
theorem VaultOk.far {s s' : Mir Γ} {r v} (H : VaultOk s r v)
    (att : ∀ u ∈ r, ∀ p ∈ pidOf u.stage, ∀ b k, s'.truth.att p b k u.j = s.truth.att p b k u.j) (sd : s'.truth.sd = s.truth.sd)
    (cm : ∀ p b j, s'.ledger.Has (.commit p b j) → s.ledger.Has (.commit p b j)) : VaultOk s' r v := by
  rcases r with _ | ⟨Y, j, u⟩
  · exact H
  cases u <;> first | exact H | exact fun p hp => ⟨fun b k => ((H p hp).1 b k).trans (att _ rfl p hp b k).symm,
    fun b e => sd ▸ (H p hp).2 b (cm _ _ _ e)⟩

namespace Apart
variable {X : Ctx Γ} {h : Ghost Γ} {c : Config (scheme Γ)} {n : ℕ} {Y : Layout Γ} {j : Place Γ} {u u' : Stage Γ}
  {s s' : Mir Γ} {L L' : Rec Γ}
variable (M : Apart X h c n Y j u s L)
include M
theorem honest : Y.S j ∉ X.C := (M.runs _ _ _ M.pool).1
theorem desk : (c.state (Y.S j)).desk = s.book.desk (Y.S j) := (M.state _ M.honest).2.2.1
theorem pos : 0 < Y.blocks.val * Y.size := (M.runs _ _ _ M.pool).2.2.2.1
theorem quiet (U : Unmoved) (q : Quiet X.C s L s' L') :
    Apart X h c n Y j u s' L' := by
  obtain ⟨u1, u2, u3, -, -⟩ := U Γ X s L s' L' h q
  have d : s'.book.desk = s.book.desk := by rw [q.book]
  have e : s'.book.begun = s.book.begun := by rw [q.book]
  refine ⟨u2 M.shut, u1 M.names, d ▸ M.pool, fun i n' r p => ?_, by rw [d, e]; exact M.approved, M.pub, fun i hi => ?_,
    M.corrupt, e ▸ M.begun, d ▸ M.signed, M.silent⟩
  · obtain ⟨a, b, c, d', k⟩ := M.runs i n' r (d ▸ p)
    exact ⟨a, b, e ▸ c, d', fun q => u3 _ _ _ _ (k q)⟩
  · obtain ⟨a, b, c, k⟩ := M.state i hi
    refine ⟨a, b, d ▸ c, fun n' e => d ▸ (k n' e).far (fun _ _ _ _ _ _ => by rw [q.truth]) (by rw [q.truth]) fun p b j ⟨a, m⟩ => ?_⟩
    obtain ⟨l, e, t⟩ := q.ledger
    exact ⟨a, (List.mem_append.1 (e ▸ m :)).resolve_left fun m => t _ m⟩
/-- The other runs hold other names or places. -/
theorem far {pid} (o : h.owner pid j = some n) (l : s.ledger.layout pid = some Y) {i n' r} (e : (s.book.desk i).pool n' = some r)
    (ne : (i, n') ≠ (Y.S j, n)) : ∀ p ∈ pidOf r.stage, (p, r.j) ≠ (pid, j) := by
  rintro p hp q
  obtain ⟨-, e1, -, -, k⟩ := M.runs i n' r e
  obtain ⟨o', l'⟩ := (k ne).owner hp
  cases q
  have := o.symm.trans o'; have := l.symm.trans l'
  simp_all
theorem add {x : Inner Γ} {a att leaf pid} (E : rootCall x) (ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick x)
    (o : h.owner pid j = some n) (l : s.ledger.layout pid = some Y) (at' : ∀ y ∈ Ledger.about s.ledger x, y = (pid, j)) (t : TrueCoins s x a)
    (kept : ∀ p b k j, ∀ u ∈ s.truth.att p b k j, u ∈ att p b k j) (far : ∀ p b k j', (p, j') ≠ (pid, j) → att p b k j' = s.truth.att p b k j')
    (same : ∀ p b k j, s.ledger.Has (.leaf p b k j) → leaf p b k j = s.book.leaf p b k j) :
    Apart X h c n Y j u (s.add x a att leaf) L := by
  refine ⟨shut_add E M.shut, names_add E M.names ok (fun y hy => by simp [at' y hy, o]) t kept, M.pool,
    fun i n' r p => ?_, M.approved, M.pub, fun i hi => ?_, M.corrupt, M.begun, M.signed, M.silent⟩
  · obtain ⟨a, b, c, d', k⟩ := M.runs i n' r p
    exact ⟨a, b, c, d', fun q => stage_add E ok same (fun p' e e' => M.far o l p q p' (by rw [e]; rfl) (at' _ e')) (k q)⟩
  · obtain ⟨a, b, c, k⟩ := M.state i hi
    exact ⟨a, b, c, fun n' e => (k n' e).far (fun r hr p hp _ _ => far _ _ _ _ (M.far o l hr e p hp)) rfl
      fun p b j m => (E.has _ id).1 m⟩
/-- The signer takes the digest and the coins. -/
theorem hold {pid y} (o : h.owner pid j = some n) (l : s.ledger.layout pid = some Y) (free : h.held pid j = none)
    (got : s.ledger.got (.coins pid) = some y.2) : Apart X (h.hold pid j y) c n Y j u s L := by
  have N := M.names
  have K {p j' z} (e : h.held p j' = some z) : (h.hold pid j y).held p j' = some z := by
    simp only [Ghost.hold]; rw [if_neg, e]; intro q; cases q; simp [free] at e
  refine ⟨M.shut, { N with held := ?_, point := ?_, ready := ?_, live := ?_ }, M.pool,
    fun i n' r p => ?_, M.approved, M.pub, M.state, M.corrupt, M.begun, M.signed, M.silent⟩
  · intro p j' z e
    simp only [Ghost.hold] at e; split_ifs at e with q
    · cases q; cases e; exact got
    · exact N.held p j' z e
  · intro lst j' e
    obtain ⟨p, hp, a, r⟩ := N.point lst j' e
    obtain ⟨z, a⟩ := Option.ne_none_iff_exists'.1 a
    exact ⟨p, hp, by simp [K a], r⟩
  · intro p j' tr e
    obtain ⟨a, lst, x, z, Z, hZ, b, r⟩ := N.ready p j' tr e
    exact ⟨a, lst, x, z, Z, hZ, K b, r⟩
  · intro p tr e
    obtain ⟨a, lst, j', z, Z, hZ, o, b, r⟩ := N.live p tr e
    exact ⟨a, lst, j', z, Z, hZ, o, K b, r⟩
  · obtain ⟨a, b, c, d', k⟩ := M.runs i n' r p
    refine ⟨a, b, c, d', fun q => ?_⟩
    have f := M.far o l p q; have S := k q
    generalize r.stage = w at f S
    cases w with
    | named => exact S
    | ended => trivial
    | started p => exact ⟨S.1, S.2.1, (if_neg (f p rfl)).trans S.2.2.1, S.2.2.2⟩
    | _ => exact ⟨S.1, S.2.1, K S.2.2.1, S.2.2.2⟩
end Apart

namespace Amid
variable {X : Ctx Γ} {h : Ghost Γ} {c : Config (scheme Γ)} {n : ℕ} {Y : Layout Γ} {j : Place Γ} {u u' : Stage Γ}
  {s s' : Mir Γ} {L L' : Rec Γ}
theorem start {i} (F : X.Fine c s L) (e : (s.book.desk i).pool n = some ⟨Y, j, u⟩) : Y.S j = i ∧ ∃ h, Amid X h c n Y j u s L ∧
    StageOk X.g s L h n Y j u ∧ VaultOk s (some ⟨Y, j, u⟩) ((c.state i).vault n) ∧ c.shared = s.ideal := by
  obtain ⟨h, N, D⟩ := F.rest
  obtain ⟨hi, rfl, -, -, S⟩ := D.pool i n _ e
  have M := F.same
  refine ⟨rfl, h, ⟨⟨F.shut, N, e, fun i n' r e => ?_, D.approved, M.pub, fun i hi => ?_, M.corrupt, M.begun,
    M.approved, M.quiet⟩, F.fine, F.tabs⟩, S, e ▸ (M.state _ hi).2.2.2 n, M.shared⟩
  · obtain ⟨a, b, c, d, e⟩ := D.pool i n' r e; exact ⟨a, b, c, d, fun _ => e⟩
  · obtain ⟨a, b, c, d⟩ := M.state i hi; exact ⟨a, b, c, fun n' _ => d n'⟩
variable (M : Amid X h c n Y j u s L)
include M
theorem good (S : StageOk X.g s L h n Y j u) (V : VaultOk s (some ⟨Y, j, u⟩) ((c.state (Y.S j)).vault n)) (w : c.shared = s.ideal) :
    X.Fine c s L := by
  refine ⟨M.fine, M.tabs, M.shut, ⟨h, M.names, fun i n' r e => ?_, M.approved⟩, M.pub, fun i hi => ?_, w, M.corrupt, M.begun,
    M.signed, M.silent⟩
  · obtain ⟨a, b, c, d, k⟩ := M.runs i n' r e
    refine ⟨a, b, c, d, ?_⟩
    by_cases q : (i, n') = (Y.S j, n)
    · cases q; cases M.pool.symm.trans e; exact S
    · exact k q
  · obtain ⟨a, b, c, d⟩ := M.state i hi
    refine ⟨a, b, c, fun n' => ?_⟩
    by_cases q : (i, n') = (Y.S j, n)
    · cases q; exact M.pool ▸ V
    · exact d n' q
/-- The run takes its new stage. -/
theorem restage (q : ∀ x, u' ≠ .named x) (y out v w) : Amid X h (afterPool c n Y j y out u' v w) n Y j u' (s.restage (Y.S j) n Y j u') L := by
  have N := M.names
  refine ⟨⟨M.shut, { N with owner := ?_, bound := ?_, msgs := ?_ }, by simp [Mir.restage_pool],
    fun i n' r e => ?_, ?_, M.pub, fun i hi => ?_, fun i => ?_, fun i n' => ?_, fun i n' r e => ?_, fun i n' t => ?_⟩,
    M.fine, { M.tabs with }⟩
  · intro pid j' n' e
    obtain ⟨Y', a1, a2, list, a3, a4, a5⟩ := N.owner pid j' n' e
    refine ⟨Y', a1, a2, list, a3, a4, fun i n r e => ?_⟩
    rw [Mir.restage_pool] at e; split_ifs at e
    · cases e; exact q _
    · exact a5 i n r e
  · simp only [Mir.restage_approved]; exact N.bound
  · simp only [Mir.restage_approved]; exact N.msgs
  · rw [Mir.restage_pool] at e; split_ifs at e with q'
    · cases e; cases q'
      obtain ⟨a, b', c, d, -⟩ := M.runs _ _ _ M.pool
      exact ⟨a, b', c, d, fun k => (k rfl).elim⟩
    · obtain ⟨a, b, c, d, k⟩ := M.runs i n' r e
      exact ⟨a, b, c, d, fun _ => (k q').moved q⟩
  · simp only [Mir.restage_approved]; exact M.approved
  · obtain ⟨s1, s2, s3, s4⟩ := M.state i hi
    by_cases q : i = Y.S j
    · subst q
      simp only [afterPool, stepped, update_self]
      refine ⟨s1, s2, by simp [Mir.restage, s3], fun n' k => ?_⟩
      rw [Mir.restage_pool, if_neg k, update_of_ne fun e => k (by rw [e])]; exact (s4 n' k).restage
    · simp only [afterPool, stepped, update_of_ne q]
      refine ⟨s1, s2, by simp [Mir.restage, s3, q], fun n' k => ?_⟩
      rw [Mir.restage_pool, if_neg k]; exact (s4 n' k).restage
  · simpa [Log.Corrupt, Log.add, afterPool, stepped] using M.corrupt i
  · simpa [Log.Started, Log.add, afterPool, stepped, Mir.restage] using M.begun i n'
  · rw [Mir.restage_approved] at e
    simpa [Log.Started, Log.add, afterPool, stepped] using M.signed i n' r e
  · rintro ⟨y', o, l, e, k⟩
    rcases List.mem_cons.1 e with e | e
    · cases e; cases k
    · exact M.silent i n' t ⟨y', o, l, e, k⟩
/-- The end of a step. -/
theorem finish (q : ∀ x, u' ≠ .named x) {v} (S : StageOk X.g s L h n Y j u') (V : VaultOk s (some ⟨Y, j, u'⟩) v) (y out) :
    X.Fine (afterPool c n Y j y out u' v s.ideal) (s.restage (Y.S j) n Y j u') L :=
  (M.restage q y out v _).good (S.moved q) (by simpa [afterPool, stepped] using V.restage) rfl
/-- The pool ends. -/
theorem ends (y out v) : X.Fine (afterPool c n Y j y out .ended v s.ideal) (s.restage (Y.S j) n Y j .ended) L :=
  M.finish (u' := .ended) nofun trivial nofun y out
omit M in
/-- The same end, as the rule for messages asks it. -/
theorem close {d y out v w} {t : Mir Γ} (e : t.book.desk (Y.S j) = d) (e' : (c.state (Y.S j)).desk = d) (q : ∀ x m tr, u' ≠ .ready x m tr)
    (F : X.Fine (afterPool c n Y j y out u' v w) (t.restage (Y.S j) n Y j u') L) :
    X.Fine (stepped c (Y.S j) n (.inr y) out (d.after n Y j u') v w) ((t.readied u').stepped (Y.S j) n (.inr y) (d.after n Y j u')) L := by
  have : t.readied u' = t := by cases u' <;> first | rfl | exact (q _ _ _ rfl).elim
  rw [this, ← e, Mir.stepped_restage, e, ← e']; exact F
theorem begin {pid l' list} (P : Laid pid Y s.ledger l') (gave : L.Gave (.pool Y list) pid) (bytes : ⟨.bytes, list j⟩ ∈ L)
    (spent : ∀ i n' r, (s.book.desk i).pool n' = some r → r.stage ≠ .named (list j)) (free : h.owner pid j = none) :
    Amid X (h.begin pid j n) c n Y j u (s.begin l' pid Y (Y.S j)) L := by
  refine ⟨⟨shut_begin P M.shut, names_begin M.names P M.honest gave M.pos bytes spent free, M.pool,
    fun i n' r p => ?_, M.approved, M.pub, fun i hi => ?_, M.corrupt, M.begun, M.signed, M.silent⟩,
    M.fine, tabs_begin M.tabs M.names P⟩
  · obtain ⟨a, b, c, d', k⟩ := M.runs i n' r p
    exact ⟨a, b, c, d', fun q => stage_begin P free (k q)⟩
  · obtain ⟨a, b, c, k⟩ := M.state i hi
    exact ⟨a, b, c, fun n' e => (k n' e).far (fun _ _ _ _ _ _ => rfl) rfl fun p b j m => by simpa [Mir.begin, P.has] using m⟩
end Amid
end Pingo.Game
