import Pingo.Game.Wire.Step.Adds

/-! # Pingo: what holds inside a step of a block -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- The real game with the vault `v` in run `n` of party `i`. -/
def withVault (c : Config (scheme Γ)) (i : Party Γ) (n : ℕ) (v : Vault Γ) : Config (scheme Γ) :=
  { c with state := update c.state i { c.state i with vault := update (c.state i).vault n v } }
/-- What holds inside a step of block `b` in run `n`, apart from the state of this block. -/
structure Mid (X : Ctx Γ) (h : Ghost Γ) (c : Config (scheme Γ)) (n : ℕ) (Y : Layout Γ) (j : Place Γ) (x : Pool Γ)
    (m : Place Γ → Roots Γ) (tr : Dig) (b : Serial) (s : Mir Γ) (L : Rec Γ) (v : Vault Γ) : Prop where
  fine : ¬ s.truth.bad
  tabs : Tabs X.g X.C X.p.key s L
  shut : Shut X.C s
  names : Names X.g X.C X.p.key s L h
  pool : (s.book.desk (Y.S j)).pool n = some ⟨Y, j, .ready x m tr⟩
  runs : ∀ i n' r, (s.book.desk i).pool n' = some r → i ∉ X.C ∧ r.L.S r.j = i ∧ s.book.begun i n' ∧ 0 < r.L.blocks.val * r.L.size ∧
    ((i, n') ≠ (Y.S j, n) → StageOk X.g s L h n' r.L r.j r.stage)
  approved : ∀ i n r, (s.book.desk i).approved n = some r → s.book.begun i n ∧ r.2.1.length < 256
  own : StageOk X.g s L h n Y j (.ready { x with block := update x.block b .used } m tr)
  same : Match X.C s X.p X.part (withVault c (Y.S j) n v)

theorem withVault_self (c : Config (scheme Γ)) (i : Party Γ) (n : ℕ) : withVault c i n ((c.state i).vault n) = c := by
  simp [withVault]
theorem StageOk.owner {g s L h n Y j u pid} (H : StageOk (Γ := Γ) g s L h n Y j u) (e : pid ∈ pidOf u) :
    h.owner pid j = some n ∧ s.ledger.layout pid = some Y := by
  cases u <;> cases e <;> exact ⟨H.1, H.2.1⟩

namespace Mid
variable {X : Ctx Γ} {h : Ghost Γ} {c : Config (scheme Γ)} {n : ℕ} {Y : Layout Γ} {j : Place Γ} {x : Pool Γ}
  {m : Place Γ → Roots Γ} {tr : Dig} {b : Serial} {s s' : Mir Γ} {L L' : Rec Γ} {v v' : Vault Γ}
theorem start {i} (F : X.Fine c s L) (e : (s.book.desk i).pool n = some ⟨Y, j, .ready x m tr⟩) (hb : b < Y.blocks) :
    Y.S j = i ∧ ∃ h, Mid X h c n Y j x m tr b s L ((c.state i).vault n) ∧ BlockOk X.g s L Y j x.pid tr b (x.block b) := by
  obtain ⟨h, N, D⟩ := F.rest
  obtain ⟨-, rfl, -, -, a1, a2, a3, a4, a5, a6, a7, B⟩ := D.pool i n _ e
  refine ⟨rfl, h, ⟨F.fine, F.tabs, F.shut, N, e, fun i n' r e => ?_, D.approved, ⟨a1, a2, a3, a4, a5, a6, a7, fun b' hb' => ?_⟩,
    (withVault_self c _ n).symm ▸ F.same⟩, B b hb⟩
  · obtain ⟨a, b, c, d, e⟩ := D.pool i n' r e; exact ⟨a, b, c, d, fun _ => e⟩
  · by_cases q : b' = b
    · subst q; simp only [update_self]; trivial
    · simp only [update_of_ne q]; exact B b' hb'
variable (M : Mid X h c n Y j x m tr b s L v)
include M
theorem honest : Y.S j ∉ X.C := (M.runs _ _ _ M.pool).1
theorem layout : s.ledger.layout x.pid = some Y := M.own.2.1
theorem vault : (∀ b k, v.att b k = s.truth.att x.pid b k j) ∧ ∀ b, s.ledger.Has (.commit x.pid b j) → v.sd b = s.truth.sd x.pid b j := by
  have := (M.same.state _ M.honest).2.2.2 n
  rw [M.pool] at this
  simpa [withVault] using this x.pid rfl
theorem shared : c.shared = ⟨s.truth.tapes, s.truth.fair, s.book.started, s.book.passed⟩ := M.same.shared
theorem quiet (U : Unmoved) (q : Quiet X.C s L s' L') (f : ¬ s'.truth.bad) (T : Tabs X.g X.C X.p.key s' L') :
    Mid X h c n Y j x m tr b s' L' v := by
  obtain ⟨u1, u2, u3, -, u5⟩ := U Γ X s L s' L' h q
  have d : s'.book.desk = s.book.desk := by rw [q.book]
  have e : s'.book.begun = s.book.begun := by rw [q.book]
  refine ⟨f, T, u2 M.shut, u1 M.names, d ▸ M.pool, fun i n' r p => ?_, by rw [d, e]; exact M.approved, u3 _ _ _ _ M.own, u5 _ M.same⟩
  obtain ⟨a, b, c, d', k⟩ := M.runs i n' r (d ▸ p)
  exact ⟨a, b, e ▸ c, d', fun q => u3 _ _ _ _ (k q)⟩
/-- The other runs hold other names or places. -/
theorem far {i n' r} (e : (s.book.desk i).pool n' = some r) (ne : (i, n') ≠ (Y.S j, n)) :
    ∀ pid ∈ pidOf r.stage, (pid, r.j) ≠ (x.pid, j) := by
  rintro pid hp q
  obtain ⟨-, e1, -, -, k⟩ := M.runs i n' r e
  obtain ⟨o, l⟩ := (k ne).owner hp
  cases q
  have := M.own.1.symm.trans o; have := M.layout.symm.trans l
  simp_all
theorem adds (U : Unmoved) {y a} (A : Adds X.C s s' y a (x.pid, b, j)) (r : L <:+ L') (T : Tabs X.g X.C X.p.key s' L')
    (free : ∀ pid b j, y = .commit pid b j → ∀ ct Y, s.ledger.place ct = some (pid, b, Y) → ¬ s.ledger.Has (.bind ct j))
    (sc : ∀ pid b k j c, y = .score pid b k j c → Stands X.g X.p.key s L' pid b k j c)
    (att : ∀ b k, v'.att b k = s'.truth.att x.pid b k j)
    (sd : ∀ b, s'.ledger.Has (.commit x.pid b j) → v'.sd b = s'.truth.sd x.pid b j) : Mid X h c n Y j x m tr b s' L' v' := by
  have e : s'.book.begun = s.book.begun := by rw [A.book]
  obtain ⟨u1, -, u3, -⟩ := U Γ X s L s L' h ⟨r, fun _ _ => id, rfl, ⟨[], rfl, nofun⟩, fun _ _ => .inl, rfl, rfl⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, B⟩ := u3 _ _ _ _ M.own
  refine ⟨A.bad ▸ M.fine, T, A.shut M.shut, A.names (u1 M.names) (by simp [a1]) (by simp [a4]) free sc, A.desk ▸ M.pool,
    fun i n' r p => ?_, by rw [A.desk, e]; exact M.approved,
    ⟨a1, A.layout ▸ a2, a3, a4, A.kappas.2 a5, a6, a7, fun b' hb => ?_⟩, M.same.pub, fun i hi => ?_, ?_, M.same.corrupt,
    e ▸ M.same.begun, A.desk ▸ M.same.approved, M.same.quiet⟩
  · rw [A.desk] at p
    obtain ⟨a, b, c, d', k⟩ := M.runs i n' r p
    exact ⟨a, b, e ▸ c, d', fun q => A.stage (M.far p q) (u3 _ _ _ _ (k q))⟩
  · by_cases q : b' = b
    · subst q; simp only [update_self]; trivial
    · exact A.block (by simp [q]) (B b' hb)
  · obtain ⟨s1, s2, s3, s4⟩ := M.same.state i hi
    rw [A.desk]
    by_cases q : i = Y.S j
    · subst q
      simp only [withVault, update_self] at s1 s2 s3 s4 ⊢
      refine ⟨s1, s2, s3, fun n' => ?_⟩
      by_cases q : n' = n
      · subst q; rw [M.pool, update_self]; rintro _ ⟨⟩; exact ⟨att, sd⟩
      · have := s4 n'
        rw [update_of_ne q] at this ⊢
        exact A.vault (fun u hu => M.far hu (by simp [q])) this
    · simp only [withVault, update_of_ne q] at s1 s2 s3 s4 ⊢
      exact ⟨s1, s2, s3, fun n' => A.vault (fun u hu => M.far hu (by simp [q])) (s4 n')⟩
  · rw [A.book, A.truth]; exact M.same.shared
end Mid

/-- The state with a new stage of run `n` of party `i`. -/
def Mir.restage (s : Mir Γ) (i : Party Γ) (n : ℕ) (Y : Layout Γ) (j : Place Γ) (u : Stage Γ) : Mir Γ :=
  { s with book := { s.book with desk := update s.book.desk i ((s.book.desk i).after n Y j u) } }
theorem Mir.restage_approved (s : Mir Γ) (i n Y j u i') : ((s.restage i n Y j u).book.desk i').approved = (s.book.desk i').approved := by
  by_cases q : i' = i
  · subst q; simp [Mir.restage, Desk.after]
  · simp [Mir.restage, q]
theorem Mir.restage_pool (s : Mir Γ) (i n Y j u i' n') : ((s.restage i n Y j u).book.desk i').pool n' =
    if (i', n') = (i, n) then some ⟨Y, j, u⟩ else (s.book.desk i').pool n' := by
  by_cases q : i' = i
  · subst q; simp [Mir.restage, Desk.after, update_apply]
  · simp [Mir.restage, q]
theorem BlockOk.restage {g} {s : Mir Γ} {L Y j pid tr b u i n Y' j' u'} (H : BlockOk g s L Y j pid tr b u) :
    BlockOk g (s.restage i n Y' j' u') L Y j pid tr b u := by cases u <;> exact H
theorem StageOk.restage {g} {s : Mir Γ} {L h n Y j u i n' Y' j' x m tr} (H : StageOk g s L h n Y j u) :
    StageOk g (s.restage i n' Y' j' (.ready x m tr)) L h n Y j u := by
  cases u
  · refine ⟨H.1, fun i n r e q => ?_⟩
    rw [Mir.restage_pool] at e; split_ifs at e
    · cases e; cases q
    · exact H.2 i n r e q
  · exact H
  · obtain ⟨a1, a2, a3, a4, a5, a6, H⟩ := H
    exact ⟨a1, a2, a3, a4, a5, a6, fun b hb => ⟨(H b hb).1.restage, (H b hb).2⟩⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, H⟩ := H
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun b hb => ⟨(H b hb).1.restage, (H b hb).2⟩⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, H⟩ := H
    exact ⟨a1, a2, a3, a4, a5, a6, a7, fun b hb => (H b hb).restage⟩
  · trivial
theorem VaultOk.restage {s : Mir Γ} {r v i n Y j u} (H : VaultOk s r v) : VaultOk (s.restage i n Y j u) r v := by
  rcases r with _ | ⟨_, _, u⟩
  · exact H
  cases u <;> exact H

namespace Mid
variable {X : Ctx Γ} {h : Ghost Γ} {c : Config (scheme Γ)} {n : ℕ} {Y : Layout Γ} {j : Place Γ} {x : Pool Γ}
  {m : Place Γ → Roots Γ} {tr : Dig} {b : Serial} {s : Mir Γ} {L : Rec Γ} {v : Vault Γ} (M : Mid X h c n Y j x m tr b s L v)
include M
theorem late : s.book.late x.pid := (M.names.ready _ _ _ M.own.2.2.2.1).1
/-- The end of the step, with the new state `u` of the block. -/
theorem finish {u} (B : BlockOk X.g s L Y j x.pid tr b u) (y : In Γ) (out) :
    let z : Stage Γ := .ready { x with block := update x.block b u } m tr
    X.Fine ⟨c.log.add (.step (Y.S j) n (.inr y) out []), update c.state (Y.S j) { c.state (Y.S j) with
      desk := (c.state (Y.S j)).desk.after n Y j z, vault := update (c.state (Y.S j)).vault n v }, c.shared⟩
      (s.restage (Y.S j) n Y j z) L := by
  intro z
  have N := M.names; have S := M.same
  refine ⟨M.fine, { M.tabs with }, M.shut, ⟨h, { N with owner := ?_, bound := ?_, msgs := ?_ }, fun i n' r e => ?_, ?_⟩,
    S.pub, fun i hi => ?_, S.shared, fun i => ?_, fun i n' => ?_, fun i n' r e => ?_, fun i n' t => ?_⟩
  · intro pid j' n' e
    obtain ⟨Y', a1, a2, list, a3, a4, a5⟩ := N.owner pid j' n' e
    refine ⟨Y', a1, a2, list, a3, a4, fun i n r e => ?_⟩
    rw [Mir.restage_pool] at e; split_ifs at e
    · cases e; exact fun q => nomatch q
    · exact a5 i n r e
  · simp only [Mir.restage_approved]; exact N.bound
  · simp only [Mir.restage_approved]; exact N.msgs
  · rw [Mir.restage_pool] at e; split_ifs at e with q
    · cases e; cases q
      obtain ⟨a, b', c, d, -⟩ := M.runs _ _ _ M.pool
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, H⟩ := M.own
      refine ⟨a, b', c, d, a1, a2, a3, a4, a5, a6, a7, fun b' hb => ?_⟩
      by_cases q : b' = b
      · subst q; simp only [update_self]; exact B.restage
      · have := H b' hb
        simp only [update_of_ne q] at this ⊢; exact this.restage
    · obtain ⟨a, b, c, d, k⟩ := M.runs i n' r e
      exact ⟨a, b, c, d, (k q).restage⟩
  · simp only [Mir.restage_approved]; exact M.approved
  · obtain ⟨s1, s2, s3, s4⟩ := S.state i hi
    by_cases q : i = Y.S j
    · subst q
      simp only [withVault, update_self] at s1 s2 s3 s4 ⊢
      refine ⟨s1, s2, by simp [Mir.restage, s3], fun n' => ?_⟩
      rw [Mir.restage_pool]; split_ifs with q
      · cases q; rw [update_self]; rintro _ ⟨⟩; exact M.vault
      · exact (s4 n').restage
    · simp only [withVault, update_of_ne q] at s1 s2 s3 s4 ⊢
      refine ⟨s1, s2, by simp [Mir.restage, s3, q], fun n' => ?_⟩
      rw [Mir.restage_pool, if_neg (by simp [q])]; exact (s4 n').restage
  · simpa [Log.Corrupt, Log.add, withVault] using S.corrupt i
  · simpa [Log.Started, Log.add, withVault, Mir.restage] using S.begun i n'
  · rw [Mir.restage_approved] at e
    simpa [Log.Started, Log.add, withVault] using S.approved i n' r e
  · rintro ⟨y', o, l, e, k⟩
    rcases List.mem_cons.1 e with e | e
    · cases e; cases k
    · exact S.quiet i n' t ⟨y', o, l, e, k⟩
end Mid
end Pingo.Game
