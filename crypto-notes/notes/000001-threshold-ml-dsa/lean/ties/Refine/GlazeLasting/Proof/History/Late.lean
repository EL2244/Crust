import Refine.GlazeLasting.Proof.History.Holds
/-! # The history of the steps from Prove or Fix on -/
noncomputable section
namespace Refine.GlazeLasting.Sign.Rules
open Aeneas Aeneas.Std Rust glaze_lasting Classical
open glaze_lasting.error (Abort)
open Common (Bytes)
open Fips204 (R)
open Glaze (F cshake digest pack)
open Glaze.Steering (challenge Admits)
open GlazeJoined (Setting Key Drawn Bound setting keyOf context cut zeros packF unpackF padCommit cellPad)
open GlazeJoined.Rules (hashes)

variable {C : Check.Fns} {Γ : Setting} {κ : Key} {O : Relation.Fns} {h : List Event} {p q : Pool O.Part} {l : Loaded} {m u : Bytes}
  (ph : ∀ b, Holds C Γ κ p.run b h p.state[b]!) {xp : sign.Pool} (rd : Pool.Reads xp.run p.run)
include rd in
theorem now {c y σ} (e : p.run.session = some σ) : Passed (h ++ [(c, .ok y, l, some xp)]) c y l σ := by
  have := rd.session
  rw [e] at this
  generalize z : xp.run.session = v at this
  cases this with | some a => exact ⟨xp, _, List.mem_append_right _ List.mem_cons_self, z, a⟩
include ph
theorem put2 {d x y s₀ e} (st : q.state = List.set s₀ d x) (h₀ : s₀ = p.state.set d y) (hx : Holds C Γ κ p.run d (h ++ [e]) x) (b : ℕ) :
    Holds C Γ κ p.run b (h ++ [e]) q.state[b]! := put ph (by rw [st, h₀, List.set_set]) hx b
include rd
/-- The call that Prove or Fix keeps has passed its gates. -/
theorem earned {d t q₀ y} (ht : p.take cshake Γ κ m u = .ok (d, t, q₀)) (hc : (q₀.begun cshake Γ d t).run = some (.ok y)) (o : Bool)
    (kind : o ↔ κ.form.1 = 4) {out} (pre : packF (List.ofFn y.1.link) <+: out) :
    Earned Γ κ p.run d o (h ++ [(if o then .fix m u else .prove m u, .ok (.send out), l, some xp)]) y.1 := by
  simp only [Pool.take, test_ok, need_ok, orElse_ok] at ht
  obtain ⟨_, -, d', hd, a, ha, _, ⟨-, lt, -⟩, ht⟩ := ht
  split at ht
  swap
  · cases ht
  rename_i x seed bd sc e
  obtain ⟨rfl, rfl, rfl⟩ : d' = d ∧ _ = t ∧ _ = q₀ := by simpa [pure, Except.pure] using ht
  simp only [Pool.begun, Pool.calling, bind_ok, sure_ok, draw_ok, pure_ok, need_ok, orElse_ok, Pool.toss] at hc
  obtain ⟨_, ⟨ρ, hρ, _, ⟨b1, b2, b3, b4, b5⟩, cells, g1, _, g2, toss, hs, lam, hlam, lanes, hlanes, rfl⟩, _, -, _, -, rfl⟩ := hc
  have := ph d'
  rw [e] at this
  obtain ⟨t, ⟨m₀, v, u', y, y', y'', a1, a2⟩, rfl, a3, ⟨toss', ht', rfl⟩, a4, a5, a6⟩ := this
  obtain rfl : toss = toss' := Option.some.inj (Eq.trans (Eq.symm hs) ht')
  have len : a.k < sc.cts.length := by rw [a4]; simpa [hashes, cut] using lt
  have ct : sc.cts[a.k]! = (cut Γ.hb Γ.per (t.score.drop 12))[a.k]! ++ zeros (64 - Γ.hb) := by
    rw [a4, hashes, getElem!_pos _ _ (by simpa [cut] using lt), List.getElem_map, getElem!_pos _ _ (by simpa [cut] using lt)]
  rw [a5, getElem!_pos _ _ (by simpa using len), List.getElem_map, ← getElem!_pos sc.cts a.k len] at b3
  obtain ⟨z, f, i, w, hw, c1, c2⟩ := a3 a.k lt
  refine ⟨{ t with call := m, called := out, mu := p.run.mu, e := p.run.e }, ⟨kind, m₀, v, u', u, y, y', y'', l, xp, a1.append (List.Sublist.refl _),
    List.forall_mem_append.2 ⟨a2, by simpa using block_named hd⟩, rd.mu.1, rd.e.2⟩, a, ha, toss, ht', ρ, hρ, ⟨lt, rfl, rfl, rfl, ct⟩, rfl, rfl, b1, b2, ⟨_, a6, b4⟩, b5, of_decide_eq_true b3, ⟨cells, g1, g2⟩, hlanes, ⟨lam, hlam, rfl, pre⟩, z, f, i, w, hw,
    Eq.trans ?_ c1, c2⟩
  show x[a.k]!.y = _
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases x[a.k]? <;> rfl
theorem prove_went (kind : κ.form.1 ≠ 4) {y} (s : p.prove cshake Γ κ m u = some (y, q)) : Went C Γ κ (h ++ [(.prove m u, y.map .send, l, some xp)]) p q := by
  rcases after_cases s with ⟨e, rfl, rfl⟩ | ⟨⟨d, t, q₀⟩, ht, s⟩
  · exact stay ph
  obtain ⟨-, -, st, -⟩ := take_ok ht
  obtain ⟨e1, e2⟩ := take_run ht
  have same : Same p.run (q₀.wipe d).run := e1 ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases y with e' | out
  · obtain rfl := keep_error s; exact ⟨same, e2, put ph st trivial⟩
  simp only [keep_ok, bind_ok, pure_ok, Prod.mk.injEq] at s
  obtain ⟨x, hx, _, -, _, -, _, -, rfl, rfl⟩ := s
  exact ⟨same, e2, put2 ph rfl st (earned ph rd ht hx false (by simpa using kind) (by simp only [List.append_assoc, List.prefix_append]))⟩
theorem fix_went (kind : κ.form.1 = 4) {y} (s : p.fix cshake Γ κ m u = some (y, q)) : Went C Γ κ (h ++ [(.fix m u, y.map .send, l, some xp)]) p q := by
  rcases after_cases s with ⟨e, rfl, rfl⟩ | ⟨⟨d, t, q₀⟩, ht, s⟩
  · exact stay ph
  obtain ⟨-, -, st, -⟩ := take_ok ht
  obtain ⟨e1, e2⟩ := take_run ht
  have same : Same p.run (q₀.wipe d).run := e1 ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases y with e' | out
  · obtain rfl := keep_error s; exact ⟨same, e2, put ph st trivial⟩
  simp only [keep_ok, bind_ok, pure_ok, Prod.mk.injEq] at s
  obtain ⟨x, hx, _, -, _, -, _, -, _, -, rfl, rfl⟩ := s
  exact ⟨same, e2, put2 ph rfl st (earned ph rd ht hx true (by simpa using kind) (by simp only [List.append_assoc, List.prefix_append]))⟩
omit ph rd in
theorem sums_ok {c sent sums y} (h : p.readSums c sent sums = .ok y) : (cut 22 p.run.size sent).mapM (fun x => (unpackF 4 x).map Glaze.four) = some y.1 ∧
    y.1[p.run.place]! = c.link ∧ y.2 = MoulinUnaided.Wire.readMod Moulin.P sums := by
  simp only [Pool.readSums, test_ok, need_ok, orElse_ok, pure, Except.pure, Except.ok.injEq, exists_const] at h
  obtain ⟨_, e, -, a, rfl⟩ := h; exact ⟨e, a, rfl⟩
omit ph rd in
theorem weighing_ran {d c links sums vw y} (h : (p.weighing cshake C Γ l d c links sums vw).run = some (.ok y)) :
    Same p.run y.2.2.run ∧ y.2.2.waiting = p.waiting ∧ ∃ σ, p.run.session = some σ ∧ ∃ toss ∈ p.run.toss, ∃ ρ ∈ p.run.record, ∃ lam ∈ Strings.lambda cshake toss (d * Γ.per + c.attempt),
      ∃ σ', (C.check σ l c.group (c.lanes.claims p.run.ask.L ρ sums lam links.sum) vw).run = some (.ok ((y.1, y.2.1), σ')) := by
  simp only [Pool.weighing, bind_ok, pure_ok, sure_ok, draw_ok, orElse_ok, Pool.toss] at h
  obtain ⟨toss, h1, ρ, h2, lam, h3, σ, h5, ⟨⟨k, out⟩, σ'⟩, h4, rfl⟩ := h
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, σ, h5, toss, h1, ρ, h2, lam, h3, σ', h4⟩
theorem weigh_went {y} (s : p.weigh cshake C Γ l m = some (y, q)) : Went C Γ κ (h ++ [(.weigh m, y.map .send, l, some xp)]) p q := by
  rcases after_cases s with ⟨e, rfl, rfl⟩ | ⟨⟨d, c⟩, ht, s⟩
  · exact stay ph
  simp only [test_ok] at ht
  obtain ⟨d', hd, ht⟩ := ht
  split at ht
  swap
  · cases ht
  rename_i c' e
  obtain ⟨rfl, rfl⟩ : d' = d ∧ c' = c := by simpa [pure, Except.pure] using ht
  rcases y with e' | out
  · obtain rfl := keep_error s; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, put ph rfl trivial⟩
  simp only [keep_ok, bind_ok, pure_ok, sure_ok, Prod.mk.injEq] at s
  obtain ⟨_, -, z, hz, y, hy, rfl, rfl⟩ := s
  obtain ⟨a1, a2, σ, hσ, toss, c1, ρ, c2, lam, c3, σ', a3⟩ := weighing_ran hy
  obtain ⟨b1, b2, b3⟩ := sums_ok hz
  rw [b3] at a3
  have := ph d'
  rw [e] at this
  exact ⟨a1, a2, put2 ph rfl (weighing_ok hy).1 ⟨Earned.more this _,
    m, _, _, _, _, l, σ, block_named hd, b1, b2, rfl, ⟨now rd hσ, rfl, rfl, rfl⟩, toss, c1, ρ, c2, lam, c3, _, σ', List.prefix_refl _, a3⟩⟩
omit rd in
theorem call_went {y} (s : p.call cshake m = some (y, q)) : Went C Γ κ (h ++ [(.call m, y.map .send, l, some xp)]) p q := by
  rcases after_cases s with ⟨e, rfl, rfl⟩ | ⟨⟨d, c⟩, ht, s⟩
  · exact stay ph
  simp only [test_ok] at ht
  obtain ⟨d', hd, ht⟩ := ht
  split at ht
  swap
  · cases ht
  rename_i c' e
  obtain ⟨rfl, rfl⟩ : d' = d ∧ c' = c := by simpa [pure, Except.pure] using ht
  rcases y with e' | out
  · obtain rfl := keep_error s; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, put ph rfl trivial⟩
  simp only [keep_ok, bind_ok, pure_ok, sure_ok, Prod.mk.injEq] at s
  obtain ⟨_, -, z, hz, _, -, -, rfl⟩ := s
  have := ph d'
  rw [e] at this
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, put ph rfl ⟨Earned.more this _, m,
    ⟨_, List.mem_append_right _ List.mem_cons_self, _, rfl⟩, block_named hd, (sums_ok hz).1, (sums_ok hz).2.1, rfl, rfl, (sums_ok hz).2.2⟩⟩
theorem open_went {y} (s : p.open cshake C Γ l m = some (y, q)) : Went C Γ κ (h ++ [(.open m, y.map .send, l, some xp)]) p q := by
  rcases after_cases s with ⟨e, rfl, rfl⟩ | ⟨⟨d, c, v⟩, ht, s⟩
  · exact stay ph
  simp only [test_ok] at ht
  obtain ⟨d', hd, ht⟩ := ht
  split at ht
  swap
  · cases ht
  rename_i c' v' e
  obtain ⟨rfl, rfl, rfl⟩ : d' = d ∧ c' = c ∧ v' = v := by simpa [pure, Except.pure] using ht
  rcases y with e' | out
  · obtain rfl := keep_error s; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, put ph rfl trivial⟩
  simp only [keep_ok, bind_ok, pure_ok, sure_ok, Prod.mk.injEq] at s
  obtain ⟨_, -, _, nodes, P, hP, y, hy, rfl, rfl⟩ := s
  have := ph d'
  rw [e] at this
  obtain ⟨a1, a2, σ, hσ, toss, c1, ρ, c2, lam, c3, σ', a3⟩ := weighing_ran hy
  obtain ⟨m₀, ⟨x, b1, b1'⟩, b2, b3, b4, b5, b6, b7⟩ := this.2
  rw [b7] at a3
  exact ⟨a1, a2, put2 ph rfl (weighing_ok hy).1 ⟨this.1.more _,
    m₀, _, _, _, _, l, σ, b2, b3, b4, b6, ⟨⟨x, List.mem_append_left _ b1, b1'⟩, ⟨m, now rd hσ, block_named hd, rfl⟩, b5, rfl, rfl, need_ok.1 nodes,
      orElse_ok.1 hP, rfl⟩, toss, c1, ρ, c2, lam, c3, _, σ', by simp only [List.append_assoc, List.prefix_append], a3⟩⟩
/-- After the tests of Check, the verdict that waits has the history of its block. -/
theorem test_went {d w l'} (hd : p.block m = .ok d) (s : p.test C l d m = some (.ok w, q, l')) : let e : Event := (.answer m, .ok (.write w), l, some xp)
    Same p.run q.run ∧ (∀ b, Holds C Γ κ p.run b (h ++ [e]) q.state[b]!) ∧ ∃ w t y, q.waiting = some (.answer d w t y) ∧
      Earned Γ κ p.run d w.tossed.isSome (h ++ [e]) w.called ∧ ∃ k, w.Ran C Γ p.run d k (h ++ [e]) ∧ Answered C p.run d k t y (h ++ [e]) := by
  obtain ⟨x, hx, s⟩ := Option.map_eq_some_iff.1 s
  rcases x with _ | ⟨w', q', l₁⟩ <;> cases s
  split at hx
  swap
  · exact (throw_ok.1 hx).elim
  rename_i w k e'
  simp only [bind_ok, pure_ok, sure_ok, orElse_ok, Prod.mk.injEq] at hx
  obtain ⟨_, -, σ, hσ, ⟨⟨t, z, l₂⟩, σ'⟩, ht, rfl, rfl, -⟩ := hx
  have := ph d
  rw [e'] at this
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, put ph rfl trivial, w, t, _, rfl, this.1.more _, k, ran_more this.2 _, m, z, l, σ, l₂, σ', now rd hσ,
    block_named hd, rfl, ht⟩

end Refine.GlazeLasting.Sign.Rules
