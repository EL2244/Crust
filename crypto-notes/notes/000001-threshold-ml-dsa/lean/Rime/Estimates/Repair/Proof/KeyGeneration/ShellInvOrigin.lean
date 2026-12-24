import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvLife
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {S F : Kept T} {L : Seen (Below T)} {p : Description G}
theorem bytes_inj {n : ℕ} {x y : B n} (h : x.bytes = y.bytes) : x = y := List.ofFn_injective h
theorem flight_seal : context "round" ≠ context "certify" := by decide
theorem flight_ack : context "round" ≠ context "ack" := by decide
theorem seal_ack : context "certify" ≠ context "ack" := by decide
theorem Inv.chain (h : Inv g S) (hp : S.1.1.description = some p) {m : ℕ} {q : Past G} (e : S.1.2.past[m]? = some q) :
    Chain g S p q.i (some (.one q.sigma q.rs q.one)) q.steps (S.1.1.runs[m]?.bind (·.2)) := by
  obtain ⟨-, p', hp', x⟩ := h.past m q e
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
  exact x.2.2.2.2.2.2
theorem Inv.pid (h : Inv g S) (hp : S.1.1.description = some p) {m : ℕ} {q : Past G} (e : S.1.2.past[m]? = some q) : Has g S.2 (.description p) := by
  obtain ⟨-, p', hp', x⟩ := h.past m q e
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
  exact x.1
theorem Inv.length (h : Inv g S) : S.1.2.past.length = S.1.1.runs.length := by simpa using congrArg List.length h.seats
theorem Inv.record (h : Inv g S) {m : ℕ} {i a} (e : S.1.1.runs[m]? = some (i, a)) : ∃ q : Past G, S.1.2.past[m]? = some q ∧ q.i = i := by
  have := congrArg (·[m]?) h.seats
  simp only [List.getElem?_map, e, Option.map_some] at this
  exact Option.map_eq_some_iff.1 this
theorem Inv.sealed (h : Inv g S) (hp : S.1.1.description = some p) {m gid V P b} (s : Sealed S.1 m gid V P b) : ∃ q : Past G, S.1.2.past[m]? = some q ∧
    S.1.1.runs[m]?.bind (·.2) = none ∧ ∃ e₁ s₂ e₂ E e₃ z e₄ x secret, At₄ g S p q e₁ s₂ e₂ E e₃ z e₄ V P b x gid secret := by
  obtain ⟨q, e, a, r, x, s⟩ := s
  obtain ⟨n, e₁, s₂, e₂, E, e₃, z, e₄, secret, y⟩ := (h.chain hp e).sealed s
  exact ⟨q, e, n, e₁, s₂, e₂, E, e₃, z, e₄, x, secret, y⟩
theorem once {s : Now T} (h : ¬ Twice s) {m m' : ℕ} {q q' : Past G} (e : s.2.past[m]? = some q) (e' : s.2.past[m']? = some q')
    (n : q.one.nonce = q'.one.nonce) : m = m' := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 e; obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 e'
  exact (List.Nodup.getElem_inj_iff (not_not.1 h) (i := m) (j := m') (hi := by simpa) (hj := by simpa)).1 (by simpa using n)
theorem Ext.nth (h : Ext S F) {m k : ℕ} {q q' : Past G} {x} (e : S.1.2.past[m]? = some q) (e' : F.1.2.past[m]? = some q')
    (n : q.steps[k]? = some x) : q'.steps[k]? = some x := by
  obtain ⟨q'', a, -, -, -, -, ⟨l, b⟩, -⟩ := h.past m q e
  obtain rfl : q'' = q' := Option.some.inj (a.symm.trans e')
  rw [← b, List.getElem?_append_left (List.getElem?_eq_some_iff.1 n).1, n]
theorem Ext.sealed (h : Ext S F) {m gid V P b} (s : Sealed S.1 m gid V P b) : Sealed F.1 m gid V P b := by
  obtain ⟨q, e, a, r, x, s⟩ := s
  obtain ⟨q', a', -, -, -, -, b', -⟩ := h.past m q e
  exact ⟨q', a', a, r, x, b'.subset s⟩
def rootOf' (g : (z : Ora T ⊕ Cell G) → Below T z) : Root G → Dig | .inl p => at' g (.description p) | .inr x => at' g (.other x)
theorem eval_root (i : Party G) (z : Root G) : Hop.eval (reads g i) (z.value (T := T)).run = some (rootOf' g z) := by cases z <;> rfl
theorem Foreign.ne (h : Inv g S) (hp : S.1.1.description = some p) (s : S.2 ⊆ L) (a : Apart mark L) (hh : Has g L (.description p)) {z : Root G}
    (f : Foreign g S z) : rootOf' g z ≠ at' g (.description p) := fun e => by
  cases z with
  | inl p' =>
    cases ((f.1.has (x := .description p') (List.mem_singleton.2 rfl) rfl).mono s).same a hh (congrArg some e)
    exact (h.params p hp).1 (f.2 p rfl)
  | inr x => cases ((f.1.has (x := .other x) (List.mem_singleton.2 rfl) rfl).mono s).same a hh (congrArg some e)
theorem Foreign.ne_view (s : S.2 ⊆ L) (a : Apart mark L) {V k es c} (hh : Has g L (.view V k es c)) {z : Root G}
    (f : Foreign g S z) : rootOf' g z ≠ at' g (.view V k es c) := fun e => by
  cases z with
  | inl p' => cases ((f.1.has (x := .description p') (List.mem_singleton.2 rfl) rfl).mono s).same a hh (congrArg some e)
  | inr x => cases ((f.1.has (x := .other x) (List.mem_singleton.2 rfl) rfl).mono s).same a hh (congrArg some e)
theorem flight_origin (h : Inv g S) (hp : S.1.1.description = some p) (s : S.2 ⊆ L) (a : Apart mark L) (hh : Has g L (.description p))
    {e₁ : Party G → FirstEntry} (v : Viewed g L (at' g (.description p)) 1 fun j => .one (e₁ j)) {j : Party G} {x : SecondEntry G} (he : Has g L (.entry (.two x)))
    (hf : Has g L (.round (view₁ (plainly g) p e₁) 2 (number j) (at' g (.entry (.two x)))))
    (y : (j, context "round", (flightOf (plainly g) (view₁ (plainly g) p e₁) j x).bytes) ∈ S.1.2.signed) :
    ∃ (m : ℕ) (q : Past G), S.1.2.past[m]? = some q ∧ q.i = j ∧ ∃ s₂, At₁ g S p q e₁ s₂ ∧ secondOf (plainly g) q.sigma q.rs (view₁ (plainly g) p e₁) = x := by
  rcases h.signed _ y with ⟨q, hq, rfl, σ, rs, x', e, m, s', d, t, p', hp', k⟩ | ⟨_, _, _, _, _, _, _, _, _, k⟩ | ⟨w, f, n, c, m, rnd, k, e, u⟩
  · obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
    obtain ⟨m', hm⟩ := List.getElem?_of_mem hq
    have c := h.chain hp hm
    obtain ⟨e', s₂, b, -⟩ := c.at₁ (c.place t)
    have := Option.some.inj ((c.place t).symm.trans b.nth)
    simp only [Prod.mk.injEq, Reply.one.injEq, Message.two.injEq] at this
    obtain ⟨-, rfl, ⟨rfl, rfl⟩, -⟩ := this
    rw [eval_view] at k
    have k := hf.same a (b.flight.mono s) (congrArg some (bytes_inj (Prod.mk.inj k).2))
    simp only [Point.round.injEq, true_and] at k
    have k' := (v.same a (b.viewed.mono s) k.1).2.2
    obtain rfl : e₁ = e := funext fun j => by simpa using congrFun k' j
    exact ⟨m', q, hm, rfl, _, b, by simpa using (b.entry.mono s).same a he (congrArg some k.2.symm)⟩
  · exact (flight_seal (Prod.mk.inj k).1).elim
  · have u' := (Prod.mk.inj u).2; replace u := (Prod.mk.inj u).1
    have r := Ran.of (o := reads g j) (p := planAway (T := T) (S.1.1.vk j) w) (by rw [e]; rfl)
    cases w with
    | run z r => simp only [planAway, eval_optionMap] at e; cases Option.map_eq_some_iff.1 e with | intro _ e => cases e.2
    | reopen z V pub i b x =>
      simp only [planAway, eval_optionBind, eval_root, eval_H, Option.bind_some, eval_test, bind_test, eval_optionMap] at e
      split_ifs at e; cases e
    | ack gid rnd => cases e; exact (flight_ack u).elim
    | certify z V pub i x tail rnd =>
      simp only [planAway, eval_optionBind, eval_root, eval_H, Option.bind_some, eval_optionPure] at e; cases e; exact (flight_seal u).elim
    | round V k i d rnd =>
      obtain ⟨r1, V', e', r2⟩ := Ran.bind r
      simp only [planAway, eval_optionBind, e', eval_H, Option.bind_some, eval_optionPure] at e; cases e
      have k := hf.same a ((n.has r2.hash.1 rfl).mono s) (congrArg some (bytes_inj u'))
      simp only [Point.round.injEq] at k
      obtain rfl := k.1
      exfalso
      cases V with
      | root z => rw [Trail.value, eval_root] at e'; exact (f z rfl).ne_view s a v.1 (Option.some.inj e')
      | near z t =>
        have r3 := (Ran.peel r1 (eval_root ..)).2 (List.mem_singleton.2 rfl)
        simp only [Trail.value, eval_optionBind, eval_root, Option.bind_some, eval_H] at e'
        have := ((n.has r3 rfl).mono s).same a v.1 (congrArg some (Option.some.inj e'))
        exact (f z rfl).ne h hp s a hh (Point.view.inj this).1
      | far V t t' =>
        have r3 := Ran.hash r1
        have := ((n.has (r3.2.2 (List.mem_singleton.2 rfl)) rfl).mono s).same a v.1 (congrArg some (Option.some.inj e'))
        cases ((n.has r3.1 rfl).mono s).same a hh (congrArg some (Point.view.inj this).1)
theorem seal_origin (h : Inv g S) (s : S.2 ⊆ L) (a : Apart mark L) {j : Party G} {gid k b} (hs : Has g L (.certify gid k b))
    (y : (j, context "certify", B.bytes (at' g (.certify gid k b))) ∈ S.1.2.signed) :
    (∃ x, Logged g S (.inr (.seed j (.mac gid k x))) ∧ b.2 = g (.inr (.seed j (.mac gid k x)))) ∧
    ((∃ (m : ℕ) (q : Past G), S.1.2.past[m]? = some q ∧ q.i = j ∧ k = number j ∧ ∃ V P, Sealed S.1 m gid V P b) ∨
      ∃ z V pub, Foreign g S z ∧ Has g S.2 (.group (rootOf' g z) V pub) ∧ gid = at' g (.group (rootOf' g z) V pub)) := by
  rcases h.signed _ y with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, k⟩ | ⟨m, q, hm, rfl, gid', V, P, b', t, k⟩ | ⟨w, f, n, c, m, rnd, k, e, u⟩
  · exact (flight_seal (Prod.mk.inj k).1.symm).elim
  · obtain ⟨-, p, hp, -⟩ := h.past m q hm
    obtain ⟨q', hq, -, _, _, _, _, _, _, _, _, x, u⟩ := h.sealed hp t
    obtain rfl : q = q' := Option.some.inj (hm.symm.trans hq)
    cases hs.same a (u.sealed.mono s) (congrArg some (bytes_inj (Prod.mk.inj k).2))
    exact ⟨⟨x, u.mac⟩, .inl ⟨m, q, hm, rfl, rfl, V, P, t⟩⟩
  · have u' := (Prod.mk.inj u).2; replace u := (Prod.mk.inj u).1
    have r := Ran.of (o := reads g j) (p := planAway (T := T) (S.1.1.vk j) w) (by rw [e]; rfl)
    cases w with
    | run z r => simp only [planAway, eval_optionMap] at e; cases Option.map_eq_some_iff.1 e with | intro _ e => cases e.2
    | reopen z V pub i b x =>
      simp only [planAway, eval_optionBind, eval_root, eval_H, Option.bind_some, eval_test, bind_test, eval_optionMap] at e
      split_ifs at e; cases e
    | ack gid rnd => cases e; exact (seal_ack u).elim
    | round V k i d rnd =>
      obtain ⟨-, V', e', -⟩ := Ran.bind r
      simp only [planAway, eval_optionBind, e', eval_H, Option.bind_some, eval_optionPure] at e; cases e; exact (flight_seal u.symm).elim
    | certify z V pub i x tail rnd =>
      simp only [planAway, eval_optionBind, eval_root, eval_H, Option.bind_some, eval_optionPure] at e; cases e
      have r1 := (Ran.peel r (eval_root ..)).hash
      have r2 := r1.2.hash
      cases hs.same a ((n.has r2.2.hash.2.hash.1 rfl).mono s) (congrArg some (bytes_inj u'))
      exact ⟨⟨x, n.mac r2.1, rfl⟩, .inr ⟨z, V, pub, f z rfl, n.has r1.1 rfl, rfl⟩⟩
end Rime.Estimates.Repair.Still.Keygen.Shell
