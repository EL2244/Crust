import Refine.MoulinHelped.Proof.Engine.CheckCalls
import Refine.MoulinHelped.Proof.Engine.CheckForms
import Refine.MoulinHelped.Proof.Wire.Back
open MoulinMajority MoulinMajority.Check MoulinHelped
/-! # Where the check stands between its rounds -/
noncomputable section
namespace Refine.Helped.Check
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Eng Refine.Helped.Pts
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} (X : Tables) {role : Role} {e e' : engine.Engine} {ch : channel.Channel} {H : Here G} {j : ℕ} {t : MoulinHelped.Task G} {i : Party G} {o : PartyState G}

theorem Holds.of (h : Holds role e t i o) (h1 : e'.sizes = e.sizes) (h2 : e'.work.plain = e.work.plain) (h3 : e'.plain_q = e.plain_q)
    (h4 : e'.kept = e.kept) : Holds role e' t i o :=
  ⟨h1 ▸ h.sizes, h.some, by have := h.plain; dsimp only at this ⊢; rwa [h2, h3], by have := h.kept; dsimp only at this ⊢; rwa [h4], rfl⟩
theorem rounds_le (t : MoulinHelped.Task G) : t.rounds.length ≤ 32 := by rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp [Task.rounds, checkRounds, tagTestRounds]
theorem rounds_late (t : MoulinHelped.Task G) {m : ℕ} (h : 28 ≤ m) : t.rounds.getD m [] ≠ (checkRounds t).getD 6 [] := by
  by_cases c : 32 ≤ m
  · rw [List.getD_eq_default _ _ ((rounds_le t).trans c)]; simp [checkRounds]
  · have : m < 32 := by omega
    interval_cases m <;> rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp [Task.rounds, checkRounds, tagTestRounds]
theorem in_bound (h : InCheck H j) : H.l.n - j + 6 < 28 := by
  by_contra c
  exact rounds_late H.l.task (by omega) (h.rounds 6 (by omega))
theorem in_fields (h : InCheck H j) (hj : j < 7) : H.l.fields = (checkRounds H.l.task).getD j [] := by
  have := h.past
  rw [Link.fields, if_pos h.attempts, ← h.rounds j hj, show H.l.n - j + j = H.l.n by omega]
/-- The session stands at step j of the check, and the engine holds its points. -/
structure Stands (role : Role) (e : engine.Engine) (H : Here G) (j : ℕ) : Prop where
  within : InCheck H j
  small : Plan.Small H.l.task.plan H.l.task
  named : role ≠ .follower → H.Named X
  keyed : role = .live → H.Keyed
  holds : Holds role e H.l.task H.l.party H.own
variable {X}
theorem Stands.sent (h : Stands X role e H j) (s : Outgoing G (PartyState G)) : Stands X role e (H.sent' s) j :=
  ⟨⟨h.within.attempts, h.within.start, h.within.past, h.within.few, h.within.rounds⟩, h.small,
    fun r => (h.named r).congr rfl rfl rfl rfl rfl rfl, h.keyed, h.holds⟩
theorem Stands.engine (h : Stands X role e H j) (h' : Holds role e' H.l.task H.l.party H.own) : Stands X role e' H j :=
  ⟨h.within, h.small, h.named, h.keyed, h'⟩
theorem own_after (h : Stands X role e H j) (a x common) : (H.afterAt X a x common).own = H.own := by
  have k := took_afterAt X H a x common; have := h.within.past
  rw [Here.own, Here.own, (k.kept (by omega)).1, k.handed, k.dith (by omega), Task.receives, if_pos h.small.plain.1, if_neg (by omega)]
theorem Stands.after (h : Stands X role e H j) (hj : j < 6) (a x common) : Stands X role e (H.afterAt X a x common) (j + 1) := by
  have k := took_afterAt X H a x common; have := h.within.past; have := in_bound h.within
  refine ⟨⟨by rw [k.link]; exact h.within.attempts, by rw [k.link]; exact h.within.start, by rw [k.n]; omega, by rw [k.n]; omega, ?_⟩,
    k.t ▸ h.small, fun r => (h.named r).afterAt (by omega) a, fun r => ?_, by rw [k.t, k.party, own_after h]; exact h.holds⟩
  · rw [k.n, k.t, show H.l.n + 1 - (j + 1) = H.l.n - j by omega]; exact h.within.rounds
  · unfold Here.Keyed; rw [k.t, k.party, (k.kept (by omega)).2.1]; exact h.keyed r

/-! ## The kinds of abort -/
theorem why_head (h : Stands X role e H j) (hj : j < 7) (a x common) : let H' := H.afterAt X a x common
    H'.l.attempts = 0 ∧ H'.l.task = H.l.task ∧ H'.past.headD {} = (H.landingAt X x common).r ∧
      H.l.task.rounds.getD (H'.l.n - 1) [] = (checkRounds H.l.task).getD j [] := by
  have k := took_afterAt X H a x common
  refine ⟨by rw [k.link]; exact h.within.attempts, k.t, by rw [k.past]; rfl, ?_⟩
  rw [k.n, Nat.add_sub_cancel, ← in_fields h.within hj, Link.fields, if_pos h.within.attempts]
theorem why_list (h : Stands X role e H j) (hj : j < 7) {M} (hf : (checkRounds H.l.task).getD j [] = [.list M]) (a x common) :
    (H.afterAt X a x common).why = if (coinOf H.l.task (H.landingAt X x common).r.list).isSome then .badCoin else .inconsistent := by
  obtain ⟨a1, a2, a3, a4⟩ := why_head h hj a x common
  simp only [Here.why, a1, a2, a3, a4, hf, ne_eq, not_true, if_false, List.head?_cons, coinOf, Option.isSome_map, id]
theorem why_gate (h : Stands X role e H 5) (a x common) : let l := (H.landingAt X x common).r.list
    (H.afterAt X a x common).why = if (fit G.point H.l.task.dealers.toFinset H.l.task.f fun j => skip (8, 16) (l j)).isSome ∧
      (fit G.point H.l.task.parties H.l.task.f fun j => cut (8, 16) (l j)).isSome then .falseRelation else .inconsistent := by
  obtain ⟨a1, a2, a3, a4⟩ := why_head h (by omega) a x common
  simp only [Here.why, a1, a2, a3, a4, checkRounds, ne_eq, not_true, if_false, List.getD_cons_succ, List.getD_cons_zero, List.head?_cons,
    h.small.plain.1, if_true]

/-! ## What the engine holds at each step -/
/-- The sums for the test of degrees. -/
def FitsAre (role : Role) (e : engine.Engine) (t : MoulinHelped.Task G) (i : Party G) (o : PartyState G) (r₀ : Kp × Kq) : Prop :=
  ∃ a b : alloc.vec.Vec U8, e.fits.val = [a, b] ∧
    (role ≠ .follower → bytes a.val = MoulinHelped.pack [(false, 8), (true, 16)] (fitSum (t.plan.kept, t.plan.keptModQ) r₀ (t.plan.points t i o true))) ∧
    (Deals role t i → bytes b.val = MoulinHelped.pack [(false, 8)] (fitSum ((t.plan.count t false).1 - 8, 0) r₀ (t.plan.points t i o false)))
/-- The claim that joins all relations. -/
def Joined (role : Role) (e : engine.Engine) (t : MoulinHelped.Task G) (i : Party G) (o : PartyState G) (seen : List OpenedRelation) (r₀ : Kp × Kq) : Prop :=
  if Deals role t i then ∃ c, e.claim = some c ∧ ClaimIs c r₀.1 r₀.1 (claim1 t.plan t i seen r₀ o) ∧ c.y.val.length ≤ t.plan.k1 * t.plan.k2
  else e.claim = none
/-- The claim c after the first fold. -/
def Folded (role : Role) (e : engine.Engine) (t : MoulinHelped.Task G) (i : Party G) (c : Pairs) : Prop := Deals role t i →
  ∃ (x y : alloc.vec.Vec KP) (z : KP), e.folded.val = [x, y] ∧ (show Array KP 1#usize from e.z).val = [z] ∧
    KsAre x.val (t.plan.k2 + 1) c.x ∧ KsAre y.val (t.plan.k2 + 1) c.y ∧ KIs z c.z
/-- The values of H at n points: the sums τ plus the masks from place a on. -/
def Summed (role : Role) (e : engine.Engine) (t : MoulinHelped.Task G) (i : Party G) (o : PartyState G) (n a : ℕ) (τ : Sums) : Prop := Deals role t i →
  KsAre (show alloc.vec.Vec KP from e.h).val n fun m => nth τ m + quadAt (own t.plan t i o) (a + 8 * m)
/-- The engine after message j of the check that began in round n, and the rest of the check. -/
inductive Phase (role : Role) (e : engine.Engine) (t : MoulinHelped.Task G) (i : Party G) (o : PartyState G) (n : ℕ) : ℕ → CheckRest G → Prop
  | one seen a : EngineAt role e t i o seen a [] 0 [] false → (seen.map (·.1.1.length)).sum ≤ t.plan.products →
      Phase role e t i o n 1 (k1 t.plan t i seen n)
  | two seen r₀ : FitsAre role e t i o r₀ → Joined role e t i o seen r₀ → Phase role e t i o n 2 (k2 t.plan t i seen n r₀)
  | three seen r₀ τ₂ : FitsAre role e t i o r₀ → Joined role e t i o seen r₀ → Summed role e t i o (2 * t.plan.k1 - 2) 24 τ₂ →
      Phase role e t i o n 3 (k3 t.plan t i seen n r₀ τ₂)
  | four seen r₀ τ₂ r₁ : FitsAre role e t i o r₀ → Folded role e t i (claim3 t.plan t i seen r₀ τ₂ r₁ o) →
      Phase role e t i o n 4 (k4 t.plan t i seen r₀ τ₂ r₁)
  | five seen r₀ τ₂ r₁ τ₄ : FitsAre role e t i o r₀ → Folded role e t i (claim3 t.plan t i seen r₀ τ₂ r₁ o) →
      Summed role e t i o (2 * t.plan.k2) (16 * t.plan.k1 + 24) τ₄ → Phase role e t i o n 5 (k5 t.plan t i seen r₀ τ₂ r₁ τ₄)
  | six : Phase role e t i o n 6 (k6 t)
variable (X) in
def At (role : Role) (e : engine.Engine) (H : Here G) (j : ℕ) (k : CheckRest G) : Prop :=
  Stands X role e H (j - 1) ∧ H.spread = false ∧ ∃ n, n + j = H.l.n + 2 ∧ Phase role e H.l.task H.l.party H.own n j k

/-! ## Messages -/
variable {k : CheckRest G} {n : ℕ} {m : alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)}
theorem sends (hc : ChannelIs role true 0 ch H) (h : Stands X role e H j) (hj : j < 6) (hn : n + j = H.l.n + 1)
    (hp : Phase role e H.l.task H.l.party H.own n (j + 1) k) {s : Outgoing G (PartyState G)} (h1 : s.step = .other) (h2 : s.spread = false) {f : MoulinHelped.Field G}
    (hf : (checkRounds H.l.task).getD j [] = [f]) (hm : PartIs X role (H.sent' s) (s.body H.own) [f] m)
    (he : isTagged f → ∀ i ∈ f.senders H.l.task, i ∈ s.echo) (hs : ∀ w x, f ≠ .batched w x)
    (hb : role = .live → s.lists → isListed f ∧ f ≠ .nonces ∧ H.l.party ∈ f.senders H.l.task ∧
      (s.body H.own).entry H.l.party = cut (Form.span (f.entry H.l.task H.l.party)) ((s.body H.own).entry H.l.party)) :
    CheckSends X role (At X role) H (j + 1) s k e m := by
  have e1 : (H.sent' s).l.fields = [f] := (in_fields (h.sent s).within (by omega)).trans hf
  have ok : RoundOk (H.sent' s).l := roundOk_session hc.group.sound h.within.attempts (.inl h.small.plain.2)
  have := h.within.past
  refine ⟨h1, h2, PartIs.message X (e1 ▸ hm), ⟨ok, fun r _ => ⟨show H.l.n ≠ 0 by omega, h.keyed r⟩, fun g hg tg a ha => ?_, fun _ w x hx => ?_⟩,
    fun r => ?_, h.sent s, h2, n, show n + (j + 1) = H.l.n + 2 by omega, hp⟩
  · obtain rfl : g = f := by simpa [e1] using hg
    refine he tg a ?_
    cases g <;> first | exact List.mem_of_mem_filter ha | cases tg
  · exact absurd (by simpa [e1] using hx : Field.batched w x = f).symm (hs w x)
  · by_cases c : s.lists
    · obtain ⟨b1, b2, b3, b4⟩ := hb r c
      exact back_of_cut X ok h2 (by simp [e1]) b1 b2 b3 b4
    · exact back_of_quiet X (show s.lists = false by simpa using c)
/-- A list of coins. -/
theorem sends_coin (hc : ChannelIs role true 0 ch H) (h : Stands X role e H j) (hj : j < 6) (hn : n + j = H.l.n + 1)
    (hp : Phase role e H.l.task H.l.party H.own n (j + 1) k) {M : Form} (hf : (checkRounds H.l.task).getD j [] = [.list M]) {x : PartyState G → Vals}
    (hx : x H.own = cut M.span (x H.own)) {c : wire.Field} {p : alloc.vec.Vec U8} (hm : m.1.val = [c] ∧ m.2.val = [p])
    (h1 : FieldIs H.l c (.list M)) (h2 : Deals role H.l.task H.l.party → bytes p.val = MoulinHelped.pack M (x H.own)) :
    CheckSends X role (At X role) H (j + 1) (lists H.l.party H.l.task.dealers.toFinset ∅ x) k e m := by
  refine sends hc h hj hn hp rfl rfl hf ⟨?_, ?_⟩ (by simp [isTagged]) (by simp) fun _ c => ?_
  · rw [hm.1]; exact .cons ⟨h1.route, trivial, h1.senders, h1.entry, h1.targets, h1.given⟩ .nil
  · rw [hm.2]
    refine .cons (fun r a => (h2 ⟨r, a⟩).trans ?_) .nil
    show _ = MoulinHelped.pack M (if H.l.party ∈ H.l.task.dealers.toFinset then _ else _)
    rw [if_pos (show H.l.party ∈ H.l.task.dealers.toFinset from List.mem_toFinset.2 a)]
  · have a : H.l.party ∈ H.l.task.dealers.toFinset := by simpa [lists] using c
    refine ⟨rfl, by simp, List.mem_toFinset.1 a, ?_⟩
    simp only [lists, if_pos a]; exact hx
end Refine.Helped.Check
