import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsLog
-- A copy of `Glaze.Centred.Game.Proof.Sessions.StepsPool` at the constants of ML-DSA-87.
/-! # Sessions: changes of one pool keep the state sane -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t t' : Top Γ} {s s' : Sim Γ} {c c' : Core U Z} {id : B32} {p p' : Pool Γ}

/-- The simulator's state with a new value for one pool. -/
abbrev _root_.Glaze.Game.Sim.put (s : Sim Γ) (id : B32) (p : Pool Γ) : Sim Γ := { s with pools := update s.pools id (some p) }
theorem put_same (hp : p ∈ s.pools id) : s.put id p = s := by rw [Sim.put, ← show s.pools id = some p from hp, update_eq_self]
theorem put_put : (s.put id p).put id p' = s.put id p' := by simp only [Sim.put, update_idem]
theorem put_mem : p ∈ (s.put id p).pools id := update_on
theorem after_put {z : B32 → Option (Pool Γ)} (A : ∀ q ∈ z id, Follows q p') (id') : ∀ q ∈ z id', ∃ q' ∈ update z id (some p') id', Follows q q' := by
  intro q hq
  by_cases e : id' = id
  · subst e; exact ⟨p', update_on, A q hq⟩
  · exact ⟨q, (update_off e).trans hq, .refl q⟩
theorem frame_put (A : ∀ q ∈ s.pools id, Follows q p') (slots : ∀ a, c.1.1 a ≠ none → c'.1.1 a = c.1.1 a)
    (count : c'.1.2 = c.1.2 ∧ c'.2 = c.2) : Frame t s c t (s.put id p') c' :=
  ⟨rfl, fun _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ h => h, fun _ _ _ _ _ sd _ h => ⟨sd, h⟩, rfl, rfl, rfl, rfl, rfl,
    fun _ _ => rfl, le_rfl, slots, count, after_put A⟩
theorem Frame.refl (t : Top Γ) (s : Sim Γ) (c : Core U Z) : Frame t s c t s c :=
  ⟨rfl, fun _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ h => h, fun _ _ _ _ _ sd _ h => ⟨sd, h⟩, rfl, rfl, rfl, rfl, rfl,
    fun _ _ => rfl, le_rfl, fun _ _ => rfl, ⟨rfl, rfl⟩, fun _ q hq => ⟨q, hq, .refl q⟩⟩
/-- A change of one pool, in which no hidden party proves. -/
theorem Sane.repool (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') (F : Frame t s c t (s.put id p') c')
    (ok : PoolOk U Z j g k t (s.put id p') c' id p')
    (quiet : ∀ q ∈ s.pools id, ∀ n, ∀ i ∉ U.1, ∀ ct ch x, q.proved (n, i, ct, ch, x) = none → p'.proved (n, i, ct, ch, x) = none)
    (places : ∀ a, c.1.1 a = none → c'.1.1 a ≠ none → a < N.a ∧ s.base id ≠ none ∧ ∃ n, p'.twists n ≠ none ∧ a = s.place id n) :
    Sane U Z j g N k t (s.put id p') c' := by
  refine H.frame F (fun id' q hq => ?_) (fun i id' h hh => H.heldSame hT F hh fun q hq q' hq' n ct ch x e => ?_) H.approved
    (H.basesSame F rfl) H.next (fun a e e' => ?_) H.contents H.commits
  · by_cases e : id' = id
    · subst e; obtain rfl := Option.mem_unique hq put_mem; exact ok
    · exact H.poolSame hT F ((update_off e).symm.trans hq) (fun _ _ => Iff.rfl) rfl
  · by_cases e' : id' = id
    · subst e'; obtain rfl := Option.mem_unique hq' put_mem; exact quiet q hq n i (H.ledgers i id' h hh).1 ct ch x e
    · exact Option.mem_unique hq ((update_off e').symm.trans hq') ▸ e
  · obtain ⟨h1, h2, n, h3, h4⟩ := places a e e'
    exact ⟨h1, id, n, p', put_mem, h2, h3, h4⟩
/-- The first call to join makes a pool. -/
theorem Sane.newPool (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') (hp : s.pools id = none) {S B} (hS : #S = (Γ.row B.row).T')
    (hB : B.size < 2 ^ 16) : Sane U Z j g N k t (s.put id { set := S, order := B }) c := by
  have hb : s.base id = none := by_contra fun e => H.bases.1 id e hp
  have no : ∀ q, q ∉ s.pools id := by simp [hp]
  refine H.repool hT (frame_put (fun q hq => (no q hq).elim) (fun _ _ => rfl) ⟨rfl, rfl⟩) ?_ (fun q hq => (no q hq).elim)
    fun _ e e' => absurd e e'
  refine ⟨⟨hS, hB, empty_subset _⟩, ⟨fun _ h => absurd rfl h, fun h => absurd rfl h⟩, fun i _ => ⟨by simp, ?_⟩, by simp [hb],
    fun _ => ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩, nofun, fun _ _ _ _ _ _ h => absurd rfl h, nofun,
    fun b v hv => absurd hp (H.made_pool (H.view_made (hv ▸ Option.some_ne_none v))), fun b hb => absurd hp (H.closedPool id b hb),
    fun e => absurd hb e⟩
  refine ⟨nofun, fun e => ?_⟩
  obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨-, q, hq, -⟩ := H.ledgers i id h hh
  exact (no q hq).elim
theorem pool_ask (x : Ask Γ) {z : Pools Γ} (h : poolFor z x = some p) : z x.pool = some p ∨
    z x.pool = none ∧ ∃ S B, #S = (Γ.row B.row).T' ∧ B.size < 2 ^ 16 ∧ p = { set := S, order := B } ∧ x = .join x.pool S B := by
  cases x
  case join id S B =>
    cases e : z id
    · simp only [poolFor, e, Option.none_or] at h
      split_ifs at h with c
      exact .inr ⟨e, S, B, c.1, c.2, (Option.some.inj h).symm, rfl⟩
    · exact .inl (e.trans (by simpa only [poolFor, e, Option.some_or] using h))
  all_goals exact .inl h
theorem Sane.poolFor (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') {x : Ask Γ} (h : poolFor s.pools x = some p) :
    Sane U Z j g N k t (s.put x.pool p) c := by
  rcases pool_ask x h with e | ⟨e, S, B, hS, hB, rfl, -⟩
  · rwa [put_same e]
  · exact H.newPool hT e hS hB
variable (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') (hp : p ∈ s.pools id)
include H hT hp
/-- A change of members, entries or tag by the adversary. -/
theorem Sane.early {J E T} (hJ : J ⊆ p.set) (hid : ∀ i ∉ U.1, (i ∈ J ↔ i ∈ p.joined) ∧ E i = p.entries i)
    (old : p.tag ≠ none → T = p.tag ∧ E = p.entries) (ent : (∀ l, E l ≠ none → l ∈ J) ∧ (T ≠ none → ∀ l ∈ p.set, E l ≠ none)) :
    Sane U Z j g N k t (s.put id { p with joined := J, entries := E, tag := T }) c := by
  have h := H.pools id p hp
  have A : Follows p { p with joined := J, entries := E, tag := T } := ⟨rfl, rfl, old, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h⟩
  have F : Frame t s c t (s.put id { p with joined := J, entries := E, tag := T }) c :=
    frame_put (fun q hq => Option.mem_unique hp hq ▸ A) (fun _ _ => rfl) ⟨rfl, rfl⟩
  refine H.repool hT F (H.poolOk hT F hp A hJ ent (fun i hi => ?_) ⟨?_, h.base.2⟩ (fun _ e e' => absurd e e') (fun _ e e' => absurd e e')
    (fun _ _ _ _ e e' => by simp [e] at e') (fun _ _ _ _ _ _ e e' => absurd e e') fun _ _ _ _ _ _ _ e => .inl e)
    (fun q hq => Option.mem_unique hp hq ▸ fun _ _ _ _ _ _ e => e) fun _ e e' => absurd e e'
  · simpa only [(hid i hi).1, (hid i hi).2] using h.hidden i hi
  · exact h.base.1.trans (exists_congr fun i => and_congr_left fun hi => (hid i hi).1.symm)
theorem Sane.shared {n} (hn : n < p.order.size) (e : p.shares n = none) (u) :
    Sane U Z j g N k t (s.put id { p with shares := update p.shares n (some u) }) c := by
  have h := H.pools id p hp
  have A : Follows p { p with shares := update p.shares n (some u) } := ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
    fun m hm => update_off fun e' => hm (e' ▸ e), fun _ h => h⟩
  have F : Frame t s c t (s.put id { p with shares := update p.shares n (some u) }) c :=
    frame_put (fun q hq => Option.mem_unique hp hq ▸ A) (fun _ _ => rfl) ⟨rfl, rfl⟩
  exact H.repool hT F (H.poolOk hT F hp A h.size.2.2 h.entries h.hidden h.base (fun _ e e' => absurd e e')
    (fun m e e' => by_contra fun c => e' ((update_off fun (e : m = n) => c (e ▸ hn)).trans e))
    (fun _ _ _ _ e e' => by simp [e] at e') (fun _ _ _ _ _ _ e e' => absurd e e') fun _ _ _ _ _ _ _ e => .inl e)
    (fun q hq => Option.mem_unique hp hq ▸ fun _ _ _ _ _ _ e => e) fun _ e e' => absurd e e'
theorem Sane.provedBy {n i ct ch o r} (hi : i ∈ U.1) (ok : ∃ ω ∈ p.twists n, ∃ E ∈ p.shares n, ∃ e ∈ (p.entries i).bind (· n),
    e.Proves (Γ.row p.order.row) (ω i) ch r (o - E i)) :
    Sane U Z j g N k t (s.put id { p with proved := update p.proved (n, i, ct, ch, o) (some r) }) c := by
  have h := H.pools id p hp
  have A : Follows p { p with proved := update p.proved (n, i, ct, ch, o) (some r) } :=
    ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ h => update_ne_none _ h⟩
  have F : Frame t s c t (s.put id { p with proved := update p.proved (n, i, ct, ch, o) (some r) }) c :=
    frame_put (fun q hq => Option.mem_unique hp hq ▸ A) (fun _ _ => rfl) ⟨rfl, rfl⟩
  have off {m l ct' ch' o'} (hl : l ∉ U.1) : update p.proved (n, i, ct, ch, o) (some r) (m, l, ct', ch', o') =
    p.proved (m, l, ct', ch', o') := update_off fun e => hl (by cases e; exact hi)
  refine H.repool hT F (H.poolOk hT F hp A h.size.2.2 h.entries h.hidden h.base (fun _ e e' => absurd e e') (fun _ e e' => absurd e e')
    (fun _ _ _ _ e e' => by simp [e] at e') (fun _ _ _ _ _ hl e e' => absurd ((off hl).trans e) e') fun m l ct' ch' o' r' _ e => ?_)
    (fun q hq => Option.mem_unique hp hq ▸ fun _ _ hl _ _ _ e => (off hl).trans e) fun _ e e' => absurd e e'
  by_cases e' : (m, l, ct', ch', o') = (n, i, ct, ch, o)
  · cases e'; obtain rfl : r = r' := by simpa using e
    exact .inr ok
  · exact .inl ((update_off e').symm.trans e)
/-- An attempt whose toss was not read has a free place in the core. -/
theorem Sane.free {n} (ht : p.tag ≠ none) (hn : n < p.order.size) (e : p.twists n = none) :
    c.1.1 (s.place id n) = none ∧ s.place id n < N.a := by
  have h := H.pools id p hp
  obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.1 (h.based hT ht)
  have lt := h.base.2 β hβ
  have nx := H.next_le
  refine ⟨by_contra fun ne => ?_, by simp only [Sim.place, hβ, Option.getD_some]; omega⟩
  obtain ⟨-, id', n', q, hq, h1, h2, h3⟩ := H.places _ ne
  obtain ⟨β', hβ'⟩ := Option.ne_none_iff_exists'.1 h1
  simp only [Sim.place, hβ, hβ', Option.getD_some] at h3
  by_cases e' : id = id'
  · subst e'; obtain rfl := Option.mem_unique hp hq
    obtain rfl := Option.some.inj (hβ.symm.trans hβ')
    exact h2 (Nat.add_left_cancel h3 ▸ e)
  · have := H.bases.2 id id' e' β hβ β' hβ' p hp q hq
    have := (((H.pools id' q hq).range n').1 h2).2
    omega
omit H hT hp in
/-- The core after the first read of a toss. -/
def begun (c : Core U Z) (a : ℕ) (A : Team Γ) (e : Party Γ.ρ → Option Entry) (ω : Party Γ.ρ → Twist Γ.R) : Core U Z :=
  ((update c.1.1 a (some { team := A, tossed := some (e, ω) }), c.1.2), c.2)
omit H hT hp in
/-- The entries of the corrupt parties for one attempt. -/
abbrev named (U : PieceSet Γ.ρ) (p : Pool Γ) (n : ℕ) : Party Γ.ρ → Option Entry := fun l => if l ∈ U.1 then (p.entries l).bind (· n) else none
theorem Sane.frame_twisted {n} (ht : p.tag ≠ none) (hn : n < p.order.size) (e : p.twists n = none) (A ent ω) :
    Frame t s c t (s.put id { p with twists := update p.twists n (some ω) }) (begun c (s.place id n) A ent ω) :=
  frame_put (fun q hq => Option.mem_unique hp hq ▸ ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun m hm => update_off fun e' => hm (e' ▸ e),
    fun _ _ => rfl, fun _ h => h⟩) (fun a ha => update_off fun e' => ha (e' ▸ (H.free hT hp ht hn e).1)) ⟨rfl, rfl⟩
theorem Sane.twisted {n} (ht : p.tag ≠ none) (hn : n < p.order.size) (e : p.twists n = none) (ω) :
    Sane U Z j g N k t (s.put id { p with twists := update p.twists n (some ω) })
      (begun c (s.place id n) ⟨p.set, p.order, (H.pools id p hp).team hT ht, j⟩ (named U p n) ω) := by
  have h := H.pools id p hp
  have F := H.frame_twisted hT hp ht hn e ⟨p.set, p.order, h.team hT ht, j⟩ (named U p n) ω
  obtain ⟨q, hq, A⟩ := F.pools id p hp
  obtain rfl := Option.mem_unique hq put_mem
  have new {m} (e : p.twists m = none) (e' : update p.twists n (some ω) m ≠ none) : m = n := by_contra fun c => e' ((update_off c).trans e)
  refine H.repool hT F (H.poolOk hT F hp A h.size.2.2 h.entries h.hidden h.base (fun _ e e' => ⟨ht, new e e' ▸ hn⟩)
    (fun _ e e' => absurd e e') (fun b m ω' hm e₁ e₂ => ?_) (fun _ _ _ _ _ _ e e' => absurd e e') fun _ _ _ _ _ _ _ e => .inl e)
    (fun q hq => Option.mem_unique hp hq ▸ fun _ _ _ _ _ _ e => e) fun a e₁ e₂ => ?_
  · obtain rfl := new e₁ (e₂.trans_ne (Option.some_ne_none _))
    obtain rfl : ω = ω' := by simpa using e₂
    have hv (i) : s.view (id, b, i) = none := by_contra fun c => (H.made_tag (H.view_made c) hp).2.2.2.2 m hm e
    have hs (i) : s.sent (id, p.order.number b m) i = none := by_contra fun c => H.sent_view hp hm c (hv i)
    obtain ⟨i, hi⟩ := hidden_in (U := U) hT h.size.1
    refine ⟨_, update_on, ⟨rfl, rfl, rfl⟩, rfl, fun i => by simp [hv], fun _ => ⟨rfl, nofun⟩, fun i => by simp [hs], nofun,
      ⟨⟨fun e => absurd rfl e, fun e => absurd rfl (e i hi)⟩, nofun⟩, ⟨fun e => absurd rfl e, fun e => ?_⟩, nofun, nofun⟩
    obtain ⟨v, -, e, -⟩ := h.closed b e
    simp [hv] at e
  · obtain rfl : a = s.place id n := by_contra fun c => e₂ ((update_off c).trans e₁)
    exact ⟨(H.free hT hp ht hn e).2, h.based hT ht, n, update_on.trans_ne (Option.some_ne_none _), rfl⟩

end Glaze.Game.Sess
