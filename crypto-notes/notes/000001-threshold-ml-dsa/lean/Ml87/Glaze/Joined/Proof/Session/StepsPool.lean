import Ml87.Glaze.Joined.Proof.Session.StepsLog
-- A copy of `Glaze.Joined.Proof.Session.StepsPool` at the constants of ML-DSA-87.
/-! # Sessions: changes of one pool keep the state sane -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t t' : Top Γ} {s s' : Sim Γ} {c c' : Core U Z} {id : Sid} {p p' : Pool Γ}

/-- The simulator's state with a new value for one pool. -/
abbrev _root_.Glaze.Game.Joined.Sim.put (s : Sim Γ) (id : Sid) (p : Pool Γ) : Sim Γ := { s with pools := update s.pools id (some p) }
theorem put_same (hp : p ∈ s.pools id) : s.put id p = s := by rw [Sim.put, ← show s.pools id = some p from hp, update_eq_self]
theorem put_put : (s.put id p).put id p' = s.put id p' := by simp only [Sim.put, update_idem]
theorem put_mem : p ∈ (s.put id p).pools id := update_on
theorem after_put {z : Sid → Option (Pool Γ)} (A : ∀ q ∈ z id, Follows q p') (id') : ∀ q ∈ z id', ∃ q' ∈ update z id (some p') id', Follows q q' := by
  intro q hq
  by_cases e : id' = id
  · subst e; exact ⟨p', update_on, A q hq⟩
  · exact ⟨q, (update_off e).trans hq, .refl q⟩
theorem frame_put (A : ∀ q ∈ s.pools id, Follows q p') (blocks : ∀ a, c.1.blocks a ≠ none → c'.1.blocks a = c.1.blocks a)
    (count : c'.1.releases = c.1.releases ∧ c'.2 = c.2) : Frame t s c t (s.put id p') c' :=
  ⟨rfl, fun _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, .refl _, .refl _, rfl, rfl, rfl, rfl, rfl, blocks, count, after_put A⟩
theorem Frame.refl (t : Top Γ) (s : Sim Γ) (c : Core U Z) : Frame t s c t s c :=
  ⟨rfl, fun _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, .refl _, .refl _, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ⟨rfl, rfl⟩, fun _ q hq => ⟨q, hq, .refl q⟩⟩
/-- A change of one pool that reads no toss anew. -/
theorem Sane.placedPut (H : Sane U Z j g N k t s c) (A : ∀ q ∈ s.pools id, Follows q p') (old : ∀ b, p'.spins b ≠ none → ∃ q ∈ s.pools id, q.spins b ≠ none) :
    Placed (s.put id p') c := by
  refine H.placedSame (after_put A) (fun id' b q hq e => ?_) rfl fun _ h => h
  by_cases c : id' = id
  · subst c; obtain rfl := Option.mem_unique hq put_mem; exact old b e
  · exact ⟨q, (update_off c).symm.trans hq, e⟩
/-- A change of one pool, in which no hidden party proves. -/
theorem Sane.repool (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (F : Frame t s c t (s.put id p') c')
    (ok : PoolOk U Z j g k t (s.put id p') c' id p') (quiet : ∀ q ∈ s.pools id, ∀ x : Claimed Γ, x.who ∉ U.1 → q.proved x = none → p'.proved x = none)
    (places : Placed (s.put id p') c') : Sane U Z j g N k t (s.put id p') c' := by
  refine H.frame F (fun id' q hq => ?_) (fun i id' h hh => H.heldSame F hh fun q hq q' hq' x hx e => ?_) H.approved H.cap places H.unique H.fresh
  · by_cases e : id' = id
    · subst e; obtain rfl := Option.mem_unique hq put_mem; exact ok
    · exact H.poolSame hT F ((update_off e).symm.trans hq) fun _ _ => Iff.rfl
  · by_cases e' : id' = id
    · subst e'; obtain rfl := Option.mem_unique hq' put_mem; exact quiet q hq x (hx ▸ (H.ledgers i id' h hh).1) e
    · exact Option.mem_unique hq ((update_off e').symm.trans hq') ▸ e
/-- The first call to join makes a pool. -/
theorem Sane.newPool (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (hp : s.pools id = none) {S B} (hS : #S = B.line.T')
    (hB : B.size < 2 ^ 17) : Sane U Z j g N k t (s.put id { set := S, order := B }) c := by
  have no : ∀ q, q ∉ s.pools id := by simp [hp]
  refine H.repool hT (frame_put (fun q hq => (no q hq).elim) (fun _ _ => rfl) ⟨rfl, rfl⟩) ?_ (fun q hq => (no q hq).elim)
    (H.placedPut (fun q hq => (no q hq).elim) fun _ h => absurd rfl h)
  refine ⟨⟨hS, hB, empty_subset _⟩, ⟨fun _ h => absurd rfl h, fun h => absurd rfl h⟩, fun i _ => ⟨by simp, ?_, nofun⟩,
    ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩, nofun, nofun, fun _ _ h => absurd rfl h, nofun,
    fun b v _ _ _ hv => absurd hp (H.made_pool (H.view_made (hv ▸ Option.some_ne_none v))), fun b hb => absurd hp (H.closedPool id b hb)⟩
  refine ⟨nofun, fun e => ?_⟩
  obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨-, q, hq, -⟩ := H.ledgers i id h hh
  exact (no q hq).elim
theorem pool_ask (x : Ask Γ) {z : Pools Γ} (h : poolFor z x = some p) : z x.pool = some p ∨
    z x.pool = none ∧ ∃ S B, #S = B.line.T' ∧ B.size < 2 ^ 17 ∧ p = { set := S, order := B } ∧ x = .join x.pool S B := by
  cases x
  case join id S B =>
    cases e : z id
    · simp only [poolFor, e, Option.none_or] at h
      split_ifs at h with c
      exact .inr ⟨e, S, B, c.1, c.2, (Option.some.inj h).symm, rfl⟩
    · exact .inl (e.trans (by simpa only [poolFor, e, Option.some_or] using h))
  all_goals exact .inl h
theorem Sane.poolFor (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {x : Ask Γ} (h : poolFor s.pools x = some p) :
    Sane U Z j g N k t (s.put x.pool p) c := by
  rcases pool_ask x h with e | ⟨e, S, B, hS, hB, rfl, -⟩
  · rwa [put_same e]
  · exact H.newPool hT e hS hB
variable (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (hp : p ∈ s.pools id)
include H hT hp
/-- A change of the pool that starts no block and in which no hidden party takes part. -/
theorem Sane.quiet (A : Follows p p') (hJ : p'.joined ⊆ p.set) (hid : ∀ i ∉ U.1, (i ∈ p'.joined ↔ i ∈ p.joined) ∧ p'.entries i = p.entries i)
    (ent : (∀ l, p'.entries l ≠ none → l ∈ p'.set) ∧ (p'.tossed ≠ none → ∀ l ∈ p'.set, p'.entries l ≠ none)) (even : p.tossed = none → ¬ Off p')
    (spins : p'.spins = p.spins) (shares : ∀ n, p.shares n = none → p'.shares n ≠ none → p'.tossed ≠ none ∧ n < p.order.size)
    (hidden : ∀ x : Claimed Γ, x.who ∉ U.1 → p'.proved x = p.proved x)
    (corrupt : ∀ (x : Claimed Γ) r, x.who ∈ U.1 → p'.proved x = some r → p.proved x = some r ∨ Shows₀ p' x r) : Sane U Z j g N k t (s.put id p') c := by
  have h := H.pools id p hp
  have A' : ∀ q ∈ s.pools id, Follows q p' := fun q hq => Option.mem_unique hp hq ▸ A
  have F : Frame t s c t (s.put id p') c := frame_put A' (fun _ _ => rfl) ⟨rfl, rfl⟩
  refine H.repool hT F (H.poolOk hT F hp A hJ ent (fun i hi => ?_) even (fun _ _ e e' => by simp [spins, e] at e') shares
    (fun x hx e e' => absurd ((hidden x hx).trans e) e') corrupt) (fun q hq x hx e => (hidden x hx).trans (Option.mem_unique hp hq ▸ e))
    (H.placedPut A' fun b e => ⟨p, hp, spins ▸ e⟩)
  simpa only [(hid i hi).1, (hid i hi).2, A.set, A.order] using h.hidden i hi
/-- A change of members, entries, toss or links by the adversary. -/
theorem Sane.early {J E T li} (hJ : J ⊆ p.set) (hid : ∀ i ∉ U.1, (i ∈ J ↔ i ∈ p.joined) ∧ E i = p.entries i)
    (old : p.tossed ≠ none → T = p.tossed ∧ E = p.entries ∧ J = p.joined) (links : p.links ≠ none → li = p.links)
    (ent : (∀ l, E l ≠ none → l ∈ p.set) ∧ (T ≠ none → ∀ l ∈ p.set, E l ≠ none))
    (even : p.tossed = none → ¬ Off { p with joined := J, entries := E, tossed := T, links := li }) :
    Sane U Z j g N k t (s.put id { p with joined := J, entries := E, tossed := T, links := li }) c :=
  H.quiet hT hp ⟨rfl, rfl, old, fun _ _ => rfl, fun _ _ => rfl, links, fun _ h => h⟩ hJ hid ent even rfl (fun _ e e' => absurd e e') (fun _ _ => rfl)
    fun _ _ _ e => .inl e
omit H hT hp in
theorem follows_shares {n} (e : p.shares n = none) (u) : Follows p { p with shares := update p.shares n (some u) } :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ hm => update_off fun e' => hm (e' ▸ e), fun _ => rfl, fun _ h => h⟩
theorem Sane.shared {n} (ht : p.tossed ≠ none) (hn : n < p.order.size) (e : p.shares n = none) (u) :
    Sane U Z j g N k t (s.put id { p with shares := update p.shares n (some u) }) c :=
  have h := H.pools id p hp
  H.quiet hT hp (follows_shares e u) h.size.2.2 (fun _ _ => ⟨Iff.rfl, rfl⟩) h.entries (absurd · ht) rfl
    (fun m e e' => ⟨ht, by_contra fun c => e' ((update_off fun (e : m = n) => c (e ▸ hn)).trans e)⟩) (fun _ _ => rfl) fun _ _ _ e => .inl e
omit H hT hp in
theorem follows_proved (x r) : Follows p { p with proved := update p.proved x (some r) } :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ h => update_ne_none _ h⟩
theorem Sane.provedBy {x : Claimed Γ} {r} (hi : x.who ∈ U.1) (ok : Shows₀ p x r) :
    Sane U Z j g N k t (s.put id { p with proved := update p.proved x (some r) }) c := by
  have h := H.pools id p hp
  refine H.quiet hT hp (follows_proved x r) h.size.2.2 (fun _ _ => ⟨Iff.rfl, rfl⟩) h.entries (fun _ => h.even) rfl (fun _ e e' => absurd e e')
    (fun y hy => update_off fun (e : y = x) => hy (e ▸ hi)) fun y r' _ e => ?_
  by_cases e' : y = x
  · cases e'; obtain rfl : r = r' := by simpa using e
    exact .inr ok
  · exact .inl ((update_off e').symm.trans e)
omit hp in
/-- Blocks of tossed pools hold no more attempts than the cap. -/
theorem Sane.sum_le (F : Finset (Sid × ℕ)) (all : ∀ x ∈ F, ∃ q ∈ s.pools x.1, q.tossed ≠ none ∧ x.2 < q.order.blocks) :
    ∑ x ∈ F, (s.pools x.1).elim 0 (·.order.K) ≤ N.a := by
  let f (x : Sid × ℕ) : (_ : Sid × Order Γ) × ℕ := ⟨(x.1, (s.pools x.1).elim 0 (·.order)), x.2⟩
  have e2 : ∑ y ∈ joins t.1, y.2.size = ∑ y ∈ (joins t.1).sigma fun y => range y.2.blocks, y.1.2.K := by
    rw [sum_sigma]; simp
  have e3 : ∑ x ∈ F, (s.pools x.1).elim 0 (·.order.K) = ∑ y ∈ F.image f, y.1.2.K := by
    rw [sum_image fun x _ y _ e => Prod.ext (congrArg (·.1.1) e) (congrArg (fun z : (_ : Sid × Order Γ) × ℕ => z.2) e)]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨q, hq, -⟩ := all x hx
    simp only [f, show s.pools x.1 = some q from hq, Option.elim_some]
  refine le_trans ?_ H.cap
  rw [e2, e3]
  refine sum_le_sum_of_subset fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨q, hq, a1, a2⟩ := all x hx
  simp only [f, show s.pools x.1 = some q from hq, Option.elim_some, mem_sigma, mem_range]
  exact ⟨(H.pools _ q hq).counted hT a1, a2⟩
omit hp in
/-- A set of attempts of started blocks is no larger than the cap. -/
theorem Sane.room (G : Finset (ℕ × ℕ)) (all : ∀ x ∈ G, ∃ y ∈ c.1.blocks x.1, x.2 < y.1.team.order.K) : #G ≤ N.a := by
  obtain ⟨F, -, h2, h3⟩ := H.places
  refine le_trans ?_ (H.sum_le hT F fun x hx => let ⟨q, hq, e⟩ := (h2 x).1 hx; ⟨q, hq, (H.pools _ q hq).range.1 _ e⟩)
  have : ∑ x ∈ F, (s.pools x.1).elim 0 (·.order.K) = #(F.sigma fun x => range ((s.pools x.1).elim 0 (·.order.K))) := by simp
  rw [this]
  refine le_trans (card_le_card fun x hx => ?_) (card_image_le (f := fun y : (_ : Sid × ℕ) × ℕ => (place y.1.1 y.1.2, y.2)))
  obtain ⟨y, hy, lt⟩ := all x hx
  obtain ⟨w, hw, e⟩ := h3 x.1 (by rw [show c.1.blocks x.1 = some y from hy]; nofun)
  obtain ⟨q, hq, sp⟩ := (h2 w).1 hw
  obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 sp
  obtain ⟨y', hy', o⟩ := (H.pools _ q hq).blocks _ ω hω
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans ((congrArg c.1.blocks e).trans hy'))
  refine Finset.mem_image.2 ⟨⟨w, x.2⟩, mem_sigma.2 ⟨hw, ?_⟩, Prod.ext e.symm rfl⟩
  rw [show s.pools w.1 = some q from hq, Option.elim_some, ← o.team.2.2]; exact mem_range.2 lt
/-- A block whose toss was not read has a free place in the core, and room for its attempts. -/
theorem Sane.free {b} (ht : p.tossed ≠ none) (hb : b < p.order.blocks) (e : p.spins b = none) :
    c.1.blocks (place id b) = none ∧ c.1.attempts + p.order.K ≤ N.a := by
  obtain ⟨F, h1, h2, h3⟩ := H.places
  have new : (id, b) ∉ F := fun m => by obtain ⟨q, hq, e'⟩ := (h2 _).1 m; exact e' (Option.mem_unique hp hq ▸ e)
  refine ⟨by_contra fun ne => ?_, le_trans (le_of_eq ?_) (H.sum_le hT (insert (id, b) F) fun x hx => ?_)⟩
  · obtain ⟨x, hx, e'⟩ := h3 _ ne
    obtain ⟨rfl, rfl⟩ := place_inj e'; exact new hx
  · rw [sum_insert new, h1, add_comm]; simp only [show s.pools id = some p from hp, Option.elim_some]
  · rcases mem_insert.1 hx with rfl | hx
    · exact ⟨p, hp, ht, hb⟩
    · obtain ⟨q, hq, e⟩ := (h2 x).1 hx; exact ⟨q, hq, (H.pools _ q hq).range.1 _ e⟩
omit H hT hp in
/-- The core after the first read of a toss. -/
abbrev begun (c : Core U Z) (a : ℕ) (A : Team Γ) (e : ℕ → Party Γ.ρ → Option Entry) (ω : Party Γ.ρ → Spin Γ.R) : Core U Z :=
  (started c.1 a A e (ω, fun _ => {}), c.2)
omit H hT hp in
theorem follows_spins {b} (e : p.spins b = none) (ω) : Follows p { p with spins := update p.spins b (some ω) } :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ hm => update_off fun e' => hm (e' ▸ e), fun _ _ => rfl, fun _ => rfl, fun _ h => h⟩
theorem Sane.frame_spun {b} (ht : p.tossed ≠ none) (hb : b < p.order.blocks) (e : p.spins b = none) (A ent ω) :
    Frame t s c t (s.put id { p with spins := update p.spins b (some ω) }) (begun c (place id b) A ent ω) :=
  frame_put (fun _ hq => Option.mem_unique hp hq ▸ follows_spins e ω) (fun _ ha => update_off fun e' => ha (e' ▸ (H.free hT hp ht hb e).1)) ⟨rfl, rfl⟩
theorem Sane.spun {b} (ht : p.tossed ≠ none) (hb : b < p.order.blocks) (e : p.spins b = none) (ω) :
    Sane U Z j g N k t (s.put id { p with spins := update p.spins b (some ω) })
      (begun c (place id b) ⟨p.set, p.order, (H.pools id p hp).team hT ht, j⟩ (p.cheating U b) ω) := by
  have h := H.pools id p hp
  have F := H.frame_spun hT hp ht hb e ⟨p.set, p.order, h.team hT ht, j⟩ (p.cheating U b) ω
  have new {m} (e : p.spins m = none) (e' : update p.spins b (some ω) m ≠ none) : m = b := by_contra fun c => e' ((update_off c).trans e)
  refine H.repool hT F (H.poolOk hT F hp (follows_spins e ω) h.size.2.2 h.entries h.hidden (absurd · ht) (fun m ω' e₁ e₂ => ?_)
    (fun _ e e' => absurd e e') (fun _ _ e e' => absurd e e') fun _ _ _ e => .inl e) (fun q hq => Option.mem_unique hp hq ▸ fun _ _ e => e) ?_
  · obtain rfl := new e₁ (e₂.trans_ne (Option.some_ne_none _))
    obtain rfl : ω = ω' := by simpa using e₂
    have hv (i) : s.view (id, m, i) = none := by_contra fun c => (H.made_tag (H.view_made c) hp).2.2.2.2 e
    obtain ⟨i, hi⟩ := hidden_in (U := U) hT h.size.1
    refine ⟨⟨ht, hb⟩, _, update_on, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, fun n hn => ?_, nofun⟩
    have hs (i) : s.sent (id, p.order.number m n) i = none := by_contra fun c => H.sent_view hp hn c (hv i)
    exact ⟨fun i => by simp [hv], fun _ => ⟨rfl, nofun⟩, fun i => by simp [hs], nofun,
      ⟨⟨fun e => absurd rfl e, fun e => absurd rfl (e i hi)⟩, nofun⟩, fun e => absurd rfl e⟩
  · obtain ⟨G, h1, h2, h3⟩ := H.places
    have ne : (id, b) ∉ G := fun m => by obtain ⟨q, hq, e'⟩ := (h2 _).1 m; exact e' (Option.mem_unique hp hq ▸ e)
    have K (x : Sid) : ((s.put id { p with spins := update p.spins b (some ω) }).pools x).elim 0 (·.order.K) = (s.pools x).elim 0 (·.order.K) := by
      by_cases c : x = id
      · subst c; simp [show s.pools x = some p from hp]
      · simp [c]
    refine ⟨insert (id, b) G, ?_, fun x => ?_, fun a ha => ?_⟩
    · simp only [K]; rw [sum_insert ne, ← h1, add_comm]; simp only [show s.pools id = some p from hp, Option.elim_some]; rfl
    · rw [mem_insert, h2]
      by_cases c : x.1 = id
      · obtain ⟨x1, x2⟩ := x; subst c
        by_cases c : x2 = b <;> simp [c, show s.pools x1 = some p from hp]
      · have : x ≠ (id, b) := fun e => c (e ▸ rfl)
        simp [c, this]
    · by_cases c : a = place id b
      · exact ⟨_, mem_insert_self .., c⟩
      · obtain ⟨x, hx, e⟩ := h3 a (fun e => ha ((update_off c).trans e)); exact ⟨x, mem_insert_of_mem hx, e⟩

end Glaze.Game.Joined.Sess
