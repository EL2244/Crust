import Ml87.Glaze.Groups.Proof.Pool.SimMove
import Ml87.Glaze.Groups.Proof.Pool.SimFrameSeat
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimPoolSeat` for keys on small groups.
/-! # A seat takes a step after List, and the relation is kept -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {k : Public} {s s' : Left Γ ν} {t t' : Right Γ ν} {i : Party Γ.ρ} {id : Sid}
  {p p' : Seat Γ} {c c' : Late Γ}

/-- What a step after List leaves as it is. -/
structure Seat.Keeps (p p' : Seat Γ) : Prop where
  (set : p'.set = p.set) (order : p'.order = p.order) (own : p'.own = p.own) (known : p'.known = p.known) (entries : p'.entries = p.entries)
  (one : 1 ≤ p.step) (four : p.step ≤ 4) (le : p.step ≤ p'.step)
  lines : 2 ≤ p.step → p'.lines = p.lines
  link : 4 ≤ p.step → p'.lam = p.lam ∧ p'.sent = p.sent
/-- The nodes and key blocks of a complete list are bound for good. -/
theorem Seats.pinned (S : Seats C s) {L} (hL : s.up.lists id = some L) (hc : s.coin.coins id = some c) {l} (hl : l ∈ c.set) :
    s.up.board.keyed (id, l, (L l).key) ≠ none ∧ ∀ b < c.order.blocks, s.up.board.bound (id, l, b, (L l).nodes.getD b 0) ≠ none := by
  obtain ⟨a, ha, all, -⟩ := (S.lists id).2 L hL
  obtain rfl := Option.mem_unique hc ha
  obtain ⟨q, hq, two, e, -⟩ := all _ (S.last hc)
  obtain ⟨set, order, -⟩ := (S.sat _ id q hq).session hc
  obtain ⟨a₁, a₂, a₃⟩ := ((S.sat _ id q hq).listed two).2 l (set ▸ hl)
  rw [onSet_eq e hl] at a₁ a₂ a₃
  refine ⟨a₂, fun b hb => a₃ b _ ?_⟩
  have : b < (L l).nodes.length := by rw [a₁]; rwa [order] at hb
  simp [List.getD, List.getElem?_eq_getElem this]
theorem Ext.known (E : Ext C i id s s') (hp : s.up.seats i id = some p) (hp' : s'.up.seats i id = some p') (K : p'.known = p.known) :
    s'.up.known id = s.up.known id := funext fun l => by
  by_cases e : l = i
  · subst e; simp only [Up.known, hp, hp', Option.elim_some, K]
  · simp only [Up.known, E.seats l id fun a => absurd a e]
/-- The ledger follows the seat after the step. -/
theorem Seats.ledger_keeps (S : Seats C s) (E : Ext C i id s s') (hp : s.up.seats i id = some p) (K : p.Keeps p') (top : s'.1 = s.1) :
    ∀ h ∈ (s'.ledger i).pools id, 1 ≤ p'.step ∧ h.set = p'.set ∧ h.order = p'.order ∧
      (∀ x ∈ h.tag, p'.step = 5 ∧ x = p'.seed) ∧ (∀ n, p'.entries n = ((s'.vault i).listed (id, n)).map (·.1)) ∧ (∀ n < h.order.size, (s'.vault i).listed (id, n) ≠ none) ∧
      ∀ b, h.stage b ≠ .fresh → h.tag ≠ none ∧ b < h.order.blocks ∧ s'.toss.spins (id, b) ≠ none ∧ (∀ n : Fin h.order.K, (s'.vault i).drawn (id, h.order.number b n) ≠ none) ∧
        (∀ v kept o, h.stage b = .scored v kept o → ∀ n, kept n ≠ none → n < h.order.K ∧ s'.coin.real (id, h.order.number b n) ≠ none) ∧
        ∀ ct n x os ℓ, h.stage b = .proved ct n x os ℓ → n < h.order.K ∧ s'.coin.real (id, h.order.number b n) ≠ none := by
  simp only [Left.ledger, Left.vault, top, K.set, K.order, K.entries, E.fixed.1, E.fixed.2.1]
  intro h hh
  obtain ⟨q, hq, -, a₁, a₂, a₃, a₄⟩ := S.ledger i (S.sat i id p hp).honest.1 id h hh
  obtain rfl := Option.mem_unique hp hq
  exact ⟨K.one.trans K.le, a₁, a₂, fun x hx => absurd (a₃ x hx).1 (by have := K.four; omega), a₄⟩
/-- What the pool of the check holds of the seats stays. -/
theorem Pooled.seats_keep {q} (P : Pooled C s t id q c) (S : Seats C s) (E : Ext C i id s s') (hc : s.coin.coins id = some c) (X : Late.Ext i c c')
    (hp : s.up.seats i id = some p) (hp' : s'.up.seats i id = some p') (K : p.Keeps p') :
    (∀ l, ∀ p ∈ s'.up.seats l id, q.order = p.order) ∧ (∀ l, l ∈ q.joined ↔ s'.up.seats l id ≠ none) ∧
    (∀ l ∉ C, q.entries l = (s'.up.seats l id).bind fun p => if 1 ≤ p.step then some fun n => (p.entries n).map (⟨·, 0, 0⟩) else none) ∧
    (∀ n, q.shares n = (s'.coin.real (id, n)).map (· + moved C s'.up id c'.set n)) ∧
    ((c'.shares = none → q.links = none) ∧ ∀ u ∈ c'.shares, ∃ w ∈ q.links, ∀ l, ∀ p ∈ s'.up.seats l id, ∀ g, w g l = linkOf p.lam (u l g).1 (u l g).2 + p.sent g) ∧
    ∀ l, ∀ p ∈ s'.up.seats l id, 1 ≤ p.step → ∀ b, ∀ d ∈ p.own.nodes[b]?, ∀ x : Shown, s'.up.board.proved ((id, l, b, d), x) ≠ none →
      q.proved ⟨x.n, l, x.ct, x.pick, x.o, x.link⟩ ≠ none := by
  have other {l} (e : l ≠ i) := E.seats l id fun a => absurd a e
  refine ⟨fun l a ha => ?_, fun l => (P.joined l).trans ?_, fun l hl => (P.honest l hl).trans ?_, fun n => ?_, ⟨X.shares ▸ P.links.1, fun u hu => ?_⟩, fun l a ha => ?_⟩
  · by_cases e : l = i
    · subst e; rw [← Option.mem_unique hp' ha, K.order]; exact P.order.2 l p hp
    · exact P.order.2 l a ((other e).symm.trans ha)
  · by_cases e : l = i
    · subst e; simp [hp, hp']
    · rw [other e]
  · by_cases e : l = i
    · subst e; simp only [hp, hp', Option.bind_some, K.entries, K.one, K.one.trans K.le]
    · rw [other e]
  · rw [P.shares, E.fixed.1, X.set]
    simp only [funext fun l => show moved C s'.up id c.set n l = moved C s.up id c.set n l by simp only [moved, E.known hp hp' K.known]]
  · rw [X.shares] at hu
    obtain ⟨w, hw, a⟩ := P.links.2 u hu
    refine ⟨w, hw, fun l b hb => ?_⟩
    by_cases e : l = i
    · subst e
      have := K.link (S.passed hp hc hu).1
      rw [← Option.mem_unique hp' hb, this.1, this.2]; exact a l p hp
    · exact a l b ((other e).symm.trans hb)
  · rw [E.fixed.2.2.2.2]
    by_cases e : l = i
    · subst e; rw [← Option.mem_unique hp' ha, K.own]; exact fun _ => P.proved l p hp K.one
    · exact P.proved l a ((other e).symm.trans ha)
theorem Rel.advance (R : Rel C k s t) (E : Ext C i id s s') (hc : s.coin.coins id = some c) (hc' : s'.coin.coins id = some c') (X : Late.Ext i c c')
    (hp : s.up.seats i id = some p) (hp' : s'.up.seats i id = some p') (K : p.Keeps p') (sat : Sat C s' i id p') (here : Here s' i id p')
    (top : s'.1 = s.1) (joins : s'.up.joins = s.up.joins) (lists : s'.up.lists = s.up.lists) (toss : s'.toss = s.toss) (table : s'.sec.table = s.sec.table)
    (stuck : p.step = 1 → ∀ L : Party Γ.ρ → Listed, (∀ l ∈ c.set \ C, ∃ p ∈ s'.up.seats l id, 2 ≤ p.step ∧ onSet c.set p.lines = onSet c.set L) →
      ∃ l ∈ c.set, ∀ x, s.sec.table ((id, l), x) ≠ some (L l).commit) (T : Tables k s' t') (log : t'.log = t.log)
    (st : t'.st = update t.st i ((t.st i).1, update (t.st i).2 id (some (roundOf C s' i id p')))) (cfg : t'.cfg = t.cfg) (good : ¬ s'.Bad) : Rel C k s' t' := by
  have S := R.seats
  have A := R.parties
  have hi := (S.sat i id p hp).honest.1
  obtain ⟨set, order, -⟩ := (S.sat i id p hp).session hc
  have mem : i ∈ c.set \ C := mem_sdiff.2 ⟨set ▸ (S.sat i id p hp).honest.2.1, hi⟩
  obtain ⟨q, hq, P⟩ := R.pooled hp hc
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := P.seats_keep S E hc X hp hp' K
  have led : s'.ledger i = s.ledger i := by rw [Left.ledger, top]
  refine R.move E hc hc' X hp' (S.move E hc hc' X hp' sat here (fun l a ha => (S.same l i id a ha p hp).trans K.order.symm) (fun nl L all => ?_)
      ⟨by rw [lists, toss]; exact (S.lists id).1, fun L hL => ?_⟩ (by rw [toss]; exact fun _ => S.tossed _ _) (by rw [lists]; exact fun e => e) (S.ledger_keeps E hp K top))
    (by rw [log, R.log, Left.log, Left.log, top]) ?_ T (by rw [st, led, A.stand i hi]) (fun _ _ => by rw [cfg]) ?_ ?_ (fun _ _ => by rw [cfg]) ?_ (q' := q)
    (by rw [cfg, ← hq, update_eq_self]) ⟨P.set.trans X.set.symm, ⟨P.order.1.trans X.order.symm, a₁⟩, a₂, a₃, fun l hl => ?_, ?_, ?_, a₄, a₅, a₆⟩ good
  · rw [table]
    by_cases one : p.step = 1
    · exact stuck one L all
    have two : 2 ≤ p.step := by have := K.one; omega
    obtain ⟨a, ha, -, e⟩ := all i mem
    obtain rfl := Option.mem_unique hp' ha
    rw [K.lines two] at e
    obtain ⟨l, hl, no⟩ := S.secrets.stuck i id p hp (lists ▸ nl) fun l hl => by
      by_cases e' : l = i
      · exact ⟨p, e' ▸ hp, two, rfl⟩
      · obtain ⟨b, hb, b₁, b₂⟩ := all l (set ▸ hl)
        exact ⟨b, (E.seats l id fun a => absurd a e').symm.trans hb, b₁, set ▸ b₂.trans e.symm⟩
    exact ⟨l, set ▸ hl, onSet_eq e (set ▸ hl) ▸ no⟩
  · rw [lists] at hL
    obtain ⟨a, ha, b₁, b₂, b₃⟩ := (S.lists id).2 L hL
    obtain rfl := Option.mem_unique hc ha
    rw [toss, table, E.tr]
    refine ⟨fun l hl => ?_, fun l b hb => (b₂ l b hb).trans ?_, b₃⟩
    · obtain ⟨a, ha, d⟩ := b₁ l hl
      by_cases e : l = i
      · subst e
        obtain rfl := Option.mem_unique hp ha
        exact ⟨p', hp', d.1.trans K.le, K.lines d.1 ▸ d.2.1, K.order ▸ d.2.2⟩
      · exact ⟨a, (E.seats l id fun a => absurd a e).trans ha, d⟩
    · split_ifs with m
      · have := S.pinned hL hc (mem_inter.1 m).1
        rw [gapAt_congr (E.bound _ (.inl (this.2 b hb))) (E.keyed _ (.inl this.1))]
      · rfl
  · rw [cfg, Left.log, top]; exact { R.logs with upper := joins ▸ R.logs.upper }
  · rw [cfg, Left.vault, top]; exact A.key i hi
  · rw [cfg, led]; exact A.approved i hi
  · rw [cfg, led]; exact A.pools i hi id
  · rw [lists, X.set]
    refine ⟨(P.cheaters l hl).1, fun e he L hL n hn => ((P.cheaters l hl).2 e he L hL n hn).trans (.symm ?_)⟩
    have := S.pinned hL hc (l := l) (by_contra fun m => by cases ((P.cheaters l hl).1.2 (.inl m)).symm.trans he)
    refine leaf_congr ?_ ?_ <;> rw [R.tables.ideal, T.ideal]
    · exact E.bound _ (.inl (this.2 _ (P.order.1 ▸ Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hn))))
    · exact E.keyed _ (.inl this.1)
  · rw [toss, X.due, X.set, E.known hp hp' K.known]; exact P.tossed
  · rw [toss]; exact P.spins

end Glaze.Game.Joined.Hybrid
