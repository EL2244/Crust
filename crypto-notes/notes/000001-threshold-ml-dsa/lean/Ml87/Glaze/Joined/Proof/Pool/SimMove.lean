import Ml87.Glaze.Joined.Proof.Pool.SimTools
import Ml87.Glaze.Joined.Proof.Pool.SimAnswerSums
-- A copy of `Glaze.Joined.Proof.Pool.SimMove` at the constants of ML-DSA-87.
/-! # A change in one pool at one party keeps the relation -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {k : Public} {s s' : Left Γ ν} {t t' : Right Γ ν} {i : Party Γ.ρ} {id : Sid}

/-- The state `s'` comes from `s` by a change in the pool `id` at the party `i`. -/
structure Ext (C : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (id : Sid) (s s' : Left Γ ν) : Prop where
  seats : ∀ l id', (l = i → id' ≠ id) → s'.up.seats l id' = s.up.seats l id'
  joins : s.up.joins ⊆ s'.up.joins
  tr : s'.up.tr = s.up.tr
  pool : ∀ id' ≠ id, s'.up.lists id' = s.up.lists id' ∧ s'.coin.coins id' = s.coin.coins id' ∧ s'.toss.tags id' = s.toss.tags id' ∧
    s'.toss.order id' = s.toss.order id' ∧ s'.toss.off id' = s.toss.off id'
  fixed : s'.coin.real = s.coin.real ∧ s'.toss.spins = s.toss.spins ∧ s'.key.K = s.key.K ∧ s'.key.hidden = s.key.hidden ∧ s'.up.board.proved = s.up.board.proved
  cells : ∀ l id', (l = i → id' ≠ id) → s'.coin.lam (id', l) = s.coin.lam (id', l) ∧ ((id', l) ∈ s'.coin.tied ↔ (id', l) ∈ s.coin.tied) ∧
    s'.key.own (id', l) = s.key.own (id', l) ∧ s'.sec.names (id', l) = s.sec.names (id', l) ∧ s'.sec.made (id', l) = s.sec.made (id', l) ∧
    ∀ x, s'.sec.table ((id', l), x) = s.sec.table ((id', l), x) ∧ s'.sec.seen ((id', l), x) = s.sec.seen ((id', l), x)
  table : Grows (V := fun _ => Dig) s.sec.table s'.sec.table
  accepted : s.sec.accepted ⊆ s'.sec.accepted
  bound : ∀ r, s.up.board.bound r ≠ none ∨ r.1 ≠ id → s'.up.board.bound r = s.up.board.bound r
  keyed : ∀ r, s.up.board.keyed r ≠ none ∨ r.1 ≠ id → s'.up.board.keyed r = s.up.board.keyed r
  tied : s.up.board.tied ⊆ s'.up.board.tied ∧ ∀ x ∈ s'.up.board.tied, x.1.2.1 ∈ C → x ∈ s.up.board.tied
  toss : Grows s.toss.table s'.toss.table ∧ ∀ tag l, s'.toss.table (.tie tag l) = s.toss.table (.tie tag l)
  tossed : ∀ tag id', (s.toss.tossed tag = some id' → s'.toss.tossed tag = some id') ∧ (id' ≠ id → s'.toss.tossed tag = some id' → s.toss.tossed tag = some id')
  own : ∀ l ≠ i, s'.1.2 l = s.1.2 l
  ledger : ∀ id' ≠ id, (s'.ledger i).pools id' = (s.ledger i).pools id' ∧
    ∀ n, (s'.vault i).listed (id', n) = (s.vault i).listed (id', n) ∧ (s'.vault i).drawn (id', n) = (s.vault i).drawn (id', n)
/-- The session changes in what it holds of the party `i` alone. -/
structure Late.Ext (i : Party Γ.ρ) (c c' : Late Γ) : Prop where
  (set : c'.set = c.set) (order : c'.order = c.order) (last : c'.last = c.last) (due : c'.due = c.due) (shares : c'.shares = c.shares)
  other : ∀ l ≠ i, (l ∈ c'.taken ↔ l ∈ c.taken) ∧ (l ∈ c'.sealed ↔ l ∈ c.sealed) ∧ c'.vouched l = c.vouched l
  vouched : c.shares ≠ none → c'.vouched i = c.vouched i
  opened : ∀ l ≠ i, c'.opened l = c.opened l
theorem either (i : Party Γ.ρ) (id : Sid) (l id') : (l = i ∧ id' = id) ∨ (l = i → id' ≠ id) := by tauto
theorem gapAt_congr {z z' : Board Γ} {L : Party Γ.ρ → Listed} {l b} (h : z'.bound (id, l, b, (L l).nodes.getD b 0) = z.bound (id, l, b, (L l).nodes.getD b 0))
    (h' : z'.keyed (id, l, (L l).key) = z.keyed (id, l, (L l).key)) : gapAt z' id L l b = gapAt z id L l b := by simp only [gapAt, h, h']
theorem leaf_congr {g g' : Stand Γ} {B : Order Γ} {L : Party Γ.ρ → Listed} {l n}
    (h : g'.ideal.2.bound (id, l, n / B.K, (L l).nodes.getD (n / B.K) 0) = g.ideal.2.bound (id, l, n / B.K, (L l).nodes.getD (n / B.K) 0))
    (h' : g'.ideal.2.keyed (id, l, (L l).key) = g.ideal.2.keyed (id, l, (L l).key)) : g'.leaf id B L l n = g.leaf id B L l n := by
  simp only [Stand.leaf, h, h']
variable {c c' : Late Γ}
theorem Ext.session (E : Ext C i id s s') (hc : s.coin.coins id = some c) (hc' : s'.coin.coins id = some c') (X : Late.Ext i c c') {id' a}
    (ha : s.coin.coins id' = some a) : ∃ a' ∈ s'.coin.coins id', a'.set = a.set ∧ a'.order = a.order ∧ a'.last = a.last ∧ a'.due = a.due ∧ a'.shares = a.shares ∧
      ∀ l, (l = i → id' ≠ id) → (l ∈ a'.taken ↔ l ∈ a.taken) ∧ (l ∈ a'.sealed ↔ l ∈ a.sealed) ∧ a'.vouched l = a.vouched l := by
  by_cases e : id' = id
  · subst e
    obtain rfl := Option.mem_unique hc ha
    exact ⟨c', hc', X.set, X.order, X.last, X.due, X.shares, fun l hl => X.other l fun a => hl a rfl⟩
  · exact ⟨a, (E.pool _ e).2.1.trans ha, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨.rfl, .rfl, rfl⟩⟩
theorem Ext.sat (E : Ext C i id s s') (hc : s.coin.coins id = some c) (hc' : s'.coin.coins id = some c') (X : Late.Ext i c c') {l id' p}
    (ne : l = i → id' ≠ id) (h : Sat C s l id' p) : Sat C s' l id' p where
  honest := ⟨h.honest.1, h.honest.2.1, h.honest.2.2.1, E.joins h.honest.2.2.2.1, h.honest.2.2.2.2⟩
  coins := by
    obtain ⟨a, ha, a₁, a₂, a₃, a₄, a₅, a₆⟩ := h.coins
    obtain ⟨a', ha', b₁, b₂, -, -, b₃, b₄⟩ := E.session hc hc' X ha
    exact ⟨a', ha', b₁.trans a₁, b₂.trans a₂, (b₄ l ne).1.2 a₃, (b₄ l ne).2.1.trans a₄, (b₄ l ne).2.2.trans a₅, b₃ ▸ a₆⟩
  blank := h.blank
  pads := E.fixed.2.2.2.1 ▸ h.pads
  own e := ⟨(h.own e).1, fun b d hd => let ⟨y, hy⟩ := (h.own e).2 b d hd; ⟨y, (E.bound _ (.inl (by simp [hy]))).trans hy⟩⟩
  listed e := ⟨(h.listed e).1, fun m hm => let ⟨a₁, a₂, a₃⟩ := (h.listed e).2 m hm
    ⟨a₁, (E.keyed _ (.inl a₂)).trans_ne a₂, fun b d hd => (E.bound _ (.inl (a₃ b d hd))).trans_ne (a₃ b d hd)⟩⟩
  linked e := let ⟨a₁, a₂, ⟨tr, a₃, a₄⟩, a₅⟩ := h.linked e
    ⟨E.toss.1 _ _ a₁, fun m hm => E.table _ _ (a₂ m hm), ⟨tr, E.tr ▸ a₃, E.toss.1 _ _ a₄⟩, E.fixed.2.2.2.1 ▸ a₅⟩
  tie e := E.toss.2 _ _ ▸ h.tie e
  checked e := ⟨(h.checked e).1, fun m hm => let ⟨Υ, a₁, a₂⟩ := (h.checked e).2 m hm; ⟨Υ, E.toss.2 _ _ ▸ a₁, E.tied.1 a₂⟩⟩
theorem Ext.round (E : Ext C i id s s') (hc : s.coin.coins id = some c) (hc' : s'.coin.coins id = some c') (X : Late.Ext i c c') {l id'}
    (ne : l = i → id' ≠ id) : roundOf C s' l id' = roundOf C s l id' := by
  funext p
  have : (s'.coin.coins id').bind (·.shares) = (s.coin.coins id').bind (·.shares) := by
    by_cases e : id' = id
    · subst e; rw [hc, hc']; exact X.shares
    · rw [(E.pool _ e).2.1]
  simp only [roundOf, this, E.fixed.2.2.2.1, (E.cells l id' ne).2.2.1, (E.cells l id' ne).2.2.2.1]
/-- The other pools of the check stay. -/
theorem Ext.pooled (E : Ext C i id s s') (T : Tables k s t) (T' : Tables k s' t') {id' q a} (e : id' ≠ id) (h : Pooled C s t id' q a) : Pooled C s' t' id' q a := by
  have seats (l) := E.seats l id' fun _ => e
  have known : s'.up.known id' = s.up.known id' := funext fun l => by simp only [Up.known, seats]
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀⟩ := h
  refine ⟨a₁, ?_, ?_, ?_, fun l hl => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [seats] using a₂
  · simpa only [seats] using a₃
  · simpa only [seats] using a₄
  · rw [(E.pool _ e).1]
    refine ⟨(a₅ l hl).1, fun x hx L hL n hn => ((a₅ l hl).2 x hx L hL n hn).trans (leaf_congr ?_ ?_).symm⟩ <;> rw [T.ideal, T'.ideal]
    exacts [E.bound _ (.inr e), E.keyed _ (.inr e)]
  · rw [(E.pool _ e).2.2.1, known]
    exact ⟨a₆.1, fun τ hτ => ⟨E.toss.1 _ _ (a₆.2 τ hτ).1, (a₆.2 τ hτ).2⟩⟩
  · rwa [E.fixed.2.1]
  · simpa only [E.fixed.1, funext₂ fun n l => show moved C s'.up id' a.set n l = moved C s.up id' a.set n l by simp only [moved, known]] using a₈
  · simpa only [seats] using a₉
  · simpa only [seats, E.fixed.2.2.2.2] using a₁₀
/-- What the relation asks of the seat `p` of `i` beside `Sat`. -/
structure Here (s : Left Γ ν) (i : Party Γ.ρ) (id : Sid) (p : Seat Γ) : Prop where
  names : (s.sec.names (id, i) ≠ none ↔ 1 ≤ p.step) ∧ (1 ≤ p.step →
    s.sec.made (id, i) = some p.own.commit ∧ ∀ x ∈ s.sec.names (id, i), s.sec.table ((id, i), x) = some p.own.commit)
  seen : ∀ x, s.sec.seen ((id, i), x) ≠ s.sec.table ((id, i), x) → s.sec.names (id, i) = some x ∧ p.step = 1
  unique : ∀ x x' d, s.sec.table ((id, i), x) = some d → s.sec.table ((id, i), x') = some d → x = x'
  accepted : 2 ≤ p.step → ∀ l ∈ p.set, ((id, l), (p.lines l).commit) ∈ s.sec.accepted
  cells : (s.key.own (id, i) ≠ none ↔ 1 ≤ p.step) ∧ ((id, i) ∈ s.coin.tied ↔ 3 ≤ p.step) ∧ s.coin.lam (id, i) = if 3 ≤ p.step then some p.lam else none
  entered : 1 ≤ p.step ↔ (s.ledger i).pools id ≠ none
  opened : ∀ c ∈ s.coin.coins id, (c.opened i).map (·.2) = s.coin.lam (id, i)
theorem Seats.here (h : Seats C s) {p} (hp : s.up.seats i id = some p) : Here s i id p where
  names := by simpa [hp] using h.secrets.names id i
  seen x e := by simpa [hp] using h.secrets.seen _ e
  unique := h.secrets.unique _
  accepted := h.secrets.accepted i id p hp
  cells := by simpa [hp] using h.cells i id
  entered := h.entered i id p hp
  opened c hc := h.opened id c hc i (h.sat i id p hp).honest.1
/-- The facts on the last hybrid stay, if they hold of the changed seat and pool. -/
theorem Seats.move (S : Seats C s) (E : Ext C i id s s') (hc : s.coin.coins id = some c) (hc' : s'.coin.coins id = some c') (X : Late.Ext i c c')
    {p'} (hp' : s'.up.seats i id = some p') (sat : Sat C s' i id p') (here : Here s' i id p') (same : ∀ l, ∀ p ∈ s.up.seats l id, p.order = p'.order)
    (stuck : s'.up.lists id = none → ∀ L : Party Γ.ρ → Listed, (∀ l ∈ c.set \ C, ∃ p ∈ s'.up.seats l id, 2 ≤ p.step ∧ onSet c.set p.lines = onSet c.set L) →
      ∃ l ∈ c.set, ∀ x, s'.sec.table ((id, l), x) ≠ some (L l).commit)
    (lists : (s'.up.lists id = none ↔ s'.toss.tags id = none) ∧ ∀ L ∈ s'.up.lists id,
      (∀ l ∈ c.set \ C, ∃ p ∈ s'.up.seats l id, 2 ≤ p.step ∧ onSet c.set p.lines = onSet c.set L ∧ s'.toss.order id = p.order) ∧
      (∀ l, ∀ b < c.order.blocks, s'.toss.off id l b = if l ∈ c.set ∩ C then gapAt s'.up.board id L l b else none) ∧
      ∀ tag ∈ s'.toss.tags id, s'.toss.tossed tag = some id ∧ (∀ l, ∀ Υ ∈ s'.toss.table (.tie tag l), ¬ s'.toss.Fits id l Υ) ∧
        ∃ sd : Party Γ.ρ → B32, (∀ l ∈ c.set, s'.sec.table ((id, l), sd l) = some (L l).commit) ∧
          ∃ tr ∈ s'.up.tr, s'.toss.table (.toss tr c.order.sn id (onSet c.set L) (onSet c.set sd)) = some tag)
    (tossed : ∀ tag, s'.toss.tossed tag = some id → s'.toss.tags id = some tag) (listed : s.up.lists id ≠ none → s'.up.lists id ≠ none)
    (ledger : ∀ h ∈ (s'.ledger i).pools id, 1 ≤ p'.step ∧ h.set = p'.set ∧ h.order = p'.order ∧
      (∀ x ∈ h.tag, p'.step = 5 ∧ x = p'.seed) ∧ (∀ n, p'.entries n = ((s'.vault i).listed (id, n)).map (·.1)) ∧ (∀ n < h.order.size, (s'.vault i).listed (id, n) ≠ none) ∧
      ∀ b, h.stage b ≠ .fresh → h.tag ≠ none ∧ b < h.order.blocks ∧ s'.toss.spins (id, b) ≠ none ∧ (∀ n : Fin h.order.K, (s'.vault i).drawn (id, h.order.number b n) ≠ none) ∧
        (∀ v kept o, h.stage b = .scored v kept o → ∀ n, kept n ≠ none → n < h.order.K ∧ s'.coin.real (id, h.order.number b n) ≠ none) ∧
        ∀ ct n x os ℓ, h.stage b = .proved ct n x os ℓ → n < h.order.K ∧ s'.coin.real (id, h.order.number b n) ≠ none) : Seats C s' := by
  have sats (l id' p) (hp : p ∈ s'.up.seats l id') : Sat C s' l id' p := by
    obtain ⟨rfl, rfl⟩ | e := either i id l id'
    · exact Option.mem_unique hp' hp ▸ sat
    · exact E.sat hc hc' X e (S.sat l id' p ((E.seats _ _ e).symm.trans hp))
  have order (l p) (hp : p ∈ s'.up.seats l id) : p.order = p'.order := by
    by_cases e : l = i
    · subst e; rw [Option.mem_unique hp' hp]
    · exact same l p ((E.seats _ _ fun a => absurd a e).symm.trans hp)
  refine ⟨sats, fun l m id' p hp q hq => ?_, ⟨fun r x y h hC => ?_, fun r x h hC => ?_⟩,
    ⟨fun id' l => ?_, fun ⟨⟨id', l⟩, x⟩ h => ?_, fun ⟨id', l⟩ x x' d => ?_, fun l id' p hp => ?_, fun l id' p hp => ?_⟩,
    fun l id' => ?_, fun id' a ha => ?_, fun id' => ?_, fun tag id' h => ?_, fun id' n => ?_, fun l hl id' h hh => ?_, fun l id' p hp => ?_,
    fun id' a ha l hl => ?_⟩
  · by_cases e : id' = id
    · subst e; rw [order l p hp, order m q hq]
    · exact S.same l m id' p ((E.seats _ _ fun _ => e).symm.trans hp) q ((E.seats _ _ fun _ => e).symm.trans hq)
  · obtain ⟨a, e, b₁, b₂⟩ := S.board.blocks r x y (E.fixed.2.2.2.2 ▸ h) hC
    exact ⟨a, e, (E.bound _ (.inl (by simp [b₁]))).trans b₁, b₂⟩
  · obtain ⟨a, e, b₁, b₂⟩ := S.board.keys r x (E.tied.2 _ h hC) hC
    exact ⟨a, e, (E.keyed _ (.inl (by simp [b₁]))).trans b₁, b₂⟩
  · obtain ⟨rfl, rfl⟩ | e := either i id l id'
    · simpa [hp'] using here.names
    · simpa only [E.seats _ _ e, E.cells _ _ e] using S.secrets.names id' l
  · obtain ⟨rfl, rfl⟩ | e := either i id l id'
    · simpa [hp'] using here.seen x h
    · simp only [E.seats _ _ e, E.cells _ _ e] at h ⊢; exact S.secrets.seen _ h
  · obtain ⟨rfl, rfl⟩ | e := either i id l id'
    · exact here.unique x x' d
    · simp only [E.cells _ _ e]; exact S.secrets.unique _ x x' d
  · obtain ⟨rfl, rfl⟩ | e := either i id l id'
    · exact Option.mem_unique hp' hp ▸ here.accepted
    · exact fun two m hm => E.accepted (S.secrets.accepted l id' p ((E.seats _ _ e).symm.trans hp) two m hm)
  · by_cases e : id' = id
    · subst e
      obtain ⟨a, ha, set, -⟩ := (sats l id' p hp).coins
      obtain rfl := Option.mem_unique hc' ha
      rw [← set, X.set]
      exact fun nl => stuck nl _
    · simp only [(E.pool _ e).1, fun m => E.seats m id' fun _ => e, fun m => E.cells m id' fun _ => e] at hp ⊢
      exact S.secrets.stuck l id' p hp
  · obtain ⟨rfl, rfl⟩ | e := either i id l id'
    · simpa [hp'] using here.cells
    · simpa only [E.seats _ _ e, E.cells _ _ e] using S.cells l id'
  · by_cases e : id' = id
    · subst e
      obtain rfl := Option.mem_unique hc' ha
      obtain ⟨a₁, a₂, a₃⟩ := S.taken id' c hc
      rw [X.set, X.order, X.last, X.due, X.shares]
      refine ⟨a₁, fun l hl free => ?_, fun u hu => ?_⟩
      · have ne : l ≠ i := fun e => by rw [e, hp'] at free; cases free
        simpa only [X.other l ne] using a₂ l hl ((E.seats _ _ fun a => absurd a ne).symm.trans free)
      · have : c'.vouched = c.vouched := funext fun l => by
          by_cases e : l = i
          exacts [e ▸ X.vouched (by simp [Option.mem_def.1 hu]), (X.other l e).2.2]
        rw [this]; exact a₃ u hu
    · simp only [fun m => E.seats m id' fun _ => e]
      exact S.taken id' a ((E.pool _ e).2.1.symm.trans ha)
  · by_cases e : id' = id
    · subst e
      exact ⟨lists.1, fun L hL => ⟨c', hc', by rw [X.set, X.order]; exact lists.2 L hL⟩⟩
    · simp only [E.pool _ e, fun m => E.seats m id' fun _ => e, fun m => E.cells m id' fun _ => e, E.toss.2, E.tr, TossSt.Fits]
      refine ⟨(S.lists id').1, fun L hL => ?_⟩
      obtain ⟨a, ha, a₁, a₂, a₃⟩ := (S.lists id').2 L hL
      refine ⟨a, ha, a₁, fun l b hb => (a₂ l b hb).trans ?_, fun tag ht => ?_⟩
      · rw [gapAt_congr (E.bound _ (.inr e)) (E.keyed _ (.inr e))]
      · obtain ⟨b₁, b₂, sd, b₃, tr, b₄, b₅⟩ := a₃ tag ht
        exact ⟨(E.tossed ..).1 b₁, b₂, sd, b₃, tr, b₄, E.toss.1 _ _ b₅⟩
  · by_cases e : id' = id
    · subst e; exact tossed tag h
    · exact (E.pool _ e).2.2.1.trans (S.tossed tag id' ((E.tossed ..).2 e h))
  · rw [E.fixed.1, E.fixed.2.1]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨a, ha, a₁, a₂⟩ := (S.drawn id' n).1 h
      obtain ⟨a', ha', -, b₁, -, -, b₂, -⟩ := E.session hc hc' X ha
      exact ⟨a', ha', b₂ ▸ a₁, b₁ ▸ a₂⟩
    · by_cases e : id' = id
      · subst e; exact listed ((S.drawn id' n).2 h)
      · exact (E.pool _ e).1 ▸ (S.drawn id' n).2 h
  · obtain ⟨rfl, rfl⟩ | e := either i id l id'
    · exact ⟨p', hp', ledger h hh⟩
    · rw [E.seats _ _ e, E.fixed.1, E.fixed.2.1]
      by_cases a : l = i
      · subst a
        simp only [E.ledger _ (e rfl)] at hh ⊢
        exact S.ledger l hl id' h hh
      · simp only [Left.ledger, Left.vault, E.own l a] at hh ⊢
        exact S.ledger l hl id' h hh
  · obtain ⟨rfl, rfl⟩ | e := either i id l id'
    · exact Option.mem_unique hp' hp ▸ here.entered
    · rw [E.seats _ _ e] at hp
      by_cases a : l = i
      · subst a; rw [(E.ledger _ (e rfl)).1]; exact S.entered l id' p hp
      · rw [Left.ledger, E.own l a]; exact S.entered l id' p hp
  · obtain ⟨rfl, rfl⟩ | e := either i id l id'
    · exact here.opened a ha
    · rw [(E.cells _ _ e).1]
      by_cases b : id' = id
      · subst b
        obtain rfl := Option.mem_unique hc' ha
        rw [X.opened l fun b => e b rfl]; exact S.opened id' c hc l hl
      · exact S.opened id' a ((E.pool _ b).2.1.symm.trans ha) l hl
/-- The relation stays, if it holds of the changed seat and pool. -/
theorem Rel.move (R : Rel C k s t) (E : Ext C i id s s') (hc : s.coin.coins id = some c) (hc' : s'.coin.coins id = some c') (X : Late.Ext i c c')
    {p'} (hp' : s'.up.seats i id = some p') (S : Seats C s') (log : t'.log = s'.log) (logs : Logs C k s'.log t'.cfg.log s'.up) (T : Tables k s' t')
    (st : t'.st = update t.st i (((t.st i).1.1, s'.ledger i, (t.st i).1.2.2), update (t.st i).2 id (some (roundOf C s' i id p'))))
    (state : ∀ l ≠ i, t'.cfg.state l = t.cfg.state l)
    (key : (t'.cfg.state i).1 = k ∧ (t'.cfg.state i).2.2 = { s'.vault i with pair := s.key.pair i }) (approved : (t'.cfg.state i).2.1.approved = (s'.ledger i).approved)
    (pools : ∀ id' ≠ id, (t'.cfg.state i).2.1.pools id' = (t.cfg.state i).2.1.pools id')
    (held : Option.Rel (fun h h₁ : Held Γ => h₁.set = h.set ∧ h₁.order = h.order ∧ h₁.tag = h.tag ∧ ∀ b, Stages (h.stage b) (h₁.stage b))
      ((s'.ledger i).pools id) ((t'.cfg.state i).2.1.pools id))
    {q'} (shared : t'.cfg.shared = update t.cfg.shared id (some q')) (pooled : Pooled C s' t' id q' c') (good : ¬ s'.Bad) : Rel C k s' t' := by
  have A := R.parties
  have pair : s'.key.pair = s.key.pair := by funext a b; exact congrFun₂ E.fixed.2.2.1 _ _
  have rounds {l id'} (e : l = i → id' ≠ id) : (s'.up.seats l id').map (roundOf C s' l id') = (s.up.seats l id').map (roundOf C s l id') := by
    rw [E.seats _ _ e, E.round hc hc' X e]
  refine ⟨log, logs, T, S, ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl id' => ?_⟩, ⟨fun id' => ?_, fun id' q hq => ?_⟩, good⟩
  · rw [st, pair]
    by_cases e : l = i
    · subst e
      rw [update_self, A.stand l hl]
      refine congrArg _ (funext fun id' => ?_)
      by_cases e : id' = id
      · subst e; rw [update_self, hp']; rfl
      · rw [update_of_ne e, rounds fun _ => e]
    · rw [update_of_ne e, A.stand l hl, show s'.ledger l = s.ledger l from congrArg (·.1) (E.own l e)]
      exact congrArg _ (funext fun id' => (rounds fun a => absurd a e).symm)
  · rw [pair]
    by_cases e : l = i
    · subst e; exact key
    · rw [state l e, Left.vault, E.own l e]; exact A.key l hl
  · by_cases e : l = i
    · subst e; exact approved
    · rw [state l e, Left.ledger, E.own l e]; exact A.approved l hl
  · by_cases e : l = i
    · subst e
      by_cases e : id' = id
      · subst e; exact held
      · rw [pools _ e, (E.ledger _ e).1]; exact A.pools l hl id'
    · rw [state l e, Left.ledger, E.own l e]; exact A.pools l hl id'
  · rw [shared]
    by_cases e : id' = id
    · subst e; exact iff_of_false (by simp) fun a => by cases (a i).symm.trans hp'
    · simp only [update_of_ne e, fun m => E.seats m id' fun _ => e]; exact R.pools.absent id'
  · rw [shared] at hq
    by_cases e : id' = id
    · subst e; obtain rfl := Option.mem_unique hq (update_self ..); exact ⟨c', hc', pooled⟩
    · obtain ⟨a, ha, h⟩ := R.pools.present id' q ((update_of_ne e ..).symm.trans hq)
      exact ⟨a, (E.pool _ e).2.1.trans ha, E.pooled R.tables T e h⟩

end Glaze.Game.Joined.Hybrid
