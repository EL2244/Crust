import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameLow
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimPoolSeat` at the constants of ML-DSA-87.
/-! # A seat takes one of the steps 3 to 7, and the relation is kept -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ} {t : Right Γ} {i : Party Γ.ρ} {id : B32} {p : Seat Γ}

/-- The state after party `i` took a step in the pool `id`. -/
abbrev Left.advanced (s : Left Γ) (i : Party Γ.ρ) (id : B32) (p : Seat Γ) (lam : B32 × Party Γ.ρ → Option Four) (sec : SecSt Γ)
    (unready : Prop) : Left Γ := (s.1, s.hash, s.up.sit i id p, { s.coin with lam }, s.key, sec, { s.toss with unready })
/-- What a step from 2 on leaves as it is. -/
structure Seat.Keeps (p p' : Seat Γ) : Prop where
  (set : p'.set = p.set) (order : p'.order = p.order) (coins : p'.coins = p.coins) (own : p'.own = p.own) (secret : p'.secret = p.secret)
  (checkSecret : p'.checkSecret = p.checkSecret) (salt : p'.salt = p.salt) (lines : p'.lines = p.lines) (known : p'.known = p.known)
  (entries : p'.entries = p.entries)
theorem Seat.Keeps.size {p' : Seat Γ} (K : p.Keeps p') : p'.size = p.size := congrArg Order.size K.order
theorem Rel.advance (R : Rel C k s t) (hp : s.up.seats i id = some p) {p' : Seat Γ} (K : p.Keeps p')
    {lam : B32 × Party Γ.ρ → Option Four} {sec : SecSt Γ} {unready : Prop}
    (two : 2 ≤ p.step) (six : p.step ≤ 6) (three : 3 ≤ p'.step) (eight : p'.step ≤ 8)
    (late : 3 ≤ p.step → p'.seed = p.seed ∧ p'.trip = p.trip)
    (lam₁ : ∀ y, y ≠ (id, i) → lam y = s.coin.lam y)
    (lam₂ : lam (id, i) = some p'.lam ∧ s.toss.table (.link p'.seed) = some p'.lam ∧
      ∀ n, p'.trip n = triple p'.lam (coinOf C s.coin s.key.hidden i id p n))
    (names₁ : ∀ y, y ≠ (2, id, i) → sec.names y = s.sec.names y ∧ sec.made y = s.sec.made y)
    (names₂ : (sec.names (2, id, i) ≠ none ↔ 5 ≤ p'.step) ∧ (5 ≤ p'.step → sec.made (2, id, i) = some (p'.share, p'.commit) ∧
      ∀ x ∈ sec.names (2, id, i), sec.table ((2, id, i), p'.share, x) = some p'.commit))
    (grow : Grows (V := fun _ => Dig) s.sec.table sec.table)
    (zero : ∀ id i x, sec.seen ((0, id, i), 0, x) = s.sec.seen ((0, id, i), 0, x) ∧
      sec.table ((0, id, i), 0, x) = s.sec.table ((0, id, i), 0, x))
    (ready : p'.step = 7 → 3 ≤ p.step ∧ s.toss.tags id = some p'.seed ∧ ∀ c ∈ s.coin.coins id,
      s.up.Sound C id p' fun n => if n < c.order.size then c.named n c.last + ∑ l ∈ c.set ∩ C, c.named n l else 0)
    (good : ¬ unready) {r table} (er : r = roundOf C (s.advanced i id p' lam sec unready) i id p')
    (et : table = joined (s.key, sec, s.toss)) :
    Rel C k (s.advanced i id p' lam sec unready)
      ((t.log, update t.st i ((t.st i).1, update (t.st i).2 id (some r)), { t.stand with table }), t.2) := by
  subst er et
  have S := R.seats
  obtain ⟨hi, mem, -, c, hc, hcs⟩ := S.honest i id p hp
  have co : coinOf C s.coin s.key.hidden i id p' = coinOf C s.coin s.key.hidden i id p := by
    funext n; simp only [coinOf, K.set, K.size, K.known]
  have seat {l id' q} (h : (s.up.sit i id p').seats l id' = some q) := sit_cases h
  have self : (s.up.sit i id p').seats i id = some p' := sit_self ..
  have other {l id'} (h : l = i → id' ≠ id) : (s.up.sit i id p').seats l id' = s.up.seats l id' := sit_other h
  have cases (l id') : (l = i ∧ id' = id) ∨ (l = i → id' ≠ id) := by tauto
  have el {α : Type} (d : α) (f : Seat Γ → α) (l id') (e : id' = id → f p' = f p) :
      ((s.up.sit i id p').seats l id').elim d f = (s.up.seats l id').elim d f := by
    obtain ⟨rfl, rfl⟩ | h := cases l id'
    · rw [self, hp]; exact e rfl
    · rw [other h]
  have due (id') : (s.up.sit i id p').due C id' = s.up.due C id' := by
    funext S named n
    exact congrArg _ (sum_congr rfl fun l _ => el _ _ l id' fun _ => congrFun K.known n)
  have mov (id') : moved C (s.up.sit i id p') id' = moved C s.up id' := by
    funext S n l
    simp only [moved, fun l => el (0 : Score) (fun p => (p.known n).1) l id' fun _ => by rw [K.known]]
  have sound {id' q named} (h : s.up.Sound C id' q named) (e : id' = id → 3 ≤ p.step) : (s.up.sit i id p').Sound C id' q named := by
    refine ⟨h.1, fun l hl => ?_, fun n hn => (h.2.2 n hn).trans ?_⟩
    · obtain ⟨q', hq', a, b⟩ := h.2.1 l hl
      obtain ⟨rfl, rfl⟩ | h := cases l id'
      · obtain rfl := Option.mem_unique hq' hp
        exact ⟨p', self, three, (late a).1.trans b⟩
      · exact ⟨q', (other h).trans hq', a, b⟩
    · rw [due]
      exact congrArg (· + _) (sum_congr rfl fun l _ => (el _ _ l id' fun a => by rw [(late (e a)).2]).symm)
  refine ⟨R.log, { R.logs with }, { R.tables with pool := funext fun y => by cases y <;> rfl },
    { S with
      honest := ?_, taken := ?_, blank := ?_, names := ?_, seen := ?_, lam := ?_, roots := ?_, lists := ?_, ready := ?_, ledger := ?_,
      entered := ?_ },
    { R.parties with stand := ?_, held := ?_, pools := R.parties.shift fun _ _ _ e => e }, ⟨?_, ?_⟩,
    fun b => R.good (b.imp_right (·.imp_right (·.imp_right (·.imp_right fun e => (good e).elim))))⟩
  · intro l id' q h
    obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := seat h
    · refine ⟨hi, K.set ▸ mem, eight, c, hc, ?_⟩
      rw [K.set, K.size, K.order]; exact hcs
    · exact S.honest _ _ _ h
  · intro id' c hc
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := S.taken id' c hc
    refine ⟨a₁, a₂, a₃, fun l m b => ?_, a₅⟩
    obtain ⟨rfl, rfl⟩ | e := cases l id'
    · exact self ▸ Option.some_ne_none _
    · exact other e ▸ a₄ l m b
  · intro l id' q h
    obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := seat h
    · rw [K.coins, K.secret, K.checkSecret, K.salt, K.size, K.known, K.set]; exact S.blank _ _ p hp
    · exact S.blank _ _ _ h
  · intro a id' l
    have := S.names a id' l
    by_cases e : (a, id', l) = (2, id, i)
    · cases e
      simp only [Left.up, Left.sec, self, Option.mem_def, Option.some.injEq, exists_eq_left', forall_eq', if_true]
      refine ⟨names₂.1, fun b => ⟨by simpa using (names₂.2 b).1, fun x hx m hm => ?_⟩⟩
      obtain rfl := Option.some.inj (hm.symm.trans (names₂.2 b).1)
      exact (names₂.2 b).2 x hx
    simp only [Left.up, Left.sec, names₁ _ e]
    obtain ⟨rfl, rfl⟩ | e' := cases l id'
    · have ne : a ≠ 2 := fun h => e (by rw [h])
      simp only [hp, Option.mem_def, Option.some.injEq, exists_eq_left', forall_eq', if_neg ne] at this
      simp only [self, Option.mem_def, Option.some.injEq, exists_eq_left', forall_eq', if_neg ne, K.own]
      have one : 1 ≤ p.step := by omega
      refine ⟨iff_of_true (this.1.2 one) (by omega), fun _ => ⟨(this.2 one).1.trans ?_, fun x hx m hm => grow _ _ ((this.2 one).2 x hx m hm)⟩⟩
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl <;> rfl
    · simp only [other e']
      exact ⟨this.1, fun q hq b => ⟨(this.2 q hq b).1, fun x hx m hm => grow _ _ ((this.2 q hq b).2 x hx m hm)⟩⟩
  · intro id' l y h
    obtain ⟨a, q, hq, b⟩ := S.seen id' l y fun e => h ((zero ..).1.trans (e.trans (zero ..).2.symm))
    refine ⟨(names₁ _ (by simp)).1.trans a, q, (other fun e e' => ?_).trans hq, b⟩
    subst e e'; rw [Option.mem_unique hq hp] at b; omega
  · intro id' l
    have := S.lam id' l
    obtain ⟨rfl, rfl⟩ | e := cases l id'
    · refine ⟨fun y hy => ⟨p', self, three⟩, fun q e b => ?_⟩
      obtain rfl := Option.mem_unique e self
      exact ⟨lam₂.1, lam₂.2.1, fun n => (lam₂.2.2 n).trans (congrArg _ (congrFun co n).symm)⟩
    · simp only [Left.up, Left.coin, other e, lam₁ (id', l) fun h => by cases h; exact e rfl rfl]; exact this
  · intro l id' q h
    obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := seat h
    · rw [K.own, K.lines, K.set]
      exact ⟨fun _ => (S.roots _ _ p hp).1 (by omega), fun _ => (S.roots _ _ p hp).2 two⟩
    · exact S.roots _ _ _ h
  · intro id'
    refine ⟨(S.lists id').1, fun L hL => ?_⟩
    obtain ⟨c, hc, a₁, a₂, a₃, a₄⟩ := (S.lists id').2 L hL
    refine ⟨c, hc, fun l hl => ?_, a₂, a₃, ?_⟩
    · obtain ⟨q, hq, a, b⟩ := a₁ l hl
      obtain ⟨rfl, rfl⟩ | h := cases l id'
      · obtain rfl := Option.mem_unique hq hp
        exact ⟨p', self, by omega, K.lines ▸ b⟩
      · exact ⟨q, (other h).trans hq, a, b⟩
    · simp only [Left.up, due]; exact a₄
  · intro l id' q h₀ seven
    obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := seat h₀
    · exact ⟨(ready seven).2.1, fun c hc => sound ((ready seven).2.2 c hc) fun _ => (ready seven).1⟩
    · refine ⟨(S.ready _ _ _ h seven).1, fun c' hc' => sound ((S.ready _ _ _ h seven).2 c' hc') ?_⟩
      rintro rfl
      obtain ⟨-, -, -, c'', hc'', set, -⟩ := S.honest _ _ _ h
      obtain rfl := Option.mem_unique hc hc''
      obtain ⟨q', hq', a, -⟩ := ((S.ready _ _ _ h seven).2 c' hc').2.1 i (mem_sdiff.2 ⟨set ▸ hcs.1 ▸ mem, hi⟩)
      exact Option.mem_unique hq' hp ▸ a
  · intro l hl id' h hh
    obtain ⟨q, a, b⟩ := S.ledger l hl id' h hh
    obtain ⟨rfl, rfl⟩ | e := cases l id'
    · obtain rfl := Option.mem_unique a hp
      exact ⟨_, self, by omega, b.2.1.trans K.set.symm, b.2.2.1.trans K.order.symm, fun y hy => absurd (b.2.2.2.1 y hy).1 (by omega),
        b.2.2.2.2⟩
    · exact ⟨q, (other e).trans a, b⟩
  · intro l id' q h
    obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := seat h
    · exact ⟨fun _ => (S.entered _ _ p hp).1 (by omega), fun _ => by omega⟩
    · exact S.entered _ _ _ h
  · intro l hl
    have := R.parties.stand l hl
    have round {id'} (e : l = i → id' ≠ id) : roundOf C (s.advanced i id p' lam sec unready) l id' = roundOf C s l id' := by
      funext q
      have (a : Fin 3) := (names₁ (a, id', l) fun h => by cases h; exact e rfl rfl).1
      simp only [roundOf, Left.sec, this]; rfl
    by_cases e : l = i
    · subst e
      refine (update_self ..).trans (Prod.ext (by rw [this]) (funext fun id' => ?_))
      by_cases e : id' = id
      · subst e; simp only [update_self, Left.up, self]; rfl
      · simp only [update_of_ne e, Left.up, other fun _ => e, this, round fun _ => e]
    · refine (update_of_ne e ..).trans (this.trans (congrArg _ (funext fun id' => ?_)))
      simp only [Left.up, other fun a => absurd a e, round fun a => absurd a e]
  · intro l id' q h
    obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := seat h
    · exact (R.parties.held _ _ p hp).trans (by rw [← co]; rfl)
    · exact R.parties.held _ _ _ h
  · intro id'
    refine (R.pools.absent id').trans (forall_congr' fun l => ?_)
    obtain ⟨rfl, rfl⟩ | e := cases l id'
    · simp only [Left.up, self, hp, reduceCtorEq]
    · simp only [Left.up, other e]
  · intro id' q hq
    obtain ⟨c, hc, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := R.pools.present id' q hq
    refine ⟨c, hc, a₁, a₂, a₃, fun l => (a₄ l).trans ?_, fun l => (a₅ l).trans ?_, a₆, fun n => (a₇ n).trans ?_, fun l hl q' h b z e => ?_⟩
    · obtain ⟨rfl, rfl⟩ | e := cases l id'
      · simp only [Left.up, self, hp, ne_eq, reduceCtorEq, not_false_eq_true, true_or]
      · simp only [Left.up, other e]; rfl
    · obtain ⟨rfl, rfl⟩ | e := cases l id'
      · simp only [Left.up, self, hp, if_neg hi, Option.bind_some, K.entries, if_pos (show 1 ≤ p.step by omega),
          if_pos (show 1 ≤ p'.step by omega)]
      · simp only [Left.up, other e]; rfl
    · simp only [Left.up, mov]
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := seat h
      · exact absurd (a₈ l hl p hp (by omega) z (K.own ▸ e)).1 (by omega)
      · exact a₈ l hl q' h b z e

end Glaze.Game.Hybrid
