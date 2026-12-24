import Refine.Glaze.Proof.History.Turn
/-! # The order of the steps that replied -/
noncomputable section
namespace Refine.Glaze.History
open Rust Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)

variable {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges}

/-- The events since the last start of a pool. -/
def since (h : List Event) : List Event := h.foldl (fun acc e => if Started e then [] else acc ++ [e]) []
theorem since_snoc (h : List Event) (e : Event) : since (h ++ [e]) = if Started e then [] else since h ++ [e] := by
  simp [since, List.foldl_append]
theorem since_append (a b : List Event) (hb : ∀ x ∈ b, ¬ Started x) : since (a ++ b) = since a ++ b := by
  induction b using List.reverseRecOn with
  | nil => simp
  | append_singleton b x ih =>
    rw [← List.append_assoc, since_snoc, if_neg (hb x (by simp)), ih fun y hy => hb y (by simp [hy]), List.append_assoc]
/-- The steps that replied since then. -/
def past (h : List Event) : List (ℕ × ℕ) := (since h).filterMap served
theorem past_none {h : List Event} {e : Event} (h1 : ¬ Started e) (h2 : served e = none) : past (h ++ [e]) = past h := by
  simp [past, since_snoc, h1, h2]
theorem past_some {h : List Event} {e : Event} {x} (h1 : ¬ Started e) (h2 : served e = some x) :
    past (h ++ [e]) = past h ++ [x] := by
  simp [past, since_snoc, h1, h2]

/-- The last step of a block that replied, unless the block is used. -/
def level : Block → Option ℕ
  | .fresh => some 7
  | .committed .. => some 8
  | .bound _ bd => some (if bd.picks = [] then 9 else 10)
  | .proved .. => some 11
  | .used => none
structure Order (h : List Event) (p : Pool) : Prop where
  begun : ∃ x ∈ h, Started x
  pool : ∀ i, 2 ≤ i → i ≤ 7 → ((i, 0) ∈ past h ↔ i ≤ stage p.link)
  block : ∀ b < p.blocks, ∀ n ∈ level p.state[b]!, ∀ i, 8 ≤ i → ((i, b) ∈ past h ↔ i ≤ n)

theorem Order.silent {h p p' e} (o : Order h p) (h1 : ¬ Started e) (h2 : served e = none) (hl : p'.link = p.link)
    (hb : p'.blocks = p.blocks) (hs : ∀ b < p.blocks, p'.state[b]! = p.state[b]! ∨ p'.state[b]! = .used) :
    Order (h ++ [e]) p' := by
  refine ⟨o.begun.imp fun x hx => ⟨by simp [hx.1], hx.2⟩, by rw [past_none h1 h2, hl]; exact o.pool, ?_⟩
  rw [past_none h1 h2, hb]
  intro b hb n hn
  rcases hs b hb with e | e <;> rw [e] at hn
  · exact o.block b hb n hn
  · cases hn
/-- A step on block b that may follow level n. -/
theorem Order.next {h p p' e b n} (o : Order h p) (g : PoolGood O Γ κ ρ p) (h1 : ¬ Started e) (h2 : served e = some (n + 1, b))
    (hb : b < p.blocks) (hn : level p.state[b]! = some n) (h7 : 7 ≤ n) (ht : p.toss.isSome) (hl : p'.link = p.link)
    (hk : p'.blocks = p.blocks) (hs : ∀ b' ≠ b, p'.state[b']! = p.state[b']!)
    (hx : level p'.state[b]! = some (n + 1) ∨ level p'.state[b]! = none) :
    Order (h ++ [e]) p' ∧ InTurn (past h) (n + 1, b) := by
  refine ⟨⟨o.begun.imp fun x hx => ⟨by simp [hx.1], hx.2⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro i h2' h7'
    rw [past_some h1 h2, hl, ← o.pool i h2' h7']
    simp; omega
  · rw [past_some h1 h2, hk]
    intro b' hb' m hm i hi
    by_cases e : b' = b
    · subst e
      rcases hx with hx | hx <;> rw [hx] at hm <;> cases hm
      have := o.block b' hb n hn i hi
      simp [this]; omega
    · rw [hs b' e] at hm
      simp [← o.block b' hb' m hm i hi, e]
  · rw [o.block b hb n hn _ (by omega)]; omega
  · intro i h2' hi
    dsimp only at hi ⊢
    split
    · rw [o.pool i h2' ‹_›, ready_of g ht]; exact ‹_›
    · rw [o.block b hb n hn i (by omega)]; omega

theorem openSums_length {pool set b sums seeds cells} (h : openSums O.H Γ pool set b sums seeds = some cells) :
    cells.length = Γ.perBlock := by
  unfold openSums at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, rfl⟩ := h
  simp

theorem Order.step {h σ σ' c r} (g : Good O Γ κ ρ σ) (t : Turn O Γ κ σ c r σ') (o : ∀ p ∈ σ.pool, Order h p) :
    (∀ p ∈ σ'.pool, Order (h ++ [(c, r)]) p) ∧ ∀ x ∈ served (c, r), (∃ y ∈ h, Started y) ∧ InTurn (past h) x := by
  have quiet {e} : served (c, .error e) = none := by cases c <;> rfl
  have calm {e} : ¬ Started (c, .error e) := by cases c <;> exact id
  have used {p : Pool} (hp : σ.pool = some p) {b} (hb : b < p.blocks) :
      ∀ b' < p.blocks, (p.put b .used).state[b']! = p.state[b']! ∨ (p.put b .used).state[b']! = .used := by
    intro b' _
    by_cases e : b = b'
    · subst e; exact .inr (put_same p ((g p hp).each.2.2 ▸ hb))
    · exact .inl (put_other p e)
  have one {p p' : Pool} {x} (hp : σ.pool = some p) (hx : served (c, r) = some x)
      (k : Order (h ++ [(c, r)]) p' ∧ InTurn (past h) x) :
      (∀ q ∈ some p', Order (h ++ [(c, r)]) q) ∧ ∀ x ∈ served (c, r), (∃ y ∈ h, Started y) ∧ InTurn (past h) x :=
    ⟨by rintro _ ⟨⟩; exact k.1, by rw [hx]; rintro _ ⟨⟩; exact ⟨(o p hp).begun, k.2⟩⟩
  cases t with
  | same => exact ⟨fun p hp => (o p hp).silent calm quiet rfl rfl fun _ _ => .inl rfl, by simp [quiet]⟩
  | coins => exact ⟨fun p hp => (o p hp).silent id rfl rfl rfl fun _ _ => .inl rfl, by simp [served]⟩
  | spent => exact ⟨fun p hp => (o p hp).silent calm quiet rfl rfl fun _ _ => .inl rfl, by simp [quiet]⟩
  | ended => exact ⟨by simp, by simp [quiet]⟩
  | @start m s out c p l _ _ _ _ h5 h6 =>
    refine ⟨?_, by simp [served]⟩
    rintro _ ⟨⟩
    have e : past (h ++ [(Call.start m s, .ok out)]) = [] := by simp [past, since_snoc, Started]
    refine ⟨⟨(Call.start m s, .ok out), by simp, trivial⟩, fun i h2 _ => by simp [e, h5, stage]; omega, fun b hb n hn i hi => ?_⟩
    rw [h6] at hn
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, hb, if_true, Option.getD_some, level] at hn
    cases hn
    simp [e]; omega
  | @early c out p p' hp h1 h2 _ h4 h5 h6 _ h8 =>
    have op := o p hp
    have s1 : 1 ≤ stage p.link := by cases p.link <;> simp [stage]
    refine one hp h1 ⟨⟨op.begun.imp fun x hx => ⟨by simp [hx.1], hx.2⟩, fun i a b => ?_, fun b hb n hn i hi => ?_⟩, ?_, ?_⟩
    · simp [past_some h2 h1, op.pool i a b, h5]; omega
    · rw [h6] at hb
      rw [h8] at hn
      simp [past_some h2 h1, ← op.block b hb n hn i hi]; omega
    · rw [op.pool _ (by omega) (by omega)]; omega
    · intro i a b
      dsimp only at b ⊢
      rw [if_pos (by omega), op.pool i a (by omega)]; omega
  | retire hp hb =>
    refine ⟨?_, by simp [served]⟩
    rintro _ ⟨⟩
    exact (o _ hp).silent id rfl rfl rfl (used hp hb)
  | unproved hp hb =>
    refine ⟨?_, by simp [served]⟩
    rintro _ ⟨⟩
    exact (o _ hp).silent id rfl rfl rfl (used hp hb)
  | @commit m s out p p' hp e =>
    obtain ⟨hb, hs, t, ht, drawn, j, cm, -, -, -, rfl⟩ := commit_inv e
    have gp := g p hp
    exact one hp rfl ((o p hp).next gp id rfl hb (by rw [hs]; rfl) le_rfl (by rw [ht]; rfl) rfl rfl
      (fun _ n => put_other p n.symm) (.inl (by rw [put_same p (gp.each.2.2 ▸ hb)]; rfl)))
  | @reveal m M out p p' hp e =>
    obtain ⟨hb, t, ht, drawn, cm, cms, sums, hs, rfl⟩ := reveal_inv e
    have gp := g p hp
    exact one hp rfl ((o p hp).next gp id rfl hb (by rw [hs]; rfl) (by omega) (by rw [ht]; rfl) rfl rfl
      (fun _ n => put_other p n.symm) (.inl (by rw [put_same p (gp.each.2.2 ▸ hb)]; simp [level])))
  | @score m s out p p' hp e =>
    obtain ⟨hb, drawn, bd, seeds, cells, scores, j, hs, h0, -, hc, -, rfl⟩ := score_inv e
    have gp := g p hp
    have hl := openSums_length hc
    have hne : cells ≠ [] := by have := gp.blocks.2.2; rintro rfl; simp at hl; omega
    exact one hp rfl ((o p hp).next gp id rfl hb (by rw [hs]; simp [level, h0]) (by omega) (toss_of gp hb (by rw [hs]; nofun))
      rfl rfl (fun _ n => put_other p n.symm) (.inl (by rw [put_same p (gp.each.2.2 ▸ hb)]; simp [level, hne])))
  | @prove m s out p b k sent drawn bd links hp hc e =>
    obtain ⟨rfl, hb, -, hs, h0⟩ := called_inv hc
    have gp := g p hp
    exact one hp rfl ((o p hp).next gp id rfl hb (by rw [hs]; simp [level, h0]) (by omega) (toss_of gp hb (by rw [hs]; nofun))
      rfl rfl (fun _ n => put_other (p.wipe Γ _) n.symm)
      (.inl (by rw [put_same (p.wipe Γ _) (show _ < p.state.length from gp.each.2.2 ▸ hb)]; rfl)))
  | @answer m r p y links bd k sent hp hb hs e =>
    have gp := g p hp
    cases r with
    | error a =>
      refine ⟨?_, by simp [served]⟩
      rintro _ ⟨⟩
      exact (o _ hp).silent id rfl rfl rfl (used hp hb)
    | ok out =>
      exact one hp rfl ((o p hp).next gp id rfl hb (by rw [hs]; rfl) (by omega) (toss_of gp hb (by rw [hs]; nofun))
        rfl rfl (fun _ n => put_other p n.symm) (.inr (by rw [put_same p (gp.each.2.2 ▸ hb)]; rfl)))

theorem Moves.order {h σ} (m : Moves O Γ κ ρ h σ) : ∀ p ∈ σ.pool, Order h p := by
  induction m with
  | new => simp
  | step _ g t ih => exact (Order.step g t ih).1

theorem Moves.once {h σ} (m : Moves O Γ κ ρ h σ) :
    (∀ h₁ h₂ e h₃, h = h₁ ++ h₂ ++ e :: h₃ → (h₁ = [] ∨ ∃ x ∈ h₁.getLast?, Started x) → (∀ x ∈ h₂, ¬ Started x) →
      ∀ x ∈ served e, h₁ ≠ [] ∧ InTurn (h₂.filterMap served) x) ∧
    ∀ h₁ e, h = h₁ ++ [e] → Started e → ∃ h₀ c r h₂, h₁ = h₀ ++ (.takeCoins c, r) :: h₂ ∧ (∀ x ∈ h₂, ¬ Started x ∧ ¬ Coined x) ∧
      ∃ p ∈ σ.pool, p.coins = c.shares ∧ p.id = c.pool ∧ p.set = c.set ∧ c.party = κ.id ∧ poolIn e = some c.pool ∧
        (h₁.filterMap poolIn).getLast? ≠ some c.pool := by
  refine ⟨fun h₁ h₂ e h₃ eq h1 h2 x hx => ?_, fun h₁ e eq he => ?_⟩
  · obtain ⟨σ₀, σ₁, m₀, g, t, -⟩ := m.before _ _ _ eq
    obtain ⟨⟨y, hy, sy⟩, k⟩ := (Order.step g t m₀.order).2 x hx
    have e0 : since h₁ = [] := by
      rcases h1 with rfl | ⟨z, hz, sz⟩
      · rfl
      · obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 hz
        rw [since_snoc, if_pos sz]
    rw [past, since_append _ _ h2, e0, List.nil_append] at k
    refine ⟨?_, k⟩
    rintro rfl
    exact h2 y (by simpa using hy) sy
  · obtain ⟨σ₀, σ₁, m₀, g, t, last⟩ := m.before _ _ _ eq
    obtain rfl := last rfl
    obtain ⟨c, r⟩ := e
    dsimp only at t
    cases t with
    | start hc h1 h2 h3 _ _ _ _ a1 a2 a3 =>
      obtain ⟨h₀, r, h₂, e, k⟩ := m₀.coins _ hc
      exact ⟨h₀, _, r, h₂, e, k, _, rfl, h1, h2, h3, a1, by rw [← h2, a2]; rfl, by rw [← m₀.last, ← h2]; exact a3⟩
    | same => cases c <;> exact he.elim
    | early _ _ n => exact (n he).elim
    | _ => exact he.elim

end Refine.Glaze.History
