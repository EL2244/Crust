import Stateless.Statement
import Common.Tools.Law
import Common.Tools.Mean
import Common.LowBits.Proof.Prog
/-! # The cap on attempts, removed

A win with no cap is a win under the cap `N`, or a run whose count passes `N`. A run with `m` requests for sessions for
attempts counts at most `2^20 m` attempts. -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common Common.Regularity
open Nunatak (NoncePiece)
open scoped BigOperators ENNReal
namespace Cap

set_option synthInstance.maxSize 2048 in
/-- The three values that an event reads. -/
def values (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (B : Forger) :
    (World.plain H expandA).Prog (Prop × Prop × ℕ) := do
  let a ← (World.plain H expandA).matrix; let s ← sample Stock.key
  let t := image a.2 s; let pk := PK.of a t
  let (n, x) ← sample (B.first (a, t))
  let key := update n.key J ((modq s.1, modq s.2) - ∑ j ∈ univ.erase J, n.key j)
  let own ← sample (unif (Dig → Index → NoncePiece × (Index → AttemptPiece)))
  let F : Pieces := fun l ν =>
    (update (n.pieces l ν).1 J (own l ν).1, fun i => update ((n.pieces l ν).2 i) J ((own l ν).2 i))
  let κ := update n.tagKey J (← sample (unif (Party → TagKey)))
  let held (mu : Bytes) (W : Party) (i : Item) :=
    itemTags (κ J W) (label mu) i (itemPart a.2 ((F (label mu) i.1).1 W) ((F (label mu) i.1).2 i.2 W))
  let ((m, σ), b) ← (B.rest x fun W => keyTags (κ J W) (key W)).serve
    (fun y b => pure (respond H a.2 pk t J (trueValues H a.2 s key F κ) held y b)) ⟨∅, ∅, ∅⟩
  pure ((← accepts (World.plain H expandA).hash 55 pk m σ),
    (m ∉ b.approved ∨ ¬ IsSignature H a.2 s J F (muOf H pk m) σ), settledCount H a.2 pk s F b)

theorem gameOn_eq (ev : Prop → Prop → ℕ → Prop) (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (B : Forger) :
    gameOn ev H expandA J B = (fun r => ev r.1 r.2.1 r.2.2) <$> values H expandA J B := by
  unfold gameOn values
  simp only [map_bind, map_pure]

theorem law_gameOn (ev : Prop → Prop → ℕ → Prop) (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (B : Forger) :
    (World.plain H expandA).env.law (gameOn ev H expandA J B) True =
      mean ((World.plain H expandA).env.law (values H expandA J B)) fun r => ind (ev r.1 r.2.1 r.2.2) := by
  rw [gameOn_eq, Env.law_map, ← mean_ind_true, mean_map]

theorem uncapped_le (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger) :
    (World.plain H expandA).Pr (uncapped H expandA J B) ≤
      (World.plain H expandA).Pr (game H expandA J N B) + (World.plain H expandA).Pr (overCap H expandA J N B) := by
  show ((World.plain H expandA).env.law (uncapped H expandA J B) True).toReal ≤
    ((World.plain H expandA).env.law (game H expandA J N B) True).toReal +
      ((World.plain H expandA).env.law (overCap H expandA J N B) True).toReal
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  rw [uncapped, game, overCap, law_gameOn, law_gameOn, law_gameOn, ← mean_add]
  refine mean_mono _ fun r _ => ?_
  by_cases h : r.1 ∧ r.2.1
  · by_cases hN : r.2.2 ≤ N
    · exact le_add_right (ind_mono fun _ => ⟨h.1, h.2, hN⟩)
    · exact le_add_left (ind_mono fun _ => not_le.1 hN)
  · rw [ind_neg h]; exact zero_le

theorem leaves_seq {Q α β : Type} {R : Q → Type} {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {P' : β → Prop}
    (hp : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)

theorem leaves_true {Q α : Type} {R : Q → Type} (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih

/-- The sessions that passed lie in a list of at most `m` sessions. -/
def Few (m : ℕ) (b : Book) : Prop := ∃ T : Finset Session, T.card ≤ m ∧ b.passed ⊆ T

theorem respond_few (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (J : Party) (V : Bytes → Values)
    (held : Bytes → Party → Item → Poly → Tag) (y : Ask) (b : Book) (k : ℕ) (h : Few k b) :
    Few (k + y.isAttempts.toNat) (respond H A pk t J V held y b).2 := by
  obtain ⟨T, hT, hb⟩ := h
  rcases y with S | S | S | ⟨S, m6⟩ | ⟨S, m7⟩ | ⟨S, m6, m8⟩ | ⟨S, W, l⟩
  · simp only [respond]; split <;> exact ⟨T, hT, hb⟩
  · simp only [respond]
    split
    · refine ⟨insert S T, (card_insert_le _ _).trans (Nat.succ_le_succ hT), ?_⟩
      rw [coe_insert]; exact Set.insert_subset_insert hb
    · exact ⟨T, hT.trans (Nat.le_add_right _ _), hb⟩
  · exact ⟨T, hT, hb⟩
  all_goals (simp only [respond]; first | (split <;> split <;> exact ⟨T, hT, hb⟩) | exact ⟨T, hT, hb⟩)

theorem serve_few {Q α : Type} {R : Q → Type} (g : (y : Ask) → Book → y.Reply × Book)
    (hg : ∀ y b k, Few k b → Few (k + y.isAttempts.toNat) (g y b).2) (p : Prog Ask Ask.Reply α) (m k : ℕ) (b : Book)
    (hp : p.Calls Ask.isAttempts m) (hb : Few k b) :
    Leaves (fun r : α × Book => Few (k + m) r.2) (p.serve (fun y b => (pure (g y b) : Prog Q R _)) b) := by
  induction p generalizing m k b with
  | ret a => obtain ⟨T, hT, h⟩ := hb; exact ⟨T, hT.trans (Nat.le_add_right _ _), h⟩
  | draw l f ih => exact fun x => ih x m k b (hp x) hb
  | ask y f ih =>
    have := ih (g y b).1 (m - y.isAttempts.toNat) (k + y.isAttempts.toNat) (g y b).2 (hp.2 _) (hg y b k hb)
    have e : k + y.isAttempts.toNat + (m - y.isAttempts.toNat) = k + m := by have := hp.1; omega
    rw [e] at this
    exact this

set_option maxRecDepth 100000 in
theorem count_le (H : Bytes → Out) (A : Mat) (pk : PK) (s : Pair) (F : Pieces) (b : Book) (m : ℕ) (h : Few m b) :
    settledCount H A pk s F b ≤ 2 ^ 20 * m := by
  obtain ⟨T, hT, hb⟩ := h
  have hc : ((T.image fun S => S.label H pk) ×ˢ (univ : Finset Item)).card ≤ 2 ^ 20 * m := by
    rw [card_product, card_univ, show Fintype.card Item = 2 ^ 20 by simp, mul_comm]
    exact Nat.mul_le_mul_left _ (card_image_le.trans hT)
  refine le_trans ?_ hc
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun x hx => ?_) (Finset.finite_toSet _)
  obtain ⟨S, hS, hl, -⟩ := hx
  rw [mem_coe, mem_product]
  exact ⟨mem_image.2 ⟨S, hb hS, hl⟩, mem_univ x.2⟩

theorem values_le (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (B : Forger) (m : ℕ) (hB : B.Lists m) :
    Leaves (fun r => r.2.2 ≤ 2 ^ 20 * m) (values H expandA J B) := by
  unfold values
  refine leaves_seq (leaves_true _) fun a _ => leaves_seq (leaves_true _) fun s _ =>
    leaves_seq (leaves_true _) fun ⟨n, x⟩ _ => leaves_seq (leaves_true _) fun own _ =>
    leaves_seq (leaves_true _) fun κ _ => ?_
  refine leaves_seq (serve_few _ (respond_few H a.2 _ _ J _ _) _ m 0 _ (hB x _) ⟨∅, le_rfl, by simp⟩) ?_
  rintro ⟨⟨msg, σ⟩, b⟩ hb
  refine leaves_seq (leaves_true _) fun ok _ => ?_
  exact count_le H a.2 _ s _ b m (by simpa using hb)

theorem overCap_zero (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (B : Forger) (m : ℕ) (hB : B.Lists m) :
    (World.plain H expandA).Pr (overCap H expandA J (2 ^ 20 * m) B) = 0 := by
  show ((World.plain H expandA).env.law (overCap H expandA J (2 ^ 20 * m) B) True).toReal = 0
  rw [overCap, law_gameOn, ENNReal.toReal_eq_zero_iff]
  refine Or.inl ((mean_congr _ fun r hr => ?_).trans (mean_const _ 0))
  refine ind_neg (not_lt.2 ?_)
  simp only [Env.law, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  obtain ⟨w, -, u, hu, rfl⟩ := hr
  exact lawWith_leaves (values_le H expandA J B m hB) w u hu
end Cap

theorem uniqueTail_of (h : Unique) : UniqueTail := fun H expandA J N n L B hn hL => by
  have h1 := h H expandA J N n L B hn hL
  have h2 := Cap.uncapped_le H expandA J N B
  linarith

theorem uniqueAll_of (h : Unique) : UniqueAll := fun H expandA J m n L B hn hm hL => by
  have h1 := uniqueTail_of h H expandA J (2 ^ 20 * m) n L B hn hL
  rw [Cap.overCap_zero H expandA J B m hm, add_zero] at h1
  exact h1
end Stateless.Sessions
