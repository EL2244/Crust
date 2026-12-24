import Ml87.Glaze.Centred.Game.Proof.Pool.SimDefs
import Ml87.Glaze.Centred.Game.Proof.Premises.Blocks
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimTools` at the constants of ML-DSA-87.
/-! # Couplings up to a flag, and flags that stay up -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Function Classical
open scoped ENNReal
section
variable {Q α β σ τ : Type} {R : Q → Type}
theorem coupled_of_left {Rel : α → β → Prop} {p : PMF α} (p' : PMF β) (h : ∀ a ∈ p.support, ∀ b, Rel a b) : Coupled Rel 1 0 p p' :=
  fun F F' _ hF => by
    rw [one_mul, add_zero]
    exact mean_le _ fun a ha => le_mean _ fun b _ => hF a b (h a ha b)
theorem Coupled.bind' {α' β' : Type} {Rel : α → β → Prop} {Rel₂ : α' → β' → Prop} {p : PMF α} {p' : PMF β} {f : α → PMF α'}
    {f' : β → PMF β'} (c : Coupled Rel 1 0 p p') (c₂ : ∀ a b, Rel a b → Coupled Rel₂ 1 0 (f a) (f' b)) :
    Coupled Rel₂ 1 0 (p.bind f) (p'.bind f') := by simpa using c.bind c₂
/-- One program under two hosts whose steps agree until a flag is up. -/
theorem coupled_run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {Bad : σ → Prop}
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (step : ∀ x s t, Inv s t → Coupled (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (p : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t) :
    Coupled (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, hs⟩)
  | draw l k ih => exact Coupled.bind' (Coupled.refl l) fun b b' e => e ▸ ih b hs
  | ask x k ih =>
    refine Coupled.bind' (step x s t hs) fun r r' e => ?_
    rcases e with e | ⟨e, i⟩
    · exact coupled_of_left _ fun a ha _ => .inl (lawWith_inv stays _ e a ha)
    · rw [← e]; exact ih r.1 i
/-- A property of the state below a host of programs, which each call below keeps. -/
theorem under_keeps {Q' : Type} {R' : Q' → Type} {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {P : τ → Prop} (hg : ∀ y t, P t → ∀ r ∈ (g y t).support, P r.2) (x : Q) (u : σ × τ) (hu : P u.2) :
    ∀ r ∈ (under g k x u).support, P r.2.2 := fun r hr => by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact lawWith_inv hg _ hu w hw
theorem leaves_bind {p : Prog Q R α} {f : α → Prog Q R β} {P : β → Prop} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_bind' {p : Prog Q R α} {f : α → Prog Q R β} {E : α → Prop} {P : β → Prop} (hp : Leaves E p)
    (h : ∀ a, E a → Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)
theorem leaves_map {p : Prog Q R α} {f : α → β} {P : β → Prop} (h : ∀ a, P (f a)) : Leaves P (f <$> p) := leaves_bind h
theorem leaves_map' {p : Prog Q R α} {f : α → β} {P : β → Prop} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) :=
  leaves_bind' h fun _ e => e
theorem leaves_pure {a : α} {P : α → Prop} (h : P a) : Leaves P (pure a : Prog Q R α) := h
end
variable {Γ : Setting} (C : Finset (Party Γ.ρ))
/-- The flags of the tosses. -/
def TossSt.Bad (s : TossSt Γ) : Prop := s.early ∨ s.reused ∨ s.total ∨ s.unready
theorem toss_stays (set : Bool) (x : TossOp Γ) (s : TossSt Γ) (h : s.Bad) : ∀ r ∈ (tossHost set x s).support, r.2.Bad := by
  intro r hr
  rcases x with z | ⟨id, tr, sn, l, size, off⟩ | ⟨id, seed, ok⟩
  · cases z
    case tossOut seed l n =>
      simp only [tossHost] at hr
      split at hr
      · split_ifs at hr
        · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h
        · (obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h)
      · (obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h)
    case link seed =>
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
      unfold TossSt.Bad at *; simp only; tauto
    all_goals (obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h)
  · simp only [tossHost] at hr
    split_ifs at hr
    · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      unfold TossSt.Bad at *; simp only; tauto
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
  · rw [(PMF.mem_support_pure_iff ..).1 hr]
    split_ifs
    · unfold TossSt.Bad at *; simp only; tauto
    · exact h
theorem base_stays (priv set : Bool) (x) (s : BaseSt Γ) (h : s.2.2.Bad) : ∀ r ∈ (base C priv set x s).support, r.2.2.2.Bad := by
  intro r hr
  rcases x with x | x | x | x <;> obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exacts [h, h, h, toss_stays set x _ h w hw]
/-- The flag on roots stays up in each step of the upper layer. -/
theorem upper_clash (Qa Qr : ℕ) (x : Mid Γ) (s : Up Γ) (h : s.clash) : Leaves (·.2.clash) (upper C Qa Qr x s) := by
  have done (tr id p) (s : Up Γ) (h : s.clash) : Leaves (·.clash) (completing C tr id p s) := by
    refine leaves_bind fun seen => ?_
    split_ifs
    · exact leaves_bind fun _ => leaves_bind fun _ => h
    · exact h
  cases x
  case ideal c x =>
    simp only [upper]
    split_ifs
    · split <;> exact leaves_map fun _ => h
    · exact h
  case ask i sent x =>
    simp only [upper]
    split_ifs
    · exact h
    · cases x
      case toss id => simp only [asking]; exact h
      case check id y =>
        obtain ⟨n, l, ct, c, o⟩ := y
        simp only [asking]
        generalize s.seats i _ = o
        rcases o with _ | p
        · exact h
        · dsimp only
          split_ifs
          · cases sent l
            · exact h
            · exact leaves_bind fun _ => h
          · exact h
      case join id S B =>
        simp only [asking]
        split_ifs
        · refine leaves_bind fun a => ?_
          cases a
          · exact h
          · exact leaves_bind fun _ => h
        · exact h
      all_goals
        simp only [asking]
        generalize s.seats i _ = o
        rcases o with _ | p
        all_goals (try dsimp only)
        all_goals (try split_ifs)
        all_goals first
          | exact h
          | exact leaves_map fun _ => h
          | exact leaves_bind fun _ => leaves_bind fun _ => leaves_bind fun _ => Or.inl h
          | exact leaves_bind fun _ => leaves_bind fun _ => leaves_pure (by split_ifs <;> exact h)
  case pool i tr id x =>
    simp only [upper]
    split_ifs
    · exact h
    · cases s.seats i id
      · exact h
      · cases x <;> simp only [Option.elim_some, pooling] <;> first
          | exact h
          | (split_ifs <;> first
              | exact h
              | exact leaves_map fun _ => h
              | exact leaves_map' (done _ _ _ _ h)
              | exact leaves_bind fun _ => leaves_map' (done _ _ _ _ h))
          | (refine leaves_bind fun _ => ?_
             split_ifs <;> repeat first | exact h | refine leaves_bind fun _ => ?_)
  all_goals first | exact h | exact leaves_map fun _ => h
theorem flat_stays (Qa Qr : ℕ) (priv set split : Bool) (x : Mid Γ) (s) (h : s.1.clash ∨ s.2.2.2.2.Bad) :
    ∀ r ∈ (flat C Qa Qr priv set split x s).support, r.2.1.clash ∨ r.2.2.2.2.2.Bad := by
  intro r hr
  rcases h with h | h
  · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact .inl (lawWith_leaves (upper_clash C Qa Qr x s.1 h) _ w hw)
  · exact .inr (under_keeps (P := fun t : CoinSt Γ × BaseSt Γ => t.2.2.2.Bad)
      (fun y t ht => under_keeps (P := fun t : BaseSt Γ => t.2.2.Bad) (base_stays C priv set) y t ht) x s h r hr)
/-- A flag below the caller. -/
def Below.Bad (s : Below Γ) : Prop := s.2.1.clash ∨ s.2.2.2.2.2.Bad
theorem top_stays (Qa Qr : ℕ) (x) (s : Below Γ) (h : s.Bad) : ∀ r ∈ (topHost C Qa Qr x s).support, r.2.Bad := by
  intro r hr
  rcases x with x | x <;> obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exacts [flat_stays C Qa Qr _ _ _ x s.2 h w hw, h]
theorem left_stays (Qa Qs Qr : ℕ) (k) (x) (s : Left Γ) (h : s.Bad) : ∀ r ∈ (left C Qa Qs Qr k x s).support, r.2.Bad :=
  under_keeps (P := Below.Bad) (top_stays C Qa Qr) x s h

end Glaze.Game.Hybrid
