import Graupel.Adaptive.Whole.Proof.SumMid
/-! # Graupel under adaptive corruption: what the rules on sums keep, and two tools for runs -/
noncomputable section
namespace Graupel.Falls.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open scoped ENNReal
variable {Q Z Z' Y σ σ' τ τ' α β : Type} {V : Q → Type} {R : Z → Type} {R' : Z' → Type}

/-- Two hosts that keep a relation give related runs. -/
theorem serve_le {H : (x : Z) → τ → PMF (R x × τ)} {H' : (x : Z') → τ' → PMF (R' x × τ')} {h : (x : Q) → σ → Prog Z R (V x × σ)}
    {h' : (x : Q) → σ' → Prog Z' R' (V x × σ')} (Rel : σ → τ → σ' → τ' → Prop)
    (step : ∀ x s u s' u' F F', Rel s u s' u' → (∀ r s u s' u', Rel s u s' u' → F (r, s) u ≤ F' (r, s') u') →
      val H F (h x s) u ≤ val H' F' (h' x s') u') {F F'} (fin : ∀ a s u s' u', Rel s u s' u' → F (a, s) u ≤ F' (a, s') u')
    (p : Prog Q V α) : ∀ s u s' u', Rel s u s' u' → val H F (p.serve h s) u ≤ val H' F' (p.serve h' s') u' := by
  induction p with
  | ret a => exact fun s u s' u' r => (val_pure ..).trans_le ((fin a s u s' u' r).trans_eq (val_pure ..).symm)
  | draw q k ih => exact fun s u s' u' r => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b s u s' u' r).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    exact fun s u s' u' r => (val_bind ..).trans_le ((step x s u s' u' _ _ r fun r s u s' u' e => ih r s u s' u' e).trans_eq (val_bind ..).symm)

/-- Reading new points, one for each marked party, is drawing their coins. -/
theorem read_new (h : (x : Z) → τ → PMF (R x × τ)) (u : Use) (s : τ) (d : β) : ∀ {n : ℕ} (p : Fin n → Party) (w : Fin n → Seed)
    (x : Fin n → Context) (c : Fin n → Prop) [DecidablePred c] (ψ : Fin n → Prog (Z ⊕ Place) (Two R Place.Ans) β) (φ : Fin n → u.Coins → β)
    (T : Tab Place.Ans) (F : (Fin n → β) → _ → ℝ≥0∞) (F' : (Fin n → u.Coins) → ℝ≥0∞), Injective p →
    (∀ i fin T, val (withCoins h) fin (ψ i) (T, s) =
      val (withCoins h) (fun v t => fin (φ i v) t) (call (R := Two R Place.Ans) (Sum.inr ⟨p i, w i, u, x i⟩)) (T, s)) → (∀ i, c i → T ⟨p i, w i, u, x i⟩ = none) →
    (∀ v T₁, (∀ i, c i → T₁ ⟨p i, w i, u, x i⟩ = some (v i)) → (∀ z, (∀ i, c i → ⟨p i, w i, u, x i⟩ ≠ z) → T₁ z = T z) →
      F (fun i => if c i then φ i (v i) else d) (T₁, s) ≤ F' v) →
    val (withCoins h) F (each n fun i => if c i then ψ i else pure d) (T, s) ≤
      avg (each n fun i => Place.law ⟨p i, w i, u, x i⟩) F'
  | 0, _, _, _, _, _, _, _, T, F, F', _, _, _, go => (val_pure ..).trans_le ((le_of_eq_of_le (congrArg (F · _) (funext fun i => i.elim0))
      (go Fin.elim0 T (fun i => i.elim0) fun _ _ => rfl)).trans_eq (avg_pure ..).symm)
  | n + 1, p, w, x, c, _, ψ, φ, T, F, F', inj, hψ, new, go => by
    have ne (i : Fin n) : (⟨p i.succ, w i.succ, u, x i.succ⟩ : Place) ≠ ⟨p 0, w 0, u, x 0⟩ := fun e =>
      Fin.succ_ne_zero i (inj (congrArg Place.j e))
    have rest (v : u.Coins) (T₀ : Tab Place.Ans) (e0 : c 0 → T₀ ⟨p 0, w 0, u, x 0⟩ = some v)
        (e1 : ∀ z, (c 0 → ⟨p 0, w 0, u, x 0⟩ ≠ z) → T₀ z = T z) :
        val (withCoins h) F ((each n fun i => if c i.succ then ψ i.succ else pure d) >>=
          fun r => pure (Fin.cons (if c 0 then φ 0 v else d) r)) (T₀, s) ≤
        avg (each n fun i => Place.law ⟨p i.succ, w i.succ, u, x i.succ⟩) fun r => F' (Fin.cons v r) := by
      rw [val_bind]
      refine read_new h u s d _ _ _ _ _ (fun i => φ i.succ) T₀ _ _ (inj.comp (Fin.succ_injective n)) (fun i => hψ i.succ)
        (fun i ci => (e1 _ fun _ => (ne i).symm).trans (new _ ci)) fun r T₁ a b => (val_pure ..).trans_le (le_of_eq_of_le
          (congrArg (F · _) (funext fun i => by cases i using Fin.cases <;> rfl)) (go (Fin.cons v r) T₁ (fun i ci => ?_) fun z n => ?_))
      · cases i using Fin.cases
        exacts [(b _ fun i _ => ne i).trans (e0 ci), a _ ci]
      · exact (b z fun i => n i.succ).trans (e1 z (n 0))
    refine (val_bind ..).trans_le (le_of_le_of_eq ?_ ((mean_bind ..).trans (congrArg _ (funext fun _ => mean_map ..))).symm)
    beta_reduce
    by_cases c0 : c 0
    · rw [if_pos c0, hψ]
      refine (val_right h ⟨p 0, w 0, u, x 0⟩ ..).trans_le ?_
      rw [new 0 c0]
      refine avg_le_avg fun v _ => ?_
      have := rest v _ (fun _ => update_self ..) fun z n => update_of_ne (n c0).symm ..
      rwa [if_pos c0] at this
    · rw [if_neg c0, val_pure, ← avg_const (Place.law ⟨p 0, w 0, u, x 0⟩) (val ..)]
      refine avg_le_avg fun v _ => ?_
      have := rest v T (absurd · c0) fun _ _ => rfl
      rwa [if_neg c0] at this

variable (E : Evaluator) (T : Table) (n : ℕ)
/-- What the rules keep. -/
structure Sound (t : Tries Y) : Prop where
  few : #t.fallen < n
  kept : ∀ τ h, t.kept τ = some h → h.Ok n E T ∧ h.x.τ = τ ∧ t.opened τ ∧
    ∀ keys, t.sealed τ = some keys → ∀ j ∈ t.honest h.x.S, h.string keys j ∈ t.taken
  shut : ∀ τ, ¬ t.opened τ → t.sealed τ = none
variable {E T n} {t : Tries Y} (s : Sound E T n t)
theorem Sound.start (n1 : 1 ≤ n) : Sound E T n (.start : Tries Y) := ⟨n1, fun _ _ => nofun, fun _ _ => rfl⟩
include s
theorem Sound.honest {S : Finset Party} (h : n ≤ #S) : (t.honest S).Nonempty :=
  sdiff_nonempty.2 fun e => absurd (s.few.trans_le h) (not_lt.2 (card_le_card e))
theorem Sound.grows {t' : Tries Y} (f : t'.fallen = t.fallen) (k : t'.kept = t.kept) (o : t'.opened = t.opened)
    (e : t'.sealed = t.sealed) (m : ∀ z ∈ t.taken, z ∈ t'.taken) : Sound E T n t' :=
  ⟨f ▸ s.few, fun τ h a => by
    obtain ⟨a1, a2, a3, a4⟩ := s.kept τ h (k ▸ a)
    exact ⟨a1, a2, o ▸ a3, fun keys b j hj => m _ (a4 keys (e ▸ b) j (by simpa only [Tries.honest, f] using hj))⟩,
    fun τ a => e ▸ s.shut τ (o ▸ a)⟩
theorem Sound.after {g x α} (a : Ready E T n x t α) (w y) : Sound E T n (t.after g E T x α w y) := by
  refine ⟨s.few, fun τ h b => ?_, fun τ b => s.shut τ fun c => b ?_⟩
  · by_cases e : τ = x.τ
    · subst e
      simp only [Tries.after, update_self] at b
      obtain ⟨o, c, rfl⟩ := Option.map_eq_some_iff.1 b
      exact ⟨⟨a.2.2.2.2.2.1, a.2.2.2.2.2.2, Up.steer_ok _ c⟩, rfl, update_self .., fun keys d =>
        nomatch (s.shut _ a.2.2.1).symm.trans d⟩
    · obtain ⟨a1, a2, a3, a4⟩ := s.kept τ h ((update_of_ne e ..).symm.trans b)
      exact ⟨a1, a2, (update_of_ne e ..).trans a3, fun keys d j hj => mem_taking.2 (.inr (a4 keys d j hj))⟩
  · by_cases e : τ = x.τ
    exacts [e ▸ update_self .., (update_of_ne e ..).trans c]
theorem Sound.sealing {τ x keys h} (a : Seals T t τ x keys h) : Sound E T n (t.sealing T τ x keys h) := by
  refine ⟨s.few, fun τ' h' b => ?_, fun τ' b => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := s.kept τ' h' b
    refine ⟨a1, a2, a3, fun keys' d j hj => mem_taking.2 ?_⟩
    by_cases e : τ' = τ
    · subst e
      obtain rfl := Option.some.inj (a.1.symm.trans b)
      simp only [Tries.sealing, update_self] at d
      obtain rfl := Option.some.inj d
      exact .inl ⟨_, by simp, j, hj, rfl⟩
    · exact .inr (a4 keys' ((update_of_ne e ..).symm.trans d) j hj)
  · exact (update_of_ne (fun e : τ' = τ => b (by subst e; exact (s.kept _ h a.1).2.2.1)) ..).trans (s.shut τ' b)
theorem Sound.fall {i} (a : i ∉ t.fallen ∧ #t.fallen + 1 < n) : Sound E T n { t with fallen := insert i t.fallen } :=
  ⟨(card_insert_of_notMem a.1).trans_lt a.2, fun τ h b => let ⟨a1, a2, a3, a4⟩ := s.kept τ h b
    ⟨a1, a2, a3, fun keys d j hj => a4 keys d j (sdiff_subset_sdiff Subset.rfl (subset_insert ..) hj)⟩, s.shut⟩
end Graupel.Falls.Sums
