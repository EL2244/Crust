import MoulinMajority.Proof.AllKeys.Base
import MoulinMajority.Proof.AllKeys.ClashFace
import MoulinMajority.Proof.AllKeys.ClashSplitCount
open Shared.Gauss MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Common.Hop (calls_add calls_pure calls_one)
variable (C : Caps)

theorem spends_map' {Q α β : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {f : α → β} {n : ℕ}
    {P : β → ℕ → Prop} (h : Law.Spends c p n fun a m => P (f a) m) : Law.Spends c (f <$> p) n P := by
  rw [map_eq_bind_pure_comp]
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem step_spends (y : IdealSigner.Step) (hy : ∀ u, y ≠ .use u) (k : KeyState) (n : ℕ)
    (P : Option (y.Value × KeyState) → ℕ → Prop) (h : ∀ o m, n ≤ m → (∀ a ∈ o, a.2.tries = k.tries) → P o m) :
    Law.Spends Up.watched (step C y k) n P := by
  cases y with
  | mask j rid =>
    simp only [step]
    split_ifs
    · exact fun D _ => h _ _ le_rfl fun a ha => by obtain rfl := (Option.some_inj.1 ha).symm; rfl
    · exact h _ _ le_rfl nofun
  | seed j =>
    simp only [step]
    split
    · exact fun ω _ => h _ _ le_rfl fun a ha => by obtain rfl := (Option.some_inj.1 ha).symm; rfl
    · exact h _ _ le_rfl nofun
  | sums j =>
    simp only [step]
    split
    · exact ⟨Nat.zero_le _, fun W Xi _ => h _ _ (by simp [Up.watched]) fun a ha => by obtain rfl := (Option.some_inj.1 ha).symm; rfl⟩
    · exact h _ _ le_rfl nofun
  | publish =>
    simp only [step]
    split
    · exact ⟨Nat.zero_le _, fun A qm _ => h _ _ (by simp [Up.watched]) fun a ha => by obtain rfl := (Option.some_inj.1 ha).symm; rfl⟩
    · exact h _ _ le_rfl nofun
  | use u => exact (hy u rfl).elim

theorem total_append (l : List KeyState) (k : KeyState) (h : k.tries.mus = []) : total (l ++ [k]) = total l := by
  simp [total, h]
theorem leftH_set (l : List KeyState) (κ : ℕ) (k k' : KeyState) (e : l[κ]? = some k) (h : k'.tries.mus = k.tries.mus) :
    leftH C (l.set κ k') = leftH C l := by
  have := total_set l κ k k' e; rw [h] at this; simp only [leftH]; omega
theorem poolH_spends (x : IdealSigner.Call) (l : List KeyState) (hx : IdealSigner.Call.isOra x = false) :
    Law.Spends Up.watched (poolH C x l) (leftH C l) fun y r => leftH C y.2 ≤ r := by
  rcases x with z | cls | ⟨κ, y⟩
  · cases hx
  · simp only [poolH, IdealSigner.answer]
    split_ifs
    · exact fun s _ => by show leftH C (l ++ [_]) ≤ leftH C l; rw [leftH, leftH, total_append _ _ rfl]
    · exact le_rfl
  · have other (y : IdealSigner.Step) (hy : ∀ u, y ≠ .use u) : Law.Spends Up.watched
        (IdealSigner.answer C (step C) (.under κ y) l) (leftH C l) fun y r => leftH C y.2 ≤ r := by
      simp only [IdealSigner.answer]
      rcases e : l[κ]? with _ | k
      · exact le_rfl
      · refine spends_map' (step_spends C y hy k _ _ fun o m hm ho => ?_)
        rcases o with _ | a
        · exact hm
        · exact (leftH_set C l κ k a.2 e (by rw [ho a rfl])).le.trans hm
    cases y with
    | use u =>
      simp only [poolH]
      split_ifs with hr
      · simp only [IdealSigner.answer]
        rcases e : l[κ]? with _ | k
        · exact le_rfl
        · simp only [step]
          rcases hl : k.live with _ | ⟨pk, T⟩
          · exact le_rfl
          · refine spends_map' (spends_map' (use_spends C _ _ _ u _ _ _ (fun m hm => hm) (fun v t' ht m hm => ?_) ?_))
            · dsimp only [Option.map]
              exact (leftH_set C l κ k _ e ht).le.trans hm
            · rintro ⟨no, i, m, W, rfl⟩ v t' ht
              have := total_set l κ k { k with live := some (pk, T), tries := t' } e
              have hr' : total l < C.opens := by simpa [Room, total, List.map_map, Function.comp_def] using hr
              simp only at this
              refine ⟨by simp only [leftH]; omega, fun m' hm' => le_trans ?_ hm'⟩
              dsimp only [Option.map]
              simp only [leftH]; omega
      · exact le_rfl
    | mask j rid => exact other _ nofun
    | seed j => exact other _ nofun
    | sums j => exact other _ nofun
    | publish => exact other _ nofun

attribute [local irreducible] pickOffset digest recompute
theorem calls_clashLast (o : Box.Output) (l : List KeyState) : Law.Calls Up.watched (clashLast o l) 7 := by
  unfold clashLast
  rcases o with ⟨_ | ⟨κ, m, σ⟩, gs⟩
  · exact calls_pure _
  · dsimp only
    split
    · exact calls_add (n := 4) (m := 3) (calls_add (n := 3) (m := 1) (Core.calls_recompute calls_hash ..) fun ⟨_, _, _⟩ =>
        calls_add (m := 0) (calls_hash _) fun _ => calls_pure _) fun _ => calls_add (n := 2) (m := 1)
          (Chain.calls_digest calls_hash ..) fun _ => calls_add (m := 0) (Core.calls_map _ (calls_hash _)) fun _ =>
            calls_pure _
    · exact calls_pure _
theorem own_clash (B : Caller) : (pooledBy C clashLast).Own IdealSigner.Call.isOra (onSide Up.watched) B (34 * C.opens + 7) := by
  refine own_left (fun l => leftH C l) _ (fun _ => ?_) (fun x s hx => ?_) (fun a s => ?_) B
  · show leftH C [] ≤ 34 * C.opens + 7
    simp [leftH, total]
  · rw [pooledBy_host]
    exact spends_lower' (poolH_spends C x s (by simpa using hx))
  · show Law.Calls _ (Hop.lower (clashLast a s)) _
    exact Law.calls_mono (calls_lower' (calls_clashLast a s)) (by simp [leftH])
end MoulinMajority.AllKeys
