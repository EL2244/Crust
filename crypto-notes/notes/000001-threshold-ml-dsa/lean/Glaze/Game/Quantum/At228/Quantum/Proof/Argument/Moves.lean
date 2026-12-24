import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Answers
/-! # One message: the environment beside the board, and the reduction above the game over the board -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Fixed Like Shadow Special Tied Wp coins_merge join_still law_ideal law_move ledgerAt merge only_control only_echo track)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Argument.Host.Tied
export Glaze.Game.Argument.Host.Tied (both comp imp maps)
end Glaze.Game.At228.Argument.Host.Tied
namespace Glaze.Game.At228.Argument.Host.Wp
export Glaze.Game.Argument.Host.Wp (tied)
end Glaze.Game.At228.Argument.Host.Wp
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Reduce
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest At228.Argument At228.Argument.Host
open _root_.Quantum.Extract (Call lift)
open _root_.Quantum.Extract renaming beside → besides
open Finset hiding image
variable {Γ : Setting} {τ Z : Type} {V : Z → Type} (H : Depth Γ τ) (g : Host.Fixed Γ) (gz : (z : Z) → V z) (C : Finset (Party Γ.ρ)) (k : Public)
  (Qa Qs Qr : ℕ)

theorem paired {H : Depth Γ τ} {g : Host.Fixed Γ} {gz : (z : Z) → V z} {C k i run Qa Qs Qr w log st state x z b n d u os} (hK : 0 < Γ.ρ.K)
    (hB : ∀ id S B, x = .pool1 id S B → 0 < B) (h : Begins C k i run Qa Qs Qr log st state x z n (deskOf d)) :
    Paired H g gz C k i run Qa Qs Qr w log st state os x z d u b := by
  by_cases hx : Special (.inr x)
  swap; · exact paired_calm h hx
  cases x <;> try exact hx.elim
  exacts [paired_join hK (hB _ _ _ rfl) h, paired_list hK h, paired_prove h, paired_answer h]
/-- The relation between the two worlds with the board. -/
def Matched (v : Host.Run Γ × Noted Γ × Bench Γ × Ideal Γ) (u : Kept' Γ × Config (scheme₂ Γ)) : Prop :=
  Good C k v.1 v.2.1 ∧ u.1.2.2 = v.2.2.1 ∧ u.2.shared = merge v.1.coins v.2.2.2 ∧ u.2.state = v.1.state ∧ Logs C v.1.log u.1.1 u.2.log ∧
    ∀ l ∉ C, Host.Shadow (v.1.state l) (u.1.2.1 l) ∧ Faces (deskOf v.2.2.1) l (u.1.2.1 l)
theorem matched_move (tame : g.Tame) (hK : 0 < Γ.ρ.K) (x : Move (scheme₃ Γ)) (hx : ¬ x.isOracle) (v u t) (rel : Matched C k v u) :
    Tied (fun r r' => (r.1 = r'.1 ∧ Matched C k (r.2.1, r.2.2.1) (r'.2.1, r'.2.2.1)) ∧ r.2.2.2 = r'.2.2.2)
      (under (useHost H C (Γ.ρ.N * Qa)) (hosting g C Qa Qs Qr) x (v.1, v.2, t))
      (under (groundHost H g gz Qa Qs Qr) (measurer C Qa Qs Qr k) (.inl x) (u.1, u.2, t)) := by
  obtain ⟨w, n, d, b⟩ := v
  obtain ⟨⟨wl, st, d'⟩, log, state, z⟩ := u
  obtain ⟨good, rfl, rfl, rfl, logs, sh⟩ : Good C k w n ∧ d' = d ∧ z = merge w.coins b ∧ state = w.state ∧ Logs C w.log wl log ∧
    ∀ l ∉ C, Host.Shadow (w.state l) (st l) ∧ Faces (deskOf d) l (st l) := rel
  have still : Matched C k (w, n, d', b) ((wl, st, d'), ⟨log, w.state, merge w.coins b⟩) := ⟨good, rfl, rfl, rfl, logs, sh⟩
  have next {i s t} {d'' : Bench Γ} (a : Host.Shadow s t) (f : Faces (deskOf d'') i t) (far : ∀ id l, l ≠ i → d''.faked (id, l) = d'.faked (id, l))
      (l) (hl : l ∉ C) : Host.Shadow (update w.state i s l) (update st i t l) ∧ Faces (deskOf d'') l (update st i t l) := by
    by_cases e : l = i
    · subst e; simp only [update_self]; exact ⟨a, f⟩
    · simp only [update_of_ne e]
      exact ⟨(sh l hl).1, fun id p m => (show (deskOf d'').faked _ = (deskOf d').faked _ from far id l e) ▸ (sh l hl).2 id p m⟩
  cases x with
  | oracle y => exact (hx rfl).elim
  | corrupt i => simp only [under, hosting, measurer, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨⟨rfl, still⟩, rfl⟩
  | ideal c x =>
    simp only [under, hosting, measurer, lawWith_map, law_boarded, law_ideal g Qa Qs Qr logs.corrupt]
    by_cases hc : ∀ l ∈ c, l ∈ C
    · simp only [if_pos hc, lawWith_map, lawWith_sample, coins_merge, PMF.map_comp]
      exact Tied.maps _ fun r hr => ⟨⟨rfl, good.coins hc hr, rfl, rfl, rfl, logs, sh⟩, rfl⟩
    · simp only [if_neg hc, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨⟨rfl, still⟩, rfl⟩
  | step i run x =>
    rcases x with t | ⟨x, os⟩
    · have iff : (i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows log i run (.inl t) ∧ ((Sum.inl t : _ ⊕ In₂ Γ).isLeft → ∀ t, ¬ log.Started i run t)) ↔
          May C Qa Qs Qr w.log i run (.inl t) := by simp only [logs.started]; rfl
      simp only [under, hosting, measurer, lawWith_seq]
      rw [law_boarded, law_move g i Qa Qs Qr logs.corrupt]
      simp only [iff]
      by_cases may : May C Qa Qs Qr w.log i run (.inl t)
      swap; · simp only [if_neg may, lawWith_pure, PMF.pure_bind, PMF.pure_map]; exact Coupled.pure ⟨⟨rfl, still⟩, rfl⟩
      obtain ⟨μ, hμ, e⟩ := (calm (g := g) (run := run) (x := .inl t) (good.sound i may.1) good.sized id).law
      simp only [if_pos may, show ¬ Empty₃ (Γ := Γ) (.inl t) from nofun, if_false, lawWith_map, lawWith_serve, Input.bare, Sum.map_inl, id, e,
        PMF.map_comp, PMF.bind_map, PMF.map_bind]
      refine Tied.both μ fun r hr => ?_
      simp only [Function.comp, lawWith_seq, deep_only ((only_control ..).via fun x _ => only_echo _ _ x), PMF.pure_bind,
        lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨⟨rfl, good.step (x := .inl t) (hμ r hr), rfl, rfl, rfl, logs.command t _ _,
        next ((hμ r hr).shadow _ (sh i may.1).1) (sh i may.1).2 fun _ _ _ => rfl⟩, rfl⟩
    have iff : (i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows wl i run (.inr x)) ↔ May C Qa Qs Qr w.log i run (.inr (x, os)) :=
      and_congr_right' ((logs.kept.allows (.inl rfl)).symm.trans (and_iff_left nofun).symm)
    simp only [under, hosting]
    rw [measurer_step]
    simp only [iff]
    by_cases may : May C Qa Qs Qr w.log i run (.inr (x, os))
    swap; · simp only [if_neg may, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨⟨rfl, still⟩, rfl⟩
    have al (x') (e : Like x x') : (model₂ Γ Qa Qs Qr).allows log i run (.inr x') := (logs.caps.allows e).1 may.2.1
    by_cases ne : Empty₃ (Γ := Γ) (.inr (x, os))
    · have like : Like x (.pool1 0 ∅ 0) := by
        cases x <;> try cases ne
        rename_i id S B; cases B; exacts [.inr (.inr ⟨id, S, rfl, rfl⟩), nomatch ne]
      have tr : track g i k run (.inr (.pool1 0 ∅ 0)) (.inner .refused) (st i) = st i :=
        congrArg (fun l => (((st i).1.1, l, (st i).1.2.2), (st i).2)) (show ledgerAt g k i run (.inr (.join 0 ∅ 0)) _ _ = _ by
          rw [ledgerAt, control, if_neg fun m => notMem_empty _ m.2.1]; rfl)
      simp only [if_pos may, if_pos ne, ahead, pure_bind, law_remain logs.corrupt may.1 (al _ like),
        join_still fun m => notMem_empty i m.2.1, lawWith_pure, PMF.pure_bind, behindLaw, PMF.pure_map, closing, tr, update_eq_self]
      exact Coupled.pure ⟨⟨rfl, good.skip, rfl, rfl, (update_eq_self ..).symm, logs.step like os _ _, by
        simpa only [Run.stepped, update_eq_self] using sh⟩, rfl⟩
    simp only [if_pos may, if_neg ne, lawWith_map, lawWith_serve, PMF.map_comp]
    refine Coupled.map (Tied.imp (Tied.comp (Wp.tied (unbarred_call H C _ i os) (steps tame may.1 (good.sound i may.1) good.sized (good.room may ne))
      ⟨rfl, rfl⟩) (paired (w := wl) (b := b) (os := os) hK (fun id S B e => (good.room may ne id S B (congrArg Sum.inr e)).1)
        ⟨logs.corrupt, may.1, al, good.sound i may.1, good.sized, (sh i may.1).1, (sh i may.1).2⟩)) ?_)
    rintro ⟨⟨y, s⟩, ⟨z', o⟩, ⟨n', d'', b'⟩, t'⟩ _ ⟨⟨_, _⟩, ⟨rfl, _, a, rfl, rfl⟩, x', like, tr, rfl, f, far⟩
    refine ⟨⟨rfl, good.step (x := .inr (x, os)) a, rfl, rfl, rfl, logs.step like os _ _, ?_⟩, rfl⟩
    simp only [Function.comp, closing, Run.stepped] at tr ⊢
    rw [tr]; exact next (a.shadow _ (sh i may.1).1) f far

end Glaze.Game.At228.Quantum.Argument.Reduce
