import Rime.Mldsa87.Proof.BoxEarlySign
import Rime.Mldsa87.Proof.BoxGiven
import Rime.Proof.Box.OneEarlyBase
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Box
namespace Soon
open Classical Function Shared.Games Shared.GamesRime Common Rime.Core.Mix
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W)) (rho : Key) (A : Mat) (g : (z : Deep ρ W) → z.Ans)

theorem reads (x : Call ρ W) (o : x.isOra) (b : Book ρ W) : ∃ y : x.Reply,
    (∀ s : State ρ W, s.book = b → fixed (seen g) (answer C' x s) = .pure (y, s)) ∧
    ∀ t : Front ρ W (Kept ρ W), t.book = b → fixed g (host C' x t) = .pure (y, t) := by
  cases x with
  | f y => exact ⟨g (.f y), fun _ _ => rfl, fun _ _ => rfl⟩
  | gm y => exact ⟨g (.gm y), fun _ _ => rfl, fun _ _ => rfl⟩
  | ct tk mu =>
    refine ⟨if (b.slots tk).isSome then (g (.entry tk mu)).2 else 0, ?_, ?_⟩ <;> rintro s rfl <;>
      simp only [answer, holding, common] <;> split_ifs <;> rfl
  | digits tk mu k =>
    refine ⟨if (b.slots tk).isSome then (g (.entry tk mu)).1 k else 0, ?_, ?_⟩ <;> rintro s rfl <;>
      simp only [answer, holding, common] <;> split_ifs <;> rfl
  | offset tk mu k =>
    refine ⟨if (b.slots tk).isSome then g (.offsets tk mu) k else Classical.arbitrary _, ?_, ?_⟩ <;> rintro s rfl <;>
      simp only [answer, holding, common] <;> split_ifs <;> rfl
  | _ => cases o
theorem step (few : ∃ j, j ∉ W.C) (cut : ∀ N, keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt N → ∀ c, admissible ρ.filt c →
      ∀ x ∈ (sampLaw (32 * ρ.V, 1) (ρ.V, 1)).support, ∀ u, Constants.acceptCut ρ.Z ρ.L ρ.lnMZ c N x u = accept ρ.Z ρ.L ρ.lnMZ c N x u)
    (x : Call ρ W) (s c p) (F : x.Reply × State ρ W → ℝ≥0∞) (F' : x.Reply × Front ρ W (Kept ρ W) → ℝ≥0∞)
    (rel : Mixed rho A s c p) (H : ∀ r s c p, Mixed rho A s c p → F (r, s) ≤ Core.Mix.mix c p fun t => F' (r, t)) :
    avg (fixed (seen g) (answer C' x s)) F ≤ Core.Mix.mix c p fun t => avg (fixed g (host C' x t)) F' := by
  cases rel with
  | dead s p h => exact avg_zero (fun r hr => dead_zero H (leaves_fixed _ (dead_stays C' x s h) r hr)) _
  | before =>
    by_cases o : x.isOra
    · obtain ⟨y, a, b⟩ := reads C' g x o .empty
      rw [a _ rfl]; exact idle H fun r E => b _ rfl
    cases x with
    | tries =>
      simp only [answer, start, if_true, fixed_map, fixed_sample, avg_map']
      refine (avg_piece _ _ (dead_zero H (.inr ⟨rfl, rfl⟩))).trans ?_
      rw [Core.Mix.mix, avg_ahead]
      exact mul_le_mul_right (avg_mono _ fun r => avg_mono _ fun E => (alive H (x := blank) (fun _ _ e => by cases e)
        ⟨Book.ok_empty, nofun, nofun, nofun⟩).trans (Eq.ge (avg_pure _ _))) _
    | deal rest => exact idle H fun r E => by simp [holding, common, Front.deal, first, fixed_pure]
    | load j e => exact idle H fun r E => rfl
    | commit i S =>
      obtain ⟨j, hj⟩ := few
      have no : ¬ (i ∈ honest S ∧ ∀ j ∉ W.C, (none : Option (Pieces ρ W)).isSome) := fun c => nomatch c.2 j hj
      have e : fixed (seen g) (answer C' (.commit i S) (start rho A)) = .pure (none, start rho A) := by
        simp only [answer, start, no, if_false]; split <;> rfl
      rw [e]
      refine idle H fun r E => ?_
      have f : (first (W := W) rho A r E).fresh i S = none := by
        simp only [Front.fresh, Option.filter_eq_none_iff, decide_eq_true_eq]; exact fun _ _ k => no k.2
      simp only [holding, f]; rfl
    | activate tk total lists => exact idle H fun r E => rfl
    | ask n tk mu => exact idle H fun r E => rfl
    | askOff n ct c => exact idle H fun r E => rfl
    | _ => exact absurd rfl o
  | live r E img shares b body y h h' =>
    rw [mix_pure]
    by_cases o : x.isOra
    · obtain ⟨z, a, b⟩ := reads C' g x o b
      rw [a _ rfl, b _ rfl]; exact sure H h h'
    cases x with
    | tries => simp only [answer, reduceCtorEq, if_false]; exact sure H h h'
    | deal rest =>
      cases img <;> simp only [holding, common, Front.deal, reduceCtorEq, and_self, and_false, if_true, if_false] <;> exact sure H h h'
    | load i e =>
      cases img with
      | none => exact sure H h h'
      | some img =>
        simp only [answer, holding, common, Front.load]
        refine ite_le (fun k => ite_le (fun c => sure H (fun j e' he S hS => ?_) ⟨h'.ok, h'.lead, h'.rest, fun n z t => ⟨?_, (h'.core n z t).2⟩⟩)
          fun _ => (avg_pure _ _).le.trans ((dead_zero H (.inl rfl)).trans zero_le)) fun _ => sure H h h'
        · by_cases ji : j = i
          · subst ji; rw [update_self] at he; exact Option.some.inj he ▸ c.2 S hS
          · rw [update_of_ne ji] at he; exact h j e' he S hS
        · by_cases ji : z.1 = i
          · rw [ji, update_self]; rfl
          · rw [update_of_ne ji]; exact (h'.core n z t).1
    | commit i S => exact commit_step C' g h h' i S F F' H
    | activate tk total lists =>
      refine sure H h (h'.book (h'.ok.activate tk total lists) ?_ _)
      cases e : (b.activate tk total lists).1
      · rw [Book.activate_false e]
      · obtain ⟨_, _, _, _, _, e⟩ := Book.activate_true e; rw [e]
    | ask n tk mu => exact ask_step C' g h h' cut n tk mu F F' H
    | askOff n ct c => exact askOff_step C' g h h' cut n ct c F F' H
    | _ => exact absurd rfl o
def ends (o : Dig × Bytes) (s : State ρ W) : X ρ W Bool := s.img.elim (pure false) fun img =>
  (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, x ∉ s.book.given)) <$> accepted (fun y => cell (.f y)) ⟨s.rho, s.A, high (∑ C, img C)⟩ o.1 o.2
theorem last (o s c p) (rel : Mixed (W := W) rho A s c p) :
    fixed (seen g) (ends o s) true ≤ Core.Mix.mix c p fun t => fixed g (t.ending (fun y => deep (.f y)) o) true := by
  have no (s : State ρ W) (h : s.img = none) (c : ℝ≥0∞) : fixed (seen g) (ends o s) true ≤ c := by simp [ends, h, fixed_pure]
  cases rel with
  | before => exact no _ rfl _
  | dead s p h =>
    rcases h with h | h
    · cases k : s.img with
      | none => exact no _ k _
      | some t => simp [ends, k, h, fixed_map, PMF.map_apply]
    · exact no _ h.2 _
  | live r E img shares b body y h h' =>
    cases img with
    | none => exact no _ rfl _
    | some t =>
      simp only [mix_pure, ends, Front.ending, Option.elim, fixed_map]
      rw [fixed_accepted (seen g) g (hash' := fun y => deep (.f y)) (o := fun y => g (.f y)) (fun _ => rfl) fun _ => rfl]
theorem scaled_le {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p p' : Prog Z V Bool) (c : ℝ≥0∞)
    (h : ∀ g, fixed g p true ≤ c * fixed g p' true) : lazy ν p (fun _ => none) true ≤ c * lazy ν p' (fun _ => none) true := by
  simpa [lazy_pure] using lazy_le ν p p' (pure false) c 0 fun g => (h g).trans (le_self_add.trans le_self_add)
theorem box_eq : box ρ W C' = Game.on Cell.law (sample (unif (Key × Mat)) >>= fun i => pure (i, start i.1 i.2)) (answer C') ends := rfl
instance (z : Deep ρ W) : Countable z.Ans := by cases z <;> exact Finite.to_countable
end Soon
open Classical Function Shared.Games Shared.GamesRime Common Rime.Core.Mix Rime.Mldsa87.Box.Soon in
theorem early (G : Given) : Early := fun ρ W C' _ _ _ _ B fine sub _ _ => by
  have few : ∃ j, j ∉ W.C := by
    have : W.C.card < Fintype.card (Fin ρ.n) := by
      have := Finset.card_le_card sub; have := C'.2; have := fine.1.1; have := fine.1.2.1
      simp only [Fintype.card_fin] at *; omega
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := Finset.univ) this
    exact ⟨j, hj⟩
  beta_reduce
  rw [box_eq, held', chance_on, chance_on, ← Box.Soon.keeps G.tools, ← ENNReal.toReal_ofReal (Soon.passRate_nonneg _), ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) ?_
  refine scaled_le _ _ _ _ fun g => ?_
  rw [fixed_route, fixed_play (i := fun i : Key × Mat => i), play, fixed_bind, bind_true]
  simp only [opening, fixed_draw, avg_bind', fixed_pure, avg_pure, Bool.false_eq_true, if_false, not_true, decide_false]
  rw [← avg_mul]
  exact avg_mono _ fun i => (val_le_mix (Mixed i.1 i.2) (last i.1 i.2 g) (step C' i.1 i.2 g few (G.fig.1 ρ fine 2 le_rfl).cut)
    (B i) _ _ _ .before).trans (by
      rw [Core.Mix.mix, Soon.avg_ahead]
      exact mul_le_mul_right (avg_mono _ fun r => avg_mono _ fun E => (fixed_run ..).ge) _)
end Rime.Mldsa87.Box
