import Refine.MoulinMajority.Join.Top
import Refine.MoulinMajority.Statement.Same
open Common.Hop MoulinMajority
/-! # The two sides give one law -/
noncomputable section
namespace Refine.Moulin
open Classical Shared.Games Moulin.Proof Common MeasureTheory Refine.Moulin.Fed
open scoped ENNReal
variable {G : Setup} {α : Type} (k : Kit G)

abbrev event (P : α → Prop) : α → State G → Box.X Bool := fun a _ => pure (decide (P a))
/-- The chance of P in the game at the tables X. -/
abbrev gameAt (P : α → Prop) (X : Tables) (A : Adversary G α) : ℝ≥0∞ :=
  fixed (tabB k (relayed k) ({}, []) (event P) X) ((Fed.beside k (relayed k) ({}, []) (event P)).play A) true
/-- At fixed tables, an end outside P on the code is no likelier than in the game. -/
theorem play_not (P : α → Prop) (X : Tables) {M} {A : Adversary G α} (hM : Common.Sends Call.isOra A M) {Rel : ℕ → World G → Count × List (Seen G) → OnState G → Prop}
    (h0 : ∀ seeds, Rel 0 { seeds := seeds } ({}, []) (firstAt k seeds))
    (hstep : ∀ ch x u n w t s, Rel n w t s → (x.isOra = false → n < M) → let y := relayAt k X ch x t s ⟨List.ofFn u, 0⟩
      (World.move k X u x w).1 = y.1.1 ∧ Rel (if x.isOra then n else n + 1) (World.move k X u x w).2 y.1.2 y.2.1) :
    (play k X A).toOuterMeasure {e | ¬ P e.1} ≤
      fixed (tabB k (relayed k) ({}, []) (event P) X) ((Fed.beside k (relayed k) ({}, []) (event P)).play A) false := by
  have hG : fixed (tabB k (relayed k) ({}, []) (event P) X) ((Fed.beside k (relayed k) ({}, []) (event P)).play A) =
      (PMF.uniformOfFintype (Party G → Dig)).bind fun s => (lawWith (fun x (t : _ × OnState G) =>
        (PMF.uniformOfFintype (Fin 2 → Sixty')).bind fun u => fedMove k (relayed k) ({}, []) (event P) X x (List.ofFn u) t)
          (A fun j => (k.K.gen (s j)).1) (({}, []), firstOn k s)).bind fun r => PMF.pure (decide (P r.1)) := by
    show fixed _ (Prog.bind (raise ((Fed.beside k _ _ (event P)).first ())) fun y =>
      Prog.bind ((A y.1).serve (fun x s => raise ((Fed.beside k _ _ (event P)).host x s)) y.2) fun r =>
        raise ((Fed.beside k _ _ (event P)).last r.1 r.2)) = _
    rw [fixed_bind', fixed_raise, beside_first]
    refine (PMF.bind_bind _ _ _).trans (congrArg _ (funext fun s => (PMF.pure_bind _ _).trans ?_))
    rw [fixed_bind', Common.fixed_serve]
    simp only [fixed_raise, fedMove_mean]
    exact congrArg₂ PMF.bind rfl (funext fun ⟨a, t, z⟩ => beside_last k _ _ (event P) X a t z (.ret _))
  simp only [play, distOn_eq]
  rw [hG, PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun s => ?_
  gcongr
  refine (Fed.sim _ Call.isOra (World.move k X) (fun x u t => fedMove k (relayed k) ({}, []) (event P) X x (List.ofFn u) t)
    (fun n w t => Rel n w t.1 t.2) M (fun a _ => ¬ P a) (fun a _ => PMF.pure (decide (¬ P a))) ?_ (fun a _ _ _ _ v => by simp [v]) _ M 0 _ (({}, []), firstOn k s) (hM _)
    (by omega) (h0 s)).trans_eq ?_
  · rintro x u n w ⟨t, s⟩ h hn r hr
    obtain ⟨ch, rfl⟩ := fedMove_support k _ _ _ X x _ t s r hr
    exact hstep ch x u n w t s h hn
  · simp only [PMF.bind_apply, PMF.pure_apply]
    exact tsum_congr fun r => by by_cases c : P r.1 <;> simp [c]
theorem matches_of (h : PartyClaim) : Matches := fun bits G k ok laid sized α P r A M hR hM => by
  let f (d : Drawn) := (play k (Tables.of k r d) A).toOuterMeasure {e | e.2.broke ∨ P e.1}
  have eq : f = fun d => gameAt k P (Tables.of k r d) A := funext fun d => by
    obtain ⟨Rel, h0, hstep, hbroke, hwin⟩ := keeps_of_party (win := fun _ _ a => P a) (last := event P) h bits ok laid sized
      (fun _ _ _ _ _ _ _ _ _ a => decide_eq_true a) r M hR d
    refine le_antisymm ?_ ?_
    · simp only [f, play, distOn_eq]
      exact play_le k (relayed k) ({}, []) (event P) (Tables.of k r d) 2 M Call.isOra (World.move k (Tables.of k r d))
        (fun s => { seeds := s }) (fun a w => w.broke ∨ P a) Rel (fun _ _ => .ret _) h0 hstep
        (fun a n w t s hr hb => hwin a n w t s hr (hb.resolve_left (by simp [hbroke n w t s hr]))) A hM
    have one : 1 ≤ f d + (play k (Tables.of k r d) A).toOuterMeasure {e | ¬ P e.1} := by
      refine le_trans ?_ (measure_union_le _ _)
      rw [((play k (Tables.of k r d) A).toOuterMeasure_apply_eq_one_iff _).2 fun e _ => by by_cases c : P e.1 <;> simp [c]]
    have sum := (fixed (tabB k (relayed k) ({}, []) (event P) (Tables.of k r d)) ((Fed.beside k (relayed k) ({}, []) (event P)).play A)).tsum_coe
    rw [tsum_bool, add_comm] at sum
    exact (ENNReal.add_le_add_iff_right (PMF.apply_ne_top _ _)).1 (sum ▸ one.trans (add_le_add le_rfl (play_not k P _ hM h0 hstep)))
  have e : (onBytes k (event P)).chance ((relay k α).run A) = (Fed.beside k (relayed k) ({}, []) (event P)).chance A := by
    unfold Game.chance Fed.beside
    rw [Hop.run_comp]; rfl
  refine Eq.trans ?_ e.symm
  rw [tools.plays.2, lazy_beside k _ _ _ r]
  show upper f = _
  rw [eq]
  exact congrArg ENNReal.toReal (le_antisymm (iInf_le_of_le _ (iInf_le_of_le (measurable_beside k _ _ _ r _) (iInf_le_of_le le_rfl le_rfl)))
    (le_iInf fun u => le_iInf fun _ => le_iInf fun v => lintegral_mono v))
end Refine.Moulin
