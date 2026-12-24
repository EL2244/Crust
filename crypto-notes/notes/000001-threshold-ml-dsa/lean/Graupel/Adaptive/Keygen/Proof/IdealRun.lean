import Graupel.Adaptive.Keygen.Proof.IdealRun.Calls
import Graupel.Keygen.Whole.Proof.IdealRun
/-! # The game with one party: a win on stand-ins with a fine table is a win in the ideal game -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Made Others Public Ideal Fine keysAt chosenKeys chosenKit standing)
open Graupel.Keygen.Whole.Bridge (coupled_until coupled_left mean_others standing_eq)
open scoped ENNReal

namespace Bridge
variable {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {c : Count} {P : Public} {κ : Made} {I : Ideal} {R : Others}
  {t₀ : Table} {d₀ : Digest} {x : Party → RQ} {K : Party × Party → Key} (ho : Orders) (hf : Fit T N h)
  (hc : ∀ k, |I.prepared.centre k| ≤ 1 / 2) (hI : I.Close κ.value)
/-- After the change the view stays. -/
theorem view_stays {w} {u u' : Stage T N F × Answers} (a : Good T N h F w u) (b : Good T N h F w u') (l : Later T N F u u')
    (e : u.1.2.1.changed = true) : u'.1.2.1.view = u.1.2.1.view := by
  have r : u.1.2.1.round = 31 := (a.order.changed e).1
  have r' : u'.1.2.1.round = 31 := (b.order.changed (l.changed e)).1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (a.order.now (r.ge.trans' (by norm_num))).2
  have hv : u.1.2.1.sent 31 = some v := r ▸ hv
  rw [Solo.view, Solo.view, r, r', l.sent _ _ hv, hv]
/-- A draw within 50 of its centre and a fine view give a short move. -/
theorem short (hc : ∀ k, |I.prepared.centre k| ≤ 1 / 2) (hT : Tight I κ.value) {v} (fine : Fine P κ I.tuple R v) :
    ∑ i, shift (chosenKit P κ I R) v i ^ 2 ≤ 11650 ^ 2 := by
  have c' : ∑ k, (-I.prepared.centre k) ^ 2 ≤ (6 : ℝ) ^ 2 := by
    refine (sum_le_card_nsmul _ _ ((1 / 2 : ℝ) ^ 2) fun k _ => ?_).trans (by norm_num)
    rw [neg_sq, ← sq_abs]; gcongr; exact hc k
  have a : I.gamma + shift (chosenKit P κ I R) v = (keysAt P κ I.tuple R v).Γ := (add_assoc ..).symm
  have far := fine.2.2
  rw [← a] at far
  generalize shift (chosenKit P κ I R) v = d at far
  have := Keygen.Whole.Bridge.sq_add_le (by norm_num) (by norm_num) (Keygen.Whole.Bridge.sq_add_le
    (b := fun k => -(I.gamma k - (Keygen.Whole.bar κ.value k + I.prepared.centre k))) (B := 50) (by norm_num)
    (by norm_num) far (by simpa only [neg_sq, Tight] using hT)) c'
  have e (k) : (((I.gamma + d) k : ℤ) - Keygen.Whole.bar κ.value k + -(I.gamma k - (Keygen.Whole.bar κ.value k + I.prepared.centre k)) +
      -I.prepared.centre k : ℝ) = d k := by rw [Pi.add_apply, Int.cast_add]; ring
  simp only [e] at this
  exact_mod_cast this.trans (show _ ≤ (11650 : ℝ) ^ 2 by norm_num)
include ho hf hc hI
/-- The two whole runs give one output on related states, unless the change came on a view that is not fine. -/
theorem runs (B : (solo T N h F c).Adversary) :
    Coupled (fun r r' => (Good T N h F (total P κ I R) r.2 ∧ Spoilt P κ I R r.2.1.2.1) ∨
        r.1 = r'.1 ∧ Good T N h F (total P κ I R) r.2 ∧ Tie T N h F P κ I R t₀ d₀ x K r.2 r'.2) 1 0
      (lawWith (under (ro dist) (fixed T N h F (total P κ I R) K)) (B ())
        ((none, .start (chosenKit P κ I R).lead.draw (R.streams h) (unlisted P ∘ x), first T N F, []), planted P))
      (lawWith (under (ro dist) (both T N h F)) (B ())
        ((⟨chosenKit P κ I R, false, .start (chosenKit P κ I R).lead.draw (R.streams h) 0, ∅, 0⟩,
          ⟨true, false, chosenKeys P κ I, dealt T N F t₀ d₀ x K, []⟩), opened P)) := by
  obtain ⟨start, step, -⟩ := ho T N h E F hf
  refine coupled_until (Lost := fun a => Good T N h F (total P κ I R) a ∧ Spoilt P κ I R a.1.2.1)
    (Inv := fun a b => Good T N h F (total P κ I R) a ∧ Tie T N h F P κ I R t₀ d₀ x K a b) ?_ ?_ _
    ⟨start .., rfl, rfl, 0, ?_, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro y a ⟨hg, hb, no⟩ r hr
    obtain ⟨good, later⟩ := step _ K y a hg r hr
    exact ⟨good, later.changed hb, view_stays hg good later hb ▸ no⟩
  · rintro y ⟨⟨n, s, g, l⟩, _⟩ ⟨⟨_, u⟩, t⟩ ⟨hg, e, hl, a, e', hu⟩
    dsimp only at e e' hl hu
    subst e e'
    refine (coupled_left (Q := fun r => Good T N h F (total P κ I R) r.2) (Rel := fun r r' =>
      Spoilt P κ I R r.2.1.2.1 ∨ r.1 = r'.1 ∧ Tie T N h F P κ I R t₀ d₀ x K r.2 r'.2)
      (Coupled.map ((joint hg hl hu hc hI y).mono (fun _ _ a _ => by exact a) le_rfl le_rfl))
      fun r hr => (step _ K y _ hg r hr).1).mono (fun r r' ⟨a, b⟩ => b.imp (⟨a, ·⟩) fun b => ⟨b.1, a, b.2⟩) le_rfl le_rfl
  · have e : fallen T N F (first T N F) = ∅ := by ext j; simp [mem_fallen, first, Log.Corrupt]
    rw [bench, e]; rfl
theorem one_run (hT : Tight I κ.value) (B : (solo T N h F c).Adversary) :
    mean (outcome T N h F c B (planted P) (standing P κ I.tuple) P.coin { R with keys := K } (unlisted P ∘ x))
      (fun r => ind (r.1 ∧ Fine P κ I.tuple R r.2.view ∧ r.2.view.coin = P.coin)) ≤ afterChoice T N h F c B P κ I R t₀ d₀ x K := by
  rw [standing_eq P κ I R, outcome, mean_map, program, mean_lawWith_seq, afterChoice, mean_lawWith_seq]
  erw [mean_lawWith_serve, serve_serve_pair, mean_lawWith_map, mean_lawWith_serve]
  refine ((runs ho hf hc hI B) _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans_eq (by rw [one_mul, add_zero]; rfl)
  rintro ⟨f, ⟨n, s, g, l⟩, t⟩ ⟨f', ⟨y, u⟩, t'⟩ d
  have e : (do pure (← (solo T N h F c).last f (K, s, g, l), s.holding N h n (total P κ I R)) : Code (Prop × Solo)) =
      (fun a => (s.changed ∧ a, s.holding N h n (total P κ I R))) <$> onQuery ((model F T N).forged 4 (c.new T N F l) f g) :=
    bind_map_left ..
  refine (congrArg (fun p => mean (lawWith (ro dist) p t) _) e).trans_le ?_
  dsimp only [Tie] at d
  rcases d with ⟨-, -, no⟩ | ⟨rfl, -, rfl, -, a, rfl, ⟨hb, -⟩ | ⟨hb, fine, g', rfl, hl, -⟩⟩
  · rw [mean_lawWith_map]; exact (mean_le _ fun _ _ => (ind_neg fun a => no a.2.1).le).trans zero_le
  · rw [mean_lawWith_map]
    exact (mean_le _ fun _ _ => (ind_neg fun a => absurd a.1.1 (by rw [hb]; nofun)).le).trans zero_le
  · by_cases coin : s.view.coin = P.coin
    swap
    · rw [mean_lawWith_map]; exact (mean_le _ fun _ _ => (ind_neg fun a => coin a.2.2).le).trans zero_le
    have sound : (bench T N h F P κ I R n s g a).Sound := ⟨coin, fun i => (congrFun (congrArg (·.t) fine.1) i).trans
      ((Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)).symm, short hc hT fine⟩
    have := coupled_code P (Rel := fun r r' => r.1.1 → r'.1) (onQuery ((model F T N).forged 4 (c.new T N F l) f g))
      (fun a => (s.changed ∧ a, s.holding N h n (total P κ I R)))
      (fun a => true ∧ Tamper.Short (keysAt P κ I.tuple R s.view) ∧ a) t' fun _ _ _ a => ⟨rfl, fine.2.1, a.2⟩
    rw [plant_onQuery] at this
    have same : (model F T N).forged 4 (c.new T N F l) f g' = (model F T N).forged 4 (c.new T N F l) f g := by
      simp only [Model.forged, hl]
    dsimp only
    rw [Bench.kept, if_pos sound, verdict, same, onQuery_map]
    exact (this _ (fun r => ind r.1) (fun _ => ind_le_one _) fun _ _ r => ind_mono fun a => r a.1).trans_eq (by rw [one_mul, add_zero])
end Bridge

theorem idealRun : Orders → IdealRun := fun ho T N h E F c B hf P κ I t d hc hI => by
  rw [worth, mean_others]
  refine mean_mono _ fun R _ => (mean_comm ..).le.trans (mean_mono _ fun x _ => mean_mono _ fun K _ => ?_)
  exact Bridge.one_run ho hf hc (le_trans hI (by norm_num)) hI B
end Graupel.Adaptive.Keygen
