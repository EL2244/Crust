import Common.Hops.Proof.On
import Rime.Mldsa87.Proof.CommitmentBox.Rule
import Rime.Mldsa87.Proof.CommitmentBox.TapeDraw
open Common.Hop Rime.Lemmas.Binding Rime.Lemmas.OneRound Rime.Lemmas.Tokens
noncomputable section
namespace Rime.Mldsa87.Tokens
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
open Rime.Lemmas.Binding (Ex Ex_bind Ex_map Ex_pure Ex_comm Ex_mono Ex_sum Ex_const Ex_mul_left Ex_le_const Ex_add Ex_prod)
open Rime.Lemmas.OneRound.Tok (scheme hop tape Widths)
variable {ρ : Row} {n : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (w : Widths ρ) (B : Caller ρ n)
namespace Late
theorem mix_bind {α β : Type} (r : ℝ) (μ ν : PMF α) (f : α → PMF β) :
    (Tok.mix r μ ν).bind f = Tok.mix r (μ.bind f) (ν.bind f) := by
  unfold Tok.mix
  rw [PMF.bind_bind]
  congr 1; funext b; cases b <;> rfl

abbrev Datum (ρ : Row) := Cols ρ × Tops ρ × Option (Fin ρ.m → Pair)
abbrev Opening (ρ : Row) := Tops ρ → PMF (Mldsa87.Mixes ρ × Option (Cores ρ × Cores ρ))
def law (A : Mat) : PMF (Datum ρ) := let S := scheme ρ O.gad A
  Tok.mix O.share ((unif (Cols ρ)).bind fun D => S.mu.map (D, ·, none)) (S.PR.bind fun R => S.mu.map (S.D true R, ·, some R))
def joined (R : Fin ρ.m → Pair) (p : Mldsa87.Mixes ρ × Option (Cores ρ × Cores ρ)) : PMF (Entry ρ) :=
  (unif Dig).map fun y => ((p.1, y), p.2.map fun r => (r.1, blend R p.1 r.2))
def entry (L : Opening ρ) (x : Datum ρ) : PMF (Entry ρ) := x.2.2.elim Tok.Hop.blank fun R => (L x.2.1).bind (joined R)
def taped (L : Opening ρ) (x : Datum ρ) : PMF (Tape ρ) := tape x.1 x.2.1 (entry L x)
theorem gadget_eq (A : Mat) (L : Opening ρ) (R : Fin ρ.m → Pair) : (hop O.gad w (setup O B)).gadget A L R =
    ((scheme ρ O.gad A).mu.map ((scheme ρ O.gad A).D true R, ·, some R)).bind (taped L) := by
  rw [PMF.bind_map, Tok.Hop.gadget]
  refine congrArg (PMF.bind _) (funext fun d => congrArg (tape _ d) (pmf_ext fun F => ?_))
  simp only [entry, Option.elim, joined, Ex_map, Ex_bind, Ex_prod]
  rfl
theorem typed_eq (A : Mat) (θ : Fin n) : (hop O.gad w (setup O B)).typed A (fun _ => true) θ =
    (law O A).bind (taped ((hop O.gad w (setup O B)).opened A)) := by
  rw [law, mix_bind, PMF.bind_bind, PMF.bind_bind]
  refine congrArg₂ (Tok.mix O.share) (congrArg (PMF.bind _) (funext fun D => ?_))
    (congrArg (PMF.bind _) (funext fun R => gadget_eq O w B A _ R))
  rw [PMF.bind_map]; rfl
theorem late_eq (A : Mat) : (lateHead O A).bind tapeOf = (law O A).bind (taped ((hop O.gad w (setup O B)).late A)) := by
  rw [law, lateHead, mix_bind, mix_bind, PMF.bind_bind, PMF.bind_bind, PMF.bind_bind, PMF.bind_bind]
  refine congrArg₂ (Tok.mix O.share) (congrArg (PMF.bind _) (funext fun D => ?_)) (congrArg (PMF.bind _) (funext fun R => ?_)) <;>
    rw [PMF.bind_map, PMF.bind_map] <;> refine congrArg (PMF.bind _) (funext fun d => congrArg (tape _ d) (pmf_ext fun F => ?_))
  · simp only [entry, Option.elim, Tok.Hop.blank, Ex_map, Ex_bind]
    exact congrArg _ (funext fun v => Ex_pure ..)
  · simp only [entry, Option.elim, Tok.Hop.late, Tok.mix, joined, Ex_bind, Ex_map]
    rw [Tok.Ex_unif_prod]
    refine congrArg _ (funext fun u => (Ex_comm ..).trans (congrArg _ (funext fun b => ?_)))
    cases b
    · simp only [Bool.false_eq_true, if_false, Ex_map]
      exact Ex_comm ..
    · have p {γ : Type} (a : γ) (f : γ → ℝ≥0∞) : Lemmas.Binding.Ex (pure a) f = f a := Ex_pure a f
      simp only [if_true, p, Ex_pure, Option.map_none]
theorem law_cells (A : Mat) (f : Tops ρ → ℝ≥0∞) : Lemmas.Binding.Ex (law O A) (fun x => f x.2.1) = Lemmas.Binding.Ex (scheme ρ O.gad A).mu f := by
  simp only [law, Tok.mix, Ex_bind]
  refine (congrArg _ (funext fun b => ?_)).trans (Ex_const ..)
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, Ex_bind, Ex_map, Ex_const]

def Fine (A : Mat) (xs : Fin n → Datum ρ) : Prop := Lat.Good ρ.V A ∧ ∀ θ k, O.serves ((xs θ).2.1 k)
def wins (A : Mat) (ts : Fin n → Tape ρ) : ℝ≥0∞ := worth ts (fun _ => 1) (B A) fun _ => none
theorem wins_le (A : Mat) (ts : Fin n → Tape ρ) : wins B A ts ≤ 1 := worth_le ts (fun _ => le_rfl) ..
def value (L : Mat → Opening ρ) : ℝ≥0∞ := Lemmas.Binding.Ex (unif Mat) fun A => Lemmas.Binding.Ex (piPMF fun _ : Fin n => law O A) fun xs =>
  Lemmas.Binding.ind (Fine O A xs) * Lemmas.Binding.Ex (piPMF fun θ => taped (L A) (xs θ)) (wins B A)
theorem value_ne_top (L : Mat → Opening ρ) : value O B L ≠ ⊤ := Tok.Ex_ne_top _ fun A => Ex_le_const _ fun _ =>
  (Tok.ind_mul_le ..).trans (Ex_le_const _ (wins_le B A))
abbrev Place (ρ : Row) (n : ℕ) := (Fin n × Dig) × Mat × Datum ρ
def place (d : Mat × (Fin n → Datum ρ)) (f : Fin n × Dig) : Place ρ n := (f, d.1, d.2 f.1)
def layer : Layer Mat (Call.Reply (ρ := ρ) (n := n)) Bool Unit (fun _ : Place ρ n => Entry ρ) Bool :=
  above ((unif Mat).bind fun A => (piPMF fun _ : Fin n => law O A).map (A, ·)) (·.1) (fun d θ => ((d.2 θ).1, (d.2 θ).2.1))
    (fun d θ mu => place d (θ, mu)) (fun _ _ _ y => y) fun d _ => Fine O d.1 d.2
theorem chance_eq (ν : Place ρ n → PMF (Entry ρ)) (L : Mat → Opening ρ)
    (h : ∀ f A x, Lat.Good ρ.V A → (∀ k, O.serves (x.2.1 k)) → ν (f, A, x) = entry (L A) x) :
    (Kit.entries (Y := fun _ => Entry ρ) ν).chance ((layer O).run B) = (value O B L).toReal := by
  rw [layer, chance_over _ _ _ _ _ ν place (fun _ _ _ e => congrArg Prod.fst e) Prod.mk B, value, Ex_bind]
  refine congrArg ENNReal.toReal (congrArg (Lemmas.Binding.Ex _) (funext fun A => ?_))
  rw [Ex_map]
  refine congrArg (Lemmas.Binding.Ex _) (funext fun xs => ?_)
  by_cases c : Fine O A xs
  · simp only [c, if_true, Lemmas.Binding.ind, one_mul, place, h _ A _ c.1 (c.2 _)]
    rw [Ex_curry]
    exact Tok.Ex_pi_map (fun θ => piPMF fun _ : Dig => entry (L A) (xs θ)) (fun θ f => ((xs θ).1, (xs θ).2.1, f)) (wins B A)
  · simp only [c, if_false, Lemmas.Binding.ind, zero_mul]
    exact Ex_const_zero_of _ fun g _ => (worth_const ..).trans (zero_mul _)
def worlds (b : Bool) (z : Place ρ n) : PMF (Entry ρ) :=
  entry (if b = false ∧ Lat.Good ρ.V z.2.1 ∧ ∀ k, O.serves (z.2.2.2.1 k) then (hop O.gad w (setup O B)).late z.2.1
    else (hop O.gad w (setup O B)).opened z.2.1) z.2.2
theorem worlds_far (G : Given) (hO : O.Ok) (z : Place ρ n) :
    tv (worlds O w B true z) (worlds O w B false z) ≤ .ofReal (ρ.K * O.far) := by
  have self {β : Type} (p : PMF β) : tv p p = 0 := by simp [tv]
  obtain ⟨f, A, D, d, R⟩ := z
  by_cases c : Lat.Good ρ.V A ∧ ∀ k, O.serves (d k)
  · cases R with
    | none => exact (self _).le.trans bot_le
    | some R =>
      have v := G.kit.varies.1
      have far := (G.facts ρ O.gad w n Dig Cn Dig (setup O B)).2.2.2.2.2.2 hO.1 hO.2.1.le
      rw [far_eq] at far
      simp only [worlds, entry, Option.elim, Bool.true_eq_false, false_and, if_false, c, implies_true, and_self, if_true]
      refine ((v _ _ _ _ ((hop O.gad w (setup O B)).opened A d)).2.2.2.2.1 (joined R) (joined R)).trans ?_
      simp only [self, avg, mul_zero, tsum_zero, add_zero]
      rw [(v _ Unit _ _ ((hop O.gad w (setup O B)).opened A d)).2.1]
      exact (le_iSup₂_of_le A d (le_iSup (fun _ : (hop O.gad w (setup O B)).Good A ∧ (hop O.gad w (setup O B)).serves A d =>
        tv ((hop O.gad w (setup O B)).late A d) ((hop O.gad w (setup O B)).opened A d)) c)).trans far
  · simp only [worlds, Bool.true_eq_false, false_and, if_false, c, and_false, self]
    exact bot_le

theorem late_le : (value O B (hop O.gad w (setup O B)).late).toReal ≤ (drawn (lateHead O) O.serves).chance B := by
  refine ENNReal.toReal_le_of_le_ofReal (chance_nonneg _ _) (.trans (le_of_eq ?_) (drawn_ge B))
  rw [value]
  refine congrArg (Lemmas.Binding.Ex _) (funext fun A => ?_)
  let F (ts : Fin n → Tape ρ) : ℝ≥0∞ := Lemmas.Binding.ind (∀ θ k, O.serves ((ts θ).2.1 k)) * wins B A ts
  have cell {D : Cols ρ} {d : Tops ρ} {P : PMF (Entry ρ)} {t : Tape ρ} (h : tape D d P t ≠ 0) : t.2.1 = d := by
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; rfl
  calc _ = Lemmas.Binding.ind (Lat.Good ρ.V A) * Lemmas.Binding.Ex (piPMF fun _ : Fin n => law O A) fun xs =>
          Lemmas.Binding.Ex (piPMF fun θ => taped ((hop O.gad w (setup O B)).late A) (xs θ)) F := by
        rw [← Ex_mul_left]
        refine congrArg _ (funext fun xs => ?_)
        rw [Fine, ind_and, mul_assoc, ← Ex_mul_left]
        refine congrArg _ (Ex_congr_on _ fun ts h => ?_)
        simp only [F, fun θ => cell (pi_ne_zero h θ)]
    _ = _ := by
        rw [Tok.Ex_pi_bind, ← late_eq, ← paired_snd, ← Tok.Ex_pi_map (fun _ => paired (lateHead O) A) fun _ => Prod.snd]
        refine congrArg _ (Ex_congr_on _ fun z h => ?_)
        have e (θ) : (z θ).2.2.1 = (z θ).1.d := by
          obtain ⟨hd, -, m⟩ := (PMF.mem_support_bind_iff ..).1 (pi_ne_zero h θ)
          obtain ⟨t, m, e⟩ := (PMF.mem_support_map_iff ..).1 m
          rw [← e]; exact cell m
        simp only [F, e, wins]
theorem after_le (G : Given) : (hop O.gad w (setup O B)).after ≤
    (value O B (hop O.gad w (setup O B)).opened).toReal + n * ρ.K * O.lost := by
  let H := hop O.gad w (setup O B)
  let miss : ℝ≥0∞ := Lemmas.Binding.Ex (unif Mat) fun A => Lemmas.Binding.ind (Lat.Good ρ.V A) * Lemmas.Binding.Ex (scheme ρ O.gad A).mu fun d => Lemmas.Binding.ind (¬ ∀ k, O.serves (d k))
  have one {P : Prop} : Lemmas.Binding.ind P ≤ 1 := (mul_one _).symm.le.trans (Tok.ind_mul_le P 1)
  have fin : miss ≠ ⊤ := Tok.Ex_ne_top _ fun A => (Tok.ind_mul_le ..).trans (Ex_le_const _ fun _ => one)
  have same : Tok.lostOne (setup O B) = O.lost := congrArg ENNReal.toReal (congrArg (Lemmas.Binding.Ex _) (funext fun d => by
    by_cases h : O.serves d <;> simp [Lemmas.Binding.ind, indB, setup, h]))
  have lost : miss.toReal ≤ ρ.K * O.lost := same ▸ (G.facts ρ O.gad w n Dig Cn Dig (setup O B)).2.2.2.2.2.1
  have main : (Lemmas.Binding.Ex (unif Mat) fun A => Lemmas.Binding.ind (Lat.Good ρ.V A) * Tok.W (table B A) (H.typed A fun _ => true)) ≤
      value O B H.opened + n * miss := by
    rw [value, ← Ex_mul_left, ← Ex_add]
    refine Ex_mono _ fun A => ?_
    by_cases c : Lat.Good ρ.V A
    · have e : Tok.W (table B A) (H.typed A fun _ => true) = Lemmas.Binding.Ex (piPMF fun _ : Fin n => law O A) fun xs =>
          Lemmas.Binding.Ex (piPMF fun θ => taped (H.opened A) (xs θ)) (wins B A) := by
        rw [Tok.Ex_pi_bind, Tok.W, show H.typed A (fun _ => true) = _ from funext (typed_eq O w B A)]
        exact congrArg _ (funext (table_all B A))
      have i : Lemmas.Binding.ind (Lat.Good ρ.V A) = 1 := if_pos c
      rw [e, i, one_mul, one_mul]
      refine (Tok.Ex_split _ (Fine O A) fun xs => Ex_le_const _ (wins_le B A)).trans (add_le_add_right ?_ _)
      calc _ ≤ Lemmas.Binding.Ex (piPMF fun _ : Fin n => law O A) fun xs => ∑ θ, Lemmas.Binding.ind (¬ ∀ k, O.serves ((xs θ).2.1 k)) := Ex_mono _ fun xs => by
            by_cases f : Fine O A xs
            · simp [Lemmas.Binding.ind, f]
            · obtain ⟨θ, h⟩ := not_forall.1 fun h => f ⟨c, h⟩
              exact one.trans ((if_pos h).symm.le.trans
                (single_le_sum (f := fun θ => Lemmas.Binding.ind (¬ ∀ k, O.serves ((xs θ).2.1 k))) (fun _ _ => bot_le) (mem_univ θ)))
        _ = _ := by
            rw [Ex_sum, sum_congr rfl fun θ _ => (Tok.Ex_pi_eval (fun _ => law O A) θ
              fun x => Lemmas.Binding.ind (¬ ∀ k, O.serves (x.2.1 k))).trans (law_cells O A fun d => Lemmas.Binding.ind (¬ ∀ k, O.serves (d k)))]
            simp
    · rw [show Lemmas.Binding.ind (Lat.Good ρ.V A) = 0 from if_neg c, zero_mul]; exact bot_le
  have top : (n : ℝ≥0∞) * miss ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) fin
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨value_ne_top O B _, top⟩) main).trans ?_
  rw [ENNReal.toReal_add (value_ne_top O B _) top, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_assoc]
  gcongr
end Late
theorem after (G : Given) : After := by
  intro ρ n Cn _ _ O w B _ hO v g N hv hp hg _ hN
  refine ⟨_, Late.after_le O w B G, ?_⟩
  have near : Near ((Kit.entries (Y := fun _ => Entry ρ) (Late.worlds O w B true)).chance ((Late.layer O).run B))
      ((Kit.entries (Y := fun _ => Entry ρ) (Late.worlds O w B false)).chance ((Late.layer O).run B)) (xT O v g N) (eT O v g N) :=
    near_over O G _ _ _ _ _ _ (Late.worlds O w B) (Late.worlds_far O w B G hO) hv hp hg hN
  rw [Late.chance_eq O B _ (Tok.hop O.gad w (setup O B)).opened fun _ _ _ _ _ => by simp [Late.worlds],
    Late.chance_eq O B _ (Tok.hop O.gad w (setup O B)).late fun _ _ _ a s => by simp [Late.worlds, a, s]] at near
  have := Late.late_le O w B
  exact near.trans (by gcongr)
end Rime.Mldsa87.Tokens
