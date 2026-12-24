import Pingo.Game.Honest.RefusalsTapes
import Pingo.Game.Honest.RefusalsSteps
import Pingo.Game.Honest.RefusalsNames
import Pingo.Game.Honest.RefusalsWindow

/-! # Pingo, an honest run: it rarely stops for a length -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold
open Pingo.Coin (rows)
open scoped ENNReal
variable {Γ : Family} {J : Job Γ} {C : Finset (Party Γ)} {g : Table Γ}

variable (J) in
/-- A mask under the name of a pool, or of a content, is too long. -/
def WidePool (T : Tapes Γ) (v : Dig) : Prop := (∃ y ∈ (univ : Finset (Place Γ × Place Γ)), ∃ t, Wide T J.L y.2 (.kappa v y.1 (J.L.S y.2) t)) ∨
  ∃ y ∈ Iio J.L.blocks ×ˢ (univ : Finset (Place Γ)), ∃ e, Wide T J.L y.2 (.leaf v y.1 (J.L.S y.2) e)
variable (J) in
def WideContent (T : Tapes Γ) (v : Dig) : Prop :=
  ∃ y ∈ Iio J.L.size ×ˢ (univ : Finset (Place Γ)), ∃ e, Wide T J.L y.2 (.later v y.1 (J.L.S y.2) e)
theorem widePool_rare (hr : Γ.row ∈ rows) (v) : mean (unif (Tapes Γ)) (fun T => ind (WidePool J T v)) ≤
    ((Γ.row.T + J.L.blocks) * Γ.row.T : ℕ) * 2⁻¹ ^ 51 := by
  refine (mean_ind_or_le ..).trans ((add_le_add ((mean_ind_exists_le ..).trans (sum_le_card_nsmul _ _ _ fun y _ =>
    wide_rare hr _ _ (fun _ _ h => by cases h; rfl) (by simp))) ((mean_ind_exists_le ..).trans (sum_le_card_nsmul _ _ _ fun y _ =>
    wide_rare hr _ _ (fun _ _ h => by cases h; rfl) (Relation.card_leaf.trans_le (by norm_num))))).trans_eq ?_)
  simp [add_mul]
theorem wideContent_rare (hr : Γ.row ∈ rows) (v) : mean (unif (Tapes Γ)) (fun T => ind (WideContent J T v)) ≤
    (J.L.size * Γ.row.T : ℕ) * 2⁻¹ ^ 51 := by
  refine ((mean_ind_exists_le ..).trans (sum_le_card_nsmul _ _ _ fun y _ => wide_rare hr _ _ (fun _ _ h => by cases h; rfl)
    (Relation.order.2.2.2.2.trans_le (by norm_num)))).trans_eq ?_
  simp

/-- A run that is stuck has a mask that is too long under one of its names. -/
theorem wide_of_stuck (E : Exactly Γ) (fit : J.Fit C) (deals : J.Deals) (pass : ∀ d ∈ Γ.deal.support, AllPass Γ.row d.swap) {r}
    (m : r ∈ (fixed g (J.run C)).support) (h : (End.of g r 0).Stuck J r.1.1) :
    (∃ v, WidePool J r.2.shared.tapes v ∧ ∀ g', r.1.1.made.Named g' → IsPool g' v) ∨
    ∃ v, WideContent J r.2.shared.tapes v ∧ ∀ g', (∀ t ∈ r.1.1.tried, t.2.Named g') → IsContent g' v := by
  obtain ⟨d, hd, ⟨-, -, more, part⟩, good⟩ := completes_proof Γ J C g fit r m
  have sound : (End.of g r d.1).Sound J := fun n => by
    simp only [End.part, part, more]
    exact ⟨(deals d hd n).1, (deals d hd n).2 _⟩
  have passes (n j) (a : Γ.Active n j) : ((End.of g r d.1).part J n j).Passes Γ.row := by
    rw [End.part, part]
    exact pass d hd _ (card_team fit.1.2.1 J n) _ (mem_map_of_mem _ (mem_actives.2 a))
  obtain ⟨pool, -, good⟩ := good sound
  obtain ⟨pid, y, e⟩ | ⟨x, b, u, k, c, π, i, e, t, void, a', ha', ϱ, hϱ, enters, f⟩ := h
  · rw [e] at pool ⊢
    obtain ⟨⟨j, hj⟩, pool⟩ := pool
    obtain ⟨n, t, -, a, f⟩ := pool j hj
    exact .inl ⟨pid, .inl ⟨(n, j), mem_univ _, t, _, kappa_le E.1 (passes n j a) t, f⟩, fun _ => id⟩
  obtain ⟨ends, order, -⟩ := good x e
  obtain ⟨⟨hk, hc, -⟩, a, p, -, -⟩ := ends _ t
  obtain rfl : a' = a i := Option.some.inj ((Option.mem_def.1 ha').symm.trans (p.kept i))
  obtain ⟨h₁, h₂, leaf, nonce, score⟩ := p.drawn i
  have fc : JointTest.Fit c.2.c := by
    have q : (pure (u.pick k) : PMF _) = pure _ := p.choice.symm.trans ((gives_digest _ _ _).bind (gives_choose _ _ _ _ _)).fixed
    have q' : u.pick k ∈ (pure (u.pick k) : PMF _).support := (PMF.mem_support_pure_iff ..).2 rfl
    rw [q] at q'
    exact (chooseOf_some (((PMF.mem_support_pure_iff ..).1 q').symm.trans hc)).1
  have fair := (sound b).2 _ (mem_actives.2 (active_seat J.j b i)) _ _ void fc _ leaf _ nonce _ (score c hc void) ϱ hϱ
    (Relation.masks (J.seat b i) (masksAt r.2.shared.tapes J.L (End.name J x b k u c i) (J.seat b i))).sums
  have long := long_of_failing E (passes b _ (active_seat J.j b i)) void leaf (by
    rw [p.sent i (by rw [hc]; rfl) void]
    exact (congrArg (fun m => Squares.Secrets.Honest _ Γ.row (publicOf _ _ (Coin.shown (a i).score m)))
      (mask_sums _ J.L (End.name J x b k u c i) (J.seat b i) _ (a i) ϱ)).mp fair) enters f
  have hb : b < J.L.blocks := by
    obtain ⟨n, rfl⟩ := List.mem_ofFn.1 (order.subset (List.mem_map_of_mem (f := (·.1)) t))
    exact n.2
  obtain ⟨t', w⟩ | ⟨t', w⟩ | ⟨t', w⟩ := long
  · exact .inl ⟨x.pid, .inl ⟨(_, _), mem_univ _, t', w⟩, fun _ q => by rwa [e] at q⟩
  · exact .inl ⟨x.pid, .inr ⟨(b, _), mem_product.2 ⟨mem_Iio.2 hb, mem_univ _⟩, t', w⟩, fun _ q => by rwa [e] at q⟩
  · exact .inr ⟨u.ct, ⟨(k, _), mem_product.2 ⟨mem_Iio.2 hk, mem_univ _⟩, t', w⟩, fun _ q => q _ t⟩

/-- The answer at a marked point meets `B`. -/
def Hits (a b : Bool) (B : Dig → Prop) : (z : Ora Γ) → Ora.Ans z → Prop
  | .other (.digest y), v => mark a b (.other (.digest y)) ∧ B v
  | _, _ => False
theorem hits_rare (a b : Bool) (B : Dig → Prop) (z : Ora Γ) : mean (Folding.answers (unif Dig) (unif F) Other.law z)
    (fun v => ind (Hits a b B z v)) ≤ (mark a b z).toNat * mean (unif Dig) fun v => ind (B v) := by
  rcases z with _ | _ | _ | _ | (y | _ | _ | _ | _ | _)
  case other.digest =>
    rcases e : mark a b (.other (.digest y)) with _ | _ <;> simp only [Hits, e]
    · simp
    · simp only [true_and, Bool.toNat_true, Nat.cast_one, one_mul]; rfl
  all_goals simp [Hits]

theorem overlong : Overlong := fun Γ J C E fit deals pass => by
  rw [Job.chance, ← mean_ind]
  refine (mean_bind ..).trans_le (mean_le _ fun a _ => (mean_bind ..).trans_le (mean_le _ fun d hd => (mean_bind ..).trans_le
    ((mean_mono (g' := fun T => ((Γ.row.T + 1) * (1 + J.L.blocks * 0) : ℕ) * mean (unif Dig) (fun v => ind (WidePool J T v)) +
      ((Γ.row.T + 1) * (0 + J.L.blocks * 1) : ℕ) * mean (unif Dig) fun v => ind (WideContent J T v)) _
      fun T _ => (mean_bind ..).trans_le (mean_le _ fun F _ => ?_)).trans ?_)))
  · refine le_trans ((mean_ind_mono _ fun r hr ⟨g, ext, stuck⟩ => ?_).trans (mean_ind_or_le ..)) (add_le_add
      (rare_marked (hits_rare true false (WidePool J T)) (calls_run fit.1.2.1 _ _))
      (rare_marked (hits_rare false true (WideContent J T)) (calls_run fit.1.2.1 _ _)))
    have run (g : Table Γ) (ext : ∀ z v, r.2 z = some v → g z = v) : r.1 ∈ (fixed g (J.run C)).support :=
      mem_fixed.2 (can_draw.2 ⟨a, PMF.mem_support_uniformOfFintype _, can_draw.2 ⟨d, hd, can_draw.2 ⟨T, PMF.mem_support_uniformOfFintype _,
        can_draw.2 ⟨F, PMF.mem_support_uniformOfFintype _, mem_fixed.1 (of_random hr ext)⟩⟩⟩⟩)
    have same : r.1.2.shared.tapes = T := tapes_stay (mem_fixed.1 (of_random hr ext))
    obtain ⟨v, w, n⟩ | ⟨v, w, n⟩ := same ▸ wide_of_stuck E fit deals pass (run g ext) stuck
    · obtain ⟨y, s, e⟩ := in_table (S := fun y => mark true false (.other (.digest y))) g fun g' ext' =>
        let ⟨_, _, e⟩ := n g' (run_named (run g' ext')).1; ⟨_, rfl, e⟩
      exact .inl ⟨.other (.digest y), v, e, s, w⟩
    · obtain ⟨y, s, e⟩ := in_table (S := fun y => mark false true (.other (.digest y))) g fun g' ext' =>
        let ⟨_, _, _, _, _, e⟩ := n g' (run_named (run g' ext')).2; ⟨_, rfl, e⟩
      exact .inr ⟨.other (.digest y), v, e, s, w⟩
  · rw [mean_add, mean_mul, mean_mul, mean_comm, mean_comm (unif (Tapes Γ))]
    refine (add_le_add (mul_le_mul_right (mean_le _ fun v _ => widePool_rare E.1 v) _)
      (mul_le_mul_right (mean_le _ fun v _ => wideContent_rare E.1 v) _)).trans_eq ?_
    push_cast; ring
end Pingo.Honest
