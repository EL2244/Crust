import Sylvanite.Proof.HeadlinePasswordsPorterRaid
import Sylvanite.Proof.Impl.Pw.YardQuota
import Sylvanite.Proof.Math.Passwords.WebSlipBind
/-! Guessing with the service's quota in the place of the count of requests: a thief of records who holds no exposed key has
`n` allowances and its tries at the web server. -/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Model
variable [Raid.Channel] {α : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes)

omit [Raid.Channel] in
theorem Spent.guesses {K St SK n j t₀ t₁ m} {b : Raid.Site K St SK} (W : Window rates t₀ t₁) (h : Spent n j t₀ t₁ b m)
    (o : ¬ Overdrawn rates m b) : b.guesses false ≤ (n * allowance rates t₀ t₁ + j : ℕ) := by
  obtain ⟨a, c, d, e, f⟩ := h
  simp only [Raid.Site.holds, decide_eq_true_eq, not_or, not_not] at f
  have : b.online ≤ m * allowance rates t₀ t₁ := not_lt.1 fun x => o (.inr ⟨t₀, t₁, W, .inr ⟨c, x⟩⟩)
  rw [Raid.Site.guesses, if_neg (by rintro (x | ⟨y, z, x⟩); exacts [e x, x (f y z).2]), List.filter_eq_nil_iff.2 (by
    rintro k hk x
    obtain ⟨y, z, x⟩ := of_decide_eq_true x
    exact (f y z).1 (x ▸ List.mem_map_of_mem hk))]
  simpa using (Nat.cast_le (α := ℕ∞)).2 (Nat.add_le_add (this.trans (Nat.mul_le_mul_right _ a)) d)

theorem drains_le {Leak} (S : Scheme Bytes H Leak) (hard) {M : Model Bytes H} {good} (hM : M.Pointwise good) {n j t₀ t₁ p}
    (W : Window rates t₀ t₁) (A : Adv M Leak Op Op.Ans Bytes) :
    (counting shape rates tenant (Drains rates n j t₀ t₁ p)).play S hard A true ≤
      (guessing shape rates tenant (n * allowance rates t₀ t₁ + j) p).play S hard A true := by
  let G := counting (α := Bytes) shape rates tenant
  have z : (G fun _ b _ m => Overdrawn rates m b).play S hard A true = 0 :=
    Game.never S hard hM (g := G _) (fun _ => True) (fun f s => Good rates tenant f s.2 s.1)
      (fun _ => ⟨⟨[], ⟨rfl, fun t₀ t₁ w id => by have := w.le; simp [Raid.Gave, Raid.cnt]; omega⟩, nofun, nofun, nofun, nofun, le_rfl⟩, nofun⟩)
      (fun _ q _ _ h => Comp.SP.map (step_inv shape h q) fun _ x => x) (fun _ _ _ h => h)
      (fun _ _ _ ⟨⟨_, i⟩, _⟩ => @decide_eq_false _ (_) i.within) ((Comp.Cost.zero A).mono_weight (by rintro (_ | _ | _) <;> simp))
  let g := n * allowance rates t₀ t₁ + j
  let w {K St SK} (x : Bytes) (b : Raid.Site K St SK) (f : Option (Raid.Site K St SK)) (_ : ℕ) :=
    b.pw.map Prod.snd = some x ∧ b.Fair false g (g + 1) p ∧ f = none
  rw [Game.play_along S hard (g := guessing shape rates tenant g p) (g' := G w) Prod.fst (s₀ := ({}, 0)) rfl rfl
    (fun h _ q s t => by simp only [G, counting, overdrawing, guessing, yard, Comp.run_map, PMF.map_comp]; exact PMF.map_id _)
    (fun _ _ => rfl) (fun _ _ => rfl), ← add_zero ((G w).play S hard A true), ← z]
  have e (v : ∀ {K St SK}, Bytes → Raid.Site K St SK → Option (Raid.Site K St SK) → ℕ → Prop) : (G v).whole S hard A = (G w).whole S hard A := by
    rw [Game.whole, Game.whole]; congr 2; funext q s; rcases q with _ | _ | _ <;> rfl
  simp only [Game.play_whole, run_map', ← pr_true_eq]
  erw [e, e fun _ b _ m => Overdrawn rates m b]
  simp only [Pr, PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.measure_mono fun o h => ?_) (MeasureTheory.measure_union_le _ _)
  obtain ⟨a, b, c, d⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  by_cases x : Overdrawn rates o.2.1.2 o.2.1.1.book
  exacts [.inr (@decide_eq_true _ (Classical.propDecidable _) x),
    .inl (@decide_eq_true _ (Classical.propDecidable _) ⟨a, ⟨c.guesses rates W x, d⟩, b⟩)]

end Sylvanite.Pw.Yard

namespace Sylvanite.Impl.Pw.YardPlay
open Aeneas Aeneas.Std sylvanite_pw Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices)

theorem drained_at (hM : ∀ O, (N.slice O).Pointwise (· = O)) (rates) {tenant : Bytes} (n j t₀ t₁ p) (A : Adv M (Option Bool) Op Op.Ans Bytes)
    (ht : tenant.length < 2 ^ 20) (W : Window (ratesV rates) t₀ t₁) (O) :
    (onDraining X rates tenant n j t₀ t₁ p O).play (M := N.slice O) A (some true) ≤
      (onGuessing X rates tenant (n * allowance (ratesV rates) t₀ t₁ + j) p O).play (M := N.slice O) A (some true) := by
  have F := @overdrawing_follows _ O (X.hs O) _ _ _ _ _ (X.spec O) _ ht (X.tame O) rates
  have F' : Follows ((X.coins O).ans X.hard) (onDraining X rates tenant n j t₀ t₁ p O)
      (counting X.shapes (ratesV rates) tenant (Drains (ratesV rates) n j t₀ t₁ p)) _ :=
    ⟨F.init, F.step, F.tick, fun _ _ _ h => by simp only [onDraining, counting]; rw [h.1.eq, h.2]; rfl⟩
  have G := @yard_follows _ O (X.hs O) _ _ _ _ _ (X.spec O) _ ht (X.tame O) rates _ fun (x : Bytes) b f =>
    let g := n * allowance (ratesV rates) t₀ t₁ + j
    b.pw.map Prod.snd = some x ∧ b.Fair false g (g + 1) p ∧ f = none
  have m (q : PMF Bool) : q.map some (some true) = q true := by simp [PMF.map_apply]
  erw [F'.play (X.coins O) X.hard (N.fixed O), G.play (X.coins O) X.hard (N.fixed O), m, m]
  exact drains_le _ _ _ _ _ (hM O) W _

theorem drained (hM : ∀ O, (N.slice O).Pointwise (· = O)) : Drained X N := by
  intro rates tenant n j t₀ t₁ p ht
  have F O := @overdrawing_follows _ O (X.hs O) _ _ _ _ _ (X.spec O) _ ht (X.tame O) rates
  have F' O : Follows ((X.coins O).ans X.hard) (onDraining X rates tenant n j t₀ t₁ p O)
      (counting X.shapes (ratesV rates) tenant (Drains (ratesV rates) n j t₀ t₁ p)) _ :=
    ⟨(F O).init, (F O).step, (F O).tick, fun _ _ _ h => by simp only [onDraining, counting]; rw [h.1.eq, h.2]; rfl⟩
  refine ⟨X.same N (counting_linear _ _ _ _ fun _ _ _ _ _ _ _ => ?_) (fun O => ⟨_, F' O⟩)
    fun _ _ => by constructor <;> simp only [onDraining, onOverdrawing, overdrawing, yard],
    fun A W => MeasureTheory.lintegral_mono (drained_at X N hM rates n j t₀ t₁ p A ht W)⟩
  simp only [Drains, Spent, Raid.Site.holds, Raid.Site.refs_map, Option.map_eq_none_iff]; rfl

end Sylvanite.Impl.Pw.YardPlay
