import Ogive.Proof.Three.HideJoinBase
import Ogive.Proof.Three.TidyShapeStep
/-! # Three signers on the box of terms: from the plain vault to the early world -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front MarksStep
open scoped ENNReal
variable {Γ : Setting}
namespace Join
/-- What holds of the books and the box on all runs. -/
def Holds (G : Tb Γ) (a : Rho × Mat) (β : Books Γ) (e : Extra Γ) (s : St Γ) : Prop :=
  Base G s ∧ (e.odd → s.hit) ∧ (e.Fine → Tidy late β e ∧ Once β e ∧ (¬ s.hit → Inv G β e s a))
def Rel (G : Tb Γ) (σ : All Γ) (t : Mine Γ × St Γ) : Prop :=
  σ = (t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2, fun _ => none) ∧ Holds G t.1.1 t.1.2.2.1 t.1.2.2.2 t.2
theorem keeps_all (k₁ : Keeps early) (k₂ : Keeps opening) (k₃ : Keeps taking) (k₄ : Keeps listing) (k₅ : Keeps scoring) (k₆ : Keeps giving) :
    Keeps fun _ => True := fun Γ G a x₀ x β e s _ => by
  cases x
  exacts [k₁ Γ G a x₀ _ β e s trivial, k₁ Γ G a x₀ _ β e s trivial, k₁ Γ G a x₀ _ β e s trivial, k₁ Γ G a x₀ _ β e s trivial, k₂ Γ G a x₀ _ β e s trivial,
    k₃ Γ G a x₀ _ β e s trivial, k₄ Γ G a x₀ _ β e s trivial, k₄ Γ G a x₀ _ β e s trivial, k₄ Γ G a x₀ _ β e s trivial, k₅ Γ G a x₀ _ β e s trivial,
    k₆ Γ G a x₀ _ β e s trivial, k₄ Γ G a x₀ _ β e s trivial]
variable {G : Tb Γ} {a : Rho × Mat} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ} {s : St Γ}
theorem Holds.answer (td : Tidies) (k : Keeps fun _ => True) (h : Holds G a β e s) (x : Op Γ) :
    ∀ r ∈ (lawWith (Terms.steps false G) ((answer late a x₀ x β e).via tr) s).support, Holds G a r.1.2.1 r.1.2.2 r.2 := by
  intro r m
  by_cases f : e.Fine
  swap
  · rw [answer_dead late a x₀ x β f] at m
    obtain rfl := mem_lawWith_pure.1 m
    exact h
  obtain ⟨t, o, i⟩ := h.2.2 f
  have books (f' : r.1.2.2.Fine) : Tidy late r.1.2.1 r.1.2.2 ∧ Once r.1.2.1 r.1.2.2 := by
    obtain ⟨-, al, n⟩ := lawWith_leaves (leaves_via (lv_answer late a x₀ x β e) tr) s r m f'
    exact ⟨lawWith_leaves (leaves_via (((td Γ late).2 a x₀ x β e).2 one_le_two t) tr) s r m f', o.next t (al.1 one_le_two) n f'⟩
  by_cases n : s.hit
  · obtain ⟨b, n'⟩ := after_hit h.1 n _ r m
    exact ⟨b, fun _ => n', fun f' => ⟨(books f').1, (books f').2, fun c => (c n').elim⟩⟩
  by_cases al : Allowed β e late.level x
  · rw [show Proof.answer late a x₀ x β e = step late a x₀ x β e from (if_neg (not_or.2 f)).trans (if_pos al)] at m
    obtain ⟨b, q⟩ := (k Γ G a x₀ x β e s trivial f t (al.1 one_le_two) o (i n) h.1).support r m
    exact ⟨b, fun c => by_contra fun n' => (q n').1 c, fun f' => ⟨(books f').1, (books f').2, fun n' => (q n').2 f'.2⟩⟩
  · rw [show Proof.answer late a x₀ x β e = pure (junk x, β, { e with lost := True }) from (if_neg (not_or.2 f)).trans (if_neg al)] at m
    obtain rfl := mem_lawWith_pure.1 m
    exact ⟨h.1, h.2.1, fun f' => (f'.2 trivial).elim⟩
theorem Holds.last (ans : Answers) (ends : Ends) (h : Holds G a β e s) (o : Forgery) :
    fixed G.pub (final (plain 2) o (a, x₀, β, e, fun _ => none)) true ≤
      avg (lawWith (Terms.steps false G) (last o (a, x₀, β, e)) s) fun r => indB (decide ((r.1 ∨ r.2.hit) ∧ r.2.charge ≤ cap r.2)) := by
  obtain ⟨n, c⟩ := verdict_plain a x₀ o β e
  have e₀ : fixed G.pub (final (plain 2) o (a, x₀, β, e, fun _ => none)) =
      .pure (Hop.eval G.pub ((verdict (plain 2) a x₀ o β e).serve (serveSec .plain a.2) fun _ => none)).1 :=
    (fixed_map G.pub _ _).trans ((congrArg _ (fixed_plain G a.2 ans n c)).trans (PMF.pure_map ..))
  rw [e₀]
  by_cases w : (Hop.eval G.pub ((verdict (plain 2) a x₀ o β e).serve (serveSec .plain a.2) fun _ => none)).1 = true
  swap
  · rw [PMF.pure_apply_of_ne _ _ (Ne.symm w)]; exact zero_le
  refine (PMF.coe_le_one _ _).trans ((avg_const _ 1).ge.trans (avg_le_avg fun r m => ?_))
  suffices (r.1 ∨ r.2.hit) ∧ r.2.charge ≤ cap r.2 by rw [decide_eq_true this]; rfl
  by_cases hit : s.hit
  · obtain ⟨b, n'⟩ := after_hit h.1 hit _ r m
    exact ⟨.inr n', b.le⟩
  have f : e.Fine := ⟨fun c => hit (h.2.1 c), fun c => by
    rw [verdict, if_neg fun c => hit (h.2.1 c), if_pos c] at w; cases w⟩
  obtain ⟨t, -, i⟩ := h.2.2 f
  obtain ⟨b, q⟩ := (ends Γ G a x₀ o β e s f t (i hit) h.1).support r m
  exact ⟨(Classical.em r.2.hit).symm.imp_left fun n' => q n' w, b.le⟩
theorem two_draws {Z Q A B X Y σ : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z) (k : (x : Q) → σ → PMF (R x × σ)) (p : PMF A) (q : PMF B)
    (f : A → B → X) (f' : A → B → Y) (s : σ) {F : X → ℝ≥0∞} {F' : Y × σ → ℝ≥0∞} (h : ∀ a b, F (f a b) ≤ F' (f' a b, s)) :
    avg (fixed g (do let a ← sample p; let b ← sample q; pure (f a b))) F ≤ avg (lawWith k (do let a ← sample p; let b ← sample q; pure (f' a b)) s) F' := by
  show avg (p.bind fun a => q.bind fun b => .pure (f a b)) F ≤ avg (p.bind fun a => q.bind fun b => .pure (f' a b, s)) F'
  simp only [avg_bind, avg_pure]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (h a b) _) _
theorem enters_cap (td : Tidies) (ans : Answers) (sp : Spares) (k : Keeps fun _ => True) (ends : Ends) (B : Caller Γ) :
    (vaultGame Γ (plain 2)).chance B ≤ (onBox false fun b s => (b ∨ s.hit) ∧ s.charge ≤ cap s).chance B := by
  have cnt : ∀ z, Countable (Two (box Γ).W (box Γ).V z) := fun | .inl _ => (box Γ).countable _ | .inr h => Terms.countable_V h
  refine (Terms.on_pub (𝒯 := box Γ) start (host (plain 2)) (final (plain 2)) B).ge.trans (on_le _ Rel (fun G F F' h => ?_) (fun G x σ t F F' r h => ?_) (fun G o σ t r => ?_) B)
  · rw [Terms.fixed_pub, Terms.fixed_under, avg_map]
    have k (a : Rho × Mat) : Holds G a .start .start .start := ⟨base_start, False.elim, fun _ => ⟨(td Γ late).1, Once.start, fun _ => inv_start a⟩⟩
    unfold start first
    exact two_draws _ _ _ _ _ _ _ fun a x => h a (a, x, .start, .start, fun _ => none) ((a, x, .start, .start), .start) ⟨rfl, k a⟩
  · obtain ⟨⟨a, x₀, β, e⟩, s⟩ := t
    obtain ⟨rfl, r⟩ := r
    rw [Terms.fixed_pub, Terms.fixed_under, avg_map, serve, lawWith_map, avg_map]
    refine (congrArg (avg · F) ((fixed_map (Terms.Table.pub G) _ _).trans (congrArg _ (couple G a.2 ans ((sp Γ a x₀ β e).1 x) s)))).trans_le ?_
    rw [avg_map, avg_map]
    exact avg_le_avg fun y m => h _ _ _ ⟨rfl, r.answer td k x y m⟩
  · obtain ⟨⟨a, x₀, β, e⟩, s⟩ := t
    obtain ⟨rfl, r⟩ := r
    rw [Terms.fixed_pub, fixed_map, Terms.fixed_serve_steps, map_true]
    exact (r.last (x₀ := x₀) ans ends o).trans (avg_le_avg fun _ _ => le_of_eq (congrArg indB (decide_eq_decide.2 Iff.rfl)))
end Join
theorem joins : Joins := fun td ans sp k₁ k₂ k₃ k₄ k₅ k₆ ends cnt Γ B q n c m => by
  refine (Join.enters_cap td ans sp (Join.keeps_all k₁ k₂ k₃ k₄ k₅ k₆) ends B).trans ?_
  unfold onBox
  rw [← Terms.game_play, ← Terms.game_play]
  refine Join.game_le _ fun G r mem h => ⟨h.1, h.2.trans ?_⟩
  obtain ⟨h₁, h₂⟩ := Join.sizes G (cnt Γ B q n c) r mem
  exact Join.cap_le m h₁ h₂
end Ogive.Three.Proof.Hide
