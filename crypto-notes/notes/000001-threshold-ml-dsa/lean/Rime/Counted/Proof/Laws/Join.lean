import Rime.Counted.Proof.Laws.Core
import Rime.Counted.Proof.Laws.Laid
open Cost Cost.Tight Rime.Counted.Library.Programs Rime.Model
noncomputable section
set_option synthInstance.maxSize 2000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 1500
namespace Rime.Counted.Laws
open Classical Function Common Rime.Keygen
open Rime.Counted.Library.Programs (split Returns worth worth_bind worth_map worth_each lazy_each lazy_call mean_side split_host split_first split_last step_same limit_same)
open Rime
open Common (Bytes Mat Vec Fq Out Prog unif call each)
open Rime.Shake (spot)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {I' Q' α' Z : Type} {R' : Q' → Type} {V : Z → Type} {ρ₀ : Option Key} {spare : Bool}

def frontCell : Bytes ⊕ Wide.Spot ⊕ Bytes → Fine x | .inl y => .inl (.xof y) | .inr (.inl p) => full x true p | .inr (.inr y) => .inl (.str y)
theorem Laid.parts {S P ν} {g : (z : Z) → Own x (V z)} (h : Laid x ρ₀ spare S P ν g) (n : ¬ S 0) : ∃ r U,
    Parts (Sum.elim All P) (laws (front x).ν ν) (fineLaw x) (Laws.join (frontBack x) r) U ∧
    ∀ F z, P z → ∃ v, worth F (r z) = some v ∧ worth F ((g z).via (back x ρ₀)) = some v := by
  obtain ⟨U, a, b, c⟩ := h
  have o (z) : owner x spare (frontCell z) = 0 := by rcases z with _ | _ | _ <;> rfl
  have a' (z) : ∃ r : Deep x (V z), P z → Only (U z) r ∧ lazy (fineLaw x) r (fun _ => none) = ν z ∧
      ∀ F, ∃ v, worth F r = some v ∧ worth (backOf x ρ₀ F) (g z) = some v :=
    (Classical.em (P z)).elim (fun p => (a z p).imp fun _ h _ => h) fun p => ⟨(g z).via (back x ρ₀), fun q => (p q).elim⟩
  choose r hr using a'
  refine ⟨r, Sum.elim (fun z w => w = frontCell z) U, ⟨?_, ?_, ?_⟩, fun F z p => ?_⟩
  · rintro ((y | y | y) | z) p
    iterate 3 exact Only.call rfl
    exact (hr z p).1
  · rintro ((y | y | y) | z) p
    iterate 3 exact lazy_call _
    exact (hr z p).2.1
  · rintro (z | z) (z' | z') w p p' u u'
    · cases u; rcases z with _ | _ | _ <;> rcases z' with _ | _ | _ <;> cases u' <;> rfl
    · cases u; exact (n (o z ▸ c _ _ p' u')).elim
    · cases u'; exact (n (o z' ▸ c _ _ p u)).elim
    · exact congrArg _ (b _ _ w p p' u u')
  · rw [worth_via (worth_back x ρ₀ F)]; exact (hr z p).2.2 F
variable {X : Chain x I' R' α'} [Merges x X.V] {at₀ : X.σ → Option Key} {A : Mat} {i : I'} {Inv : X.σ → Prop}
def after (X : Chain x I' R' α') [Merges x X.V] (lay : I' → PMF Wide.Patch) (at₀ : X.σ → Option Key)
    (D : Player (Shake.full x.C) (Output x.ρ x.W)) (i : I') (P : Wide.Patch) : Low x R' α' :=
  ((fun y => (y.1, y.2, P)) <$> (merged x X).first i) >>= fun y => (D y.1).serve (flat' x X lay (fat x X at₀)).host y.2 >>= fun r =>
    (merged x X).last r.1 r.2.1
theorem after_even (H : Ready x X at₀ ρ₀ A i Inv) (lay D) {P : Wide.Patch} {T₀} (t : ∀ F, Over F T₀ → worth F (keptAt x A ρ₀) = some P) :
    Even (fineLaw x) (Past (fineLaw x) T₀) ((after X lay at₀ D i P).via (Library.Programs.through (back x ρ₀)))
      ((whole ((front x).comp (merged x X)) D i).via (Library.Programs.through (join (frontBack x) (back x ρ₀)))) := by
  have f : (((front x).comp (merged x X)).first i).via (Library.Programs.through (join (frontBack x) (back x ρ₀))) =
      (fun y => (y.1, (), y.2)) <$> ((merged x X).first i).via (Library.Programs.through (back x ρ₀)) := by
    have : (((front x).comp (merged x X)).first i).via (Library.Programs.through (join (frontBack x) (back x ρ₀))) =
      Prog.via (Library.Programs.through (join (frontBack x) (back x ρ₀))) ((right ((merged x X).first i)).bind fun y => .ret (y.1, (), y.2)) := rfl
    rw [this, _root_.Cost.via_bind, right_join]; rfl
  have l (a) (s : Unit × X.σ) : (((front x).comp (merged x X)).last a s).via (Library.Programs.through (join (frontBack x) (back x ρ₀))) =
      ((merged x X).last a s.2).via (Library.Programs.through (back x ρ₀)) := right_join ..
  have := even_run (grows_past (ν := fineLaw x) T₀) (h' := fun z s => ((flat' x X lay (fat x X at₀)).host z s).via (Library.Programs.through (back x ρ₀))) (m := fun s : Unit × X.σ => (s.2, P)) (Inv := fun s => Inv s.2)
    (f := (fun y => (y.1, (), y.2)) <$> ((merged x X).first i).via (Library.Programs.through (back x ρ₀)))
    (l := fun a s => ((merged x X).last a s.2).via (Library.Programs.through (back x ρ₀))) (l' := fun a s => ((merged x X).last a s.1).via (Library.Programs.through (back x ρ₀)))
    (Hop.leaves_bind (leaves_via H.first) fun _ => id) (over_keeps H) (flat_even H lay t) (fun _ _ => rfl) D
  refine (Even.of_eq ?_).trans (this.trans (.of_eq ?_))
  · simp only [after, map_eq, seq_eq, _root_.Cost.via_bind, bind_bind, Prog.bind, Prog.via, Library.Programs.via_serve]
  · rw [← f]
    refine Eq.symm ((_root_.Cost.via_bind _ _ _).trans (congrArg _ (funext fun y => (_root_.Cost.via_bind _ _ _).trans ?_)))
    exact (congrArg (Prog.bind · _) (Library.Programs.via_serve ..)).trans (congrArg _ (funext fun r => l _ _))
theorem spots : ∃ F : Finset Piece, (F.card : ℝ≥0∞) ≤ (2 ^ 256 * 30 : ℕ) ∧ ∀ p ∉ F, fullLaw x p = p.law x.L := by
  have (U : Finset Wide.Spot) (c : U.card = 2 ^ 256 * 30) (m : ∀ q, q ∈ U) :
      ∃ F : Finset Piece, (F.card : ℝ≥0∞) ≤ (2 ^ 256 * 30 : ℕ) ∧ ∀ p ∉ F, fullLaw x p = p.law x.L := by
    refine ⟨U.image fun p => .xof (spot p), Nat.cast_le.2 (Finset.card_image_le.trans c.le), fun p c => ?_⟩
    rcases p with y | y | k | ⟨k, n⟩
    · rfl
    · rw [fullLaw, if_neg fun ⟨q, e⟩ => c (Finset.mem_image.2 ⟨q, m q, congrArg _ e⟩)]; rfl
    all_goals rfl
  exact this _ (Finset.card_univ.trans card_spot) Finset.mem_univ
theorem core [_root_.Cost.Data Q'] [∀ z, _root_.Cost.Data (R' z)] (row : x.ρ ∈ Rime.rows) {X₁ : Chain x I' R' α'} {m g S P} (maps : Maps X₁ (merged x X) m g)
    (sp : Spares ((front x).comp X₁) (Sum.elim All P)) (laid : Laid x ρ₀ spare S P X₁.ν g) (n : ¬ S 0) (H : Ready x X at₀ ρ₀ A i Inv)
    {lay} (hl : lay i = layAt A ρ₀) (D b) :
    Close b (1 / 2 ^ 1100) (((front x).comp X₁).run D i) ((flat' x X lay (fat x X at₀)).run D i) := fun σ h s _ φ u => by
  obtain ⟨r, U, parts, twin⟩ := laid.parts n
  have nil : Sound (fineLaw x) fun _ => none := fun _ _ m => by cases m
  rw [run_eq, run_eq, avg_aside, avg_aside]
  change mean _ h φ _ _ s ≤ mean _ h φ (.draw (lay i) (after X lay at₀ D i)) _ s + _
  have e₁ := mean_fresh (h := h) (φ := φ) parts (sp.whole D i) (fun _ _ _ _ => rfl) s
  have e₂ := (twinOn (ν := fineLaw x) (r := join (frontBack x) r) (r' := join (frontBack x) fun z => (g z).via (back x ρ₀)) (P := Sum.elim All P)
    (fun F => fun | .inl z, _ => by rcases z with _ | _ | _ <;> exact ⟨_, rfl, rfl⟩ | .inr z, p => twin F z p) _ (sp.whole D i)).mean (h := h) (φ := φ) (s := s) nil
  have e₃ : (whole ((front x).comp (merged x X)) D i).via (Library.Programs.through (join (frontBack x) (back x ρ₀))) =
      (whole ((front x).comp X₁) D i).via (Library.Programs.through (join (frontBack x) fun z => (g z).via (back x ρ₀))) := by
    rw [((Maps.refl (front x)).comp maps).whole, ← both_join]; exact through_through ..
  have e₄ := (Even.first (q := (keptAt x A ρ₀).via fun w => call (R := Two R' (FineV x)) (.inr w)) (fun F => by rw [valueBy_side, kept_worth]; nofun)
    fun P T₀ t => after_even H lay D fun F o => (valueBy_side F _).symm.trans (t F o)).mean (h := h) (φ := φ) (s := s) nil
  refine (e₁.trans (e₂.trans ((congrArg (mean _ h φ · _ s) e₃).symm.trans e₄.symm))).le.trans ?_
  have e₅ : ∀ y ∈ (lazyT (fineLaw x) (keptAt x A ρ₀) fun _ => none).support,
      mean (fineLaw x) h φ ((after X lay at₀ D i y.1).via (Library.Programs.through (back x ρ₀))) y.2 s = mean (fullLaw x) h φ (after X lay at₀ D i y.1) (fun _ => none) s :=
    fun y hy => (mean_fresh (back_parts x ρ₀ row) (Within.all _ fun | .inl _ => trivial | .inr _ => trivial)
      (fun p w _ c => (kept_only x ρ₀ A).off _ y hy w fun ⟨q, a, b⟩ => c.2 q a b) s).symm
  rw [mean_side, avg_same _ e₅, ← avg_map _ Prod.fst fun P => mean (fullLaw x) h φ (after X lay at₀ D i P) (fun _ => none) s, ← lazy_eq_map,
    mean_draw, hl]
  obtain ⟨F, c, d⟩ := spots (x := x)
  refine (avg_mono _ fun P _ => mean_near u (near_pieces x) _ F _ s fun p c _ => d p c).trans ?_
  rw [avg_add]
  refine (add_le_add (kept_near x ρ₀ A _ fun _ => mean_le_one u ..) (mul_le_mul_left c _)).trans ?_
  rw [add_assoc]
  exact add_le_add_right ((add_comm _ _).le.trans small) _
end Rime.Counted.Laws
