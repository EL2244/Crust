import Glaze.Game.Quantum.Databases.Proof.Run
import Quantum.Proof.Finite
/-! # From the true second oracle to two databases

Up to a small chance, the points that are read classically lie in a finite set. The oracle on this set is compressed,
which is exact, and the oracle on the other points is drawn whole. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Glaze.Game.Quantum.Databases.Proof
open Classical Common Matrix Function _root_.Quantum _root_.Quantum.Extract Induct Reset MeasureTheory
open scoped ENNReal
variable {C C' T Q X Y W α β σ : Type} {R : Q → Type} {S : Regs} (pick : X → Option C')

theorem shadow_outer (t : Tree S (Q ⊕ X) (Two R fun _ => W) α) (φ) : (outer pick t).shadow φ = (t.shadow φ).via (route pick) := by
  induction t generalizing φ with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b φ)
  | ask y k ih => exact (shadow_after _ _ _).trans (congrArg _ (funext fun r => ih r φ))
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun i => ih i _)
  | layer l f k ih =>
    rw [outer, shadow_layer, shadow_layer, Textbook.via_bind, every, every, Common.via_map, via_each]
    exact congrArg _ (funext fun v => ih _)
theorem skip_outer (t : Tree S (Q ⊕ X) (Two R fun _ => W) α) : skip (outer pick t) = outer pick t := by
  induction t with
  | ret a => rfl
  | draw p k ih => exact congrArg (Tree.draw p) (funext ih)
  | ask y k ih =>
    rcases y with y | x
    · exact congrArg (Tree.ask _) (funext ih)
    · simp only [outer, route]
      cases pick x <;> exact congrArg (Tree.ask _) (funext ih)
  | act m op k ih => exact congrArg (Tree.act m op) (funext ih)
  | layer l f k ih => exact congrArg (Tree.layer l _) ih
theorem slot_route {m : Q ⊕ X → Bool} {f : Prog (Q ⊕ X) (Two R fun _ => W) β} (h : Law.Plain m f 1) : Slot m 1 (f.via (route pick)) := by
  cases f with
  | ret v => exact .inr ⟨.ret v, trivial, rfl⟩
  | draw p k => exact h.elim
  | ask y k =>
    have : ∀ r, ∃ v, k r = .ret v := fun r => by
      have := h.2.2 r
      cases e : k r with
      | ret v => exact ⟨v, rfl⟩
      | draw p k => rw [e] at this; exact this.elim
      | ask y m => rw [e] at this; exact absurd this.2.1 (by simp)
    choose v hv using this
    obtain rfl : k = fun r => .ret (v r) := funext hv
    rcases y with y | x
    · exact .inr ⟨_, h, rfl⟩
    · simp only [Prog.via, route]
      cases pick x with
      | none => exact .inr ⟨_, h, rfl⟩
      | some c => exact .inl ⟨c, v, rfl⟩
theorem caps_outer {m : Q ⊕ X → Bool} {c} {t : Tree S (Q ⊕ X) (Two R fun _ => W) α} {q d n} (h : t.Caps c (Law.Plain m · 1) q d n) :
    (outer pick t).Caps (fun _ => false) (Slot m 1) q d 0 := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => exact caps_after_none fun r => ih r (h.2 r)
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i)⟩
  | layer l f k ih => exact ⟨fun x => slot_route pick (h.1 x), h.2.1, h.2.2.1, ih h.2.2.2⟩
theorem caps_noted {c ok} {t : Twofold S C T Y X W R α} {q d n} (h : t.Caps c ok q d n) (E H G) : (noted t E H G).Caps c ok q d n := by
  induction t generalizing q d n E H G with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) _ _ _
  | ask x k ih => rcases x with _ | _ | _ | _ <;> exact ⟨h.1, fun r => ih r (h.2 r) _ _ _⟩
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i) _ _ _⟩
  | layer l f k ih => exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 _ _ _⟩
/-- The host with the second oracle fixed to the table `g`. -/
def besides (host : (x : Q) → σ → PMF (R x × σ)) (g : X → W) : (y : Q ⊕ X) → σ → PMF (Two R (fun _ : X => W) y × σ)
  | .inl y, s => host y s
  | .inr x, s => .pure (g x, s)
theorem law_besides (host : (x : Q) → σ → PMF (R x × σ)) (g : X → W) (p : Prog (Q ⊕ X) (Two R fun _ => W) α) (s) :
    lawWith host (fixSide (V := fun _ => W) g p) s = lawWith (besides host g) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask y k ih =>
    rcases y with y | x
    · exact congrArg (host y s).bind (funext fun r => ih r.1 r.2)
    · exact (ih (g x) s).trans (PMF.pure_bind (g x, s) fun r => lawWith (besides host g) (k r.1) r.2).symm
variable [Fintype W] [Inhabited W]
section
variable [Fintype C'] [LinearOrder C'] {pick}
/-- One oracle on all points is an oracle on the named cells beside an oracle on the other points. -/
theorem aside_real {e : C' → X} (he : ∀ x c, pick x = some c → e c = x) (t : Tree S (Q ⊕ X) (Two R fun _ => W) α) (φ) :
    Alike (aside (fun _ => unif W) (real (outer pick t) φ)) (aside (fun _ => unif W) (t.shadow φ)) := by
  rw [real, aside_aside, shadow_outer, via_via, Common.serve_via]
  have e₀ : (fun x => (pick x).elim none fun _ => none) = fun _ : X => (none : Option W) := funext fun x => by cases pick x <;> rfl
  conv_rhs => rw [aside, ← e₀]
  refine alike_sim_fst (h' := keeps fun _ : X => unif W)
    (fun (u : Tab (fun _ : C' => W) × Tab fun _ : X => W) x => (pick x).elim (u.2 x) u.1) (fun y u => ?_) _ (fun _ => none, fun _ => none)
  obtain ⟨T₁, T⟩ := u
  rcases y with y | x
  · exact .refl _
  · cases p : pick x with
    | none =>
      simp only [route, p, Option.elim, call, Prog.via, Prog.serve, Law.nest, keeps, Law.map_eq, Prog.bind]
      cases T x with
      | some v => exact .refl _
      | none =>
        refine .draw _ fun v _ => alike_of_eq (congrArg (fun T => Prog.ret (v, T)) (funext fun y => ?_))
        by_cases h : y = x
        · subst h; simp [p]
        · simp only [update_of_ne h]
    | some c =>
      simp only [route, p, Option.elim, call, Prog.via, Prog.serve, Law.nest, keeps, Law.map_eq, Prog.bind]
      cases T₁ c with
      | some v => exact .refl _
      | none =>
        refine .draw _ fun v _ => alike_of_eq (congrArg (fun T => Prog.ret (v, T)) (funext fun y => ?_))
        by_cases h : y = x
        · subst h; simp [p]
        · rw [update_of_ne h]
          cases p' : pick y with
          | none => rfl
          | some c' =>
            have n : c' ≠ c := fun i => h ((he _ _ p').symm.trans ((congrArg e i).trans (he _ _ p)))
            dsimp only
            convert update_of_ne n (some v) T₁
end
theorem cut_le (t : Tree S (Q ⊕ X) (Two R fun _ => W) β) (φ) {o : Q → Bool} {host : (x : Q) → σ → PMF (R x × σ)} (still : Still o host) (s)
    (bad : β → Prop) (pts : β → List (X × W)) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ n (pick : X → Option (Fin n)) (e : Fin n → X), (∀ x c, pick x = some c → e c = x) →
      ∀ host', Still (Sum.elim o fun _ : X => true) host' →
      chance host' s (fun r => bad r.1 ∧ ∀ g ∈ pts r.1, pick g.1 ≠ none) (real (outer pick t) φ) ≤ x) :
    chance host s (fun r => bad r.1) (aside (fun _ => unif W) (t.shadow φ)) ≤ x := by
  rw [Extract.chance, Textbook.pr_eq]
  refine ENNReal.toReal_le_of_le_ofReal hx (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_)
  obtain ⟨A, hA⟩ := small_tail (lawWith host (aside (fun _ => unif W) (t.shadow φ)) s) (η := η) (by exact_mod_cast hη)
  let F : Finset X := A.biUnion fun r => ((pts r.1).map Prod.fst).toFinset
  let pick (x : X) : Option (Fin F.card) := if h : x ∈ F then some (F.equivFin ⟨x, h⟩) else none
  have he (x c) (k : pick x = some c) : (F.equivFin.symm c).1 = x := by
    simp only [pick] at k
    split_ifs at k
    cases k; simp
  let V (r : β × σ) : Prop := bad r.1 ∧ ∀ g ∈ pts r.1, pick g.1 ≠ none
  have a : avg (lawWith host (aside (fun _ => unif W) (t.shadow φ)) s) (Textbook.ind V) ≤ .ofReal x := by
    rw [← (aside_real he t φ).lawWith_eq host s, aside_eq_low]
    refine (mean_low _ host _ _ s _).trans_le ((lintegral_mono fun g => ?_).trans (by simp : ∫⁻ _, ENNReal.ofReal x ∂_ ≤ _))
    have := h _ pick _ he (besides host (laid _ (fun _ => none) g)) (by
      rintro (y | y) u k
      exacts [still y u k, ⟨_, rfl⟩])
    rw [Extract.chance, Textbook.pr_eq, ← law_besides] at this
    exact (ENNReal.ofReal_toReal (Textbook.avg_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal this)
  refine le_trans ?_ (add_le_add a hA)
  rw [avg, avg, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  by_cases k : r ∈ A
  · refine le_add_right (Common.ind_mono (p' := V r) fun b => ⟨b, fun g hg => ?_⟩)
    have : g.1 ∈ F := Finset.mem_biUnion.2 ⟨r, k, by simpa using ⟨g.2, hg⟩⟩
    simp [pick, this]
  · rw [if_neg k]; exact le_add_left (Textbook.ind_le _ _)
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
theorem fst_noted (mark : C → Y → T) (t : Twofold S C T Y X W R α) (E H G L) (φ : (regs S C Y).Basis → ℂ) :
    Prod.fst <$> (compress mark (noted t E H G) L).shadow φ = (compress mark t L).shadow φ := by
  induction t generalizing E H G L φ with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b E H G L φ)
  | ask x k ih =>
    rcases x with c | τ | x | x
    · exact congrArg (Prog.draw _) (funext fun i => ih _ _ _ _ _ _)
    · exact congrArg (Prog.draw _) (funext fun i => ih _ _ _ _ _ _)
    · exact congrArg (Prog.ask _) (funext fun r => ih r E H G L φ)
    · exact congrArg (Prog.ask _) (funext fun r => ih r E H _ L φ)
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun i => ih i E H G L _)
  | layer l f k ih =>
    refine congrArg (Prog.draw _) (funext fun i => ?_)
    exact (Law.bind_assoc _ _ _).trans (congrArg (Prog.bind _) (funext fun v => ih E H G L _))
theorem aside_fst {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) (α × β)) :
    aside ν (Prod.fst <$> p) = Prod.fst <$> aside ν p := by
  rw [aside, aside, Common.serve_map, Functor.map_map, Functor.map_map]
theorem rarely_holds : Rarely := by
  intro C T Q X Y W α σ R S _ _ _ _ _ _ _ mark t ψ o q d h₁ h₂ l B U ρ ε host s bad m one fits c3 still g ends p x
  have main (J : Finset Bool) (hJ : true ∈ J) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (seen : ∀ n (e : Fin n → X) E L c (φ : (Nested S C Y (Fin n) W).Basis → ℂ), √(∑ v, weight B U e J E (insert c L) (look L c v *ᵥ φ)) ≤
        √(weight B U e J E L φ + a * mass φ) + b * √(mass φ)) : p ≤ (√(h₂ * a) + (√J.card * x + h₂ * b)) ^ 2 := by
    have e₁ : p = chance host s (fun r => bad r.1.1) (aside (fun _ => unif W) ((compress mark (noted t [] [] []) ∅).shadow (empty ψ))) := by
      simp only [p, simulated]
      rw [← fst_noted mark t [] [] [], aside_fst, chance_map]
    rw [e₁]
    refine cut_le (compress mark (noted t [] [] []) ∅) _ still s (fun r => bad r.1) (·.2.2.2) (sq_nonneg _) fun n pick e he host' still' => ?_
    have c := caps_outer pick (caps_compress mark (c := fun _ => false) ∅ (n := 0)
      (caps_unmark (fun x => by cases x <;> rfl) (caps_noted fits.1 [] [] [])))
    have one' : mass (empty (C := C) (Y := Y) ψ) = 1 := (mass_empty ψ).trans one
    rw [Extract.chance, exact _ _ _ _ _ _ _ _ (fun _ _ => ()) _ _ _ _ _ _ host' s one' c still', skip_outer, ← Extract.chance,
      simulated_form stays _ still' c one']
    have := rarely_run host' g he hJ ha hb (seen n e) (Induct.value host') bad t ∅ ∅ [] [] [] [] (empty (empty ψ)) s
      (caps_mark fits.1 (fun x => by cases x <;> rfl) rfl) (caps_mark fits.2 (fun x => by cases x <;> rfl) rfl) c3 ends (m := 0) (m' := 0)
      (fun D => ⟨fun z hz => (sparse C T Q Y R S 0 0 ∅).1 ψ z fun k => hz (by rw [row, empty, own_mk, k, ite_self]), fun _ hv => nomatch hv⟩)
      ((sparse _ Unit Q W R _ 0 0 ∅).1 _) (fun _ hv => nomatch hv) (fun _ hv => nomatch hv) (by omega) (by omega) (by simp)
    have zero : weight B U e J [] ∅ (empty (empty ψ) : (Nested S C Y (Fin n) W).Basis → ℂ) = 0 := Finset.sum_eq_zero fun b _ =>
      mass_eq_zero.2 (funext fun z => by
        rw [pk, empty, empty]
        split_ifs with k₁ k₂ k₃
        · rw [k₂, k₃] at k₁
          rcases k₁ with k | ⟨_, _, k, _⟩
          exacts [(g.start k).elim, nomatch k]
        all_goals rfl)
    rw [zero, mass_empty, one', zero_add, mul_one, Real.sqrt_one, mul_one] at this
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) this
  have hε := g.signs.2
  refine ⟨(main {true} (by simp) le_rfl (b := 3 * √ε) (by positivity) fun n e E L c φ => weight_read g c).trans_eq ?_,
    (main .univ (by simp) (a := 5 * ε) (by positivity) le_rfl fun n e E L c φ => weight_squares g c).trans_eq ?_⟩
  · simp; ring
  · rw [show (h₂ : ℝ) * (5 * ε) = 5 * h₂ * ε by ring]; simp; ring
end Glaze.Game.Quantum.Databases.Proof
