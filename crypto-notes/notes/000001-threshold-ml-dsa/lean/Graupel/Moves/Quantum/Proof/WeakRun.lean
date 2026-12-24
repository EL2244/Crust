import Common.Tools.Coupled
import Quantum.Proof.BaseServe
import Quantum.Weak.Statement
/-! # Runs with weak tests as values in a world, and tests that are read above a host -/
noncomputable section
namespace Adaptive.Tables.Above
open Classical Common Quantum Quantum.Puncture Matrix
open Quantum.Weak (trial weak)
open scoped ENNReal
variable {Q C Z α β ω ω' σ τ υ ε : Type} {R : Q → Type} {RC : C → Type} {V : Z → Type} {S : Regs}

/-- A test that cannot find leaves the vector as it is. -/
theorem born_quiet {w : ℝ} {P : S.Basis → Prop} (h : w = 1 ∨ ∀ z, ¬ P z) (ψ) :
    born (m := 1) (trial w P) ψ = .pure 0 ∧ trial w P 0 *ᵥ ψ = ψ := by
  have a : trial w P 0 = 1 := by
    rw [trial, ← diagonal_one]; congr 1; funext z; rcases h with rfl | h <;> simp [*]
  have b : trial w P 1 = 0 := by
    rw [trial, ← diagonal_zero]; congr 1; funext z; rcases h with rfl | h <;> simp [*]
  refine ⟨?_, by rw [a, one_mulVec]⟩
  unfold born
  dsimp only
  split
  · rename_i e
    have z : ENNReal.ofReal (mass (trial w P 1 *ᵥ ψ) / mass ψ) = 0 := by simp [b, mass]
    rw [Fin.sum_univ_two, z, add_zero] at e
    ext o
    fin_cases o
    · simpa using e
    · simpa using z
  · rfl
section
variable (W : (x : Q) → ω → PMF (R x × ω)) (hit : ω → Q → Prop) (w : ℝ) (fin : α → ω → ℝ≥0∞) (c₀ c₁ : ℝ≥0∞)
/-- The value of a run in the world W with tests at the pass w. A classical find is worth c₀, and a find in a layer c₁. -/
def worth : Tree S Q R α → (S.Basis → ℂ) → ω → ℝ≥0∞
  | .ret a, _, s => fin a s
  | .draw p k, ψ, s => mean p fun b => worth (k b) ψ s
  | .ask x k, ψ, s => if hit s x then c₀ else mean (W x s) fun r => worth (k r.1) ψ r.2
  | .act _ op k, ψ, s => mean (born op ψ) fun o => worth (k o) (op o *ᵥ ψ) s
  | .layer l f k, ψ, s => mean (born (m := 1) (trial w (Meets (hit s) l f)) ψ) fun o => if o = 0 then
      mean (lawWith W (every f) s) fun r => worth k (shift l r.1 (trial w (Meets (hit s) l f) 0 *ᵥ ψ)) r.2 else c₁
variable {W hit w fin c₀ c₁}
theorem worth_le_one (a : ∀ b s, fin b s ≤ 1) (a₀ : c₀ ≤ 1) (a₁ : c₁ ≤ 1) (t : Tree S Q R α) (ψ s) : worth W hit w fin c₀ c₁ t ψ s ≤ 1 := by
  induction t generalizing ψ s with
  | ret => exact a ..
  | draw p k ih => exact mean_le_one _ fun _ => ih ..
  | ask x k ih => unfold worth; split; exacts [a₀, mean_le_one _ fun _ => ih ..]
  | act m op k ih => exact mean_le_one _ fun _ => ih ..
  | layer l f k ih => exact mean_le_one _ fun _ => by split; exacts [mean_le_one _ fun _ => ih .., a₁]
/-- On states that no call leaves, with no test and one value at the end, the run has this value. -/
theorem settled {I : ω → Prop} {c} (keeps : ∀ x s, I s → ∀ r ∈ (W x s).support, I r.2) (quiet : ∀ s x, I s → ¬ hit s x)
    (last : ∀ a s, I s → fin a s = c) (t : Tree S Q R α) (ψ s) (i : I s) : worth W hit w fin c₀ c₁ t ψ s = c := by
  have one {γ : Type} (p : PMF γ) {f : γ → ℝ≥0∞} (h : ∀ b ∈ p.support, f b = c) : mean p f = c :=
    le_antisymm (mean_le _ fun b m => (h b m).le) (le_mean _ fun b m => (h b m).ge)
  induction t generalizing ψ s with
  | ret => exact last _ _ i
  | draw p k ih => exact one _ fun _ _ => ih _ _ _ i
  | ask x k ih => rw [worth, if_neg (quiet s x i)]; exact one _ fun r m => ih _ _ _ (keeps x s i r m)
  | act m op k ih => exact one _ fun _ _ => ih _ _ _ i
  | layer l f k ih =>
    rw [worth, (born_quiet (.inr fun _ ⟨_, _, x, _, _, h⟩ => quiet s x i h) ψ).1, mean_pure, if_pos rfl]
    exact one _ fun r m => ih _ _ (lawWith_inv keeps _ i r m)
variable {W' : (x : Q) → ω' → PMF (R x × ω')} {hit' : ω' → Q → Prop} {fin' : α → ω' → ℝ≥0∞} {c₀' c₁' : ℝ≥0∞} {o : Q → Bool}
/-- **Two tested runs side by side.** The tests agree in layers, and each call keeps the relation or decides the comparison. -/
theorem worth_le {Rel : ω → ω' → Prop} {Low : ω → Prop} {High : ω' → Prop} (a : ∀ b s, fin b s ≤ 1) (a₀ : c₀ ≤ 1) (a₁ : c₁ ≤ 1)
    (low : ∀ (t : Tree S Q R α) ψ s, Low s → worth W hit w fin c₀ c₁ t ψ s = 0)
    (high : ∀ (t : Tree S Q R α) ψ s, High s → worth W' hit' w fin' c₀' c₁' t ψ s = 1)
    (last : ∀ b s s', Rel s s' → fin b s ≤ fin' b s') (found : c₁ ≤ c₁')
    (asks : ∀ x s s', Rel s s' → (hit s x ∧ (c₀ = 0 ∨ hit' s' x ∧ c₀ ≤ c₀')) ∨ (hit' s' x ∧ c₀' = 1) ∨ ¬ hit s x ∧ ¬ hit' s' x ∧
      Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2 ∨ Low r.2 ∨ High r'.2) 1 0 (W x s) (W' x s'))
    (tests : ∀ s s', Rel s s' → w = 1 ∨ ∀ x, o x → (hit s x ↔ hit' s' x))
    (looks : ∀ x s s', o x → Rel s s' → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (W x s) (W' x s'))
    {t : Tree S Q R α} {m q d n} (ht : t.Caps m (Law.Plain o · 1) q d n) (ψ) {s s'} (r : Rel s s') :
    worth W hit w fin c₀ c₁ t ψ s ≤ worth W' hit' w fin' c₀' c₁' t ψ s' := by
  have top := worth_le_one (S := S) (W := W) (hit := hit) (w := w) a a₀ a₁
  have use {A B : Type} {X p p'} (c : Coupled X 1 0 p p') {f : A → ℝ≥0∞} {g : B → ℝ≥0∞} (f1 : ∀ y, f y ≤ 1) (h : ∀ y z, X y z → f y ≤ g z) :
      mean p f ≤ mean p' g := by simpa using c f g f1 h
  have bind {A B A' B' : Type} {X : A → B → Prop} {X' : A' → B' → Prop} {p p' f f'} (c : Coupled X 1 0 p p')
      (c' : ∀ a b, X a b → Coupled X' 1 0 (f a) (f' b)) : Coupled X' 1 0 (p.bind f) (p'.bind f') := by simpa using c.bind c'
  have plain {γ : Type} {p : Prog Q R γ} {j} (u : Law.Plain o p j) : ∀ {s s'}, Rel s s' →
      Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (lawWith W p s) (lawWith W' p s') := by
    induction p generalizing j with
    | ret => exact fun r => .pure ⟨rfl, r⟩
    | draw => exact u.elim
    | ask x k ih => exact fun r => bind (looks x _ _ u.1 r) fun ⟨y, _⟩ ⟨_, _⟩ ⟨e, r⟩ => by cases e; exact ih y (u.2.2 y) r
  have all {N} {g : Fin N → Prog Q R S.V} (u : ∀ i, Law.Plain o (g i) 1) : ∀ {s s'}, Rel s s' →
      Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (lawWith W (each N g) s) (lawWith W' (each N g) s') := by
    induction N with
    | zero => exact fun r => .pure ⟨rfl, r⟩
    | succ N ih =>
      intro s s' r
      simp only [each, lawWith_seq]
      refine bind (plain (u 0) r) fun ⟨y, _⟩ ⟨_, _⟩ ⟨e, r⟩ => bind (ih (fun i => u i.succ) r) fun ⟨z, _⟩ ⟨_, _⟩ ⟨e', r⟩ => ?_
      cases e; cases e'; exact .pure ⟨rfl, r⟩
  induction t generalizing ψ s s' q d n with
  | ret => exact last _ _ _ r
  | draw p k ih => exact mean_mono _ fun b m => ih b (ht b m) ψ r
  | ask x k ih =>
    rcases asks x s s' r with ⟨h, e | ⟨h', e⟩⟩ | ⟨h', e⟩ | ⟨h, h', c⟩
    · rw [worth, if_pos h, e]; exact zero_le
    · rwa [worth, worth, if_pos h, if_pos h']
    · exact (top ..).trans_eq (by rw [worth, if_pos h', e])
    · rw [worth, worth, if_neg h, if_neg h']
      refine use c (fun _ => top ..) ?_
      rintro ⟨y, u⟩ ⟨_, u'⟩ (⟨rfl, r⟩ | l | l)
      exacts [ih y (ht.2 y) ψ r, (low _ _ _ l).le.trans zero_le, (top ..).trans (high _ _ _ l).ge]
  | act m op k ih => exact mean_mono _ fun i _ => ih i (ht.2 i) _ r
  | layer l f k ih =>
    have step (φ) : mean (lawWith W (every f) s) (fun y => worth W hit w fin c₀ c₁ k (shift l y.1 φ) y.2) ≤
        mean (lawWith W' (every f) s') fun y => worth W' hit' w fin' c₀' c₁' k (shift l y.1 φ) y.2 := by
      rw [every, mean_lawWith_map, mean_lawWith_map]
      exact use (all (fun _ => ht.1 _) r) (fun _ => top ..) fun ⟨_, _⟩ ⟨_, _⟩ ⟨e, r⟩ => by cases e; exact ih ht.2.2.2 _ r
    rw [worth, worth]
    rcases tests s s' r with e | e
    · simp only [born_quiet (.inl e), mean_pure, if_true]; exact step ψ
    · have : Meets (hit s) l f = Meets (hit' s') l f := funext fun z => propext (exists_congr fun u => and_congr_right fun _ =>
        exists_congr fun x => exists_congr fun g => and_congr_right fun i => e x (i ▸ ht.1 (z.1 u)).1)
      rw [this]
      exact mean_mono _ fun i _ => by split; exacts [step _, found]
end

/-! ## Tested trees -/
variable (G : (z : Z) → ε → PMF (V z × ε))
theorem mean_every {h : (x : Q) → σ → Prog Z V (R x × σ)} {f : S.X → Prog Q R S.V} (a : ∀ x, Stays h (f x)) (s e) (φ : _ → ℝ≥0∞) :
    mean (lawWith (under G h) (every f) (s, e)) φ = mean (lawWith G (every fun x => Prod.fst <$> (f x).serve h s) e) fun r => φ (r.1, s, r.2) := by
  have := mean_lawWith_serve G h (every f) s e fun r => φ (r.1.1, r.1.2, r.2)
  rwa [serve_every a, mean_lawWith_map, eq_comm] at this
theorem worth_weak {h : (x : Q) → σ → Prog Z V (R x × σ)} (fin : α → σ → β) (hit : σ → Q → Prop) (w) (φ : Verdict β → ℝ≥0∞)
    {t : Tree S Q R α} {m ok q d n} (ht : t.Caps m ok q d n) (a : ∀ f, ok f → Stays h f) (ψ s e) :
    mean (lawWith G ((weak h (fun b s => .ret (fin b s)) hit (fun _ _ => False) w t s).shadow ψ) e) (fun r => φ r.1) =
      worth (under G h) (fun u => hit u.1) w (fun b u => φ (.done (fin b u.1))) (φ (.found false)) (φ (.found true)) t ψ (s, e) := by
  induction t generalizing ψ s e q d n with
  | ret => exact mean_pure ..
  | draw p k ih => exact (mean_bind ..).trans (le_antisymm (mean_mono _ fun b m => (ih b (ht b m) ..).le) (mean_mono _ fun b m => (ih b (ht b m) ..).ge))
  | ask x k ih =>
    simp only [weak, worth]
    split_ifs
    · exact mean_pure ..
    · contradiction
    · rw [shadow_after, ← bind_eq, mean_lawWith_seq, under, mean_map]
      exact congrArg _ (funext fun r => ih _ (ht.2 _) ..)
  | act m op k ih => exact (mean_bind ..).trans (congrArg _ (funext fun i => ih i (ht.2 i) ..))
  | layer l f k ih =>
    refine (mean_bind ..).trans (congrArg _ (funext fun i => ?_))
    match i with
    | 0 =>
      rw [if_pos rfl, mean_every G fun x => a _ (ht.1 x)]
      exact (mean_lawWith_seq ..).trans (congrArg _ (funext fun r => ih ht.2.2.2 ..))
    | 1 => exact mean_pure ..

/-! ## Tests above a host -/
variable (low : (x : Q) → τ → Prog C RC (R x × τ)) (H H' : (c : C) → υ → Prog Z V (RC c × υ)) (hit : υ → C → Prop) (o : Q → Bool)
/-- The host H', which notes a call in the set. -/
def flagged (c : C) (s : υ × Prop) : Prog Z V (RC c × υ × Prop) := (fun r => (r.1, r.2, s.2 ∨ hit s.1 c)) <$> H' c s.1
/-- The host low over it. An oracle call is answered over the host that look chooses, and keeps the state. -/
def raised (look : τ × υ × Prop → (c : C) → υ → Prog Z V (RC c × υ)) (x : Q) (s : τ × υ × Prop) : Prog Z V (R x × τ × υ × Prop) :=
  if o x then (·, s) <$> (Prod.fst <$> (Prod.fst <$> low x s.1).serve (look s) s.2.1) else Law.nest low (flagged H' hit) x s
/-- The oracle call reads a point of the set, and no call was noted. -/
def aims (s : τ × υ × Prop) (x : Q) : Prop := o x ∧ ¬ s.2.2 ∧ Asks (hit s.2.1) (low x s.1)
variable {H' hit}
theorem stays_flagged (p : Prog C RC α) {s : υ × Prop} (f : s.2) (e) : ∀ r ∈ (lawWith G (p.serve (flagged H' hit) s) e).support, r.1.2.2 :=
  lawWith_serve_inv (Inv := fun (s : υ × Prop) _ => s.2) (fun _ _ _ f _ m => let ⟨_, _, e⟩ := mem_lawWith_map.1 m; e ▸ .inl f) p f
theorem mean_flagged (p : Prog C RC α) (u) {f : Prop} (i : f) (e) (c : ℝ≥0∞) (g : _ → ℝ≥0∞) :
    mean (lawWith G (p.serve (flagged H' hit) (u, f)) e) (fun r => if r.1.2.2 then c else g r) = c :=
  le_antisymm (mean_le _ fun r m => (if_pos (stays_flagged G p (s := (u, f)) i e r m)).le)
    (le_mean _ fun r m => (if_pos (stays_flagged G p (s := (u, f)) i e r m)).ge)
theorem unflag (p : Prog C RC α) (s : υ × Prop) : (fun r => (r.1, r.2.1)) <$> p.serve (flagged H' hit) s = p.serve H' s.1 :=
  serve_abs Prod.fst (fun _ _ => (Functor.map_map ..).trans (id_map _)) p s
theorem stays_raised {look} (x) (s : (τ × υ × Prop) × ε) (f : s.1.2.2) : ∀ r ∈ (under G (raised low H' hit o look) x s).support, r.2.1.2.2 := by
  intro r m
  obtain ⟨y, i, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  unfold raised at i
  split at i <;> obtain ⟨z, j, rfl⟩ := mem_lawWith_map.1 i
  exacts [f, stays_flagged G _ f _ z j]
variable {low H o} {o' : C → Bool} {o'' : Z → Bool} {j : ℕ}
theorem pointwise_raised {look} (a : Law.Pointwise o o' 1 low) (b : ∀ s, Law.Pointwise o' o'' 1 (look s)) :
    Law.Pointwise o o'' 1 (raised low H' hit o look) := fun x s u => by
  obtain ⟨g, i, e⟩ := a x s.1 u
  exact ⟨_, plain_served (j := 1) (b s) ((plain_map _).2 (e ▸ (plain_map _).2 i)) _, if_pos u⟩
variable (agree : ∀ u c, ¬ hit u c → H' c u = H c u) {w : ℝ} {φ : β → ℝ≥0∞} {c₀ c₁ : ℝ≥0∞}
include agree
theorem worth_after (p : Prog C RC α) (k : α → Tree S C RC β) (ψ u) {f : Prop} (n : ¬ f) (e) :
    worth (under G H) (fun s => hit s.1) w (fun b _ => φ b) c₀ c₁ (after p k) ψ (u, e) =
      mean (lawWith G (p.serve (flagged H' hit) (u, f)) e) fun r =>
        if r.1.2.2 then c₀ else worth (under G H) (fun s => hit s.1) w (fun b _ => φ b) c₀ c₁ (k r.1.1) ψ (r.1.2.1, r.2) := by
  induction p generalizing u f e with
  | ret => exact Eq.symm ((mean_pure ..).trans (if_neg n))
  | draw q g ih => exact (congrArg _ (funext fun b => ih b u n e)).trans (mean_bind ..).symm
  | ask c g ih =>
    rw [after_ask, worth, Prog.ask_eq, serve_seq, serve_call, mean_lawWith_seq, flagged, mean_lawWith_map]
    split
    · rename_i h
      simp only [mean_flagged G _ _ (Or.inr h), mean_const]
    · rename_i h
      rw [under, mean_map, agree u c h]
      exact congrArg _ (funext fun r => ih _ _ (not_or.2 ⟨n, h⟩) _)
/-- **The tests may be read above the host low.** A noted call counts as a classical find. -/
theorem worth_raised (a : Law.Pointwise o o' 1 low) (b : Law.Pointwise o' o'' 1 H) (out : α → τ → β) {t : Tree S Q R α} {m q d n}
    (ht : t.Caps m (Law.Plain o · 1) q d n) (ψ) (s : τ × υ × Prop) (f : ¬ s.2.2) (e) :
    worth (under G H) (fun s => hit s.1) w (fun b _ => φ b) c₀ c₁ (t.serve low (fun a s => .ret (out a s)) s.1) ψ (s.2.1, e) =
      worth (under G (raised low H' hit o fun _ => H)) (fun s => aims low hit o s.1) w (fun a s => if s.1.2.2 then c₀ else φ (out a s.1.1))
        c₀ c₁ t ψ (s, e) := by
  induction t generalizing ψ s e q d n with
  | ret => exact (if_neg f).symm
  | draw p k ih => exact le_antisymm (mean_mono _ fun b m => (ih b (ht b m) _ _ f _).le) (mean_mono _ fun b m => (ih b (ht b m) _ _ f _).ge)
  | ask x k ih =>
    obtain ⟨s, u, f'⟩ := s
    rw [Tree.serve, worth_after G agree _ _ _ _ f, worth]
    split
    · obtain ⟨-, -, c, g, i, h⟩ := ‹aims ..›
      rw [i, Prog.ask_eq, serve_seq, serve_call, mean_lawWith_seq, flagged, mean_lawWith_map]
      simp only [mean_flagged G _ _ (Or.inr h), mean_const]
    rename_i h
    have : raised low H' hit o (fun _ => H) x (s, u, f') = Law.nest low (flagged H' hit) x (s, u, f') := by
      unfold raised
      split
      swap; · rfl
      rename_i i
      obtain ⟨g, p, e⟩ := a x s i
      simp only [Law.nest, e]
      rcases g with _ | _ | ⟨c, g⟩
      · rfl
      · exact p.elim
      have h' : ¬ hit u c := fun z => h ⟨i, f, c, _, e, z⟩
      obtain ⟨g', -, e'⟩ := b c u p.1
      have : ∀ r, ∃ y, g r = .ret y := fun r => by
        have := p.2.2 r
        cases e : g r <;> rw [e] at this
        exacts [⟨_, rfl⟩, this.elim, absurd this.2.1 (by simp)]
      choose y hy using this
      rw [funext hy]
      change _ <$> _ <$> (H c u).bind _ = _ <$> (flagged H' hit c (u, f')).bind _
      rw [flagged, agree u c h', e', show (f' ∨ hit u c) = f' by simp [h']]
      simp only [← bind_eq, _root_.map_bind, bind_map_left]; rfl
    rw [under, mean_map, this, Law.nest, mean_lawWith_map]
    refine congrArg _ (funext fun r => ?_)
    split
    · rename_i z
      exact (settled (I := fun s : (τ × υ × Prop) × ε => s.1.2.2) (stays_raised G low o) (fun _ _ i z => z.2.1 i) (fun _ _ i => if_pos i) _ _ _ z).symm
    · exact ih _ (ht.2 _) ψ (r.1.1.2, r.1.2) ‹_› _
  | act m op k ih => exact congrArg _ (funext fun i => ih i (ht.2 i) _ _ f _)
  | layer l g k ih =>
    have one (x) : (∃ y, g x = .ret y) ∨ ∃ y, o y ∧ ∃ v : R y → S.V, g x = .ask y fun r => .ret (v r) := by
      have p := ht.1 x
      rcases e : g x with _ | _ | ⟨y, g'⟩ <;> rw [e] at p
      · exact .inl ⟨_, rfl⟩
      · exact p.elim
      have : ∀ r, ∃ y, g' r = .ret y := fun r => by
        have := p.2.2 r
        cases e : g' r <;> rw [e] at this
        exacts [⟨_, rfl⟩, this.elim, absurd this.2.1 (by simp)]
      choose v hv using this
      exact .inr ⟨y, p.1, v, congrArg _ (funext hv)⟩
    have tests : Meets (hit s.2.1) l (fun x => Prod.fst <$> (g x).serve low s.1) = Meets (aims low hit o s) l g := by
      refine funext fun z => propext (exists_congr fun u => and_congr_right fun _ => ?_)
      rcases one (z.1 u) with ⟨y, i⟩ | ⟨y, p, v, i⟩ <;> simp only [i]
      · exact iff_of_false (fun ⟨_, _, e, _⟩ => nomatch e) fun ⟨_, _, e, _⟩ => nomatch e
      refine Iff.trans ?_ (show Asks (hit s.2.1) (low y s.1) ↔ _ from ⟨fun h => ⟨y, _, rfl, p, f, h⟩, fun ⟨_, _, e, h⟩ => by cases e; exact h.2.2⟩)
      rw [Prog.serve]
      cases low y s.1
      iterate 2 exact iff_of_false (fun ⟨_, _, e, _⟩ => nomatch e) fun ⟨_, _, e, _⟩ => nomatch e
      exact ⟨fun ⟨_, _, e, h⟩ => by cases e; exact ⟨_, _, rfl, h⟩, fun ⟨_, _, e, h⟩ => by cases e; exact ⟨_, _, rfl, h⟩⟩
    have reads (x) : Prod.fst <$> (Prod.fst <$> (g x).serve low s.1).serve H s.2.1 = Prod.fst <$> (g x).serve (raised low H' hit o fun _ => H) s := by
      rcases one x with ⟨y, i⟩ | ⟨y, p, v, i⟩ <;> rw [i]
      · rfl
      simp only [Prog.serve, raised, if_pos p, ← bind_eq, _root_.map_bind, bind_map_left, serve_seq, Common.serve_map]
      rfl
    simp only [Tree.serve, worth, tests]
    refine congrArg _ (funext fun i => ?_)
    split
    swap; · rfl
    rw [mean_every G fun x => stays_plain b (plain_served a (ht.1 x) _), mean_every G fun x => stays_plain (pointwise_raised a fun _ => b) (ht.1 x)]
    simp only [reads]
    exact congrArg _ (funext fun r => ih ht.2.2.2 _ _ f _)
end Adaptive.Tables.Above
