-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyShowLay`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyShowLoop
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyView
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgDefs
import MoulinMajority.Adaptive.Counted.Proof.Code.RunPlan
import MoulinMajority.Counted.Proof.Programs.AlgDot
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}

abbrev Laid := Fp × List (Fp × Fp) × Fp
abbrev laidAs : _root_.Cost.Rep Laid := _root_.Cost.both fp (_root_.Cost.both (many (_root_.Cost.both fp fp) 127) fp)
def lay (V : Bool → Vals) (s : List Laid × ℕ × ℕ) (y : Relation Fp) : List Laid × ℕ × ℕ :=
  let z : Fp := (Claim.parts y).2.2.elim 0 fun b => (V b (if b then s.2.2 else s.2.1)).1
  ((z, (Claim.parts y).1, (Claim.parts y).2.1 - z) :: s.1, if (Claim.parts y).2.2 = some false then s.2.1 + 1 else s.2.1,
    if (Claim.parts y).2.2 = some true then s.2.2 + 1 else s.2.2)
def laidOf (f : Affine → Fp) (l : List (Relation Affine)) (p : Bool → ℕ) : List Laid :=
  List.zipWith (fun y z => (f z, y.pairs.map fun e => (f e.1, f e.2), f (y.v - z))) l (assign l p).1
theorem lay_assign (V : Bool → Vals) : ∀ (l : List (Relation Affine)) (p : Bool → ℕ) (s : List Laid),
    (l.map (Relation.map fun z => z fun b n => (V b n).1)).foldl (lay V) (s, p false, p true) =
      ((laidOf (fun z => z fun b n => (V b n).1) l p).reverse ++ s, (assign l p).2 false, (assign l p).2 true)
  | [], _, _ => rfl
  | y :: l, p, s => by
    have := lay_assign V l (fun b => if y.mask = some b then p b + 1 else p b)
    simp only [List.map_cons, List.foldl_cons, laidOf, assign, List.zipWith_cons_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] at this ⊢
    rw [← this]; congr 2
    rcases e : y.mask with _ | _ | _ <;> simp [lay, Claim.parts, Relation.map, e, cell]
theorem lay_le (V : Bool → Vals) : ∀ (l : List (Relation Fp)) (s : List Laid × ℕ × ℕ), (l.foldl (lay V) s).1.length = s.1.length + l.length ∧
    (l.foldl (lay V) s).2.1 ≤ s.2.1 + l.length ∧ (l.foldl (lay V) s).2.2 ≤ s.2.2 + l.length
  | [], _ => by simp
  | y :: l, s => by
    have := lay_le V l (lay V s y)
    have h : (lay V s y).1.length = s.1.length + 1 ∧ (lay V s y).2.1 ≤ s.2.1 + 1 ∧ (lay V s y).2.2 ≤ s.2.2 + 1 := by
      simp only [lay, List.length_cons]; refine ⟨trivial, ?_, ?_⟩ <;> split_ifs <;> omega
    simp only [List.foldl_cons, List.length_cons]; omega
scoped instance {y : Relation Fp} [h : Ev E v y claim c m] :
    Ev E v (Claim.parts y) (_root_.Cost.both (many (_root_.Cost.both fp fp) 127) (_root_.Cost.both fp (maybe (sized 2)))) c m := h.as fun _ => id
theorem layStep_made : Made 1000 fun g => ∀ E a (V : Bool → Vals) (s : List Laid × ℕ × ℕ) (y : Relation Fp) u₁ u₂ u₃, Has (sides vals) V u₁ →
    Has (_root_.Cost.both (many laidAs a) (_root_.Cost.both (sized 25) (sized 25))) s u₂ → Has claim y u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (lay V s y) (_root_.Cost.both (many laidAs (a + 1)) (_root_.Cost.both (sized 26) (sized 26))) g (5 * 2 ^ 10) := by
  apply Exists.intro; refine ⟨fun E a V s y u₁ u₂ u₃ _ _ _ => ?_, ?_⟩
  · have h1 := seekAs E (pair (pair u₁ u₂) u₃) ((Claim.parts y).2.2.elim (0 : Fp) fun b => (V b (if b then s.2.2 else s.2.1)).1) fp
    have h2 := fun z : Held fp => seekAs E (pair (pair (pair u₁ u₂) u₃) z.w) (z.a, (Claim.parts y).1, (Claim.parts y).2.1 - z.a) laidAs
    have h3 := fun z : Held fp => (((h2 z).two (seek E _ s.1)).as (e' := (z.a, (Claim.parts y).1, (Claim.parts y).2.1 - z.a) :: s.1)
      (r' := many laidAs (a + 1)) fun _ ⟨_, _, e, p, p'⟩ => e ▸ many.cons p p')
    have h4 := fun z : Held fp => ev_pair (h3 z) (seekAs E _ (if (Claim.parts y).2.2 = some false then s.2.1 + 1 else s.2.1,
      if (Claim.parts y).2.2 = some true then s.2.2 + 1 else s.2.2) (_root_.Cost.both (sized 26) (sized 26)))
    exact Ev.le (hold (fun z : Fp => ((z, (Claim.parts y).1, (Claim.parts y).2.1 - z) :: s.1,
      if (Claim.parts y).2.2 = some false then s.2.1 + 1 else s.2.1, if (Claim.parts y).2.2 = some true then s.2.2 + 1 else s.2.2)) h1 h4)
      (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem small25 {x : ℕ} (h : x ≤ 2 ^ 23) (u : sized b x w) : sized 25 x w := ⟨u.1, u.1 ▸ size_le_of_lt (d := 24) (by omega)⟩
theorem lay_made : Made 1200 fun g => ∀ E (V : Bool → Vals) (p : ℕ × ℕ) (l : List (Relation Fp)) u₁ u₂ u₃, sides vals V u₁ →
    _root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 22)) p u₂ → many claim (2 ^ 19) l u₃ →
    Ev E (pair (pair u₁ u₂) u₃) ((l.foldl (lay V) ([], p)).1.reverse, (l.foldl (lay V) ([], p)).2)
      (_root_.Cost.both (many laidAs (2 ^ 19)) (_root_.Cost.both (sized 25) (sized 25))) g (3 * 2 ^ 30) := by
  apply Exists.intro; refine ⟨fun E V p l u₁ u₂ u₃ h₁ h₂ h₃ => ?_, ?_⟩
  · have e1 := h₂.1.2; have e2 := h₂.2.2
    have h1 := (ev_snd (E := E) (v := pair u₁ u₂) h₃).walk (x := ()) (s₀ := fun _ t => t = pair (num 0) u₂) (c' := .pair (.num 0) (.comp .snd .fst))
      (m' := 5) (e := l.foldl (lay V) ([], p)) (s₁ := _root_.Cost.both (many laidAs (2 ^ 19)) (_root_.Cost.both (sized 25) (sized 25)))
      (c'' := .comp layStep_made.code (.pair (.pair (.comp .fst (.comp .fst (.comp .fst .fst))) (.comp .snd .fst)) .snd)) (m'' := 13 + 5 * 2 ^ 10 + 1)
      (fun d => _root_.Cost.both (many laidAs d.length) (_root_.Cost.both (sized 25) (sized 25)) (d.foldl (lay V) ([], p))) ⟨_, _, rfl, rfl, le_rfl⟩
      (fun _ e => e ▸ ⟨many_nil.2 rfl, small25 (by simp; omega) (upto_sized h₂.1), small25 (by simp; omega) (upto_sized h₂.2)⟩)
      (fun d y t e u s q q' => Ev.comp (e := ()) (r := fun _ t => t = pair (pair u₁ s) u) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e' => e' ▸
        (layStep_made.spec E _ V _ y _ _ _ ⟨h₁⟩ ⟨q'⟩ ⟨q⟩).as fun _ t => by
          have := lay_le V (d ++ [y]) ([], p); have := done_lt e h₃.1
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton] at *
          exact ⟨t.1, small25 (by omega) t.2.1, small25 (by omega) t.2.2⟩)
      fun _ u => ⟨u.1.le (u.1.1.trans h₃.1), u.2⟩
    exact Ev.le (h1.once (f := fun z => (z.1.reverse, z.2)) fun z => seek E z.w (z.a.1.reverse, z.a.2)) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem pairs_sum : ∀ l : List (Fp × Fp), (l.map fun e : Fp × Fp => ((e.1, 0) : Twin) * (e.2, 0)).sum.1 = (l.map fun e => e.1 * e.2).sum
  | [] => rfl
  | e :: l => by rw [List.map_cons, List.sum_cons, Prod.fst_add, pairs_sum l]; rfl
theorem shown_made : Made 1000 fun g => ∀ E (z : Held (many laidAs (2 ^ 19))),
    Ev E z.w (fun i => (z.a.map fun y => (y.2.1.map fun e => e.1 * e.2).sum + y.2.2).getD i 0) (table fp) g (3 * 2 ^ 36) :=
  ⟨_, fun E z => by
    have (y : Held laidAs) : Ev E (pair z.w y.w) (y.a.2.1.map fun e => e.1 * e.2).sum fp _ _ :=
      (ev_dotT (f := fun e : Fp × Fp => (e.1, 0)) (g := fun e => (e.2, 0)) (seek E _ y.a.2.1) (by omega) fun e _ => seekAs E _ _ _).comp
        (c' := .fst) (m' := 1) fun _ p => ⟨_, _, rfl, pairs_sum _ ▸ p.1, le_rfl⟩
    exact Ev.le (ev_load (seekAs E z.w (z.a.map fun y => (y.2.1.map fun e => e.1 * e.2).sum + y.2.2) (many fp (2 ^ 19))))
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def beside (l : List Laid) (y : Vals) : List (Laid × Fp) := l.zip ((List.range l.length).map fun i => (y i).1)
theorem beside_snoc (l : List Laid) (x : Laid) (y : Vals) : beside (l ++ [x]) y = beside l y ++ [(x, (y l.length).1)] := by
  rw [beside, List.length_append, List.length_singleton, List.range_succ, List.map_append, List.zip_append (by simp)]; rfl
theorem beside_made : Made 1000 fun g => ∀ E (z : Held (_root_.Cost.both (many laidAs (2 ^ 19)) vals)),
    Ev E z.w (beside z.a.1 z.a.2) (many (_root_.Cost.both laidAs fp) (2 ^ 19)) g (2 ^ 27) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have h1 := fun (s : Held (_root_.Cost.both (upto (2 ^ 19)) (many (_root_.Cost.both laidAs fp) (2 ^ 19)))) (x : Held laidAs) =>
      ev_pair (seek E (pair (pair z.w s.w) x.w) (s.a.1 + 1)) ((seekAs E _ (x.a, (z.a.2 s.a.1).1) (_root_.Cost.both laidAs fp)).two (seek E _ s.a.2))
    have h2 := fun s : Held (_root_.Cost.both any (many (_root_.Cost.both laidAs fp) (2 ^ 19)) : _root_.Cost.Rep (Unit × List (Laid × Fp))) => seek E s.w s.a.2.reverse
    refine (((seek E z.w z.a.1).walk (x := ()) (s₀ := fun _ s => s = pair (num 0) (num 0)) (c' := .pair (.num 0) (.num 0)) (m' := 3)
      (e := ((), (beside z.a.1 z.a.2).reverse)) (s₁ := _root_.Cost.both any (many (_root_.Cost.both laidAs fp) (2 ^ 19)))
      (fun d s => _root_.Cost.both (upto (2 ^ 19)) (many (_root_.Cost.both laidAs fp) (2 ^ 19)) (d.length, (beside d z.a.2).reverse) s) ⟨_, _, rfl, rfl, le_rfl⟩
      (fun s e => e ▸ ⟨⟨rfl, by simp⟩, many_nil.2 rfl⟩) (fun d x t e w s q q' => (h1 ⟨_, s, q'⟩ ⟨x, w, q⟩).as fun u g => ?_)
      fun _ q => ⟨trivial, q.2⟩).comp fun u q => (h2 ⟨_, u, q⟩).as fun _ g => by simpa using g).le (by decide +kernel)
    have := done_lt e z.ok.1.1
    obtain ⟨g₁, _, _, g₂, g₃, g₄⟩ := g
    refine ⟨⟨by rw [List.length_append]; exact g₁.1, by simp; omega⟩, ?_⟩
    rw [beside_snoc, List.reverse_append, g₂]; exact (many.cons g₃ g₄).le (by simp [beside]; omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Early
