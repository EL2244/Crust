import Refine.MoulinMajorityFull.Proof.Game.Run.NatBase
open Moulin
namespace MoulinMajority
open Finset Shared.Games Moulin.Proof
variable {S T α γ : Type}

section
variable (g : S → T)

theorem forall₂_getD' [Zero α] [Zero γ] {R : α → γ → Prop} (h0 : R 0 0) :
    ∀ {l : List α} {l' : List γ}, List.Forall₂ R l l' → ∀ i, R (l.getD i 0) (l'.getD i 0)
  | [], [], .nil, _ => by simpa using h0
  | _ :: _, _ :: _, .cons h hl, 0 => by simpa using h
  | _ :: _, _ :: _, .cons _ hl, i + 1 => by simpa using forall₂_getD' h0 hl i

theorem maps_all' [Zero α] [Zero γ] {R : α → γ → Prop} (h0 : R 0 0) (p : ℕ → Program S α) (q : ℕ → Program T γ)
    (h : ∀ i, (p i).Maps' g R (q i)) (n : ℕ) : (all n p).Maps' g (fun a b => ∀ i, R (a i) (b i)) (all n q) := by
  unfold all
  have : ∀ l : List ℕ, ((l.map p).foldr (fun (x : Program S α) (y : Program S (List α)) => (fun z : α × List α => z.1 :: z.2) <$> x.par y) (pure [])).Maps' g (List.Forall₂ R)
      ((l.map q).foldr (fun (x : Program T γ) (y : Program T (List γ)) => (fun z : γ × List γ => z.1 :: z.2) <$> x.par y) (pure [])) := by
    intro l; induction l with
    | nil => exact maps_pure' g .nil
    | cons i l ih => exact maps_map' g (fun a b hab => List.Forall₂.cons hab.1 hab.2) (maps_par' g _ _ _ _ (h i) ih)
  exact maps_map' g (fun a b hab => forall₂_getD' h0 hab) (this _)
end

section
variable [AddCommGroup S] [Module Fp S] [One S] [AddCommGroup T] [Module Fp T] [One T] (g : S →ₗ[Fp] T)

def pmap' (z : S × S) : T × T := (g z.1, g z.2)
def Num.map' (x : Num S) : Num T := ⟨x.g, fun i => g (x.bits i), fun i => g (x.pairs i)⟩

omit [One S] [One T] in
theorem maps_tell' (n : ℕ) (p : Pairs S) (v : ℕ → S) (p' : Pairs T) (v' : ℕ → T)
    (hp : p' = p.map fun x => (g ∘ x.1, g ∘ x.2)) (hv : ∀ i, v' i = g (v i)) :
    (reveal n p v).Maps' g (fun a b => b = a) (reveal n p' v') := by
  unfold reveal
  exact maps_map' g (f := fun (r : ℕ → Fp × S) i => (r i).1) (f' := fun (r : ℕ → Fp × T) i => (r i).1)
    (R' := fun a b => b = a) (fun a b hab => funext fun i => by simp [hab i]) (maps_claims' g none n p v p' v' hp hv)

omit [One S] [One T] in
theorem maps_masked' (kept : Bool) (n : ℕ) (p : Pairs S) (v : ℕ → S) (p' : Pairs T) (v' : ℕ → T)
    (hp : p' = p.map fun x => (g ∘ x.1, g ∘ x.2)) (hv : ∀ i, v' i = g (v i)) :
    (maskedOpen kept n p v).Maps' g (fun a b => ∀ i, b i = g (a i)) (maskedOpen kept n p' v') := by
  unfold maskedOpen
  exact maps_map' g (f := fun (r : ℕ → Fp × S) i => (r i).2) (f' := fun (r : ℕ → Fp × T) i => (r i).2)
    (fun a b hab i => by simp [hab i]) (maps_claims' g kept n p v p' v' hp hv)

omit [One S] [One T] in
theorem maps_times' (n : ℕ) (x y : ℕ → S) (x' y' : ℕ → T) (hx : ∀ i, x' i = g (x i)) (hy : ∀ i, y' i = g (y i)) :
    (mulShared n x y).Maps' g (fun a b => ∀ i, b i = g (a i)) (mulShared n x' y') :=
  maps_masked' g false n _ 0 _ 0 (by simp [funext hx, funext hy, Function.comp_def]) (by simp)

theorem map_onDigit' (hg : g 1 = 1) (f : ℕ → Fp) (low high pair : S) :
    g (onDigit f low high pair) = onDigit f (g low) (g high) (g pair) := by
  simp [onDigit, hg]

theorem segments_map' (hg : g 1 = 1) (x : Num S) (k : ℕ) : (x.map' g).segments k = (x.segments k).map (pmap' g) := by
  simp [Num.segments, Num.map', pmap', map_onDigit' g hg]

omit [One S] [One T] in
theorem maps_round' : ∀ l : List (S × S), (mergeRound l).Maps' g (fun a b => b = a.map (pmap' g)) (mergeRound (l.map (pmap' g)))
  | x :: y :: l => by
    simp only [List.map_cons, mergeRound, List.map_eq_nil_iff]
    have ht := maps_times' g (if l = [] then 1 else 2) (fun _ => x.2) (fun i => if i = 0 then y.1 else y.2)
      (fun _ => (pmap' g x).2) (fun i => if i = 0 then (pmap' g y).1 else (pmap' g y).2) (fun _ => rfl)
      (fun i => by split_ifs <;> rfl)
    refine maps_map' g (R := fun a b => (∀ i, b.1 i = g (a.1 i)) ∧ b.2 = a.2.map (pmap' g)) ?_
      (maps_par' g _ _ _ _ ht (maps_round' l))
    intro a b hab
    simp [pmap', hab.1, hab.2]
  | [] => by simp only [List.map_nil, mergeRound]; exact maps_pure' g rfl
  | [x] => by simp only [List.map_cons, List.map_nil, mergeRound]; exact maps_pure' g rfl

omit [One S] [One T] in
theorem maps_rounds' : ∀ (n : ℕ) (l : List (S × S)),
    (mergeRounds n l).Maps' g (fun a b => b = a.map (pmap' g)) (mergeRounds n (l.map (pmap' g)))
  | 0, l => by simp only [mergeRounds]; exact maps_pure' g rfl
  | n + 1, l => by
    simp only [mergeRounds]
    exact maps_bind' g (fun a b hab => by subst hab; exact maps_rounds' n a) _ _ (maps_round' g l)

theorem maps_less'' (hg : g 1 = 1) (x : Num S) (k : ℕ) : (x.less k).Maps' g (fun a b => b = g a) ((x.map' g).less k) := by
  unfold Num.less
  rw [segments_map' g hg]
  refine maps_map' g (fun a b hab => ?_) (maps_rounds' g 5 _)
  subst hab
  cases a <;> simp [pmap']

omit [One S] [One T] in
theorem maps_good' (n : ℕ) (lt : ℕ → S) (lt' : ℕ → T) (h : ∀ i, lt' i = g (lt i)) :
    (revealBits n lt).Maps' g (fun a b => b = a) (revealBits n lt') := by
  unfold revealBits
  refine maps_bind' g (fun a b hab => ?_) _ _ (maps_tell' g n [] lt [] lt' rfl h)
  subst hab
  exact maps_bind' g (R' := fun a b => b = a) (fun _ _ _ => maps_pure' g rfl) _ _ (maps_need' g _)

omit [One S] [One T] in
theorem maps_paired' (n : ℕ) (b : ℕ → S) (b' : ℕ → T) (h : ∀ i, b' i = g (b i)) :
    (paired n b).Maps' g (fun a c => ∀ i, c i = g (a i)) (paired n b') :=
  maps_times' g n _ _ _ _ (fun _ => h _) (fun _ => h _)
end
end MoulinMajority
