import Model.PF2.Flat
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog
attribute [local instance] Semiring.natCast Ring.intCast

section gen
variable {I J K : Type} [DecidableEq I] [DecidableEq J]
theorem resample {d : Dist K} (hd : d.mass = 1) (k0 : K) {u : List I} {i : I} (hi : i ∈ u) (G : (I → K) → Rat) :
    (prodF (fun _ => d) (fun _ => k0) u).E G = d.E fun x => (prodF (fun _ => d) (fun _ => k0) u).E fun κ => G (setAt κ i x) := by
  induction u generalizing G with
  | nil => cases hi
  | cons j u ih =>
    simp only [prodF, E_bind, E_map]
    by_cases e : j = i
    · subst e; simp only [setAt_setAt, PF.E_one hd]
    · have hu : i ∈ u := (List.mem_cons.1 hi).resolve_left fun h => e h.symm
      rw [E_congr d fun x => ih hu fun κ => G (setAt κ j x), E_comm]
      exact E_congr _ fun y => E_congr _ fun x => E_congr _ fun κ => by rw [setAt_comm _ e]
def putL (e : J → I) (l : List J) (κ' : J → K) (κ : I → K) : I → K := l.foldr (fun j f => setAt f (e j) (κ' j)) κ
theorem putL_congr (e : J → I) {l : List J} {a b : J → K} (h : ∀ j ∈ l, a j = b j) (κ : I → K) : putL e l a κ = putL e l b κ := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    show setAt (putL e l a κ) _ _ = setAt (putL e l b κ) _ _
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx), h j List.mem_cons_self]
theorem resample_list {d : Dist K} (hd : d.mass = 1) (k0 k1 : K) {u : List I} (e : J → I) {l : List J} (hn : l.Nodup)
    (hl : ∀ j ∈ l, e j ∈ u) (G : (I → K) → Rat) : (prodF (fun _ => d) (fun _ => k0) u).E G =
      (prodF (fun _ => d) (fun _ => k1) l).E fun κ' => (prodF (fun _ => d) (fun _ => k0) u).E fun κ => G (putL e l κ' κ) := by
  induction l generalizing G with
  | nil => simp only [prodF, E_pure]; rfl
  | cons j l ih =>
    have hn' := List.nodup_cons.1 hn
    rw [resample hd k0 (hl j List.mem_cons_self)]
    simp only [prodF, E_bind, E_map]
    refine E_congr _ fun x => ?_
    rw [ih hn'.2 (fun y hy => hl y (List.mem_cons_of_mem _ hy)) fun κ => G (setAt κ (e j) x)]
    refine E_congr _ fun κ' => E_congr _ fun κ => ?_
    show _ = G (setAt (putL e l (setAt κ' j x) κ) (e j) (setAt κ' j x j))
    rw [setAt_self, putL_congr e (a := setAt κ' j x) (b := κ') fun y hy => setAt_ne _ _ fun h => hn'.1 (h ▸ hy)]
theorem putL_mem (e : J → I) (he : ∀ a b, e a = e b → a = b) {l : List J} (κ' : J → K) (κ : I → K) {j : J} (h : j ∈ l) :
    putL e l κ' κ (e j) = κ' j := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    show setAt (putL e l κ' κ) _ _ _ = _
    by_cases c : j = a
    · rw [c, setAt_self]
    · rw [setAt_ne _ _ fun x => c (he _ _ x)]; exact ih ((List.mem_cons.1 h).resolve_left c)
theorem putL_not (e : J → I) {l : List J} (κ' : J → K) (κ : I → K) {x : I} (h : ∀ j ∈ l, x ≠ e j) : putL e l κ' κ x = κ x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show setAt (putL e l κ' κ) _ _ _ = _
    rw [setAt_ne _ _ (h a List.mem_cons_self)]; exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem find_key {α : Type} (f : α → I) {l : List α} (hn : (l.map f).Nodup) {a : α} (h : a ∈ l) :
    l.find? (fun z => decide (f z = f a)) = some a := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have : f b ≠ f a := fun e => hn.1 (e ▸ List.mem_map_of_mem h)
      rw [List.find?_cons_of_neg (by simpa using this)]; exact ih hn.2 h
theorem find_set {α : Type} (f : α → I) {l : List α} (hn : (l.map f).Nodup) {u : Nat} {a a' : α} (h : l[u]? = some a)
    (e : f a' = f a) (x : I) : (l.set u a').find? (fun z => decide (f z = x)) =
      if x = f a then some a' else l.find? fun z => decide (f z = x) := by
  induction l generalizing u with
  | nil => cases h
  | cons b l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    cases u with
    | zero =>
      cases h
      by_cases c : x = f a
      · simp [c, e]
      · have c' : ¬ f a = x := fun z => c z.symm
        simp [c, c', e]
    | succ u =>
      have h' : l[u]? = some a := h
      have ne : f b ≠ f a := fun z => hn.1 (z ▸ List.mem_map_of_mem (List.mem_of_getElem? h'))
      rw [List.set_cons_succ, List.find?_cons, List.find?_cons, ih hn.2 h']
      by_cases c : x = f a
      · subst c; simp [ne]
      · simp only [c, if_false]
end gen

section det
variable {X A α β : Type} (O : X → A)
/-- All outputs under O have the property P. -/
def Only (P : α → Prop) : Prog X A α → Prop
  | .ret a => P a
  | .ask x k => Only P (k (O x))
  | .coin d k => ∀ b, d.Supp b → Only P (k b)
variable {O}
theorem Only.supp {P : α → Prop} {T : Prog X A α} (h : Only O P T) {r : α} (hr : (under O T).Supp r) : P r := by
  obtain ⟨y, hy, rfl⟩ := supp_map hr
  clear hr
  induction T with
  | ret a => rw [supp_pure hy]; exact h
  | ask x k ih =>
    obtain ⟨z, hz, hy⟩ := supp_bind hy
    rw [supp_pure hz] at hy; exact ih _ h hy
  | coin d k ih => obtain ⟨z, hz, hy⟩ := supp_bind hy; exact ih z (h z hz) hy
theorem only_bind {P : β → Prop} (T : Prog X A α) {f : α → Prog X A β} (h : ∀ a, Only O P (f a)) : Only O P (T.bind f) := by
  induction T with
  | ret a => exact h a
  | ask x k ih => exact ih _
  | coin d k ih => exact fun b _ => ih b
theorem only_bind' {P : β → Prop} {Q : α → Prop} {T : Prog X A α} (hT : Only O Q T) {f : α → Prog X A β} (h : ∀ a, Q a → Only O P (f a)) :
    Only O P (T.bind f) := by
  induction T with
  | ret a => exact h a hT
  | ask x k ih => exact ih _ hT
  | coin d k ih => exact fun b hb => ih b (hT b hb)
theorem only_map {P : β → Prop} (T : Prog X A α) {f : α → β} (h : ∀ a, P (f a)) : Only O P (T.map f) := only_bind T h
theorem only_fail {P : α → Prop} : Only O P (Prog.fail : Prog X A α) := fun b _ => b.elim
theorem under_askList (l : List X) (g : List A → Rat) : (under O (askList l)).E g = g (l.map O) := by
  induction l generalizing g with
  | nil => exact under_ret ..
  | cons x l ih => rw [askList, under_ask, under_map, ih]; rfl
end det

variable {O : Bytes → Y}
theorem under_askAll (l : List Bytes) (g : List Y → Rat) : (under O (askAll l)).E g = g (l.map O) := by
  induction l generalizing g with
  | nil => exact under_ret ..
  | cons x l ih => rw [askAll, under_bind, askH, under_ask, under_ret, under_map, ih]; rfl
theorem under_encResp (x : List FP) (z : List Fq) (g : Bytes → Rat) :
    (under O (encRespProg x z)).E g = g (xorY (encRespText z) ((tab 49 (encRespPt x)).map O)) := by
  rw [encRespProg, under_map, under_askAll]; rfl
/-- The pair under O. -/
noncomputable def selO (O : Bytes → Y) (E : Env) (A : Mat) (μ : Y) (w : Nat → Fq) (d : Y) : Option (Sig.NP Int × Sig.NP Int) :=
  selOf E (pickPts A μ (wShift A w d)) ((pickPts A μ (wShift A w d)).map O)
attribute [local irreducible] pickPts wShift selOf in
theorem under_picks (E : Env) (A : Mat) (μ : Y) (l : List ((Nat → Fq) × Y)) (g : List (Option (Sig.NP Int × Sig.NP Int)) → Rat) :
    (under O (picks E A μ l)).E g = g (l.map fun x => selO O E A μ x.1 x.2) := by
  induction l generalizing g with
  | nil => exact under_ret ..
  | cons x l ih => rw [picks, under_bind, under_askAll, under_map, ih]; rfl
attribute [local irreducible] pickPts wShift selOf in
theorem under_pickSeed (E : Env) (A : Mat) (μ : Y) (ψ : List FP) (l : List ((Nat → Fq) × Nat)) (g : List (Option (Sig.NP Int × Sig.NP Int)) → Rat) :
    (under O (pickSeed E A μ ψ l)).E g = g (l.map fun x => selO O E A μ x.1 (O (gPt ψ x.2))) := by
  induction l generalizing g with
  | nil => exact under_ret ..
  | cons x l ih => rw [pickSeed, under_bind, askH, under_ask, under_ret, under_bind, under_askAll, under_map, ih]; rfl
attribute [local irreducible] pickPts wShift selOf askAll in
theorem only_pick (E : Env) (A : Mat) (μ : Y) (ψ : List FP) : ∀ l, Only O (fun o => o.length = l.length) (pickSeed E A μ ψ l)
  | [] => rfl
  | x :: l => by
    rw [pickSeed]
    exact only_bind _ fun y => only_bind _ fun ys => only_bind' (only_pick E A μ ψ l) fun o e => congrArg (· + 1) e
theorem zip_tab {α β γ : Type} (l : List α) (h : l.length ≤ 3) (f : Nat → β) (F : α → β → γ) :
    (l.zip (tab 3 f)).map (fun x => F x.1 x.2) = l.zipIdx.map fun x => F x.1 (f x.2) := by
  apply List.ext_getElem
  · simp [tab]; omega
  · intro i h1 h2; simp [tab]

abbrev Kap := Ix2 → List FP
noncomputable def stR (n : Nat) (O : Bytes → Y) : Step Kap (Bytes ⊕ PQ Ix2 (List FP)) (Y ⊕ PA (List FP) Y) :=
  fun κ q => under O ((pool n).real κ q)
theorem mem_none {n b p : Nat} (hb : b < n) (hp : p < 32) : ((b, p, none) : Ix2) ∈ (pool n).ix :=
  List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, List.mem_flatMap.2 ⟨p, List.mem_range.2 hp, List.mem_cons_self⟩⟩
theorem mem_some {n b p j : Nat} (hb : b < n) (hp : p < 32) (i : Id) (hj : j < 6) : ((b, p, some (i, j)) : Ix2) ∈ (pool n).ix :=
  List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, List.mem_flatMap.2 ⟨p, List.mem_range.2 hp, List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩)⟩⟩
variable {n : Nat} {κ : Kap} {α : Type}
theorem run_liftP (T : Prog Bytes Y α) (g : α × Kap → Rat) : ((liftP T).run (stR n O) κ).E g = (under O T).E fun a => g (a, κ) := by
  induction T with
  | ret a => rw [under_ret]; exact E_pure ..
  | ask x k ih =>
    rw [under_ask, ← ih]
    simp only [liftP, run, E_bind, stR, Pool.real, under_ask, under_ret]
  | coin d k ih => rw [under_coin]; simp only [liftP, run, E_bind, ih]
theorem run_open {i : Ix2} (hi : i ∈ (pool n).ix) (f : List FP → List Y → PP α) (g : α × Kap → Rat) :
    ((openP i f).run (stR n O) κ).E g = ((f (κ i) (((pool n).pts i (κ i)).map O)).run (stR n O) κ).E g := by
  simp only [openP, run, E_bind, stR, Pool.real, PQ.at, hi, not_true_eq_false, if_false, under_map, under_askList]
theorem run_encResp {i : Ix2} (hi : i ∈ (pool n).ix) (f : Y ⊕ PA (List FP) Y → PP α) (g : α × Kap → Rat) :
    ((Prog.ask (.inr (.encResp i)) f).run (stR n O) κ).E g = ((f (.inr (.vals (((pool n).pts i (κ i)).map O)))).run (stR n O) κ).E g := by
  simp only [run, E_bind, stR, Pool.real, PQ.at, hi, not_true_eq_false, if_false, under_map, under_askList]
theorem run_test {i : Ix2} (hi : i ∈ (pool n).ix) (x : List FP) (f : Y ⊕ PA (List FP) Y → PP α) (g : α × Kap → Rat) :
    ((Prog.ask (.inr (.test i x)) f).run (stR n O) κ).E g = ((f (.inr (.bit (decide (x = κ i))))).run (stR n O) κ).E g := by
  simp only [run, E_bind, stR, Pool.real, PQ.at, hi, not_true_eq_false, if_false, under_ret]
theorem run_openAll {b p j : Nat} (hb : b < n) (hp : p < 32) (hj : j < 6) (l : List Id) (g : _ × Kap → Rat) :
    ((openAll b p j l).run (stR n O) κ).E g =
      g (l.map fun i => (i, κ (b, p, some (i, j)), (tab 49 (encRespPt (κ (b, p, some (i, j))))).map O), κ) := by
  induction l generalizing g with
  | nil => exact E_pure ..
  | cons i l ih => rw [openAll, run_open (mem_some hb hp i hj), E_run_map, ih]; rfl
theorem key_massK : key10.mass = 1 := (PF.mass_map _ _).trans (PF.draws_mass uP_mass _ _)
theorem keys_mass (n : Nat) : (pool n).keys.mass = 1 := prodF_mass _ (fun _ => key_massK) _

end E2E.PF2
