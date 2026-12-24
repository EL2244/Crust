import Proof.Dsa.Mu
import Proof.Dsa.Routines
import Proof.Kem.Final
/-! # From the checks in the kernel to the claim -/
namespace PQ.Dsa
open Top Spec.Dsa NistP.Edge

def Build.judge (B : Build) (n : Nat) (f : Option Fn) (t : Tree) : Bool :=
  match f with
  | some f => f.judge B.T (setOf n) B.common t
  | none => judgeMu B.T (setOf n) B.common t

set_option maxRecDepth 100000 in
kernelize Build.judge

noncomputable def Build.function [Perm] (B : Build) (n : Nat) : Option Fn → Meaning
  | some f => f.meaning B.T (setOf n)
  | none => muC

def Build.sig (B : Build) (n : Nat) : Option Fn → Sig
  | some f => f.sig B.T (setOf n)
  | none => muSig

abbrev Build.Ran (B : Build) (P : Program) (f : String) (μ : Perm → Meaning) : Prop := Hides (linked P) (@Build.Routines · B) f μ

theorem valid_set {n} (hn : n ∈ [44, 65, 87]) : Math.Dsa.Valid (setOf n) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem Build.function_sig {B : Build} {n φ} (π : Perm) : (B.function n φ).sig = B.sig n φ := by
  cases φ with
  | none => rfl
  | some φ => exact φ.sig_eq ..

theorem Build.settled {B : Build} {n φ t g} (hn : n ∈ [44, 65, 87]) (j : Build.judge.k B n φ t = true) (like : Like (B.sig n φ) g) :
    Settles (@Build.table · B n) t (@Build.function · B n φ) g := by
  rw [Build.judge.k_eq] at j
  cases φ with
  | none => exact mu_settled (valid_set hn) j like
  | some φ => exact φ.settled (valid_set hn) (by decide : 640 ≤ 832) j like

theorem Build.ran {B : Build} {P : Program} {n φ f F globs used hints t} {fs : List (String × Func)} (hn : n ∈ [44, 65, 87])
    (hg : globsOf P.data 0 = globs) (ap : B.Apart (linked P)) (calls : B.admits n (linked P) used = true)
    (found : fs.map (fun e => (linked P).funcs.lookup e.1) = fs.map fun e => some e.2) (own : (linked P).funcs.lookup f = some F)
    (run : whole (envOf globs (B.sig n φ) used (B.sigOf n) strict hints) fs (B.sig n φ) F = t) (j : Build.judge.k B n φ t = true) :
    B.Ran P f (@Build.function · B n φ) :=
  .of (Build.env_ok (P := linked P) (g := B.sig n φ) (hints := hints) hn hg calls ap) (List.map_inj_left.1 found) own fun g like => by
    rw [function_sig] at like ⊢
    exact run ▸ settled hn j like

def nameOf (t : String) : (String × Nat) × Option Fn → String
  | (_, none) => "fastpq_mldsa_mu_" ++ t
  | (s, some φ) => "fastpq_mldsa" ++ s.1 ++ "_" ++ φ.name ++ "_" ++ t

def offered : List ((String × Nat) × Option Fn) := (("44", 44), none) :: sets.flatMap fun s => Fn.all.map fun φ => (s, some φ)

theorem named_inj {t} : ∀ i ∈ offered, ∀ j ∈ offered, nameOf t i = nameOf t j → i = j := fun i hi j hj e => by
  have k : ∀ x, nameOf t x = nameOf "" x ++ t := fun x => by rcases x with ⟨_, _ | _⟩ <;> simp [nameOf]
  rw [k, k, String.append_left_inj] at e
  exact List.inj_on_of_nodup_map (by decide +kernel : (offered.map (nameOf "")).Nodup) hi hj e

theorem offered_all {B : Build} {π : Perm} {t f ν} (a : api (keys B.T) t f ν) : ∃ i ∈ offered, f = nameOf t i ∧ ν = B.function i.1.2 i.2 := by
  rcases a with ⟨rfl, rfl⟩ | ⟨s, hs, e, he, rfl, rfl⟩
  · exact ⟨_, List.mem_cons_self .., rfl, rfl⟩
  have : ∃ n, (s.1, n) ∈ sets ∧ s.2 = setOf n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨44, by decide, rfl⟩
    · exact ⟨65, by decide, rfl⟩
    · exact ⟨87, by decide, rfl⟩
  obtain ⟨n, hn, e2⟩ := this
  rw [e2] at he
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 (show e ∈ Fn.all.map fun φ => (φ.name, φ.meaning B.T (setOf n)) from he)
  exact ⟨((s.1, n), some φ), List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, hn, List.mem_map_of_mem hφ⟩), rfl, rfl⟩

theorem blind {B : Build} {P R} (h : ∀ i ∈ offered, Hides P R (nameOf B.name i) (@Build.function · B i.1.2 i.2)) :
    Blind P R fun _ : Perm => api (keys B.T) B.name :=
  blind_of (· ∈ offered) (nameOf B.name) (fun i π => B.function i.1.2 i.2) (fun i π => (B.function_sig π).trans (B.function_sig _).symm)
    (fun i j _ a b e _ _ => named_inj i a j b e ▸ rfl) (fun _ _ _ => offered_all) h

theorem Build.all {B : Build} {P : Program} (m : B.Ran P ("fastpq_mldsa_mu_" ++ B.name) (@Build.function · B 44 none))
    (h : ∀ s ∈ sets, ∀ φ ∈ Fn.all, B.Ran P ("fastpq_mldsa" ++ s.1 ++ "_" ++ φ.name ++ "_" ++ B.name) (@Build.function · B s.2 (some φ))) :
    Blind (linked P) (@Build.Routines · B) fun _ : Perm => api (keys B.T) B.name :=
  blind fun i hi => by
    rcases List.mem_cons.1 hi with rfl | hi
    · exact m
    · obtain ⟨s, hs, hi⟩ := List.mem_flatMap.1 hi
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hi
      exact h s hs φ hφ

/-- Executes a function for parameter set n symbolically in the kernel, and checks the tree. -/
macro "dsa_top " N:ident text:ident B:ident n:num φ:term:max f:str : command => do
  let id (x : Lean.Name) := Lean.mkIdent (N.getId ++ x)
  let eq := Lean.mkIdent (text.getId ++ `globs_eq)
  `(c_tree $N $text $f (Build.sig $B $n $φ) (Build.pick $B (if ($φ : Option Fn) = none then 0 else $n)) (Build.sigOf $B $n) strict (if ($φ : Option Fn) = none then ⟨[], [], [], ["*"]⟩ else policy)
    theorem $(id `judged) : Build.judge.k $B $n $φ $(id `tree) = true := by kernel_rfl
    theorem $(id `ran) : Build.Ran $B $text $f (@Build.function · $B $n $φ) :=
      Build.ran (by decide) $eq $(Lean.mkIdent `apart) (by decide +kernel) $(id `found) $(id `own) $(id `tree_eq) $(id `judged))

end PQ.Dsa
