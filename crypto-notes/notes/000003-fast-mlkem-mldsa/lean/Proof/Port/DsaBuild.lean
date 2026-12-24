import Proof.Link.Calls
import Proof.Port.DsaJobs
import Proof.Dsa.Final
/-! # The top level of ML-DSA in the linked program -/
namespace PQ.Dsa.Portable
open Top Spec.Dsa NistP.Edge Port
open Spec.Keccak (real)

def build : Build := ⟨"portable", "fastpq_edge_wipe_portable",
  [("fastpq_keccak_one136_portable", .absorbs true 0 17), ("fastpq_keccak_one168_portable", .absorbs true 0 21)],
  "portable", "portable", "portable", "portable", "portable", S⟩

/-- The name of a function in its file. -/
def bare (f : String) : String := if f = "dsa.verify_c" then "verify_c" else f
/-- The two Keccak functions are never entered. -/
def pick (n : Nat) (f : String) (c : List Nat) : Option (List Nat) :=
  if f = build.wipe then none else if f ∈ keccak ∧ c = [] then some [] else build.pick n (bare f) c
def slim (tag : List Nat) : Bool := entered tag && !strict tag
def sigOf (n : Nat) : List Nat → Sig := tightBy (build.sigOf n) slim
def loose (n : Nat) (t : Tree) : Tree := t.loosen (droppedBy (build.sigOf n) slim)

def admits (n : Nat) (used : Used) : Bool :=
  used.all fun e => (if e.2.2 = [115] then e.1 = "dsa.verify_c" else build.named n e.1 e.2.2) && e.2.2.head? != some 1 && e.2.2.head? != some 3 &&
    (strict e.2.2 || (build.sigOf n e.2.2).sane && (sigOf n e.2.2).params.all (!isFree ·))

structure Done : Prop where
  own : ∀ e ∈ build.own, Made e.1 (e.2.meaning build.T build.stack)
  transform : Made "dsa.verify_c" (readyingC build.T)

theorem plain_in {P} (h : P ∈ forms) : Program.Extends P C.plain := by
  rcases List.mem_pair.1 h with rfl | rfl <;> exact .of_check (by decide +kernel)

theorem made_own {e : String × Own} {n tag} (hn : n ∈ [44, 65, 87]) (o : ownOf n tag = some e.2) (he : e ∈ build.own)
    (h : Made e.1 (e.2.meaning build.T build.stack)) : slim tag = true ∧ entered tag = true ∧ strict tag = false ∧ Performs e.1 (@Build.table · build n tag) := by
  have plain := List.all_eq_true.1 (by decide +kernel : build.own.all (fun e => !(e.2 matches .maskWith _ | .commitWith _)) = true) e he
  obtain ⟨f, c⟩ := e
  unfold ownOf at o
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  split at o <;> cases o <;> first | cases plain; done | (rcases hn with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, h.makes⟩)

theorem tight_sig (π : Perm) (n tag) : (tightened (build.table n) slim tag).sig = sigOf n tag := by
  rw [tightened_sig, funext (build.sig_eq n)]; rfl

theorem env_ok {n g used hints} (hn : n ∈ [44, 65, 87]) (h : admits n used = true) (done : Done) (Z : Setting) :
    (envOf image.globs g used (sigOf n) entered hints).All Z.P Z.X Z.Λ (fun w => tightened (@Build.table (Z.π w) build n) slim) True where
  globs _ _ e := data_form Z.form ▸ image.globs_eq ▸ e
  sig _ _ _ t _ := tight_sig _ n t ▸ ⟨rfl, rfl⟩
  called f l tag e := by
    have := List.all_eq_true.1 h _ (pickIn_mem e)
    simp only [Bool.and_eq_true, Bool.or_eq_true] at this
    obtain ⟨⟨⟨nm, one⟩, three⟩, st⟩ := this
    have sz : (setOf n).τ ≤ 64 ∧ (setOf n).k ≤ 8 ∧ (setOf n).ω ≤ 255 := by clear * - hn; revert n; decide
    have made (r : slim tag = true) (s : strict tag = false) (m : Performs f (@Build.table · build n tag)) :
        Enters Z.P Z.X Z.Λ f (fun w => tightened (@Build.table (Z.π w) build n) slim tag) (sigOf n tag) := by
      obtain ⟨sane, free⟩ := st.resolve_left (by simp [s])
      have free (π : Perm) : (tightened (build.table n) slim tag).sig.params.all (!isFree ·) = true := tight_sig π n tag ▸ free
      have mean (π : Perm) : tightened (build.table n) slim tag = (build.table n tag).tight := by
        rw [tightened, r, build.sig_eq, show (build.sigOf n tag).sane = true from sane]; rfl
      simp only [mean] at free ⊢
      exact (m Z).enters (fun _ _ => id) fun _ => free _
    change if entered tag = true then _ else _
    split at nm
    · rename_i t; subst t
      obtain rfl := of_decide_eq_true nm
      exact made rfl rfl done.transform.makes
    unfold Build.named at nm
    split at nm
    · obtain ⟨x, hx, e⟩ := (Option.any_eq_true ..).1 nm
      obtain rfl := of_decide_eq_true e
      refine made rfl rfl ?_
      change Performs _ (@Common.meaning · 0 (build.commons.getD _ _).2.1)
      rw [List.getD_eq_getElem?_getD, hx]
      have hx := List.mem_of_getElem? hx
      have c : ∀ n ∈ Keccak.counts, 1 ≤ n ∧ n ≤ 12 := by decide
      simp only [Build.commons, build, callsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, Family.calls, List.map_map, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact Single.makes ⟨c j hj, .inl ⟨rfl, rfl⟩⟩
      · exact Single.makes ⟨c j hj, .inr ⟨rfl, rfl⟩⟩
    · cases one
    · obtain rfl := of_decide_eq_true nm
      have o := fun w => Z.compare w _ _ ⟨rfl, ‹Nat›, rfl⟩
      exact ⟨no_memcmp Z, fun w => ⟨(o w).1, (st.resolve_left nofun).2, fun _ => (o w).2⟩⟩
    · cases three
    · exact absurd rfl ‹_›
    · obtain rfl := of_decide_eq_true nm
      exact Steadily.enters (fun _ _ => id) fun g l => (C.spread_serves (plain_in Z.form) sz.1 g l).2.alone (Λ' := silent)
    · obtain rfl := of_decide_eq_true nm
      exact Steadily.enters (fun _ _ => id) fun g l => (C.pack_serves (plain_in Z.form) sz.2.1 sz.2.2 g l).2.alone (Λ' := silent)
    · obtain rfl := of_decide_eq_true nm
      exact Steadily.enters (fun _ _ => id) fun g l => (C.unpack_serves (plain_in Z.form) sz.2.1 sz.2.2 g l).2.alone (Λ' := silent)
    · obtain rfl := of_decide_eq_true nm
      exact Steadily.enters (fun _ _ => id) (Z.message _)
    · obtain ⟨c, hc, e⟩ := (Option.any_eq_true ..).1 nm
      obtain ⟨x, hx, e⟩ := List.any_eq_true.1 e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨a, b, c, d⟩ := made_own hn hc hx (done.own x hx)
      rw [ite_eq_left b]
      exact made a c d

def Ran (f : String) (μ : Perm → Meaning) : Prop := Done → Proceeds f μ

theorem ran {n φ f F used hints t} {fs : List (String × Func)} (hn : n ∈ [44, 65, 87]) (calls : admits n used = true)
    (found : ((f, F) :: fs).map (fun e => image.funcs.lookup e.1) = ((f, F) :: fs).map fun e => some e.2)
    (kept : ((f, F) :: fs).all (·.1 ∉ keccak) = true)
    (run : whole (envOf image.globs (build.sig n φ) used (sigOf n) entered hints) fs (build.sig n φ) F = t)
    (j : Build.judge.k build n φ (loose n t) = true) : Ran f (@Build.function · build n φ) := fun done =>
  .of (@Build.sig_eq · build n) (env_ok hn calls done) found kept (Build.function_sig _) run fun _ => Build.settled hn j

def All : Prop := ∀ i ∈ offered, Ran (nameOf "portable" i) (@Build.function · build i.1.2 i.2)

theorem all (m : Ran "fastpq_mldsa_mu_portable" (@Build.function · build 44 none))
    (h : ∀ s ∈ sets, ∀ φ ∈ Fn.all, Ran ("fastpq_mldsa" ++ s.1 ++ "_" ++ φ.name ++ "_" ++ "portable") (@Build.function · build s.2 (some φ))) : All :=
  fun i hi => by
    rcases List.mem_cons.1 hi with rfl | hi
    · exact m
    · obtain ⟨s, hs, hi⟩ := List.mem_flatMap.1 hi
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hi
      exact h s hs φ hφ

macro "port_dsa_top " N:ident n:num φ:term:max f:str : command => do
  let id (x : Lean.Name) := Lean.mkIdent (N.getId ++ x)
  let body := Lean.mkIdent (`PQ.Port.image ++ .mkSimple f.getString)
  `(c_tree $N image $f (Build.sig build $n $φ) (pick (if ($φ : Option Fn) = none then 0 else $n)) (sigOf $n) entered
      (if ($φ : Option Fn) = none then ⟨[], [], [], ["*"]⟩ else policy)
    theorem $(id `judged) : Build.judge.k build $n $φ (loose $n $(id `tree)) = true := by kernel_rfl
    theorem $(id `ran) : Ran $f (@Build.function · build $n $φ) :=
      ran (F := $body) (by decide) (by decide +kernel) (by kernel_rfl) (by kernel_rfl) $(id `tree_eq) $(id `judged))

port_dsa_top mu44 44 none "fastpq_mldsa_mu_portable"

end PQ.Dsa.Portable
