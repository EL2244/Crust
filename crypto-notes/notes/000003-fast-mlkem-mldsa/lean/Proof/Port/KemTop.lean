import Proof.Link.Calls
import Proof.Port.Run.Lists
import TCB.Portable
/-! # The top level of ML-KEM in the linked program -/
namespace PQ.Kem.Portable
open Top Spec.Kem NistP.Edge Port
open Spec.Keccak (real)

def ones (r : Nat) (f : String) : List Entry := Keccak.counts.map fun c => (f, .common (.one true r c), 0)

def build : Build := ⟨"portable", ⟨T, false⟩, "fastpq_edge_wipe_portable",
  samples "fastpq_kem_sample_portable" ++ arithmetic jobList selectList ++
    ones 17 "fastpq_keccak_one136_portable" ++ ones 21 "fastpq_keccak_one168_portable"⟩

/-- The two Keccak functions are never entered. -/
def pick (f : String) (c : List Nat) : Option (List Nat) :=
  if f = build.wipe then none else if f ∈ keccak ∧ c = [] then some [] else build.pick f c
def sigOf : List Nat → Sig := tightBy build.sigOf entered
def loose (t : Tree) : Tree := t.loosen (droppedBy build.sigOf entered)

def admits (used : Used) : Bool :=
  used.all fun e => build.named e.1 e.2.2 && e.2.2.head? != some 1 && (build.sigOf e.2.2).sane && (sigOf e.2.2).params.all (!isFree ·)

def Done : Prop := ∀ e ∈ build.calls, Performs e.1 (@Call.meaning · T e.2.2 e.2.1)

def Ran (f : String) (μ : Perm → Meaning) : Prop := Done → Proceeds f μ

theorem tight_sig (π : Perm) (tag) : (tightened build.meaning entered tag).sig = sigOf tag := by
  rw [tightened_sig, funext build.sig_eq]; rfl

theorem ran {f F μ used hints t} {fs : List (String × Func)}
    (calls : admits used = true) (fixed : (μ real).sig.params.all (!isFree ·) = true)
    (found : ((f, F) :: fs).map (fun e => image.funcs.lookup e.1) = ((f, F) :: fs).map fun e => some e.2)
    (kept : ((f, F) :: fs).all (·.1 ∉ keccak) = true)
    (run : whole (envOf image.globs (μ real).sig used sigOf entered hints) fs (μ real).sig F = t)
    (s : Settles (@Build.meaning · build) (loose t) μ (μ real).sig) : Ran f μ := fun done =>
  .of (@Build.sig_eq · build) (fun Z => ⟨fun _ _ e => data_form Z.form ▸ image.globs_eq ▸ e,
    fun _ _ _ t _ => tight_sig _ t ▸ ⟨rfl, rfl⟩, fun f l tag e => by
      have := List.all_eq_true.1 calls _ (pickIn_mem e)
      simp only [Bool.and_eq_true] at this
      obtain ⟨⟨⟨nm, one⟩, sane⟩, free⟩ := this
      have free (π : Perm) : (tightened build.meaning entered tag).sig.params.all (!isFree ·) = true := tight_sig π tag ▸ free
      unfold Build.named at nm
      split at nm
      · obtain ⟨x, hx, e⟩ := (Option.any_eq_true ..).1 nm
        obtain rfl := of_decide_eq_true e
        rename_i i _ _
        have mean (π : Perm) : tightened build.meaning entered [0, i] = (x.2.1.meaning T x.2.2).tight := by
          rw [tightened, build.sig_eq, show (build.sigOf [0, i]).sane = true from sane]
          simp only [Build.meaning, Build.table, hx, Option.map_some]; rfl
        change Enters Z.P Z.X Z.Λ _ (fun w => tightened (@Build.meaning (Z.π w) build) entered [0, i]) _
        simp only [mean] at free ⊢
        exact (done x (List.mem_of_getElem? hx) Z).enters (fun _ _ => id) fun _ => free _
      · cases one
      · obtain rfl := of_decide_eq_true nm
        have o := fun w => Z.compare w _ _ ⟨rfl, ‹Nat›, rfl⟩
        exact ⟨no_memcmp Z, fun w => ⟨(o w).1, free _, fun _ => (o w).2⟩⟩
      · cases nm⟩) found kept rfl run fun _ like => s.like (like_eq like fixed)

def All : Prop := ∀ s ∈ sets, ∀ n ∈ List.range 8, Ran ("fastpq_mlkem" ++ s.1 ++ "_" ++ called[n]! ++ "_" ++ "portable") (build.function s.2 n)

macro "port_top " N:ident P:ident n:num f:str : command => do
  let id (x : Lean.Name) := Lean.mkIdent (N.getId ++ x)
  let body := Lean.mkIdent (`PQ.Port.image ++ .mkSimple f.getString)
  `(c_tree $N image $f (Build.function build $P $n real).sig pick sigOf entered ⟨[], ["fastpq_kem_sample"], [], ["select", "fastpq_kem_select"]⟩
    theorem $(id `judged) : Build.judge.k build $P $n (loose $(id `tree)) = true := by kernel_rfl
    theorem $(id `ran) : Ran $f (Build.function build $P $n) :=
      ran (F := $body) (by decide +kernel) (by decide +kernel) (by kernel_rfl) (by kernel_rfl) $(id `tree_eq)
        (Build.settled build (by unfold Fine; decide) (by decide) $(id `judged)))

end PQ.Kem.Portable
