import Proof.Kem.Ready
import Proof.Kem.Calls
/-! # From the kernel's runs to the claim -/
namespace PQ.Kem
open Top Spec.Kem NistP.Edge
open Spec.Keccak (real)

def Build.goal (B : Build) (P : Params) : Nat → Goal × State
  | 0 => keygenGoal P | 1 => encapsGoal P | 2 => decapsGoal P | 3 => prepareEkGoal P | 4 => prepareDkGoal P B.L
  | 5 => keygenPreparedGoal P B.L | 6 => encapsPreparedGoal P | _ => decapsPreparedGoal P B.L

def Build.function (B : Build) (P : Params) (n : Nat) (_ : Perm) : Meaning :=
  match n with
  | 0 => keygen P | 1 => encaps P | 2 => decaps P | 3 => prepareEk P (keys B.L) | 4 => prepareDk P (keys B.L)
  | 5 => keygenPrepared P (keys B.L) | 6 => encapsPrepared P (keys B.L) | _ => decapsPrepared P (keys B.L)

def Build.judge (B : Build) (P : Params) (n : Nat) (t : Tree) : Bool :=
  verdict B.L.T (fun t => (B.table t).map (·.1)) B.sigOf t (B.goal P n)

set_option maxRecDepth 100000 in
kernelize Build.judge

theorem seen_none : ∀ (i : List Bytes) {α : Type} (l : List α), ((i.zip (l.map fun _ => false)).filter (·.2)).map (·.1) = []
  | [], _, _ | _ :: _, _, [] => by simp
  | _ :: r, _, _ :: l => by simpa using seen_none r l

theorem Build.function_sig (B : Build) (P n π) : (B.function P n π).sig = (B.function P n real).sig := by
  unfold function; split <;> rfl

theorem Build.settled (B : Build) {P : Params} (f : Fine P) {n t} (hn : n < 8) (v : Build.judge.k B P n t = true) :
    Settles (@meaning · B) t (B.function P n) (B.function P n real).sig := by
  rw [Build.judge.k_eq] at v
  have s := Kem.settled B.table_ok (fun π t => @sig_eq π B t ▸ rfl) (B.function_sig P n) v
  have a := settled_all B.table_ok (fun π t => @sig_eq π B t ▸ rfl) (B.function_sig P n) v
  match n, hn with
  | 0, _ => exact s fun _ => keygen_fits f
  | 1, _ => exact s fun _ => encaps_fits f
  | 2, _ => exact s fun _ => decaps_fits f
  | 3, _ => exact s fun _ => prepareEk_fits f
  | 4, _ => exact s fun _ => prepareDk_fits f
  | 5, _ => exact s fun _ => keygenPrepared_fits f
  | 6, _ =>
    refine a (fun _ k i => PreparedEk B.L P k i.dropLast) (fun _ k i o => Encaps P k i.getLast! o[1]! o[0]!) (fun _ _ => rfl) (fun _ _ => id) (fun _ _ _ => id) fun π i k l p => ?_
    obtain ⟨x, y, rfl, lx, ly⟩ := List.map_eq_append_iff.1 (show i.map (·.length) = sizes (publicSpans P) ++ [32] by
      simpa [Build.function, encapsPrepared, Kem.sig, Sig.inSizes, reads, Param.output, Param.input, keys, sizes] using l)
    obtain ⟨m, rfl, lm⟩ := one_out ly
    have : (B.function P 6 π).seen (x ++ [m]) = [] := by
      have := seen_none (x ++ [m]) (publicSpans P ++ [(0, 0)])
      simpa [Build.function, encapsPrepared, Kem.sig, Meaning.seen, Sig.inPublic, reads, Param.output, Param.input, keys] using this
    simpa [this, Build.goal] using encapsPrepared_ready f lx lm (by simpa using p)
  | 7, _ =>
    refine a (fun _ k i => PreparedDk B.L P k i.tail) (fun _ k i o => Decaps P k i[0]! o[0]!) (fun _ _ => rfl) (fun _ _ => id) (fun _ _ _ => id) fun π i k l p => ?_
    obtain ⟨c, x, rfl, lc, lx⟩ := List.map_eq_cons_iff.1 (show i.map (·.length) = ctSize P :: sizes (privateSpans B.L P) by
      simpa [Build.function, decapsPrepared, Kem.sig, Sig.inSizes, reads, Param.output, Param.input, keys, sizes] using l)
    have : (B.function P 7 π).seen (c :: x) = [c] := by
      have := seen_none x (privateSpans B.L P)
      simpa [Build.function, decapsPrepared, Kem.sig, Meaning.seen, Sig.inPublic, reads, Param.output, Param.input, keys] using this
    exact this ▸ decapsPrepared_ready f lx lc p

def Build.Ran (B : Build) (P : Program) (f : String) (μ : Perm → Meaning) : Prop := Hides (linked P) (@Routines · B) f μ

theorem like_eq {g g' : Sig} (h : Like g g') (fixed : g.params.all (!isFree ·) = true) : g'.params = g.params :=
  List.ext_getElem h.2.1 fun i h1 h2 => by
    have := h.2.2 (g.params[i], g'.params[i]) (List.mem_iff_getElem?.2 ⟨i, by simp [List.getElem?_zip_eq_some, h1, h2]⟩)
    rwa [ite_eq_right (by simpa using List.all_eq_true.1 fixed _ (List.getElem_mem h2))] at this

theorem Build.ran {B : Build} {P : Program} {f F globs used hints t} {μ : Perm → Meaning} {fs : List (String × Func)} (hg : globsOf P.data 0 = globs)
    (calls : B.admits (linked P) used = true) (fixed : (μ real).sig.params.all (!isFree ·) = true)
    (found : fs.map (fun e => (linked P).funcs.lookup e.1) = fs.map fun e => some e.2) (own : (linked P).funcs.lookup f = some F)
    (run : whole (envOf globs (μ real).sig used B.sigOf (fun _ => false) hints) fs (μ real).sig F = t)
    (s : Settles (@meaning · B) t μ (μ real).sig) : B.Ran P f μ :=
  .of (Build.env_ok (P := linked P) (hints := hints) hg calls) (List.map_inj_left.1 found) own fun _ like => run ▸ s.like (like_eq like fixed)

def sets : List (String × Params) := [("512", p512), ("768", p768), ("1024", p1024)]
def called : List String := ["keygen", "encaps", "decaps", "prepare_ek", "prepare_dk", "keygen_prepared", "encaps_prepared", "decaps_prepared"]

theorem names_inj : ∀ s ∈ sets, ∀ n ∈ List.range 8, ∀ s' ∈ sets, ∀ n' ∈ List.range 8,
    "fastpq_mlkem" ++ s.1 ++ "_" ++ called[n]! = "fastpq_mlkem" ++ s'.1 ++ "_" ++ called[n']! → s = s' ∧ n = n' := by decide +kernel

theorem Build.blind {B : Build} {P : Program} {R}
    (h : ∀ s ∈ sets, ∀ n ∈ List.range 8, Hides P R ("fastpq_mlkem" ++ s.1 ++ "_" ++ called[n]! ++ "_" ++ B.name) (B.function s.2 n)) :
    Blind P R fun _ : Perm => api (keys B.L) B.name := by
  refine blind_of (fun i : (String × Params) × Nat => i.1 ∈ sets ∧ i.2 ∈ List.range 8) _ (fun i => B.function i.1.2 i.2) (fun _ => B.function_sig _ _)
    (fun i j _ a b e _ _ => ?_) ?_ fun i a => h _ a.1 _ a.2
  · obtain ⟨x, y⟩ := names_inj _ a.1 _ a.2 _ b.1 _ b.2 ((String.append_left_inj _).1 ((String.append_left_inj _).1 e))
    rw [x, y]
  rintro π _ _ ⟨s, hs, e, he, rfl, rfl⟩
  obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem he
  refine ⟨(s, n), ⟨hs, List.mem_range.2 lt⟩, ?_⟩
  match n, lt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact ⟨rfl, rfl⟩

theorem Build.all {B : Build} {P : Program}
    (h : ∀ s ∈ sets, ∀ n ∈ List.range 8, B.Ran P ("fastpq_mlkem" ++ s.1 ++ "_" ++ called[n]! ++ "_" ++ B.name) (B.function s.2 n)) :
    Blind (linked P) (fun π => @Build.Routines π B) fun _ : Perm => api (keys B.L) B.name := Build.blind h

/-- Executes function number n for the parameters P symbolically in the kernel, and checks the tree. -/
macro "kem_top " N:ident text:ident B:ident P:ident n:num f:str : command => do
  let id (x : Lean.Name) := Lean.mkIdent (N.getId ++ x)
  let eq := Lean.mkIdent (text.getId ++ `globs_eq)
  `(c_tree $N $text $f (Build.function $B $P $n real).sig (Build.pick $B) (Build.sigOf $B) (fun _ => false)
      ⟨[], ["fastpq_kem_sample"], [], ["select", "fastpq_kem_select"]⟩
    theorem $(id `judged) : Build.judge.k $B $P $n $(id `tree) = true := by kernel_rfl
    theorem $(id `ran) : Build.Ran $B $text $f (Build.function $B $P $n) :=
      Build.ran $eq (by decide +kernel) (by decide +kernel) $(id `found) $(id `own) $(id `tree_eq)
        (Build.settled $B (by unfold Fine; decide) (by decide) $(id `judged)))

end PQ.Kem
