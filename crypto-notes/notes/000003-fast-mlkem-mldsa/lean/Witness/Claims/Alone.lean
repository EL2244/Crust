import Challenge
import Proof.Twin.DsaApi
import Witness.Claims.Calls
import Witness.Claims.KemInputs
import Witness.Claims.Run
/-! # The C text of a target cannot serve its contracts without routines -/
namespace PQ.Alone
open NistP.Edge Controls

def nowhere : Outside := fun _ _ _ => none

/-- The constant data, then a block for each buffer. -/
def memory (P : Program) (c : List (List Cell)) : Mem :=
  List.toArray (P.data.map (fun d : Nat × List Init => Block.mk (d.2.flatMap Init.cells).toArray false d.1 none 0) ++
    c.map fun x => Block.mk x.toArray true 64 none 0)

def pointers (P : Program) (c : List (List Cell)) : List Val := c.zipIdx.map fun x => .ptr ⟨P.data.length + x.2, 0, x.1.length, 0⟩

/-- The call on the buffers `c` and the words `w` is valid, and it is stuck if no external function is defined. -/
def stuck (P : Program) (f : String) (g : Sig) (c : List (List Cell)) (w : List Val) (ins : List Bytes) : Bool :=
  let (m, args) := (memory P c, pointers P c ++ w)
  c.all (·.all Controls.plain) && w.all (· matches .int _) && args.length = g.params.length &&
  ((g.params.zip args).mapM fun x : Param × Val => x.1.areas m x.2).any (fun l =>
    l.flatten.all (fun a => m.room a.at' a.size a.align) &&
    l.flatten.Pairwise fun a b => (a.written || b.written) = true → a.at'.apart a.size b.at' b.size = true) &&
  g.inCells m args = ins.map cells && big P nowhere (fun _ _ _ => []) 200 (.call f args) #[] m matches .stuck

theorem quiet {P Λ t v m e v' m' l} (h : Ev P nowhere Λ t v m e v' m' l) : Ev P nowhere (fun _ _ _ => []) t v m e v' m' l := by
  induction h with
  | outside _ x => cases x
  | jump a _ i => exact .jump a i
  | leaveNext _ a _ b i j => exact .leaveNext i a j b
  | again _ a _ _ i j k => exact .again i a j k
  | callJump _ _ i j => exact .callJump i j
  | _ => constructor <;> assumption

theorem unserved {P Λ f c w ins} {μ : Meaning} (h : stuck P f μ.sig c w ins = true) (pre : μ.pre ins) : ¬Serves P nowhere Λ f μ := fun s => by
  simp only [stuck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨pl, wd⟩, len⟩, l, e, ok, ap⟩, i⟩, run⟩ := h
  obtain ⟨_, _, _, ev, -⟩ := s _ _ ins (fun j d e => by
      rw [memory, List.getElem?_toArray, List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 e).1), List.getElem?_map, e]; rfl)
    ⟨len, l, e, fun a ha => ⟨((Mem.room_iff ..).1 (ok a ha)).1, fun _ => ok a ha⟩, ap⟩ (fun _ _ _ _ _ _ p hp k _ => by
      rcases List.mem_append.1 (List.of_mem_zip hp).2 with m | m
      · obtain ⟨x, hx, e⟩ := List.mem_map.1 m
        cases e
        have hx := List.mem_zipIdx_iff_getElem?.1 hx
        simp only [Mem.cell, memory, List.getElem?_toArray, List.getElem?_append_right, List.length_map, Nat.le_add_right,
          Nat.add_sub_cancel_left, List.getElem?_map, hx, Option.map_some, Option.bind_some]
        cases q : x.1[0 + k]? with
        | none => exact .inl rfl
        | some y => exact plain_iff.1 (pl _ (List.mem_of_getElem? hx) y (List.mem_of_getElem? q))
      · cases wd _ m) i pre
  rcases big_of (quiet ev) 200 with r | r <;> rw [r] at run <;> cases run

/-- The texts as `Joined` reads them, and as `Proved` does. -/
def texts : List (String × Program) :=
  ([("avx2", Text.avx2), ("avx512y", Text.avx512y), ("avx512", Text.avx512), ("zen", Text.zen), ("neon", Text.neon), ("sha3", Text.sha3),
    ("v2", Text.v2), ("apple", Text.apple)].flatMap fun e => [e, (e.1, Top.linked e.2)]) ++
  [("portable", Port.withoutKeccak Port.library)]

def zeros (n : Nat) : Bytes := .replicate n 0
def new : List Bytes := Sha3.fresh (136, 6)

def stops (e : String × Program) : Bool :=
  stuck e.2 ("fastpq_mlkem512_keygen_" ++ e.1) (Kem.keygen Spec.Kem.p512).sig [blank 800, blank 1632, cells (zeros 64)] [] [zeros 64] &&
  stuck e.2 ("fastpq_mldsa44_keygen_" ++ e.1) (Dsa.keygen Spec.Dsa.mldsa44).sig [blank 1312, blank 2560, cells (zeros 32)] [] [zeros 32] &&
  stuck e.2 ("fastpq_sha3_squeeze_" ++ e.1) (Sha3.squeezing (fun _ _ _ _ => True) 1).sig
    [cells new[0]! ++ blank 4 ++ cells new[1]!, blank 1] [.int 1] new

set_option maxHeartbeats 0
theorem avx2 : stops ("avx2", Text.avx2) = true := by kernel_rfl
theorem avx2' : stops ("avx2", Top.linked Text.avx2) = true := by kernel_rfl
theorem avx512y : stops ("avx512y", Text.avx512y) = true := by kernel_rfl
theorem avx512y' : stops ("avx512y", Top.linked Text.avx512y) = true := by kernel_rfl
theorem avx512 : stops ("avx512", Text.avx512) = true := by kernel_rfl
theorem avx512' : stops ("avx512", Top.linked Text.avx512) = true := by kernel_rfl
theorem zen : stops ("zen", Text.zen) = true := by kernel_rfl
theorem zen' : stops ("zen", Top.linked Text.zen) = true := by kernel_rfl
theorem neon : stops ("neon", Text.neon) = true := by kernel_rfl
theorem neon' : stops ("neon", Top.linked Text.neon) = true := by kernel_rfl
theorem sha3 : stops ("sha3", Text.sha3) = true := by kernel_rfl
theorem sha3' : stops ("sha3", Top.linked Text.sha3) = true := by kernel_rfl
theorem v2 : stops ("v2", Text.v2) = true := by kernel_rfl
theorem v2' : stops ("v2", Top.linked Text.v2) = true := by kernel_rfl
theorem apple : stops ("apple", Text.apple) = true := by kernel_rfl
theorem apple' : stops ("apple", Top.linked Text.apple) = true := by kernel_rfl
theorem portable : stops ("portable", Port.withoutKeccak Port.library) = true := by kernel_rfl

theorem runs : ∀ e ∈ texts, stops e = true := by
  simp only [texts, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true]
  exact ⟨avx2, avx2', avx512y, avx512y', avx512, avx512', zen, zen', neon, neon', sha3, sha3', v2, v2', apple, apple', portable, trivial⟩

/-- The functions of `api` are not served if no external function is defined. -/
def Needs (api : String → Meaning → Prop) (P : Program) : Prop := ∀ Λ, ¬Served api P nowhere Λ

theorem needs {K K' Is} (ok : Sha3.Proper Is) : ∀ e ∈ texts,
    Needs (Kem.api K e.1) e.2 ∧ Needs (Dsa.api K' e.1) e.2 ∧ Needs (Sha3.api Is e.1) e.2 := fun e he =>
  have ⟨h, c⟩ := Bool.and_eq_true_iff.1 (runs e he)
  have ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
  ⟨fun _ s => unserved a (Kem.Claims.seed_ends (.head _))
      (s _ _ ⟨_, .head _, _, .head _, rfl, rfl⟩ _ (like_refl _)),
    fun _ s => unserved b trivial (s _ _ (.inr ⟨_, .head _, _, .head _, rfl, rfl⟩) _ (like_refl _)),
    fun _ s => unserved (μ := Sha3.squeezing Is 1) c ⟨_, by decide, _, _, ok.1 (136, 6) (by decide)⟩
      (s _ _ (.inr ⟨rfl, 1, by decide, rfl⟩) _ (like_refl _))⟩

variable {api : String → Meaning → Prop} {P : Program}

/-- The contracts `R` in `Proved` are not empty. -/
theorem some_contract {R claim : Perm → String → Meaning → Prop} (h : Needs (claim Spec.Keccak.real) P) (k : Blind P R claim) :
    ∃ f μ, R Spec.Keccak.real f μ := Classical.byContradiction fun n =>
  h (fun _ _ _ => []) fun _ _ a g l => (k.steady _ (fun f μ r => (n ⟨f, μ, r⟩).elim) a g l).serves

/-- The results `E` in `Joined` are not empty. -/
theorem some_result {E : Results} {κ} (h : Needs api P)
    (k : ∀ X : Outside, (∀ f args m, (∃ r, E f args m r) → ∃ r, E f args m r ∧ X f args m = some r) →
      ∀ f μ, api f μ → ∀ g, Like μ.sig g → Calm P X κ f { μ with sig := g }) : ∃ f a m r, E f a m r := Classical.byContradiction fun n =>
  h _ fun f μ a g l m args ins p q r s t =>
    let ⟨_, c⟩ := k _ (fun f a m ⟨r, e⟩ => (n ⟨f, a, m, r, e⟩).elim) f μ a g l
    let ⟨v, m', l, ev, _, r⟩ := c m args ins p q r s t
    ⟨v, m', l, ev, trivial, r⟩

end PQ.Alone
