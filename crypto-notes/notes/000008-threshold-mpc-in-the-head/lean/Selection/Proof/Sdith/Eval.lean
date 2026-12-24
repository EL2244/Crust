import Selection.Proof.Eval
import Selection.Proof.Ratio.Mass
import Selection.Spec.Sdith.Statements
/-! The routines draw no coins, and their values. -/
namespace Selection.Sdith
open Faest Seeds
open Faest.Prog hiding pure bind
open Eval (ev det_bind det_ask ev_bind ev_pure lift_det det_lift)
variable {S : Sig} {α β : Type} {P : Params}

abbrev Fns (P : Params) := (q : (O P).Q) → (O P).R q

theorem det_each {g : α → Prog S β} (h : ∀ a, Deterministic (g a)) (l : List α) (done) :
    Deterministic (each g l done) := by
  induction l generalizing done with
  | nil => trivial
  | cons a l ih => exact det_bind (h a) fun _ => ih _

theorem ev_each_from (F : (q : S.Q) → S.R q) (g : α → Prog S β) (l : List α) (done) :
    ev F (each g l done) = done ++ (l.map fun a => ev F (g a)).toArray := by
  induction l generalizing done with
  | nil => simp [each]
  | cons a l ih => simp only [each, ev_bind, ih]; simp

@[simp] theorem ev_each (F : (q : S.Q) → S.R q) (g : α → Prog S β) (l : List α) :
    ev F (each g l) = (l.map fun a => ev F (g a)).toArray := by simp [ev_each_from]

theorem det_enc (k p) : Deterministic (enc (P := P) k p) := det_ask _
theorem det_hash (t x) : Deterministic (hash (P := P) t x) := det_ask _
theorem det_encAll {m} (k) (xs : Blocks 128 m) : Deterministic (encAll (P := P) k xs) :=
  det_bind (det_each (det_enc k) _ _) fun _ => trivial
def matrixColumn (seed : Block) (j : Nat) : Prog (O P) (Word 432) := do
  let b ← encAll seed (.ofFn fun t : Fin 4 => .ofNat 128 (4 * j + t))
  pure ⟨(b[3] ++ b[2] ++ b[1] ++ b[0]).setWidth 432⟩
theorem matrix_eq (s) : matrix (P := P) s = each (matrixColumn s) (List.range 9928) := by
  delta matrix; generalize List.range 9928 = l; rfl
theorem det_matrix (s) : Deterministic (matrix (P := P) s) := by
  rw [matrix_eq]; generalize List.range 9928 = l
  exact det_each (fun _ => by unfold matrixColumn; exact det_bind (det_encAll _ _) fun _ => trivial) _ _
theorem det_acceptedWords (s n found) : Deterministic (acceptedWords (P := P) s n found) := by
  induction n generalizing found with
  | zero => trivial
  | succ n ih =>
    unfold acceptedWords
    split
    · trivial
    · exact det_bind (det_enc _ _) fun _ => ih _
theorem det_keyPair (s pos) : Deterministic (keyPair (P := P) s pos) := det_bind (det_matrix _) fun _ => trivial
theorem det_children (k salt v) : Deterministic (children (P := P) k salt v) := det_encAll _ _
theorem det_leafValues (k salt v) : Deterministic (leafValues (P := P) k salt v) := det_encAll _ _
theorem det_below (salt v k) : Deterministic (below (P := P) salt v k) := by
  fun_induction below (P := P) salt v k with
  | case1 v k h ih1 ih2 =>
    exact det_bind (det_children _ _ _) fun _ => det_bind (ih1 _) fun _ => det_bind (ih2 _) fun _ => trivial
  | case2 => trivial
theorem det_nodesBelow (salt z a) : Deterministic (nodesBelow (P := P) salt z a) :=
  det_bind (det_each (fun _ => det_below _ _ _) _ _) fun _ => trivial
theorem det_expand (salt o) : Deterministic (expand (P := P) salt o) :=
  det_bind (det_nodesBelow _ _ _) fun _ =>
    det_bind (det_each (fun v => by cases o.outs.lookup v; exact det_leafValues _ _ _; trivial) _ _) fun _ => trivial
theorem det_auxDigest (salt coms aux) : Deterministic (auxDigest (P := P) salt coms aux) :=
  det_bind (det_each (fun _ => det_hash _ _) _ _) fun _ => det_bind (det_hash _ _) fun _ => det_hash _ _
theorem det_checkMatrix (h) : Deterministic (checkMatrix (P := P) h) := det_bind (det_hash _ _) fun _ => trivial
theorem det_linesDigest (h y b) : Deterministic (linesDigest (P := P) h y b) := det_hash _ _
theorem det_constraints (pk h) : Deterministic (constraints (P := P) pk h) :=
  det_bind (det_matrix _) fun _ => det_bind (det_hash _ _) fun _ => trivial
theorem det_prove (pk w salt l) : Deterministic (prove (P := P) pk w salt l) :=
  det_bind (det_auxDigest _ _ _) fun _ => det_bind (det_checkMatrix _) fun _ => det_bind (det_linesDigest _ _ _) fun _ =>
    det_bind (det_constraints _ _) fun _ => trivial
theorem det_preFrom (pk w salt r) : Deterministic (preFrom (P := P) pk w salt r) :=
  det_bind (det_expand _ _) fun _ => det_bind (det_prove _ _ _ _) fun _ => trivial
theorem det_preWith (pk w salt o) : Deterministic (preWith (P := P) pk w salt o) :=
  det_bind (det_expand _ _) fun _ => det_prove _ _ _ _
theorem det_recompute (pk salt i z c y free) : Deterministic (recompute (P := P) pk salt i z c y free) :=
  det_bind (det_expand _ _) fun _ => det_bind (det_auxDigest _ _ _) fun _ => det_bind (det_checkMatrix _) fun _ =>
    det_bind (det_linesDigest _ _ _) fun _ => det_bind (det_constraints _ _) fun _ => trivial

variable {f : Fns P}

theorem withFns_det {p : Prog (O P) α} (hp : Deterministic p) : withFns f p = .pure (ev (S := O P) f p) := lift_det hp

theorem yields_iff {p : Prog (O P) α} (hp : Deterministic p) {a : α} : Yields f p a ↔ ev (S := O P) f p = a := by
  show withFns f p = _ ↔ _
  rw [withFns_det hp]; exact ⟨fun h => by injection h, fun h => h ▸ rfl⟩

@[simp] theorem ev_encAll {m} (k) (xs : Blocks 128 m) :
    ev (S := O P) f (encAll k xs) = xs.map fun x => (f (.enc k x) : Block) := by
  simp only [encAll, ev_bind, ev_pure, ev_each]
  ext j hj : 1
  simp [enc]; rfl

/-! Facts on the hidden leaves that several files use. -/

theorem tau_pos (P : Params) : 0 < P.tau := by cases P <;> decide

theorem get_lt (i : Indices P) (e : Nat) : i.get e < P.N := (i.val.extractLsb' _ _).isLt

theorem place_lt {e j : Nat} (he : e < P.tau) (hj : j < P.N) : j * P.tau + e < P.leaves := by
  have : (j + 1) * P.tau ≤ P.N * P.tau := Nat.mul_le_mul_right _ hj
  rw [Params.leaves, Nat.mul_comm P.tau]; grind

theorem place_inj {e j e' j' : Nat} (he : e < P.tau) (he' : e' < P.tau) (h : j * P.tau + e = j' * P.tau + e') :
    e = e' ∧ j = j' := by
  have h1 := congrArg (· % P.tau) h
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt he'] at h1
  subst h1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (tau_pos P) (by omega)⟩

theorem mem_leaves {i : Indices P} {v : Nat} : v ∈ i.leaves ↔ ∃ e < P.tau, v = P.leaves + i.get e * P.tau + e := by
  simp [Indices.leaves, eq_comm]

theorem length_leaves (i : Indices P) : i.leaves.length = P.tau := by simp [Indices.leaves]

theorem nodup_leaves (i : Indices P) : i.leaves.Nodup := by
  refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {a b} ha hb h e => ?_)
  have := place_inj (List.mem_range.1 ha) (List.mem_range.1 hb) (j := i.get a) (j' := i.get b) (by omega)
  omega

end Selection.Sdith
