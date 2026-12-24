import Selection.Proof.Eval
import Selection.Spec.Mqom.Statements
/-! The routines draw no coins. -/
namespace Selection.Mqom
open Faest
open Faest.Prog hiding pure bind
variable {S : Sig} {α β : Type} {P : Params}

export Eval (ev ex det_bind det_ask det_pure det_lift lift_det ev_pure ev_pure' ev_bind ev_bind' ev_lift
  ex_bind ex_pure ex_det ex_mono ex_const ex_lift ex_bits ex_vec avg_pos avg_set)

variable {F : (q : S.Q) → S.R q}

theorem det_tabulate {n : Nat} {g : Fin n → Prog S α} (h : ∀ i, Deterministic (g i)) :
    Deterministic (tabulate n g) := by
  induction n with
  | zero => trivial
  | succ n ih => exact det_bind (ih fun _ => h _) fun _ => det_bind (h _) fun _ => trivial

@[simp] theorem ev_tabulate (n : Nat) (g : Fin n → Prog S α) :
    ev F (tabulate n g) = Vector.ofFn fun i => ev F (g i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tabulate, ev_bind, ev_pure, ih, Vector.ofFn_succ]; rfl

theorem det_mapM {d : Nat} {g : α → Prog S β} (h : ∀ a, Deterministic (g a)) (t : Tree α d) :
    Deterministic (t.mapM g) := by
  induction t with
  | leaf a => exact det_bind (h a) fun _ => trivial
  | node l r il ir => exact det_bind il fun _ => det_bind ir fun _ => trivial

@[simp] theorem ev_mapM {d : Nat} (g : α → Prog S β) (t : Tree α d) :
    ev F (t.mapM g) = t.map fun a => ev F (g a) := by
  induction t with
  | leaf a => simp [Tree.mapM, Tree.map]
  | node l r il ir => simp [Tree.mapM, Tree.map, il, ir]

theorem det_enc (k p : K) : Deterministic (enc (P := P) k p) := det_ask _
theorem det_hash (t x) : Deterministic (hash (P := P) t x) := det_ask _
theorem det_dm (k u : K) : Deterministic (dm (P := P) k u) := det_bind (det_ask _) fun _ => trivial

theorem det_equations (s) : Deterministic (equations (P := P) s) :=
  det_tabulate fun _ => det_bind (det_hash _ _) fun _ => det_bind (det_tabulate fun _ => det_enc _ _) fun _ => trivial
theorem det_publicKey (w s) : Deterministic (publicKey (P := P) w s) := det_bind (det_equations _) fun _ => trivial
theorem det_expand (key h u) : Deterministic (expand (P := P) key h u) := by
  induction h generalizing u with
  | zero => trivial
  | succ h ih => exact det_bind (det_dm _ _) fun _ => det_bind (ih _) fun _ => det_bind (ih _) fun _ => trivial
theorem det_correlated (key d δ ρ) : Deterministic (correlated (P := P) key d δ ρ) := by
  cases d
  · trivial
  · exact det_bind (det_expand _ _ _) fun _ => det_bind (det_expand _ _ _) fun _ => trivial
theorem det_expandOpen (key i z d) : Deterministic (expandOpen (P := P) key i z d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact det_bind (det_expand _ _ _) fun _ => det_bind ih fun _ => trivial
theorem det_recover (key i d y) : Deterministic (recover (P := P) key i d y) := by
  induction d generalizing y with
  | zero => trivial
  | succ d ih => exact det_bind (det_expand _ _ _) fun _ => det_bind (ih _) fun _ => trivial
theorem det_leaf (salt e u) : Deterministic (leaf (P := P) salt e u) :=
  det_bind (det_dm _ _) fun _ => det_bind (det_dm _ _) fun _ => det_bind (det_enc _ _) fun _ =>
    det_bind (det_enc _ _) fun _ => det_bind (det_enc _ _) fun _ => trivial
theorem det_leavesWith (salt e i z hd) : Deterministic (leavesWith (P := P) salt e i z hd) :=
  det_bind (det_expandOpen _ _ _ _) (det_mapM fun u => by cases u; trivial; exact det_leaf _ _ _)
theorem det_gamma (c) : Deterministic (gamma (P := P) c) := det_bind (det_hash _ _) fun _ => trivial
theorem det_line (eqs w salt e t) : Deterministic (line (P := P) eqs w salt e t) :=
  det_bind (det_hash _ _) fun _ => det_bind (det_gamma _) fun _ => trivial
theorem det_evalLine (eqs y salt e i t aux a) : Deterministic (evalLine (P := P) eqs y salt e i t aux a) :=
  det_bind (det_hash _ _) fun _ => det_bind (det_gamma _) fun _ => trivial
theorem det_finish (pk w salt l) : Deterministic (finish (P := P) pk w salt l) :=
  det_bind (det_equations _) fun _ => det_bind (det_tabulate fun _ => det_line _ _ _ _ _) fun _ => trivial
theorem det_allLeaves (δ salt r) : Deterministic (allLeaves (P := P) δ salt r) :=
  det_tabulate fun _ => det_bind (det_correlated _ _ _ _) (det_mapM (det_leaf _ _))
theorem det_preFrom (pk w salt r) : Deterministic (preFrom (P := P) pk w salt r) :=
  det_bind (det_allLeaves _ _ _) (det_finish _ _ _)
theorem det_openedNodes (salt i y) : Deterministic (openedNodes (P := P) salt i y) :=
  det_tabulate fun _ => det_bind (det_recover _ _ _ _) fun _ => trivial
theorem det_encode (pub a id y) : Deterministic (encode (P := P) pub a id y) := by
  refine det_bind (det_search _ _) fun r => ?_
  match r with
  | none => trivial
  | some (_, _) => exact det_bind (det_openedNodes _ _ _) fun _ => trivial
theorem det_recompute (pk salt i z c aux a) : Deterministic (recompute (P := P) pk salt i z c aux a) :=
  det_bind (det_equations _) fun _ =>
    det_bind (det_tabulate fun _ => det_bind (det_leavesWith _ _ _ _ _) fun _ => det_evalLine _ _ _ _ _ _ _ _) fun _ => trivial
theorem det_released (salt i z) : Deterministic (released (P := P) salt i z) :=
  det_bind (det_tabulate fun _ => det_expandOpen _ _ _ _) fun _ => trivial
theorem det_preWith (pk w salt i z c a b) : Deterministic (preWith (P := P) pk w salt i z c a b) :=
  det_bind (det_tabulate fun _ => det_leavesWith _ _ _ _ _) (det_finish _ _ _)
theorem det_verify (pk σ) : Deterministic (verify (P := P) pk σ) := by
  cases σ with
  | none => trivial
  | some σ =>
    refine det_bind (det_lift (fun q => det_ask (S := VerSig (O P) 2 256 1 256) (.other q)) (det_deriveChallenge _ _)) fun r => ?_
    cases r with
    | none => trivial
    | some i =>
      exact det_bind (det_lift (fun q => det_ask (S := VerSig (O P) 2 256 1 256) (.other q)) (det_recompute _ _ _ _ _ _ _)) fun _ => det_bind (det_ask _) fun _ =>
        det_bind (det_ask _) fun _ => det_bind (det_ask _) fun _ => trivial

abbrev Fns (P : Params) := (q : (O P).Q) → (O P).R q

variable {f : Fns P}

theorem run_det {p : Prog (O P) α} (hp : Deterministic p) : run f p = .pure (ev (S := O P) f p) := lift_det hp

theorem yields_iff {p : Prog (O P) α} (hp : Deterministic p) {a : α} : Yields f p a ↔ ev (S := O P) f p = a := by
  show run f p = _ ↔ _
  rw [run_det hp]; exact ⟨fun h => by injection h, fun h => h ▸ rfl⟩

end Selection.Mqom
