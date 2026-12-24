import Gyre.Async.Proof.Forms.AnnexChain
import Gyre.Async.Proof.Forms.Shape
import Gyre.Async.Statement.Game.Signing
open Gyre.Async.Arith Gyre.Async.Circuit Common
noncomputable section
namespace Gyre.Async
open Gyre.Async.Arith Gyre.Async.Arith.Forms

def prepareSigs : List Forms.Sig :=
  [.fresh 80453, .fresh 5635, .fresh 5635, .multiply 86088, .fresh 2830, .fresh 5660, .multiply 11295, .multiply 2830,
    .reveal 1536] ++ products 24
def finishSigs : List Forms.Sig := [.reveal 308, .hash, .hash, .reveal 1280, .reveal 1536, .reveal 640]

section Circuits
variable {S : Type} [AddCommGroup S] [Module Fq S] [One S]
theorem products_succ (n : ℕ) : products (n + 1) = products n ++ ([.fresh 1536, .multiply 1536] ++ []) := by
  simp [products, List.replicate_succ']
theorem follows_pairs (b : ℕ → Vec 6 S) : ∀ n, Follows (fun _ => False) (Circuit.pairs b n) (products n)
  | 0 => .done _
  | n + 1 => by
    rw [products_succ, Circuit.pairs]
    exact (follows_pairs b n).bind fun _ => (Follows.product _ _).bind fun _ => .done _
attribute [local irreducible] passing Circuit.pairs
theorem follows_rounding (d : Vec 6 Fq) (u r4 : Vec 6 S) (ub b : ℕ → Vec 6 S) :
    Follows (fun _ => False) (rounding d u r4 ub b) (products 24) := by
  unfold rounding
  have P {f : Vec 6 S → Arith.Circ S (Vec 6 S)} {x y : Vec 6 S} {L : List Forms.Sig} (h : ∀ a, Follows (fun _ => False) (f a) L) :
      Follows (fun _ => False) (product x y >>= f) (.fresh 1536 :: .multiply 1536 :: L) :=
    Follows.bind (L := [_, _]) (.product x y) h
  exact Follows.bind (L := [_, _]) (.differ _ _) fun _ => Follows.bind (L := [_, _]) (.differ _ _) fun _ =>
    Follows.bind (L := [_, _]) (.differ _ _) fun _ => Follows.bind (L := products 7) (follows_pairs _ 7) fun _ =>
    P fun _ => P fun _ => P fun _ => P fun _ => P fun _ => P fun _ => P fun _ => P fun _ => P fun _ => P fun _ =>
    P fun _ => P fun _ => P fun _ => P fun _ => .done _
attribute [local irreducible] rounding

theorem follows_prepare (A : Arith.Mat) : Follows (· = none) (prepare A : Arith.Circ S _) prepareSigs := by
  unfold prepare
  generalize @passing = pass
  revert pass
  as_aux_lemma =>
    intro pass
    refine Follows.bind (L := [_]) (.call (.fresh _)) fun a => Follows.bind (L := [_]) (.call (.fresh _)) fun t =>
      Follows.bind (L := [_]) (.call (.fresh _)) fun l => Follows.bind (L := [_]) (.call (.multiply _ _ _ _)) fun one => ?_
    dsimp only
    rcases pass 80450 fun x : Fin 80453 => one (.castAdd _ x) ≠ 0 with _ | place
    · exact .stop _ rfl
    refine Follows.bind (L := [_]) (.call (.fresh _)) fun g => Follows.bind (L := [_]) (.call (.fresh _)) fun l' =>
      Follows.bind (L := [_]) (.call (.multiply _ _ _ _)) fun two => ?_
    rcases pass 5632 fun x : Fin 5635 => two (.natAdd _ x) ≠ 0 with _ | third
    · exact .stop _ rfl
    refine Follows.bind (L := [_]) (.call (.multiply _ _ _ _)) fun test => ?_
    rcases pass 2816 fun s => ¬ IsSquare (test s) with _ | slot
    · exact .stop _ rfl
    exact Follows.bind (L := [_]) (.call (.reveal _ _)) fun d =>
      Follows.bind (L := products 24) (L' := []) (follows_rounding ..) fun _ => .done _

theorem follows_finish (A : Arith.Mat) (t : Vec 6 Fq) (s1 : Vec 5 S) (r : Ready S) (mu : Bytes) :
    Follows (fun _ => True) (finish A t s1 r mu) finishSigs := by
  unfold finish
  refine Follows.bind (L := [_]) (.call (.reveal _ _)) fun e => Follows.bind (L := [_]) (.call (.hash _)) fun o =>
    Follows.bind (L := [_]) (.call (.hash _)) fun o' => Follows.bind (L := [_]) (.call (.reveal _ _)) fun psi =>
    Follows.bind (L := [_]) (.call (.reveal _ _)) fun psi' => ?_
  dsimp only
  split
  · exact .ask (x := .reveal _ _) fun _ => .done _
  · exact .stop _ trivial
end Circuits

theorem openSigs_prepare : openSigs prepareSigs = [.multiply 86088, .multiply 11295, .multiply 2830, .reveal 1536] ++
    List.replicate 24 (.multiply 1536) := by decide
theorem freshTotal_prepare : freshTotal prepareSigs = 137077 := by decide
theorem openSigs_finish : openSigs finishSigs = [.reveal 308, .reveal 1280, .reveal 1536, .reveal 640] := by decide
theorem freshTotal_finish : freshTotal finishSigs = 0 := by decide
theorem prepare_no_hash : Sig.hash ∉ prepareSigs := by decide

theorem mem_group {i k : ℕ} : i ∈ group k ↔ i < 28 ∧ stepAt i = k := by
  simp [group, List.mem_filter]
theorem stage_lt {i : ℕ} (h : i < 28) : stepAt i < 11 := by unfold stepAt; split_ifs <;> omega

section Same
variable {S : Type} [AddCommGroup S] [Module Fq S] [One S] (H : Bytes → Common.Out) (sup : ℕ → S) (A : Arith.Mat)
def SameCalls {α : Type} (n : ℕ) (c c' : Arith.Circ S α) : Prop :=
  ∀ u X X', X.length = n → X'.length = n → opens H sup c u X = opens H sup c' u X'
def Blind {α : Type} (n k : ℕ) (c : Arith.Circ S α) : Prop :=
  ∀ u P X X', P.length = n → X.length = k → X'.length = k → opens H sup c u (P ++ X) = opens H sup c u (P ++ X')
section
variable {H sup} {α : Type} {n k j : ℕ}
omit [AddCommGroup S] [Module Fq S] [One S] in
theorem SameCalls.reveal (v : Fin k → S) {f f' : (Fin k → Fq) → Arith.Circ S α} (h : ∀ a a', SameCalls H sup n (f a) (f' a')) :
    SameCalls H sup (n + 1) (Arith.reveal v >>= f) (Arith.reveal v >>= f')
  | u, _ :: X, _ :: X', e, e' => congrArg (_ :: ·) (h _ _ u X X' (Nat.succ.inj e) (Nat.succ.inj e'))
theorem SameCalls.head (x y : Fin k → S) (f f' : (Fin k → S) → Arith.Circ S α) :
    SameCalls H sup 0 (Arith.product x y >>= f) (Arith.product x y >>= f') := fun _ X X' h h' => by
  rw [List.length_eq_zero_iff.1 h, List.length_eq_zero_iff.1 h']; rfl
theorem SameCalls.product (x y : Fin k → S) {f f' : (Fin k → S) → Arith.Circ S α} (h : ∀ a a', SameCalls H sup n (f a) (f' a')) :
    SameCalls H sup (n + 1) (Arith.product x y >>= f) (Arith.product x y >>= f')
  | u, _ :: X, _ :: X', e, e' => congrArg (_ :: ·) (h _ _ (u + k) X X' (Nat.succ.inj e) (Nat.succ.inj e'))
theorem SameCalls.differ (x y : Vec 6 S) {f f' : Vec 6 S → Arith.Circ S α} (h : ∀ a a', SameCalls H sup n (f a) (f' a')) :
    SameCalls H sup (n + 1) (Arith.differ x y >>= f) (Arith.differ x y >>= f')
  | u, _ :: X, _ :: X', e, e' => congrArg (_ :: ·) (h _ _ (u + 6 * 256) X X' (Nat.succ.inj e) (Nat.succ.inj e'))
theorem pairs_succ (b : ℕ → Vec 6 S) (m : ℕ) (g : (ℕ → Vec 6 S) → Arith.Circ S α) : Circuit.pairs b (m + 1) >>= g =
    Circuit.pairs b m >>= fun a => product (b (2 * m + 10)) (b (2 * m + 9)) >>= fun v => g (Function.update a m v) := by
  rw [Circuit.pairs]; simp only [bind_assoc, pure_bind]
theorem SameCalls.pairs (b : ℕ → Vec 6 S) : ∀ (m : ℕ) {n : ℕ} {f f' : (ℕ → Vec 6 S) → Arith.Circ S α},
    (∀ a a', SameCalls H sup n (f a) (f' a')) → SameCalls H sup (n + m) (Circuit.pairs b m >>= f) (Circuit.pairs b m >>= f')
  | 0, _, _, _, h => h _ _
  | m + 1, n, f, f', h => by
    rw [pairs_succ, pairs_succ, show n + (m + 1) = n + 1 + m by omega]
    exact SameCalls.pairs b m fun _ _ => .product _ _ fun _ _ => h _ _
omit [AddCommGroup S] [Module Fq S] [One S] in
theorem Blind.here {c : Arith.Circ S α} (h : SameCalls H sup j c c) : Blind H sup 0 j c := fun u P X X' e => by
  rw [List.length_eq_zero_iff.1 e]; exact h u X X'
omit [AddCommGroup S] [Module Fq S] [One S] in
theorem Blind.reveal (v : Fin k → S) {f : (Fin k → Fq) → Arith.Circ S α} (h : ∀ a, Blind H sup n j (f a)) :
    Blind H sup (n + 1) j (Arith.reveal v >>= f)
  | u, _ :: P, X, X', e, e1, e2 => congrArg (_ :: ·) (h _ u P X X' (Nat.succ.inj e) e1 e2)
theorem Blind.product (x y : Fin k → S) {f : (Fin k → S) → Arith.Circ S α} (h : ∀ a, Blind H sup n j (f a)) :
    Blind H sup (n + 1) j (Arith.product x y >>= f)
  | u, _ :: P, X, X', e, e1, e2 => congrArg (_ :: ·) (h _ (u + k) P X X' (Nat.succ.inj e) e1 e2)
theorem Blind.differ (x y : Vec 6 S) {f : Vec 6 S → Arith.Circ S α} (h : ∀ a, Blind H sup n j (f a)) :
    Blind H sup (n + 1) j (Arith.differ x y >>= f)
  | u, _ :: P, X, X', e, e1, e2 => congrArg (_ :: ·) (h _ (u + 6 * 256) P X X' (Nat.succ.inj e) e1 e2)
theorem Blind.pairs (b : ℕ → Vec 6 S) : ∀ (m : ℕ) {n : ℕ} {f : (ℕ → Vec 6 S) → Arith.Circ S α},
    (∀ a, Blind H sup n j (f a)) → Blind H sup (n + m) j (Circuit.pairs b m >>= f)
  | 0, _, _, h => h _
  | m + 1, n, f, h => by
    rw [pairs_succ, show n + (m + 1) = n + 1 + m by omega]
    exact Blind.pairs b m fun _ => .product _ _ fun _ => h _
attribute [local irreducible] Circuit.pairs digit differ product
variable (u r4 : Vec 6 S) (ub b : ℕ → Vec 6 S)
theorem rounding_first (d d' : Vec 6 Fq) (g g' : Vec 6 S → Arith.Circ S α) :
    SameCalls H sup 9 (rounding d u r4 ub b >>= g) (rounding d' u r4 ub b >>= g') := by
  simp only [rounding, bind_assoc]
  refine .differ _ _ fun _ _ => .differ _ _ fun _ _ => .differ _ _ fun _ _ => ?_
  rw [pairs_succ b 6, pairs_succ b 6]
  refine SameCalls.pairs (n := 0) b 6 fun _ _ => ?_
  exact .head _ _ _ _
theorem rounding_later (d : Vec 6 Fq) (g : Vec 6 S → Arith.Circ S α) (h : n = 0 ∧ j = 5 ∨ (n = 6 ∨ n = 8 ∨ n = 10) ∧ j = 1) :
    Blind H sup (n + 7 + 3) j (rounding d u r4 ub b >>= g) := by
  simp only [rounding, bind_assoc]
  refine .differ _ _ fun _ => .differ _ _ fun _ => .differ _ _ fun _ => .pairs _ 7 fun _ => ?_
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩
  · exact .here (.product _ _ fun _ _ => .product _ _ fun _ _ => .product _ _ fun _ _ => .product _ _ fun _ _ =>
      .product _ _ fun _ _ => .head _ _ _ _)
  all_goals
    repeat refine .product _ _ fun _ => ?_
    exact .here (.product _ _ fun _ _ => .head _ _ _ _)
end
attribute [local irreducible] passing rounding
theorem prepare_blind {n j : ℕ} (h : n = 0 ∧ j = 10 ∨ n = 11 ∧ j = 5 ∨ (n = 17 ∨ n = 19 ∨ n = 21) ∧ j = 1) :
    Blind H sup (n + 3) j (prepare A)
  | u, a0 :: a1 :: a2 :: P, X, X', e, e1, e2 => by
    have e : P.length = n := by simpa using e
    unfold prepare
    generalize @passing = pass
    revert pass
    as_aux_lemma =>
      intro pass
      simp only [product, fresh, multiply, Coin.call, bind, Coin.Prog.bind, pure, opens, List.cons_append]
      split
      · simp only [opens]
        split
        · simp only [opens]
          split
          · refine congrArg (fun z => _ :: _ :: _ :: z) ?_
            rcases h with ⟨rfl, rfl⟩ | h
            · exact Blind.here (.reveal _ fun _ _ => rounding_first _ _ _ _ _ _ _ _) _ P X X' e e1 e2
            · obtain ⟨m, rfl, hm⟩ : ∃ m, n = m + 7 + 3 + 1 ∧ (m = 0 ∧ j = 5 ∨ (m = 6 ∨ m = 8 ∨ m = 10) ∧ j = 1) :=
                ⟨n - 11, by omega, by omega⟩
              exact Blind.reveal _ (fun _ => rounding_later _ _ _ _ _ _ hm) _ P X X' e e1 e2
          · rfl
        · rfl
      · rfl
variable {H sup}
omit [One S] in
theorem Blind.same {α : Type} {c : Arith.Circ S α} {n j i : ℕ} (h : Blind H sup n j c) (u : ℕ) {a a' : ℕ → List Fq}
    (hn : n ≤ i) (hj : i ≤ n + j) (ha : ∀ i' < n, a i' = a' i') :
    (opens H sup c u ((List.range i).map a))[i]? = (opens H sup c u ((List.range i).map a'))[i]? := by
  have fill (x : ℕ → List Fq) : (opens H sup c u ((List.range i).map x))[i]? = (opens H sup c u ((List.range n).map x ++
      (((List.range i).map x).drop n ++ List.replicate (n + j - i) [])))[i]? := by
    rw [← opens_append H sup c u _ (List.replicate (n + j - i) []) i (by simp), ← List.append_assoc]
    congr 3
    conv_lhs => rw [← List.take_append_drop n ((List.range i).map x), ← List.map_take, List.take_range, Nat.min_eq_left hn]
  rw [fill a, fill a', List.map_congr_left fun i' hi' => ha i' (List.mem_range.1 hi')]
  exact congrArg (·[i]?) (h u _ _ _ (by simp) (by simp; omega) (by simp; omega))
end Same

end Gyre.Async
