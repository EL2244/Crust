import Sylvanite.Spec.Math.Nizk.Defs
import Sylvanite.Spec.Lemmas.Math.Merkle
import Sylvanite.Spec.Lemmas.Eqns.Spec.Oracle
/-!
Prover and verifier are natural in the oracle. Under the random oracle they toss no coins, make boundedly many
queries, and on a fixed function run as with that function for oracle.
-/
namespace Sylvanite.Nizk
open Merkle
variable {St Wit Coins Msg Part Leaf X D : Type}

section Sim
variable {m : Type → Type*} {n : Type → Type*} [Monad m] [Monad n] (S : Sim m n)

theorem sim_mapM [LawfulMonad m] [LawfulMonad n] {α β : Type} {f : α → m β} {g : α → n β}
    (h : ∀ a, S.rel (f a) (g a)) (l : List α) : S.rel (l.mapM f) (l.mapM g) := by
  induction l with
  | nil => rw [List.mapM_nil, List.mapM_nil]; exact S.pure _
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact S.bind (h a) fun _ => S.bind ih fun _ => S.pure _

/-- Two oracles whose calls are related one by one. -/
structure Oracle.Rel (O : Oracle m St Msg Leaf D X) (O' : Oracle n St Msg Leaf D X) : Prop where
  hash : ∀ q, S.rel (O.hash q) (O'.hash q)
  xof : ∀ q, S.rel (O.xof q) (O'.xof q)

variable {S} {O : Oracle m St Msg Leaf D X} {O' : Oracle n St Msg Leaf D X}
  (h : Oracle.Rel S O O') (P : Iop St Wit Coins Msg Part Leaf X)
include h

theorem Oracle.Rel.rounds (st w c r h₀ ms xs) :
    S.rel (P.rounds O st w c r h₀ ms xs) (P.rounds O' st w c r h₀ ms xs) := by
  induction r generalizing h₀ ms xs with
  | zero => exact S.pure _
  | succ r ih =>
    refine S.bind (h.xof _) fun x => ?_
    dsimp only
    split
    · exact S.bind (h.hash _) fun _ => ih ..
    · exact S.pure _

theorem Oracle.Rel.findNonce (h₀ r s) : S.rel (P.findNonce O h₀ r s) (P.findNonce O' h₀ r s) := by
  induction r generalizing s with
  | zero => exact S.pure _
  | succ r ih =>
    refine S.bind (h.xof _) fun x => ?_
    split
    · exact S.pure _
    · exact ih _

omit P in
theorem Oracle.Rel.replay (h₀ xs ms) : S.rel (Iop.replay O h₀ xs ms) (Iop.replay O' h₀ xs ms) := by
  induction ms generalizing h₀ xs with
  | nil => exact S.pure _
  | cons mi ms ih => exact S.bind (h.xof _) fun _ => S.bind (h.hash _) fun _ => ih ..

variable [LawfulMonad m] [LawfulMonad n]

theorem Oracle.Rel.hashLeaves (f) : S.rel (P.hashLeaves O f) (P.hashLeaves O' f) :=
  sim_mapM S (fun _ => h.hash _) _

theorem Oracle.Rel.prove [Inhabited D] (st w c) : S.rel (P.prove O st w c) (P.prove O' st w c) := by
  refine S.bind (h.hash _) fun _ => S.bind (h.hashLeaves P _) fun _ =>
    S.bind (S.build (fun _ _ _ => h.hash _) ..) fun _ => S.bind (h.hash _) fun _ =>
    S.bind (h.rounds P ..) fun o => ?_
  rcases o with _ | ⟨h₁, ms, xs⟩
  · exact S.pure _
  refine S.bind (h.findNonce P ..) fun o => ?_
  rcases o with _ | ⟨nonce, x⟩
  · exact S.pure _
  dsimp only
  split <;> exact S.pure _

theorem Oracle.Rel.verify [DecidableEq D] (st π) : S.rel (P.verify O st π) (P.verify O' st π) := by
  refine S.bind (h.hash _) fun _ => S.bind (h.hash _) fun _ => S.bind (h.replay ..) fun _ =>
    S.bind (h.xof _) fun x => ?_
  split
  · exact S.pure _
  · exact S.bind (sim_mapM S (fun _ => S.bind (h.hash _) fun _ => S.pure _) _) fun _ =>
      S.bind (S.root (fun _ _ _ => h.hash _) ..) fun _ => S.pure _
end Sim

section Graded
variable {m : Type → Type*} [Monad m] [LawfulMonad m] (G : Graded m)

theorem graded_mapM {α β : Type} {f : α → m β} (h : ∀ a, G.le (f a) 1) (l : List α)
    {γ : Type} {c : List β → m γ} {k : ℕ} (hc : ∀ r, r.length = l.length → G.le (c r) k) :
    G.le (l.mapM f >>= c) (l.length + k) := by
  induction l generalizing c with
  | nil => rw [List.mapM_nil, pure_bind]; exact G.mono (hc _ rfl) (by simp)
  | cons a l ih =>
    rw [List.mapM_cons]
    simp only [bind_assoc, pure_bind]
    exact G.mono (G.bind (h a) fun _ => ih fun r hr => hc _ (by simp [hr])) (by simp; omega)

variable {G} {O : Oracle m St Msg Leaf D X} (hh : ∀ q, G.le (O.hash q) 1)
  (hx : ∀ q, G.le (O.xof q) 1) (P : Iop St Wit Coins Msg Part Leaf X)
include hh hx

omit [LawfulMonad m] in
theorem graded_rounds (st w c r h₀ ms xs) : G.le (P.rounds O st w c r h₀ ms xs) (2 * r) := by
  induction r generalizing h₀ ms xs with
  | zero => exact G.pure ..
  | succ r ih =>
    refine G.mono (G.bind (k := 1 + 2 * r) (hx _) fun x => ?_) (by omega)
    dsimp only
    split
    · exact G.bind (hh _) fun _ => ih ..
    · exact G.pure ..

omit [LawfulMonad m] hh in
theorem graded_findNonce (h₀ r s) : G.le (P.findNonce O h₀ r s) r := by
  induction r generalizing s with
  | zero => exact G.pure ..
  | succ r ih =>
    refine G.mono (G.bind (k := r) (hx _) fun x => ?_) (by omega)
    split
    · exact G.pure ..
    · exact ih _

omit [LawfulMonad m] P in
theorem graded_replay (h₀ xs ms) : G.le (Iop.replay O h₀ xs ms) (2 * ms.length) := by
  induction ms generalizing h₀ xs with
  | nil => exact G.pure ..
  | cons mi ms ih =>
    exact G.mono (G.bind (hx _) fun _ => G.bind (hh _) fun _ => ih ..) (by simp; omega)

theorem graded_prove [Inhabited D] (st w c) :
    G.le (P.prove O st w c) (2 * 2 ^ P.logN + 2 * P.n + P.maxNonce + 1) := by
  have : 1 ≤ 2 ^ P.logN := Nat.one_le_two_pow
  refine G.mono (G.bind (hh _) fun _ => graded_mapM G (fun _ => hh _) _ fun _ _ =>
    G.bind (G.build (fun _ _ _ => hh _) ..) fun _ => G.bind (hh _) fun _ =>
    G.bind (k := P.maxNonce + 0) (graded_rounds hh hx P ..) fun o => ?_) (by simp; omega)
  rcases o with _ | ⟨h₁, ms, xs⟩
  · exact G.pure ..
  refine G.bind (graded_findNonce hx P ..) fun o => ?_
  rcases o with _ | ⟨nonce, x⟩
  · exact G.pure ..
  dsimp only
  split <;> exact G.pure ..

theorem graded_verify [DecidableEq D] {l : ℕ} (hl : ∀ x S, P.pos x = some S → S.length ≤ l) (st π) :
    G.le (P.verify O st π) (2 * π.msgs.length + l * (P.logN + 1) + 3) := by
  refine G.mono (G.bind (hh _) fun _ => G.bind (hh _) fun _ =>
    G.bind (graded_replay hh hx ..) fun _ =>
    G.bind (k := l * (P.logN + 1)) (hx _) fun x => ?_) (by omega)
  split
  · exact G.pure ..
  · rename_i S hS
    have h1 : (S.zip π.parts).length ≤ l := (by simp : _ ≤ S.length).trans (hl x S hS)
    refine G.mono (graded_mapM G (k := (S.zip π.parts).length * P.logN + 0)
      (fun _ => G.bind (k := 0) (hh _) fun _ => G.pure ..) _ fun r hr =>
      G.bind (hr ▸ G.root (fun _ _ _ => hh _) ..) fun _ => G.pure ..) ?_
    nlinarith [Nat.mul_le_mul_right P.logN h1]
end Graded

/-! ## Oracle programs -/
section Comp
variable {Q : Type} {R : Q → Type} {α β : Type}

instance lawfulComp : LawfulMonad (Comp Q R) := LawfulMonad.mk' _
  (id_map := fun x => by
    induction x with
    | pure a => rfl
    | query q k ih => exact congrArg _ (funext ih)
    | sample p k ih => exact congrArg _ (funext ih))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by
    induction x with
    | pure a => rfl
    | query q k ih => exact congrArg _ (funext ih)
    | sample p k ih => exact congrArg _ (funext ih))

theorem det_bind {x : Comp Q R α} {f : α → Comp Q R β} (hx : x.Det) (hf : ∀ a, (f a).Det) :
    (x >>= f).Det := by
  induction hx with
  | pure a => exact hf a
  | query q k _ ih => exact .query _ _ ih

theorem cost_mono {w : Q → ℕ} {x : Comp Q R α} {j k : ℕ} (h : x.Cost w j) (hjk : j ≤ k) :
    x.Cost w k := by
  induction h generalizing k with
  | pure a => exact .pure ..
  | query q c n _ ih =>
    rw [show k = w q + (k - w q) by omega]
    exact .query _ _ _ fun r => ih r (by omega)
  | sample p c n _ ih => exact .sample _ _ _ fun b => ih b hjk

theorem cost_bind {w : Q → ℕ} {x : Comp Q R α} {f : α → Comp Q R β} {j k : ℕ} (hx : x.Cost w j)
    (hf : ∀ a, (f a).Cost w k) : (x >>= f).Cost w (j + k) := by
  induction hx with
  | pure a => exact cost_mono (hf a) (by omega)
  | query q c n _ ih => rw [Nat.add_assoc]; exact .query _ _ _ ih
  | sample p c n _ ih => exact .sample _ _ _ ih

/-- Coin-freeness, as a relation that `pure` and `bind` keep. -/
def simDet (Q : Type) (R : Q → Type) : Sim (Comp Q R) (Comp Q R) where
  rel x _ := x.Det
  pure a := .pure a
  bind := det_bind

def gradedCost (R : Q → Type) (w : Q → ℕ) : Graded (Comp Q R) where
  le x k := x.Cost w k
  pure a k := .pure a k
  bind := cost_bind
  mono := cost_mono

theorem eval_bind (H : ∀ q, R q) (x : Comp Q R α) (f : α → Comp Q R β) :
    (x >>= f).eval H = (x.eval H).bind fun a => (f a).eval H := by
  induction x with
  | pure a => exact (PMF.pure_bind a fun a => (f a).eval H).symm
  | query q k ih => exact ih _
  | sample p k ih =>
    change p.bind _ = (p.bind _).bind _
    rw [PMF.bind_bind]; exact congrArg _ (funext ih)

/-- A program run on a fixed function returns a fixed value. -/
def simEval (H : ∀ q, R q) : Sim (Comp Q R) Id where
  rel x y := x.eval H = PMF.pure y.run
  pure _ := rfl
  bind h1 h2 := by rw [eval_bind, h1, PMF.pure_bind]; exact h2 _

theorem subst_bind {Q' : Type} {R' : Q' → Type} (h : ∀ q, Comp Q' R' (R q)) (x : Comp Q R α)
    (f : α → Comp Q R β) : (x >>= f).subst h = x.subst h >>= fun a => (f a).subst h := by
  induction x with
  | pure a => rfl
  | query q k ih =>
    change (h q >>= _) = (h q >>= _) >>= _
    rw [bind_assoc]; exact congrArg _ (funext ih)
  | sample p k ih => exact congrArg _ (funext ih)

variable [DecidableEq Q]

theorem evalLog_bind (L : Log Q R) (x : Comp Q R α) (f : α → Comp Q R β) :
    L.evalLog (x >>= f) = L.evalLog x >>= fun a => L.evalLog (f a) := by
  induction x with
  | pure a => rfl
  | query q k ih =>
    change (L.get q).bind _ = ((L.get q).bind _).bind _
    rw [Option.bind_assoc]; exact congrArg _ (funext ih)
  | sample p k ih => rfl

/-- `L'` gives every answer that `L` gives. -/
def Extends (L L' : Log Q R) : Prop := ∀ q r, L.get q = some r → L'.get q = some r

theorem Extends.refl (L : Log Q R) : Extends L L := fun _ _ h => h
theorem get_cons_ne (L : Log Q R) {q q' : Q} (r : R q) (h : q' ≠ q) :
    Log.get (⟨q, r⟩ :: L) q' = L.get q' := List.dlookup_cons_ne _ _ h

/-- Reading a program off a log. -/
def simLog (L : Log Q R) : Sim (Comp Q R) Option :=
  Sim.ofHom (fun x => L.evalLog x) (fun _ => rfl) (evalLog_bind L)

end Comp

section Rom
variable (P : Iop St Wit Coins Msg Part Leaf X)

/-- The oracle given by a fixed function. -/
def funOracle (H : ∀ q, Ans St Msg Leaf D X q) : Oracle Id St Msg Leaf D X where
  hash q := H (.inl q)
  xof q := H (.inr q)

theorem rel_det : Oracle.Rel (simDet _ _) (romOracle : Oracle _ St Msg Leaf D X) romOracle :=
  ⟨fun _ => .query _ _ fun _ => .pure _, fun _ => .query _ _ fun _ => .pure _⟩

theorem rel_eval (H : ∀ q, Ans St Msg Leaf D X q) :
    Oracle.Rel (simEval H) romOracle (funOracle H) := ⟨fun _ => rfl, fun _ => rfl⟩

theorem det_prove [Inhabited D] (st w c) :
    (P.prove (romOracle (D := D)) st w c).Det := rel_det.prove P st w c
theorem det_verify [DecidableEq D] (st π) :
    (P.verify (romOracle (D := D)) st π).Det := rel_det.verify P st π

theorem cost_ask {Q : Type} {R : Q → Type} (q : Q) : (Comp.ask (R := R) q).QBound 1 :=
  .query q _ 0 fun _ => .pure ..

theorem qbound_prove [Inhabited D] (st w c) :
    (P.prove (romOracle (D := D)) st w c).QBound (2 * 2 ^ P.logN + 2 * P.n + P.maxNonce + 1) :=
  graded_prove (G := gradedCost _ fun _ => 1) (O := romOracle)
    (fun q => cost_ask (R := Ans St Msg Leaf D X) (Sum.inl q))
    (fun q => cost_ask (R := Ans St Msg Leaf D X) (Sum.inr q)) P st w c

theorem qbound_verify [DecidableEq D] {l : ℕ} (hl : ∀ x S, P.pos x = some S → S.length ≤ l)
    (st π) : (P.verify (romOracle (D := D)) st π).QBound
      (2 * π.msgs.length + l * (P.logN + 1) + 3) :=
  graded_verify (G := gradedCost _ fun _ => 1) (O := romOracle)
    (fun q => cost_ask (R := Ans St Msg Leaf D X) (Sum.inl q))
    (fun q => cost_ask (R := Ans St Msg Leaf D X) (Sum.inr q)) P hl st π

theorem eval_prove [Inhabited D] (H : ∀ q, Ans St Msg Leaf D X q) (st w c) :
    (P.prove romOracle st w c).eval H = PMF.pure (P.prove (funOracle H) st w c).run :=
  (rel_eval H).prove P st w c
theorem eval_verify [DecidableEq D] (H : ∀ q, Ans St Msg Leaf D X q) (st π) :
    (P.verify romOracle st π).eval H = PMF.pure (P.verify (funOracle H) st π).run :=
  (rel_eval H).verify P st π

end Rom

end Sylvanite.Nizk
