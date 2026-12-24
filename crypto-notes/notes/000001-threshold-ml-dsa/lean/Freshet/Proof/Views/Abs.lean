import Freshet.Proof.Views.Plumb
import Freshet.Proof.Views.Pre
/-! # Two locks: the reduction's state read off the game's

For the target key `κ` and its share `b`, the map `absR` reads the state of the reduction's run (its copy of the game's
state, its notes, its table of `G`, the core's state and the table of `H`) off the game's state and table of both
oracles. The reduction's copy hides the target's secrets (`eraseK`). Its table of `G` lacks the pad points of honest
finalize votes of the target's views that have not opened, whose ciphertexts stand in its notes (`extraOf`). The core's
slots hold the nonces, the bindings of full digests (`bindingOf`) and whether their views opened. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}
theorem block_view {M : Bytes} {v : ℕ} (h : St.view M = v) : St.block (v / St.L) (St.body M) = M := h ▸ St.block_body M
/-- The table of `H` read at a point, or 0 where it holds nothing. -/
def lookH (T : PTab St) (x : Bytes) : Out := (T (.h x)).getD 0
/-- The target's secrets hidden, as the reduction keeps the game's state. -/
def eraseK (κ : ℕ) (s : State St) : State St :=
  let s1 := { s with keys := update s.keys κ ((s.keys κ).map fun k : Key St => { k with s := 0 }) }
  { s1 with nonces := update s.nonces κ fun n => (s.nonces κ n).map fun nn : Nonce St => { nn with y := 0 } }
/-- A full digest of view `v`: a block, the digest and an honest party that voted for it, once `D` honest parties did. -/
def fullOf (s : State St) (v : ℕ) : Option (Bytes × Dig × Fin St.N) :=
  if h : ∃ t : Bytes × Dig × Fin St.N, t.2.2 ∉ St.C ∧ (∃ c, s.v1 t.2.2 v = some (t.1, t.2.1, c)) ∧
      St.D ≤ (notarizers s v t.2.1).card then some (Classical.choose h) else none
/-- The key's polynomial coefficients of the first lock, for a digest with multipliers in the table. -/
def keyOf (s : State St) (T : PTab St) (v : ℕ) (dig : Dig) : Option (Fin (St.f + 1) → St.F) :=
  match s.locks v, T (.g (.mult dig)) with
  | some P, some α => some (keyPoly (firstLock P α))
  | _, _ => none
/-- The entry of party `i`'s table for view `v`: the number of the view's nonce and its `w₁`. -/
def entOf (s : State St) (i : Fin St.N) (v : ℕ) : Option (Fin St.L × Vec 6 (ZMod 16)) :=
  (s.tabs i (v / St.L)).bind fun t => entAt t.2 v
/-- **The binding of view `v`**: the slot that the voter's table gives it, the block, the slot's `w₁`, the salt at the
salt point, and `μ` and `c` as FIPS 204 computes them from the table of `H`. -/
def bindingOf (a : Rho × Mat) (s : State St) (T : PTab St) (v : ℕ) : Option (Fin St.L × Core.Binding) :=
  match fullOf s v with
  | some (M, dig, i) => match entOf s i v, s.keys (v / St.L), keyOf s T v dig with
    | some (n, w1), some k, some φ => (T (.g (.salt dig φ))).map fun salt =>
      let mu := take 64 (lookH T (take 64 (lookH T (PK.of a k.t).encode) ++ Core.formatted salt (St.body M)))
      let c := sampleInBall (lookH T (take 48 (lookH T (mu ++ w1Encode w1))))
      (n, ⟨St.body M, w1, salt, mu, c⟩)
    | _, _, _ => none
  | none => none
/-- The view of key `κ` whose binding takes slot `n`, with the binding. -/
def slotView (a : Rho × Mat) (κ : ℕ) (s : State St) (T : PTab St) (n : ℕ) : Option (ℕ × Core.Binding) :=
  if h : ∃ p : ℕ × Core.Binding, p.1 / St.L = κ ∧ ∃ m : Fin St.L, (m : ℕ) = n ∧ bindingOf a s T p.1 = some (m, p.2) then
    some (Classical.choose h) else none
/-- The pad of party `i`'s finalize vote in view `v`, as the table holds it. -/
def padOf (s : State St) (T : PTab St) (i : Fin St.N) (v : ℕ) : Option (Share St) :=
  match s.v3 i v, s.locks v with
  | some M, some P => match digOf s T i v M with
    | some dig => T (.g (.pad dig i (P 3 0 (St.x i))))
    | none => none
  | _, _ => none
variable (St)
/-- The pad points of honest finalize votes of the target's views that have not opened. -/
def TargetPending (κ : ℕ) (s : State St) (T : PTab St) (z : GIn St) : Prop :=
  ∃ i v M, v / St.L = κ ∧ i ∉ St.C ∧ s.v3 i v = some M ∧ ¬ Opened s v M ∧ padPoint s T i v = some z
/-- The reduction's table of `G`. -/
def gtabOf (κ : ℕ) (s : State St) (T : PTab St) : GTab St := fun z => if TargetPending St κ s T z then none else T (.g z)
/-- A party's share of the response of a view of the target, for the challenge `c`. -/
def shareAt (b : Pair) (k : Key St) (nn : Nonce St) (c : Fin 256 → ℤ) (i : Fin St.N) : Share St :=
  rot nn.g (shareOf (modq nn.y.1) nn.coins i) + scale c (rot k.r (shareOf (modq b.1) k.coins i))
/-- The reduction's notes: the response of each opened view of the target, and the ciphertext of each honest finalize
vote of a view of the target that has not opened. -/
def extraOf (a : Rho × Mat) (κ : ℕ) (b : Pair) (s : State St) (T : PTab St) : Extra St :=
  ⟨fun v => if v / St.L = κ then
      match bindingOf a s T v, s.keys κ with
      | some (n, bd), some k => match s.nonces κ n with
        | some nn => if Opened s v (St.block (v / St.L) bd.msg) then some (rot nn.g nn.y.1 + scale bd.c (rot k.r b.1), bd.c) else none
        | none => none
      | _, _ => none
    else none,
   fun i v => if v / St.L = κ ∧ i ∉ St.C then
      match s.v3 i v, bindingOf a s T v, padOf s T i v, s.keys κ with
      | some M, some (n, bd), some pad, some k => match s.nonces κ n with
        | some nn => if Opened s v M then none else some (shareAt St b k nn bd.c i + pad)
        | none => none
      | _, _, _, _ => none
    else none⟩
/-- The core's state: the share, the key vector and rotation, and a slot for each shown nonce. -/
def coreOf (a : Rho × Mat) (κ : ℕ) (b : Pair) (s : State St) (T : PTab St) : Core.State St.S :=
  ⟨b, (s.keys κ).map (·.t), ((s.keys κ).map (·.r)).getD 0, fun n => if n < St.L then
    (s.nonces κ n).map fun nn => ⟨nn.y, nn.g, (slotView a κ s T n).map (·.2),
      decide (∃ p, slotView a κ s T n = some p ∧ Opened s p.1 (St.block (p.1 / St.L) p.2.msg))⟩ else none⟩
/-- **The reduction's state read off the game's.** -/
def absR (a : Rho × Mat) (κ : ℕ) (b : Pair) (j : J1 St) : RAll St :=
  ((((eraseK κ j.1, extraOf St a κ b j.1 j.2.1), gtabOf St κ j.1 j.2.1), coreOf St a κ b j.1 j.2.1), fun x => j.2.1 (.h x))
variable {St}

theorem fullOf_empty (v : ℕ) : fullOf (.empty : State St) v = none := by
  simp [fullOf, State.empty]

theorem bindingOf_empty (a : Rho × Mat) (T : PTab St) (v : ℕ) : bindingOf a (.empty : State St) T v = none := by
  simp [bindingOf, fullOf_empty]

theorem slotView_empty (a : Rho × Mat) (κ : ℕ) (T : PTab St) (n : ℕ) : slotView a κ (.empty : State St) T n = none := by
  simp [slotView, bindingOf_empty]

theorem absR_start (a : Rho × Mat) (κ : ℕ) (b : Pair) : absR St a κ b (j1Start St) = cStart St b := by
  have e1 : eraseK κ (.empty : State St) = .empty := by
    simp only [eraseK, State.empty, Option.map_none]
    congr 1 <;> funext x <;> simp [update_apply]
  have e2 : extraOf St a κ b .empty (fun _ => none) = .empty := by
    simp only [extraOf, Extra.empty, bindingOf_empty]
    congr 1 <;> funext x <;> [skip; funext y] <;> split_ifs <;> simp [State.empty]
  have e3 : gtabOf St κ .empty (fun _ => none) = fun _ => none := by
    funext z; simp [gtabOf]
  have e4 : coreOf St a κ b .empty (fun _ => none) = ⟨b, none, 0, fun _ => none⟩ := by
    simp only [coreOf, State.empty, Option.map_none, Option.getD_none]
    congr 1; funext n; split_ifs <;> rfl
  simp only [absR, cStart, j1Start, e1, e2, e3, e4]
end Freshet.Views
