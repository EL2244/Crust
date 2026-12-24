import LedgerRules.OmCompiledEquiv
import LedgerRules.WeightsAnySort
/-! The two sides of the test omOk over any algebra with named atoms, in a form that the kernel evaluates, and maps between algebras. -/
namespace CompiledCircuits.WeightIdentity
open TowerProofs LedgerRules.ChainCircuits.ChildWeights
open LedgerRules.ChainCircuits (U)
open CompiledCircuits.OmTransport (Ops omG)
open CompiledCircuits.SignatureRow (R)
/-- nodes, 32 bits an entry -/
def ndW (h : ℕ) : ℕ := Nat.shiftRight (eval% (nodes.foldr (fun e a => e.2.1 + 1024 * e.2.2.1 + 1048576 * e.2.2.2 + 4294967296 * a) 0)) (Nat.mul 32 (Nat.sub h 353))
noncomputable def nvK {M} (f : ℕ) (b : ℕ → M) (op : M → M → ℕ → M) : ℕ → M := Nat.rec b (fun _ r h => cond (Nat.ble 353 h && Nat.ble h 580)
  (op (r (Nat.mod (ndW h) 1024)) (r (Nat.mod (Nat.div (ndW h) 1024) 1024)) (Nat.mod (Nat.div (ndW h) 1048576) 32)) (b h)) f
structure Alg (α : Type) where
  (add mul : α → α → α)
  (zero one : α)
  sum : List α → α
  atm : ℕ → ℕ → ℕ → α
namespace Alg
variable {α : Type} (A : Alg α)
def sm (n : ℕ) (f : ℕ → α) : α := A.sum ((List.range n).map f)
def xk (c : U) : α := A.sm 64 fun z => if tb c z then A.atm 0 0 z else A.zero
@[reducible] def ops : Ops α := ⟨A.add, fun a b c _ => A.add (A.sum (a.zipWith A.mul b)) c, id, A.mul (A.atm 0 1 1), id, fun c a => A.mul (A.xk ⟨c⟩) a, A.zero, A.one, A.zero⟩
def e1 (i b : ℕ) : α := if b % 2 = 0 then A.add A.one (A.atm 0 i 1) else A.atm 0 i 1
def Up (w z : ℕ) : α := A.mul (A.atm 1 (z % 8) 1) (A.mul (A.atm 2 (z / 8 % 4) 1) (A.mul (A.e1 11 (z / 32)) (A.mul (A.e1 12 w) (A.mul (A.e1 13 (w / 2)) (A.mul (A.atm 3 (w / 4 % 4) 1) (A.atm 12 (w / 16) 1))))))
def Eqq (q : ℕ) : α := A.mul (A.e1 8 q) (A.mul (A.e1 9 (q / 2)) (A.mul (A.atm 4 (q / 4 % 4) 1) (A.mul (A.atm 5 (q / 16 % 8) 1) (A.e1 7 (q / 128)))))
def Ez (z : ℕ) : α := A.mul (A.atm 6 (z % 8) 1) (A.mul (A.atm 7 (z / 8 % 4) 1) (A.e1 10 (z / 32)))
def vwP (e : Pd) : α := A.mul (A.xk (.ofNat e.co)) (if e.vw = 0 then A.sm 64 fun z => A.mul (if tb (bm e.j) z then A.atm 0 0 z else A.zero) (A.Up e.w z) else A.Up e.w e.j)
def svP (s : ℕ) (l : List Pd) : α := A.sum (l.map fun e => if e.src = s then A.vwP e else A.zero)
def t3P (s t q : ℕ) : α := let f := fun j => A.sm 3 fun c => A.mul (A.atm 0 1 c) (A.svP s (pk8 t q (3 * j + c))); A.add (A.add (f 0) (A.mul (A.atm 0 5 1) (f 1))) (A.mul (A.atm 0 6 1) (f 2))
noncomputable def hvP : ℕ → ℕ → α := nvK 228 (fun h z => if h = 0 ∨ 352 < h then A.zero else A.Up (240 + (h - 1) / 2) (z + 32 * ((h - 1) % 2))) fun a b r z => A.add (a ((z + r) % 32)) (b ((z + r) % 32))
noncomputable def SP : α := A.add (A.sm 16 (fun l => A.mul (A.atm 11 l 1) (A.sm 25 fun j => A.sm 64 fun z => A.mul (A.mul (A.mul (A.atm 0 14 (j % 5 + 1)) (A.atm 8 (j / 5) 1)) (A.mul (A.atm 9 (z % 8) 1) (A.atm 10 (z / 8) 1)))
    (@KeccakPerm.linB _ ⟨A.add⟩ (fun j z => (if j < 21 then inSrc l j else none).elim A.zero (A.Up · z)) j z))))
  (A.add (A.sm 128 fun q => A.mul (A.Eqq q) (A.add (A.add (A.add (A.add (A.t3P 0 2 q) (A.mul (A.atm 0 3 1) (A.t3P 1 2 q))) (A.mul (A.atm 0 4 1) (A.t3P 2 2 q))) (A.mul (A.atm 0 2 1) (A.svP 0 (pk8 0 q 0)))) (A.mul (A.atm 0 2 2) (A.t3P 0 1 q))))
  (A.sm 128 fun p => A.mul (A.Eqq (128 + p)) (A.sm 64 fun z => let y := @br _ ⟨A.add⟩ ⟨A.zero⟩ A.hvP A.Up p z; A.mul (A.Ez z) (A.add (A.add y.2.2 (A.mul (A.atm 0 2 1) y.1)) (A.mul (A.atm 0 2 2) y.2.1)))))
def OP (s1 : List (List ℕ) → List (List ℕ)) (P : (ℕ → ℕ → α) → List (List ℕ) → List (α × α)) (S : HiddenChild.Sh) : α := let a := fun s i => A.atm s i 1; @omK _ A.ops s1 P S (a 0 2) (a 0 3) (a 0 4) (a 0 7) (a 0 8) (a 0 9) (a 0 10) (a 0 11) (a 0 12) (a 0 13) (a 0 14) [A.one, a 0 5, a 0 6] (R 4 fun i => A.mul (A.e1 8 i) (A.e1 9 (i / 2))) (R 4 (a 4)) (R 8 (a 5)) (R 16 (a 11))
  (R 8 (a 1)) (R 4 (a 2)) (R 2 (A.e1 11)) (R 4 fun i => A.mul (A.e1 12 i) (A.e1 13 (i / 2))) (R 4 (a 3)) (R 32 (a 12)) (R 8 (a 6)) (R 4 (a 7)) (R 5 (a 8)) (R 8 (a 9)) (R 8 (a 10))
noncomputable def tm (v : ℕ → ℕ → α) (t : Tm) : α := Tm.rec v A.zero A.one (fun _ _ => A.add) (fun _ _ => A.mul) (fun _ => A.mul (A.atm 0 1 1)) (fun c _ => A.mul (A.xk ⟨c⟩)) t
end Alg
deriving instance Lean.ToExpr for Tm
def S0 := HiddenChild.pinned [0, 0, 0, 0]
def tbl := eval% factored S0
noncomputable def cmpL (a : List ℕ) : List ℕ → Ordering := List.rec (fun b => List.rec .eq (fun _ _ _ => .lt) b) (fun x _ r b => List.rec .gt (fun y u _ => cond (Nat.beq x y) (r u) (cond (Nat.ble x y) .lt .gt)) b) a
noncomputable def ins {α} (c : α → α → Ordering) (a : α) (l : List α) : List α := List.rec [a] (fun b t r => Ordering.rec (a :: b :: t) (b :: t) (b :: r) (c a b)) l
noncomputable def srtK {α} (c : α → α → Ordering) (l : List α) : List α := List.rec [] (fun a _ r => ins c a r) l
noncomputable def cmpLL (a : List (List ℕ)) : List (List ℕ) → Ordering := List.rec (fun b => List.rec .eq (fun _ _ _ => .lt) b) (fun x _ r b => List.rec .gt (fun y u _ => Ordering.rec .lt (r u) .gt (cmpL x y)) b) a
noncomputable def Alg.look {α} (A : Alg α) (v : ℕ → ℕ → α) (T : List (List ℕ)) : List (α × α) := List.rec (@OmTransport.prts _ A.ops v 20 (HiddenChild.srt T))
  (fun x _ r => Ordering.rec r (x.2.map fun p => (A.tm v p.1, A.tm v p.2)) r (cmpLL x.1 T)) tbl
/-- maps that keep the operations and the atoms -/
structure AH {α β} (A : Alg α) (B : Alg β) (φ : α → β) : Prop where
  add : ∀ a b, φ (A.add a b) = B.add (φ a) (φ b)
  mul : ∀ a b, φ (A.mul a b) = B.mul (φ a) (φ b)
  zero : φ A.zero = B.zero
  one : φ A.one = B.one
  sum : ∀ l, φ (A.sum l) = B.sum (l.map φ)
  atm : ∀ s i e, φ (A.atm s i e) = B.atm s i e
theorem nvK_rel {M N} {r : M → N → Prop} {b op b' op'} (h0 : ∀ h, r (b h) (b' h)) (h1 : ∀ a c a' c' n, r a a' → r c c' → r (op a c n) (op' a' c' n)) (f) : ∀ h, r (nvK f b op h) (nvK f b' op' h) := by
  induction f with
  | zero => exact h0
  | succ f ih => intro h; show r (cond _ _ _) (cond _ _ _); cases (Nat.ble 353 h && Nat.ble h 580); exacts [h0 h, h1 _ _ _ _ _ (ih _) (ih _)]
namespace AH
variable {α β : Type} {A : Alg α} {B : Alg β} {φ : α → β} (h : AH A B φ)
include h
theorem sm (n f) : φ (A.sm n f) = B.sm n fun i => φ (f i) := by rw [Alg.sm, h.sum, List.map_map]; rfl
theorem xk (c) : φ (A.xk c) = B.xk c := by simp only [Alg.xk, h.sm, apply_ite φ, h.atm, h.zero]
theorem ops : @OmTransport.Hom _ _ A.ops B.ops φ := @OmTransport.Hom.mk _ _ A.ops B.ops _ h.add
  (fun a b c _ => (h.add ..).trans (congrArg (B.add · _) ((h.sum _).trans (congrArg _ (by rw [List.map_zipWith, List.zipWith_map]; simp only [h.mul]))))) (fun _ => rfl)
  (fun a => (h.mul ..).trans (congrArg (B.mul · _) (h.atm ..))) (fun _ => rfl) (fun c a => (h.mul ..).trans (congrArg (B.mul · _) (h.xk _))) h.zero h.one h.zero
theorem e1 (i b) : φ (A.e1 i b) = B.e1 i b := by simp only [Alg.e1, apply_ite φ, h.add, h.one, h.atm]
theorem Up (w z) : φ (A.Up w z) = B.Up w z := by simp only [Alg.Up, h.mul, h.e1, h.atm]
theorem svP (s l) : φ (A.svP s l) = B.svP s l := by simp only [Alg.svP, Alg.vwP, h.sum, List.map_map, Function.comp_def, apply_ite φ, h.mul, h.xk, h.sm, h.atm, h.zero, h.Up]
theorem SP : φ A.SP = B.SP := by
  have v : ∀ k, ∀ z < 32, φ (A.hvP k z) = B.hvP k z := fun k z _ => nvK_rel (r := fun (a : ℕ → α) (b : ℕ → β) => ∀ z, φ (a z) = b z) (fun _ _ => by simp only [apply_ite φ, h.zero, h.Up]) (fun _ _ _ _ _ p q _ => by rw [h.add, p, q]) _ k z
  have b := fun p z l => @br_map _ _ ⟨A.add⟩ ⟨A.zero⟩ ⟨B.add⟩ ⟨B.zero⟩ (fun a b => φ a = b) h.zero (fun p q => (h.add ..).trans (congrArg₂ _ p q)) _ _ _ _ v (fun w _ z _ => h.Up w z) p z l
  rw [Alg.SP, Alg.SP, h.add, h.add, h.sm, h.sm, h.sm]
  refine congrArg₂ _ (congrArg _ (funext fun l => ?_)) (congrArg₂ _ ?_ (congrArg B.sum (List.map_congr_left fun p m => ?_)))
  · simp only [h.mul, h.sm, h.atm, ← @KeccakPerm.linB_map _ _ ⟨A.add⟩ ⟨B.add⟩ φ h.add]
    congr; funext j; congr; funext z; congr; funext j z; cases (if j < 21 then inSrc l j else none); exacts [h.zero, h.Up ..]
  · simp only [Alg.t3P, Alg.Eqq, h.mul, h.add, h.sm, h.atm, h.e1, h.svP]
  · rw [h.mul, h.sm]; refine congrArg₂ _ (by simp only [Alg.Eqq, h.mul, h.atm, h.e1]) (congrArg B.sum (List.map_congr_left fun z n => ?_))
    have := b p z ⟨List.mem_range.1 m, List.mem_range.1 n⟩
    simp only [Alg.Ez, h.mul, h.add, h.atm, h.e1, this.1, this.2.1, this.2.2]
theorem OP (s S) {P P'} (p : ∀ v T, (P v T).map (Prod.map φ φ) = P' (fun s i => φ (v s i)) T) : φ (A.OP s P S) = B.OP s P' S := by
  rw [Alg.OP, Alg.OP, @omK_hom _ A.ops s _ B.ops _ h.ops _ _ p]; simp only [OmTransport.mR, List.map_cons, List.map_nil, h.atm, h.one, h.mul, h.e1]
theorem tm (v t) : φ (A.tm v t) = B.tm (fun s i => φ (v s i)) t := by
  induction t with
  | v => rfl
  | o => exact h.zero
  | i => exact h.one
  | ad _ _ p q => exact (h.add ..).trans (congrArg₂ _ p q)
  | ml _ _ p q => exact (h.mul ..).trans (congrArg₂ _ p q)
  | y _ p => exact (h.mul ..).trans (congrArg₂ _ (h.atm ..) p)
  | sk _ _ p => exact (h.mul ..).trans (congrArg₂ _ (h.xk _) p)
theorem look (v T) : (A.look v T).map (Prod.map φ φ) = B.look (fun s i => φ (v s i)) T := by
  unfold Alg.look; induction tbl with
  | nil => exact @OmTransport.Hom.prts _ _ A.ops B.ops _ h.ops v _ _
  | cons x _ ih => dsimp only; cases cmpLL x.1 T; exacts [ih, by simp only [List.map_map, Function.comp_def, Prod.map_apply, h.tm], ih]
end AH
/-- the sum of the two sides -/
noncomputable def Alg.G {α} (A : Alg α) : α := A.add (A.OP (srtK cmpL) A.look S0) A.SP
theorem AH.G {α β} {A : Alg α} {B : Alg β} {φ} (h : AH A B φ) : φ A.G = B.G := by rw [Alg.G, h.add, h.OP _ _ h.look, h.SP]; rfl
/-! Terms (monomial, mask): bit b of the mask is the coefficient when the atoms (0, 7), …, (0, 13) take the values of the bits of b. Atoms that keep refuses are 0. -/
abbrev B := List (ℕ × ℕ)
def pr (k : ℕ) : ℕ := Nat.mod (Nat.shiftRight (eval% (CompiledPolyTest.primes.foldr (fun p a => p + 4096 * a) 0)) (Nat.mul 12 k)) 4096
def full : ℕ := 340282366920938463463374607431768211455
def bms : List ℕ := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
noncomputable def app (a b : B) : B := List.rec b (fun x _ r => x :: r) a
noncomputable def ad (a b : B) : B := List.rec b (fun x t _ => List.rec (List.rec a (fun y u _ => List.rec (cond (Nat.beq x.1 y.1) (cond (Nat.beq x.2 y.2) [] [(x.1, Nat.xor x.2 y.2)]) [x, y]) (fun _ _ _ => x :: b) u) b) (fun _ _ _ => app a b) t) a
noncomputable def mu (a b : B) : B := List.rec [] (fun x _ r => List.rec r (fun y _ s => cond (Nat.beq (Nat.land x.2 y.2) 0) s ((Nat.mul x.1 y.1, Nat.land x.2 y.2) :: s)) b) a
noncomputable def cat (l : List B) : B := List.rec [] (fun a _ r => app a r) l
def atmB (keep : ℕ → ℕ → Bool) (s i e : ℕ) : B := cond (Nat.beq s 0 && (Nat.ble 7 i && Nat.ble i 13)) [(1, cond (Nat.beq e 0) full (bms.getD (i - 7) 0))] (cond (keep s i) [(Nat.pow (pr (Nat.add (Nat.mul 32 s) i)) e, full)] (cond (Nat.beq e 0) [(1, full)] []))
noncomputable def AB (keep : ℕ → ℕ → Bool) : Alg B := ⟨ad, mu, [], [(1, full)], cat, atmB keep⟩
noncomputable def mrg (f : ℕ) : B → B → B := Nat.rec app (fun _ m a b => List.rec b (fun x t _ => List.rec a (fun y u _ =>
  cond (Nat.beq x.1 y.1) (cond (Nat.beq x.2 y.2) (m t u) (m ((x.1, Nat.xor x.2 y.2) :: t) u)) (cond (Nat.ble x.1 y.1) (x :: m t b) (y :: m a u))) b) a) f
noncomputable def pass (l : List B) : List B := (List.rec (motive := fun _ => Option B → List B) (fun o => o.toList) (fun a _ r o => Option.rec (r (some a)) (fun b => mrg 1000000 b a :: r none) o) l) none
noncomputable def zeroB (l : B) : Bool := (Nat.rec (motive := fun _ => List B) (l.map fun x => [x]) (fun _ r => pass r) 20).all List.isEmpty
def keepT (t u s i : ℕ) : Bool := cond (Nat.beq s 5) (Nat.beq i t) (cond (Nat.beq s 11) (Nat.beq (i + 8) t) (cond (Nat.beq s 4) (Nat.beq u 5 || Nat.beq i u) true))
/-- both sides cancel with one atom left of (5, ·) and (11, ·), and, if u ≠ 5, one of (4, ·) -/
def Slice (t u : ℕ) : Prop := zeroB (AB (keepT t u)).G = true
noncomputable instance (t u) : Decidable (Slice t u) := inferInstanceAs (Decidable (_ = true))
end CompiledCircuits.WeightIdentity
