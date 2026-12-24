import Proof.Dsa.Claims.Pieces
import Proof.Routine.Sound
/-! # NTTs as lines of a claim -/
namespace PQ.Dsa
open Isa Spec Spec.Dsa Math.Dsa Lanes

theorem done_of {C : Claim} {μ : Meaning} {f : Fn} (g : C.Gives μ) (s : fits μ = true) (m : C.Met f) : Done μ f :=
  fun x h => g.use m (of_decide_eq_true s) noCalls x h

/-- The twiddle factors, 24 bits each. -/
def rootTable : Nat := 0x74b6d710170e73f1ce1cfe14464ade433aac35e1dd7b406479e1fe2ca5e665adb351e0ed5e694223fc652faa325e888568c5590223d43458240d1ff0776d0b07c0f16f0a112f6316741e780852600347603352d62e16696af66c7fb19a3cf42f4c76c811c14e1ef2061969261a4b5d6739572733333cbd37427e230b70093f4cf558018c2decd42867ba7ab60d51957363e1e374d0bd6dbfd407c0176a9dfa2603bd1e6d3e69568856038e080e6d6de02408f20160d7725ba4ff201fc6671ac75ea06c7361b86330bb1f1d684ae53c3da604628c3778e00d5e061e6be1cc095b766b337526587a7e832c022a0b2dbfcb7faf8013232e28542430c31c454df212eb67230923392db24f58597bc75948c39b246e3965859121762a64d3d5409ba95a68b07c0db309b43449b0e3465d8d28de064bd579662960468298437f31185d9661ab985a6d800f66d50c8d0d7f735d4728af4dc04e5cd5b4437ff8435e8709b7ff0154a8120a232a4e787ef8f564b5fe28983869a8ef574b3c6257c50006d91a9e7b5dbecb628b34459b7e5bf3da0f6e177adf5905528c78de6675e826234a864af67055795d28f18655853614b2a0337caa2ca4f86d285c3b8820097a6c2e534c258ecb6bc4d35bd5326c09d1400c7e35225e5d787a5b63d01b48275884cc31b8594e481703978f1a7e794f16c11e54e64aa582404ce84cff122592ec0296d8773e9e52aca91187ba075d591751023f72886ef1f552589c2ae59b45a6d41d90a21ef2562648b47bb175503ee14eb2ea3fd54c3ac6ef57a930137eb92ee3f11c5b70330e2b1c496e2c83da3b0e6d087f3830b62253aa5f439a1c65ad0562564a3952f649553f7366811ad873341c1d20e6123177f4428cd41f9d154a5f3510b72c0e2bed0603a411b2c33887f72010a250685f49267329d13f30911e36f72a22d8d52af697492bb77611bd1649ee2571df1a28774e9f1d6b7d810a52ee7940344a18a766528a28a3d241e0b44c72946d3dc808819270894a397283207fe428edb0360dd576b1ae4f066b4fe03353df734f062b396569397567495e02000001
def zt (m : Nat) : Int := Int.ofNat (Nat.mod (Nat.shiftRight rootTable (24 * m)) 16777216)

theorem zt_eq {m : Nat} (h : m < 256) : ((zt m : Int) : Z) = (zetaN m : Nat) := by
  have : ∀ m < 256, zt m = (zetaN m : Nat) := by decide +kernel
  rw [this m h, Int.cast_natCast]

def fwdLine (src len i : Nat) : Line :=
  let z := zt (128 / len + i / (2 * len))
  if i % (2 * len) < len then .lin ⟨0, [(1, src + i), (z, src + (i + len))]⟩ false false
  else .lin ⟨0, [(1, src + (i - len)), (-z, src + i)]⟩ false false

def bwdLine (src len i : Nat) : Line :=
  let z := zt (256 / len - 1 - i / (2 * len))
  if i % (2 * len) < len then .lin ⟨0, [(1, src + i), (1, src + (i + len))]⟩ false false
  else .lin ⟨0, [(-z, src + (i - len)), (z, src + i)]⟩ false false

/-- Each layer reads the 256 variables before it. -/
def layers (g : Nat → Nat → Nat → Line) (src : Nat) : List Nat → List Line
  | [] => []
  | len :: r => block 256 (g src len) ++ layers g (src + 256) r

@[simp] theorem length_layers (g src) : ∀ l, (layers g src l).length = 256 * l.length := by
  intro l; induction l generalizing src with
  | nil => rfl
  | cons a r ih => simp [layers, ih, Nat.mul_succ, Nat.add_comm]

/-- The variables from src on, modulo q. -/
def view (ν : Nat → Int) (src i : Nat) : Z := (ν (src + i) : Int)

variable {small : List (List Step)} {ν : Nat → Int}

theorem layers_view {g} {F : (Nat → Z) → Nat → Nat → Z}
    (hg : ∀ src len i, len ∈ lens → i < 256 → (((g src len i).eval q small ν : Int) : Z) = F (view ν src) len i)
    (hF : ∀ f f' len, len ∈ lens → Same f f' → Same (F f len) (F f' len)) :
    ∀ (l : List Nat) (src : Nat) (f : Nat → Z), (∀ len ∈ l, len ∈ lens) → Same (view ν src) f →
      Def q small ν (src + 256) (layers g src l) → Same (view ν (src + 256 * l.length)) (l.foldl F f)
  | [], _, _, _, h, _ => h
  | len :: r, src, f, hl, h, d => by
    have a := hl len (List.mem_cons_self ..)
    have := layers_view hg hF r (src + 256) (F f len) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (fun i hi => by rw [view, d.left.at hi, hg _ _ _ a hi]; exact hF _ _ _ a h i hi) (d.right (length_block ..))
    rwa [List.length_cons, Nat.mul_succ, Nat.add_comm (256 * _), ← Nat.add_assoc]

theorem fwdZ_same {f g : Nat → Z} (h : Same f g) {len : Nat} (hl : len ∈ lens) : Same (fwdZ f len) (fwdZ g len) := fun i hi => by
  have p := layer_places len hl i hi
  simp only [fwdZ]; split
  · rename_i c; rw [h i hi, h _ (p.2.1 c).1]
  · rw [h i hi, h (i - len) (by omega)]

theorem fwdLine_eval (src len i : Nat) (hl : len ∈ lens) (hi : i < 256) :
    (((fwdLine src len i).eval q small ν : Int) : Z) = fwdZ (view ν src) len i := by
  simp only [fwdLine, fwdZ, ← zt_eq (layer_places len hl i hi).1]
  generalize zt _ = z
  split <;> simp [Line.eval, Lin.eval, sumTerms, view, sub_eq_add_neg]

theorem bwdLine_eval (src len i : Nat) : (((bwdLine src len i).eval q small ν : Int) : Z) = bwdZ (view ν src) len i := by
  have : 256 / len - 1 - i / (2 * len) < 256 := Nat.lt_of_le_of_lt (Nat.sub_le ..) (by have := Nat.div_le_self 256 len; omega)
  simp only [bwdLine, bwdZ, ← zt_eq this]
  generalize zt _ = z
  split <;> simp [Line.eval, Lin.eval, sumTerms, view]
  ring

theorem forward_view {src : Nat} {f : Nat → Z} (h : Same (view ν src) f) (d : Def q small ν (src + 256) (layers fwdLine src lens)) :
    Same (view ν (src + 2048)) (nttZ f) := by
  have := layers_view (F := fwdZ) fwdLine_eval (fun _ _ _ hl h => fwdZ_same h hl) lens src f (fun _ h => h) h d
  rwa [show 256 * lens.length = 2048 from rfl] at this

def ups : List Nat := [1, 2, 4, 8, 16, 32, 64, 128]

theorem backward_view {src : Nat} {f : Nat → Z} (h : Same (view ν src) f) (d : Def q small ν (src + 256) (layers bwdLine src ups)) :
    Same (fun i => 8347681 * view ν (src + 2048) i) (nttInvZ f) := fun i hi => by
  have := layers_view (F := bwdZ) (fun src len i _ _ => bwdLine_eval src len i) (fun _ _ _ hl h => bwdZ_same h hl) ups src f (by decide) h d
  rw [show 256 * ups.length = 2048 from rfl] at this
  simp only [this i hi, nttInvZ, ups]

theorem lane_field (x : List W) (w : Nat) {k : Nat} (hk : k < 256) : (piece w 32 k true).of x = (large (bytesOf (x.drop w) 1024)).at k := by
  rw [large, at_poly _ hk, piece_field x w 1024 32 k true (by omega) (by omega)]

theorem byte_field (x : List W) (w : Nat) {k : Nat} (hk : k < 256) : (piece w 8 k true).of x = (Dsa.small (bytesOf (x.drop w) 256)).at k := by
  rw [Dsa.small, at_poly _ hk, piece_field x w 256 8 k true (by omega) (by omega)]

end PQ.Dsa
