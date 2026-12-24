import Graupel.Proof.RowsSpec
import Graupel.Statement.Circuit.NoiseBounds
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise
open Classical Finset Graupel.Proof.Rows
open Graupel.RingOk (X zeta7 zeta11)

def Card : Prop := Fintype.card Emb = 61440 ∧ #{σ : Emb | Kept σ} = 30720 ∧ #points = 256 ∧
  (∀ z ∈ points, #{σ : Emb | σ (RingSk.ofOk X) = z} = 240) ∧ ∀ σ : Emb, #{τ : Emb | odd τ = odd σ} = 256
def Autos : Prop := ∀ m : Automorphism, Odd m.1 → (∀ v, auto m (RingSk.element v) = RingSk.image m v) ∧ auto m (RingSk.ofOk X) = RingSk.ofOk X ^ m.1 ∧
  auto m RingSk.zeta5 = RingSk.zeta5 ^ 2 ^ m.2.1 ∧ auto m (RingSk.ofOk zeta7) = RingSk.ofOk zeta7 ^ 3 ^ m.2.2.1 ∧
  auto m (RingSk.ofOk zeta11) = RingSk.ofOk zeta11 ^ 2 ^ m.2.2.2 ∧ (Even m.2.1 → auto m Rows.tp = Rows.tp)
def Abelian : Prop := (∀ h k : Auto, h * k = k * h) ∧ ∀ σ : Emb, ∃ h, σ = after RingSk.val.toRingHom h
def Spread : Prop := √30720 ≤ one ∧ ∀ (σ : Emb) v, ‖σ (RingSk.element v)‖ ≤ √30720 * size v
def Orbit : Prop := ∀ σ : Emb, (∀ v, ∑ k : Fin 128, ‖σ ((auto (5, 0, 0, 0) ^ k.val) (RingSk.element v))‖ ^ 2 ≤ 30720 * size v ^ 2) ∧
  Function.Injective fun k : Fin 128 => σ ((auto (5, 0, 0, 0) ^ k.val) (RingSk.ofOk X))
def Frame : Prop := ∀ v, 256 * size v ^ 2 ≤ ∑ σ : Emb, ‖σ (RingSk.element v)‖ ^ 2 ∧ ∑ σ : Emb, ‖σ (RingSk.element v)‖ ^ 2 ≤ 256 * 385 * size v ^ 2

def Known : Prop := ∀ S w a e (f : Emb → ℂ), (∀ σ, ‖f σ - a σ‖ ≤ e σ) → Meets S w (.known a e) f
def Seeded : Prop := ∀ S w b, Meets S w (.seed b) fun σ => σ (w b)
def Added : Prop := ∀ S w x y f f', Meets S w x f → Meets S w y f' → Meets S w (x.add y) (f + f')
def Scaled : Prop := ∀ S w k x f, Meets S w x f → Meets S w (x.scale k) (k * f)
def Covered : Prop := ∀ S w big small f, Covers big small → Meets S w small f → Meets S w big f
def Product : Prop := ∀ S w x y f f', (∀ σ : Emb, ‖σ S‖ ≤ smax) → x.Flat → y.Flat → Meets S w x f → Meets S w y f' →
  Meets S w (x.mul y) (f * f')
def Imaged : Prop := ∀ S w h x f, Meets S w x f → Meets S w (x.image h) fun σ => f (after σ h)
def Profile : Prop := ∀ S (ms : List Auto), Inside S → ∀ σ : Emb, ∑ i : Fin ms.length, ‖σ (ms[i] S)‖ ^ 2 ≤ profile ms
def Folded : Prop := ∀ S w x f, Inside S → Meets S w x f → Meets S w x.fold f
def Down : Prop := ∀ S w (S2 : RingSk) (m n : ℕ) t0 t1 key (sub : Bool) x f (K : Emb → ℂ), (∀ σ : Emb, ‖σ S2‖ ≤ s2max) →
  (∀ σ, ‖K σ‖ ≤ key σ) → Meets S w x f → Meets S w (x.down m n t0 t1 key sub)
    fun σ => f σ / m + σ Rows.tp ^ n * (K σ - t0 σ - t1 σ * σ (if sub then S2 else S))
def Absorbed : Prop := ∀ S w a B x f, (∀ σ, reach w σ ≤ B σ) →
  (x.seeds = fun w σ => σ (Claim.orbit a w)) → Meets S w x f → Meets S w (x.absorb a B) f
def Keyed : Prop := ∀ (n : ℕ) (D E : Fin n → ℂ) (B : ℝ), 0 ≤ B → (∀ g, ‖E g‖ ≤ B) → ‖∑ g, D g * E g‖ ≤ √(∑ g, ‖D g‖ ^ 2) * (B * √n)

def Bounds : Prop := ∀ S w x f (l : Emb → ℂ), Inside S → x.seeds = 0 → Meets S w x f → let n := above fun σ => l σ * f σ
  rms (‖n ·‖) ≤ x.norm l ∧ ‖∑ z ∈ points, n z‖ / 256 ≤ x.first l
def Dual : Prop := ∀ W v, ∀ z ∈ points, above (fun σ => σ (dual W) / 385 * σ (RingSk.element v)) z = ∑ i, (weigh W v i : ℂ) * z ^ i.val
def Read : Prop := ∀ S w x W (Q : ℕ) y v, Inside S → x.seeds = 0 → Meets S w x (fun σ => σ v) → (Q : RingSk) ∣ Rows.tp ^ 4 * RingSk.element y - v →
  ∃ (m : Parts) (n : Fin 256 → ℝ), (P4 : RingSk) ∣ cof * v + Q * RingSk.element m ∧ (∀ i, (weigh W y i : ℝ) = Q * weigh W m i / P4 + n i) ∧
    √(∑ i, n i ^ 2) ≤ x.norm (lam W) ∧ |n 0| ≤ x.first (lam W)

def Ring : Prop := Card ∧ Autos ∧ Abelian ∧ Spread ∧ Orbit ∧ Frame
def Rules : Prop := Known ∧ Seeded ∧ Added ∧ Scaled ∧ Covered ∧ Product ∧ Imaged ∧ Profile ∧ Folded ∧ Down ∧ Absorbed ∧ Keyed
def Reads : Prop := Bounds ∧ Dual ∧ Read
end Graupel.Proof.Noise
