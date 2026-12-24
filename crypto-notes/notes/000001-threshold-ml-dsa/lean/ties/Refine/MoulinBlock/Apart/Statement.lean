import Refine.MoulinBlock.Statement.EngineModel
import Refine.MoulinUnaided.Apart.Statement
/-! # No two draws of a block read one byte of G

The claims of Refine/MoulinUnaided/Apart that read the counts, the widths or toss 1 of a block. Its claims Turns, Others and Whole speak of definitions that blocks share, and serve as they stand.
No claim takes a bound from a random function to these reads. -/
noncomputable section
namespace Refine.MoulinBlock.Apart
open Classical Finset Common _root_.MoulinBlock.Engine Refine.MoulinUnaided.Ring Refine.MoulinBlock.Engine
open Refine.MoulinUnaided.Wire (Calls Stream Landed check purpose le ascii)
open Refine.MoulinUnaided.Engine (elem inTurn kept filledIn stream chain secretsOf crsElem linkWeights modOf slotted keyMasks errorMasks)
open Refine.MoulinUnaided.Apart (spread)
open Refine.MoulinUnaided
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)

/-- The vectors of Table 3 of specs/moulin-unaided-engine.md, at the counts and widths of a block. The small ones are sk, uk, ck, rk, cn, e_2 to e_5, e_0 and e_1,
of which the first nine have masks. The pairs are for lk and for Ko. -/
inductive Vec
  | small (v : Fin 11) | nz (k : Fin 656) | ym (i : Fin 3) | gm | lane | laneEven | key (v : Fin 2) | hm (p : Fin 728) | pm (p : Fin 728)
  | mask (v : Fin 9) | keyEven (v : Fin 2) | keyMask (v : Fin 2)
/-- The deviation and length of a Gaussian vector's table, with the weights of its sum. The other vectors read one stream by rejection. -/
def Vec.law : Vec → Option (ℝ × ℕ × List ℕ) :=
  let chain (n last : ℕ) := some (13.2, 155, Moulin.Sampler.weights n last)
  fun | .small _ => some (4.2, 48, [1]) | .nz _ => chain 16 9062201101803 | .lane => chain 51 1642492255488433999629502841505270534891003 | .key _ => chain 13 28143753123
      | .ym i => chain (![22, 5, 6] i) (![187917426909946968, 5778, 0] i) | .pm _ => chain 45 10561089071334944582554298238593092402 | .mask _ => chain 3 0
      | .keyMask _ => chain 15 881438214802 | _ => none
/-- Byte n of table draw t of coefficient i of a vector, or byte n of its stream. -/
structure Place where (v : Vec) (i t n : ℕ)
def Place.Read (x : Place) : Prop := match x.v.law with | some l => x.t < l.2.2.length ∧ x.n < 16 | none => x.i = 0 ∧ x.t = 0
section
variable (H : Calls) (b : Place → List Bytes × ℕ)
/-- The map b gives each place an input of G and the number of a byte. -/
def bytes (v : Vec) (i t : ℕ) : Stream := fun n => H.g (purpose "draw") (b ⟨v, i, t, n⟩).1 (b ⟨v, i, t, n⟩).2
def value (v : Vec) (i : ℕ) : ℤ := match v.law with
  | some l => ∑ t : Fin l.2.2.length, l.2.2[t] * MoulinUnaided.Engine.gauss l.1 l.2.1 (bytes H b v i t) 0 | none => 0
def even (h : ℕ) (v : Vec) (i : ℕ) : ℤ := kept (Nat.size (2 * h)) (2 * h) (bytes H b v 0 0) i h - h
end
/-- **Each table draw reads 16 bytes of its own, and each vector by rejection a stream of its own**, over the four steps that draw of a block, for any streams
f n that give their keys. The steps are the functions that OnDraws finds in the model's party. -/
def Draws : Prop := ∀ f : ℕ → Stream, ∃ b : Place → List Bytes × ℕ, Set.InjOn b {x | x.Read} ∧ (∀ x, ∀ p ∈ (b x).1, p.length ≤ 64) ∧
  ∀ (G : Setup) (H : Calls) (j : Party G) (s : Held G) l a t, s.D.L.block = true → let v := value H b; let e (x : Vec) := elem 1 (v x) 0
  (∀ D, Held.upload H j (f 1) D =
    let y := spread j fun i => v (.small (i.castLE (by omega)))
    let x := formed y.1 y.2 (fun k => e (.nz k)) (fun _ => e (.small 9)) (fun _ => e (.small 10)) (fun i r => v (.ym i) r)
      (fun l d => even H b (9 * 2 ^ 152) .laneEven (8 * l + d)) (fun l d => v .lane (8 * l + d)) (fun c => elem 128 (inTurn .Q1 4608 (bytes H b .gm 0 0)) c) 0
    ({ D, x, m := D.first x }, sent D j (D.first x) 0 .upload, slotted D.L.cts fun k => cell (D.phase x k))) ∧
  (∀ z, s.jointKey H j l a (f 2) z =
    let D := took s.D l a 1 .upload; let w := keyValues s.x fun _ => e (.key 0)
    ({ s with D, w }, sent D j (keyMessage D s.x w (fun _ => e (.key 1)) (poly 1 z)) 0 .jointKey)) ∧
  (s.multiply H j l a t (f 3) = do
    let D := { took s.D l a 2 .jointKey with c1 := coin1 s.D (t.stream H) }; let ph := s.D.phase s.x
    let hm := hidden D fun p c => 16384 * kept 44 Moulin.P (bytes H b (.hm p) 0 0) c
    let y := productValues D s.w ph (fun p => e (.pm p)) hm; let pr := s.x.ym + D.proj (ownValues s.x s.w ph)
    check .JointKey D.E1
    check .OwnProjection (E2 s.D.L.block 1 pr)
    pure ({ s with D }, sent D j (fun | .x p => D.third j y p | _ => 0) pr .multiply, slotted D.L.pairs.length fun p c => -cell (hm p) c)) ∧
  (∀ weigh, ∃ c2 lane, ∃ cu : String → O, cu "lk" = elem 1 (even H b (3 * 2 ^ 47) (.keyEven 0)) 0 ∧ cu "fk" = elem 1 (even H b (3 * 2 ^ 47) (.keyEven 1)) 0 ∧
    s.commit H j t (f 6) weigh = do
    let D := { s.D with c2, lane }; let masks := spread j fun i => v (.mask i)
    let mw := keyMasks masks.1 fun _ => cu "lk" + e (.keyMask 0)
    let m := commitMessage D s.x (ownValues s.x s.w (s.D.phase s.x)) s.w mw (errorMasks masks.2 fun _ => cu "fk" + e (.keyMask 1))
    check .OwnTerms (OwnTerms D s.x fun p => D.dot p (s.D.phase s.x) (s.D.phase s.x))
    pure ({ s with D, m := s.m + m, mw, cu }, sent D j m 0 .commit))

/-- The entries of toss 1 that meet a coefficient: in the third vector those of the T signers, in the subring of Z^16. -/
def Meets {G : Setup} (T n : ℕ) : Column G → Prop
  | .rk i _ | .e2 i _ => i.val < T ∧ 16 ∣ n | .e3 _ => 16 ∣ n | _ => True
/-- **Each entry of the matrices of toss 1 reads two bits of its own, and each direction of the public signs a stream of its own.** -/
def First : Prop := ∀ (G : Setup) (D : Scene G), ∃ (b : Fin 256 × Column G × Fin 16384 × Fin 2 → (Fin (2 ^ 16) × Fin (2 ^ 16)) × ℕ × Fin 8)
  (c : Fin 18 → Fin (2 ^ 16) × Fin (2 ^ 16)), Set.InjOn b {x | Meets D.T x.2.2.1 x.2.1} ∧ Function.Injective c ∧ (∀ x a, (b x).1 ≠ c a) ∧ ∀ (f : ℕ → ℕ → Stream),
    (∀ r s n, let bit (e : Fin 2) := let y := b (r, s, n, e); (f y.1.1 y.1.2 y.2.1).val / 2 ^ y.2.2.val % 2
      (coin1 D f).1 r s n = .ofNat 4 (2 * bit 0 + bit 1)) ∧ ∀ a i, (coin1 D f).2 a i = f (c a).1 (c a).2 i
/-- **In toss 2 each claim has a stream for each prime and each lane a stream.** -/
def Later : Prop := ∃ b : Fin 12 × Fin 4 ⊕ Fin 3 → Fin (2 ^ 16) × Fin (2 ^ 16), Function.Injective b ∧
    ∀ (G : Setup) H (j : Party G) (s : Held G) t f weigh r, s.commit H j t f weigh = .ok r →
      let g x := t.stream H (b x).1 (b x).2
      (∀ c i, r.1.D.c2.1 c i = .ofNat _ (MoulinUnaided.Engine.joined (modOf c) fun p => kept (Nat.size (prime p)) (prime p) (g (.inl (c, .ofNat 4 p))) i).toNat) ∧
      ∀ l, r.1.D.lane l = weigh (g (.inr l))
/-- The elements of the string. An escrow matrix belongs to a seed and a point. -/
inductive Elt | ct (k : Fin 656) | ka | ca | cb | cm | ae (i e : Fin 6) | w (seed : Option Bytes) (point : Fin 128) (g : Fin 32) (e : Fin 6)
/-- **Each element reads a stream of its own for each prime.** -/
def Strings : Prop := ∃ b : Elt × Fin 4 → List Bytes, Function.Injective b ∧ ∀ (G : Setup) H seed, let s : Crs G := strOf H seed
  let r (m : Modulus) (d : ℕ) (x : Elt) := elem d (filledIn m (16384 / d) fun p => H.g (purpose "crs") (b (x, .ofNat 4 p))) 0
  (∀ k, s.a k = r .Q1 1 (.ct k)) ∧ s.ka 0 = r .Q2 1 .ka ∧ s.ca = r .Q3 1 .ca ∧ s.cb = r .Q3 1 .cb ∧ s.cm = r .Q1 1 .cm ∧
  (∀ i e, s.Ae i e = r .Q3 16 (.ae i e)) ∧ ∀ j (p : Fin 128), G.point j = p.val + 1 → ∀ g e, s.W j g e = r .Q3 16 (.w seed p g e)
end Refine.MoulinBlock.Apart
