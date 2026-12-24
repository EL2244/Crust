import Refine.MoulinUnaided.Statement.EngineModel
import Refine.MoulinUnaided.Statement.Making
import Refine.MoulinUnaided.Statement.Dealing
/-! # No two draws read one byte of G

The model's party draws independent values, and the code reads them from streams of G. The claims below name no stream. Each says that some
map, which does not depend on G, gives each draw bytes or inputs of its own, and that the specification on bytes reads them there. So under a random function the draws are
independent, also if the keys of two steps are equal. The last claim says that the samplers by rejection reach all lists of values. No claim takes a bound from a random
function to these reads, or gives the law of a sampler by rejection. -/
noncomputable section
namespace Refine.MoulinUnaided.Apart
open Classical Finset Common _root_.Moulin.Engine Refine.MoulinUnaided.Ring Refine.MoulinUnaided.Engine
open Refine.MoulinUnaided.Wire (Calls Stream Landed check purpose le)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)

/-! ## A party's own draws -/
/-- The vectors of Table 3 of specs/moulin-unaided-engine.md, and the wide masks of share conversion. The small ones are sk, uk, ck, rk, cn, e_2 to e_5, e_0 and e_1,
of which the first nine have masks. The pairs are for lk and for Ko. -/
inductive Vec
  | small (v : Fin 11) | nz (k : Fin 176) | ym (i : Fin 3) | gm | lane | laneEven | key (v : Fin 2) | hm (p : Fin 192) | pm (p : Fin 192)
  | mask (v : Fin 9) | keyEven (v : Fin 2) | keyMask (v : Fin 2) | wide
/-- The deviation and length of a Gaussian vector's table, with the weights of its sum. The other vectors read one stream by rejection. -/
def Vec.law : Vec → Option (ℝ × ℕ × List ℕ) :=
  let chain (n last : ℕ) := some (13.2, 155, Moulin.Sampler.weights n last)
  fun | .small _ => some (4.2, 48, [1]) | .nz _ => chain 16 9062201101803 | .lane => chain 51 0 | .key _ => chain 13 28143753123
      | .ym i => chain (![21, 5, 6] i) (![182778553957199204, 5778, 0] i) | .pm _ => chain 45 0 | .mask _ => chain 3 0
      | .keyMask _ => chain 15 881438214802 | .wide => chain 13 0 | _ => none
/-- Byte n of table draw t of coefficient i of a vector, or byte n of its stream. -/
structure Place where (v : Vec) (i t n : ℕ)
def Place.Read (x : Place) : Prop := match x.v.law with | some l => x.t < l.2.2.length ∧ x.n < 16 | none => x.i = 0 ∧ x.t = 0
section
variable (H : Calls) (b : Place → List Bytes × ℕ)
/-- The map b gives each place an input of G and the number of a byte. -/
def bytes (v : Vec) (i t : ℕ) : Stream := fun n => H.g (purpose "draw") (b ⟨v, i, t, n⟩).1 (b ⟨v, i, t, n⟩).2
def value (v : Vec) (i : ℕ) : ℤ := match v.law with
  | some l => ∑ t : Fin l.2.2.length, l.2.2[t] * Engine.gauss l.1 l.2.1 (bytes H b v i t) 0 | none => 0
def even (h : ℕ) (v : Vec) (i : ℕ) : ℤ := kept (Nat.size (2 * h)) (2 * h) (bytes H b v 0 0) i h - h
end
/-- Nine vectors as the values of the maps and the errors e_2 to e_5. -/
def spread {G : Setup} (j : Party G) (v : Fin 9 → ℕ → ℤ) : (Part G → O) × (Relation G → O) :=
  (fun | .sk => elem 1 (v 0) 0 | .uk => elem 1 (v 1) 0 | .ck => elem 1 (v 2) 0 | .lk _ => 0
       | .rk i e => if i = j then elem 16 (v 3) e else 0 | .cn g => elem 128 (v 4) g,
   fun | .ua i e => if i = j then elem 16 (v 5) e else 0 | .ub g => elem 16 (v 6) g | .ca => elem 1 (v 7) 0 | .cb g => elem 128 (v 8) g | _ => 0)
/-- **Each table draw reads 16 bytes of its own, and each vector by rejection a stream of its own**, over the four steps that draw and the wide masks, for any streams
f n that give their keys. The steps are the functions that OnDraws finds in the model's party. -/
def Draws : Prop := ∀ f : ℕ → Stream, ∃ b : Place → List Bytes × ℕ, Set.InjOn b {x | x.Read} ∧ (∀ x, ∀ p ∈ (b x).1, p.length ≤ 64) ∧
  ∀ (G : Setup) (H : Calls) (j : Party G) (s : Held G) l a t, let v := value H b; let e (x : Vec) := elem 1 (v x) 0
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
    check .OwnProjection (E2 1 pr)
    pure ({ s with D }, sent D j (fun | .x p => D.third j y p | _ => 0) pr .multiply, slotted D.L.pairs.length fun p c => -cell (hm p) c)) ∧
  (∀ weigh, ∃ c2 lane, ∃ cu : String → O, cu "lk" = elem 1 (even H b (3 * 2 ^ 47) (.keyEven 0)) 0 ∧ cu "fk" = elem 1 (even H b (3 * 2 ^ 47) (.keyEven 1)) 0 ∧
    s.commit H j t (f 6) weigh = do
    let D := { s.D with c2, lane }; let masks := spread j fun i => v (.mask i)
    let mw := keyMasks masks.1 fun _ => cu "lk" + e (.keyMask 0)
    let m := commitMessage D s.x (ownValues s.x s.w (s.D.phase s.x)) s.w mw (errorMasks masks.2 fun _ => cu "fk" + e (.keyMask 1))
    check .OwnTerms (OwnTerms D s.x fun p => D.dot p (s.D.phase s.x) (s.D.phase s.x))
    pure ({ s with D, m := s.m + m, mw, cu }, sent D j m 0 .commit)) ∧
  ∀ i, Wire.wideMasks H (f 0) i = v .wide i

/-! ## Tosses -/
/-- The entries of toss 1 that meet a coefficient: in the third vector those of the T signers, in the subring of Z^16. -/
def Meets {G : Setup} (T n : ℕ) : Column G → Prop
  | .rk i _ | .e2 i _ => i.val < T ∧ 16 ∣ n | .e3 _ => 16 ∣ n | _ => True
/-- **Each entry of toss 1 reads two bits of its own.** The map gives a stream, a byte and a bit. -/
def First : Prop := ∀ (G : Setup) (D : Scene G), ∃ b : Fin 256 × Column G × Fin 16384 × Fin 2 → (Fin (2 ^ 16) × Fin (2 ^ 16)) × ℕ × Fin 8,
  Set.InjOn b {x | Meets D.T x.2.2.1 x.2.1} ∧ ∀ (f : ℕ → ℕ → Stream) r s n,
    let bit (e : Fin 2) := let y := b (r, s, n, e); (f y.1.1 y.1.2 y.2.1).val / 2 ^ y.2.2.val % 2
    coin1 D f r s n = .ofNat 4 (2 * bit 0 + bit 1)
/-- **In toss 2 each claim has a stream for each prime and each lane a stream, and in toss 4 each vector.** -/
def Later : Prop := (∃ b : Fin 12 × Fin 4 ⊕ Fin 3 → Fin (2 ^ 16) × Fin (2 ^ 16), Function.Injective b ∧
    ∀ (G : Setup) H (j : Party G) (s : Held G) t f weigh r, s.commit H j t f weigh = .ok r →
      let g x := t.stream H (b x).1 (b x).2
      (∀ c i, r.1.D.c2.1 c i = .ofNat _ (Engine.joined (modOf c) fun p => kept (Nat.size (prime p)) (prime p) (g (.inl (c, .ofNat 4 p))) i).toNat) ∧
      ∀ l, r.1.D.lane l = weigh (g (.inr l))) ∧
  ∃ b : Fin 6 → Fin (2 ^ 16) × Fin (2 ^ 16), Function.Injective b ∧ ∀ H (t : Wire.Coin) (g : Fin 6 → Fin 5895 → Fp),
    Wire.dealWeights H t = .ok (List.ofFn g) ↔ ∀ l, Wire.draw Moulin.P 5895 (t.stream H (b l).1 (b l).2) = some (g l)
/-- **Each step takes its own toss.** A toss sums all 64 bytes of each sender's piece under the commitment for its number. The products take toss 1, and the commitment and the
response of the final check tosses 2 and 3. The streams of a toss are values of G on inputs that fix the toss and both numbers. -/
def Turns : Prop :=
  (∀ H sid l i k l' i' ι t, Wire.toss H sid l i k l' i' ι = .ok t → ∃ x : List Bytes,
    t = ⟨sid, ι, le 64 (x.map fun y => Nat.ofDigits 256 (y.map Fin.val)).sum⟩ ∧ ∀ f ∈ l.fields[i]?, List.Forall₂ (fun j y => y.length = 64 ∧
      Wire.commit H sid (l.parties.number j) (Wire.tossName ι) y (l'.entry i' j) = ((l.entry i j).drop (128 * k)).take 128) (l.parties.places f.src) x) ∧
  (∀ (ε ω : Type) H (E : Wire.Engine ε ω) (ch : Wire.Chan) c (p : Wire.Prep ε) l,
    let Is (ι : ℕ) (t : Wire.Coin) := ∃ k ∈ p.listed, Wire.toss H ch.sid k.1 k.2 (ι - 1) l 0 ι = .ok t
    (∀ r, p.multiply H E ch c l = .ok r → ∃ t e f x, Is 1 t ∧ E.multiply e l 1 t f = .ok x ∧ r.2 = x.2.1) ∧
    ∀ w r, ch.party → (p.finalCheck H E ch c l w 1 = .ok r → ∃ t e f x, Is 2 t ∧ E.commit e t w f = .ok x ∧ r.1.engine = some x.1 ∧ r.1.seed = t.total) ∧
      (p.finalCheck H E ch c l w 3 = .ok r → ∃ t e l' x, Is 3 t ∧ E.respond e l' 0 t = .ok x ∧ r.1.engine = some x.1)) ∧
  ∃ b : Wire.Coin × Fin (2 ^ 16) × Fin (2 ^ 16) → List Bytes, Set.InjOn b {x | x.1.number < 2 ^ 16} ∧
    ∀ (H : Calls) (x : Wire.Coin × Fin (2 ^ 16) × Fin (2 ^ 16)), x.1.stream H x.2.1 x.2.2 = H.g (purpose "toss") (b x)

/-! ## The reference string and the other uses of G -/
/-- The elements of the string. An escrow matrix belongs to a seed and a point. -/
inductive Elt | ct (k : Fin 176) | ka | ca | cb | cm | ae (i e : Fin 6) | w (seed : Option Bytes) (point : Fin 128) (g : Fin 32) (e : Fin 6)
/-- **Each element reads a stream of its own for each prime.** -/
def Strings : Prop := ∃ b : Elt × Fin 4 → List Bytes, Function.Injective b ∧ ∀ (G : Setup) H seed, let s : Crs G := strOf H seed
  let r (m : Modulus) (d : ℕ) (x : Elt) := elem d (filledIn m (16384 / d) fun p => H.g (purpose "crs") (b (x, .ofNat 4 p))) 0
  (∀ k, s.a k = r .Q1 1 (.ct k)) ∧ s.ka 0 = r .Q2 1 .ka ∧ s.ca = r .Q3 1 .ca ∧ s.cb = r .Q3 1 .cb ∧ s.cm = r .Q1 1 .cm ∧
  (∀ i e, s.Ae i e = r .Q3 16 (.ae i e)) ∧ ∀ j (p : Fin 128), G.point j = p.val + 1 → ∀ g e, s.W j g e = r .Q3 16 (.w seed p g e)
/-- **The six purposes of G differ.** The weights of share conversion read a stream for each session, late seed and vector. A commitment takes its tag and its pad, and an identity its
two secrets, from different bytes. -/
def Others : Prop := (["draw", "toss", "crs", "weights", "commit", "identity"].map purpose).Nodup ∧
  (∃ b : Bytes × Moulin.LateSeed × Fin 21 → List Bytes, Function.Injective b ∧ ∀ H sid sd l k, Wire.weightsOf H sid sd l k = H.g (purpose "weights") (b (sid, sd, l)) k) ∧
  (∀ (H : Calls) sid j title x rnd, let g := H.g (purpose "commit") [sid, j, title, rnd]
    Wire.commit H sid j title x rnd = g.first 64 ++ Wire.xor ((past g 64).first x.length) x) ∧
  ∀ (H : Calls) K seed, let g := H.g (purpose "identity") [seed]
    Wire.Identity.new H K seed = ⟨g.first 64, (past g 64).first 64, K.pub (g.first 64)⟩

/-! ## Whole reads -/
/-- **The samplers reach all lists of values**: by rejection below m, prime after prime, for the string, for pads and dealt values, and for the challenge. So none reads
short or reads a word twice. An element takes its own coefficients from a list. -/
def Whole : Prop :=
  (∀ b m (x : ℕ → ℕ), m ≤ 2 ^ b → (∀ i, x i < m) →
    (∃ f, ∀ i z, kept b m f i z = x i) ∧ ∃ f, ∀ u, ∀ i < u, pooled b m u f i = x i) ∧
  (∀ (m : Modulus) n (x : ℕ → ℤ), (∀ i, 0 ≤ x i ∧ x i < Ring.value m) → (∃ f, ∀ i < n, inTurn m n f i = x i) ∧ (∃ f, ∀ i, Engine.apart m f i = x i) ∧
    ∃ f, ∀ i < n, filledIn m n f i = x i) ∧
  (∀ m n n' [NeZero m] (x : Fin n → ZMod m) (y : Fin n' → ZMod m), (∃ f, Wire.filled m n f = x) ∧
    ∃ f g, Wire.uniform m n f = .ok (x, g) ∧ (·.1) <$> Wire.uniform m n' g = .ok y) ∧
  (∀ x : ℕ → ℤ, (∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1) → #{i ∈ range 128 | x i ≠ 0} = 32 → ∃ f, challengeOf f = poly 128 x) ∧
  ∀ d ∈ [1, 16, 128], ∀ x k, ∀ i < 16384 / d, co (elem d x k) (d * i) = x (16384 / d * k + i)
end Refine.MoulinUnaided.Apart
