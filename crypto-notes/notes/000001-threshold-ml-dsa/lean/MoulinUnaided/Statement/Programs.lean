import Moulin.Engine.Field
/-! # Programs on an arithmetic black box

A program is a tree of calls on shared values modulo `P`: fresh random values, exact products, openings, and tests on
opened values. The adversary names every share and every opened value. A run passes only if each product is exact and
each opened value is true, and then the shares of the honest party `i₀` are drawn again among those that fit. The
programs below make signs, trits, comparisons, MAC rows, the key, a dealing to a committee and the attempts of a
batch.

*Merged into exact products:* the masks and openings by which the engine multiplies. The layouts put them back. -/
open Common Moulin Moulin.Proof Moulin.Proof.Nonce
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games

/-- The parties of all committees, the corrupt set `C`, the caps of the game, and for each party its committee and point. -/
structure Setup where (n R B Rh N : ℕ) (C : Finset (Fin n)) (home point : Fin n → ℕ) (t : ℕ → ℕ) (cls : ℕ → Proof.Class) (coins : ℕ)
/-- The parties of committee `ρ`. -/
def Setup.on (G : Setup) (ρ : ℕ) : Finset (Fin G.n) := {j | G.home j = ρ}
/-- The cap that a parameter set puts on the threshold of a committee and on the number of signers of a batch. The small set stops at 32 here, below the 40 signers that the specification allows it. -/
def most : Proof.Class → ℕ | .c32 => 32 | .c128 => 128
/-- Points rise in `[1, 128]`, and each committee has a threshold from 2 to `most` of its parameter set, fewer corrupt parties than its threshold, and either no
party or at least as many parties as its threshold. -/
def Setup.Ok (G : Setup) : Prop := (∀ j, 1 ≤ G.point j ∧ G.point j ≤ 128) ∧ ∀ ρ, StrictMonoOn G.point (G.on ρ) ∧
  2 ≤ G.t ρ ∧ G.t ρ ≤ most (G.cls ρ) ∧ #(G.on ρ ∩ G.C) < G.t ρ ∧ (G.on ρ = ∅ ∨ G.t ρ ≤ #(G.on ρ))
variable {G : Setup} {S S' ι κ α β : Type} {n g : ℕ}
/-- A party, by its number. -/
abbrev Party (G : Setup) := Fin G.n
/-- A party's point, or 0. -/
def node (F : Type) [CommRing F] (o : Option (Party G)) : F := o.elim 0 fun j => (G.point j : ℕ)
def lead (P : Finset (Party G)) : Option (Party G) := ((P \ G.C).sort (· ≤ ·)).head?
def weight (F : Type) [CommRing F] [Inv F] (P : Finset (Party G)) (j : Party G) : F :=
  ∏ i ∈ P.erase j, node F (some i) * (node F (some i) - node F (some j))⁻¹
/-- A uniform value among those that pass the test. -/
def pick [Fintype β] (p : β → Prop) (d : β) : PMF β :=
  if _ : Nonempty {b // p b} then (unif {b // p b}).map Subtype.val else pure d

/-- A share for each party and for the coordinator (`none`), and a public constant. -/
def Sh (G : Setup) : Type := (Option (Party G) → Fp) × Fp
instance : AddCommGroup (Sh G) := inferInstanceAs (AddCommGroup (_ × _))
instance : Module Fp (Sh G) := inferInstanceAs (Module Fp (_ × _))
instance : One (Sh G) := ⟨(0, 1)⟩
/-- The share of a party, or of the coordinator (`none`). -/
def holding (o : Option (Party G)) : Sh G →ₗ[Fp] Fp := LinearMap.proj o ∘ₗ LinearMap.fst Fp _ _
/-- The public constant. -/
def constant : Sh G →ₗ[Fp] Fp := LinearMap.snd Fp _ _
/-- The value: the shares of the parties `P` and of the coordinator, plus the constant. -/
def value (P : Finset (Party G)) : Sh G →ₗ[Fp] Fp := ∑ j ∈ P, holding (some j) + holding none + constant
/-- No party of `P` lies below `j`. -/
def Least (P : Finset (Party G)) (j : Party G) : Prop := ∀ i ∈ P, j ≤ i
/-- The share of party `j`. The least party takes the constant. -/
def share (P : Finset (Party G)) (j : Party G) : Sh G →ₗ[Fp] Fp := holding (some j) + if Least P j then constant else 0
/-- Fresh values, products, openings, and a test that ends the run if it fails. -/
inductive Program (S α : Type) : Type 1
  | ret (a : α)
  | fresh (ι : Type) (fin : Fintype ι) (k : (ι → S) → Program S α)
  | mul (ι : Type) (fin : Fintype ι) (x y : ι → S) (k : (ι → S) → Program S α)
  | tell (ι : Type) (fin : Fintype ι) (v : ι → S) (k : (ι → Fp) → Program S α)
  | need (p : Prop) (k : Program S α)
/-- Runs one program after another. -/
def Program.bind : Program S α → (α → Program S β) → Program S β
  | ret a, f => f a
  | fresh ι i k, f => fresh ι i fun v => (k v).bind f
  | mul ι i x y k, f => mul ι i x y fun v => (k v).bind f
  | tell ι i x k, f => tell ι i x fun v => (k v).bind f
  | need p k, f => need p (k.bind f)
instance : Monad (Program S) := { pure := .ret, bind := Program.bind }
/-- The entries of a sequence from the place `u` on, one for each index. -/
def since (ι : Type) [Fintype ι] (x : ℕ → α) (u : ℕ) : ι → α := fun i => x (u + Fintype.equivFin ι i)
/-- The result, on the supply `sup` of fresh values and products and the opened values `view`. -/
def Program.out (sup : ℕ → S) (view : ℕ → Fp) : Program S α → (u w : ℕ) → Option α
  | ret a, _, _ => some a
  | fresh ι _ k, u, w | mul ι _ _ _ k, u, w => (k (since ι sup u)).out sup view (u + Fintype.card ι) w
  | tell ι _ _ k, u, w => (k (since ι view w)).out sup view u (w + Fintype.card ι)
  | need p k, u, w => if p then k.out sup view u w else none
/-- Each product is exact and each opened value is true. -/
def Program.Exact [AddCommGroup S] [Module Fp S] (φ : S →ₗ[Fp] Fp) (sup : ℕ → S) (view : ℕ → Fp) : Program S α → (u w : ℕ) → Prop
  | ret _, _, _ => True
  | fresh ι _ k, u, w => (k (since ι sup u)).Exact φ sup view (u + Fintype.card ι) w
  | mul ι _ x y k, u, w => (∀ i, φ (since ι sup u i) = φ (x i) * φ (y i)) ∧
      (k (since ι sup u)).Exact φ sup view (u + Fintype.card ι) w
  | tell ι _ x k, u, w => (∀ i, since ι view w i = φ (x i)) ∧ (k (since ι view w)).Exact φ sup view u (w + Fintype.card ι)
  | need _ k, u, w => k.Exact φ sup view u w
/-- Entry `i` of a vector, or 0 past its end. -/
def nth [Zero α] (v : Fin n → α) (i : ℕ) : α := if h : i < n then v ⟨i, h⟩ else 0
/-- One holder's shares of fresh values and products, in the order of the calls. Key generation, resharing and a batch take no more at thresholds up to 128. -/
abbrev Tape := Fin (2 ^ 24) → Fp
/-- What the adversary names modulo `P`: each holder's shares and each opened value. -/
structure Script (G : Setup) where (tape : Option (Party G) → Tape) (view : ℕ → Fp)
/-- The shares at the place `u` of the tapes. -/
def Script.supply (x : Script G) (u : ℕ) : Sh G := (fun o => nth (x.tape o) u, 0)
/-- The result of a program on the script. -/
def Script.out (x : Script G) (c : Program (Sh G) α) : Option α := c.out x.supply x.view 0 0
/-- The script is true on the program. -/
def Script.True (x : Script G) (P : Finset (Party G)) (c : Program (Sh G) α) : Prop := c.Exact (value P) x.supply x.view 0 0
/-- The shares of `h` are drawn again, uniformly among those that meet the test. -/
def Script.redraw (x : Script G) (h : Party G) (test : Script G → Prop) : PMF (Script G) :=
  let put (τ : Tape) : Script G := ⟨update x.tape (some h) τ, x.view⟩
  (pick (fun τ => test (put τ)) (x.tape (some h))).map put
/-- One entry for each wide mask: 1,280 for `s₁` and 21 for the test. -/
abbrev Mv (S : Type) := Vec 5 S × (Fin 21 → S)
/-- These values modulo `q`. -/
def Mv.modq (w : Mv ℤ) : Mv Fq := (Common.modq w.1, fun l => (w.2 l : Fq))
/-- What the adversary names modulo `q`: wide masks and the higher coefficients of their sharings. -/
structure WideInputs (G : Setup) where (wide : Party G → Mv ℤ) (high : Party G → Fin 127 → Mv Fq)
/-- Party `j`'s dealing modulo `q` at the point `o`, for polynomials of degree below `t`. -/
def WideInputs.«at» (x : WideInputs G) (t : ℕ) (j : Party G) (o : Option (Party G)) : Mv Fq :=
  (x.wide j).modq + ∑ e : Fin 127 with e.val + 1 < t, node Fq o ^ (e.val + 1) • x.high j e
/-- The wide masks of `h` are Gaussian, and its coefficients keep what it dealt to corrupt receivers. -/
def WideInputs.redraw (x : WideInputs G) (h : Party G) (ρ : ℕ) : PMF (WideInputs G) := do
  let wm ← each _ fun _ => gauss sW; let wb ← each _ fun _ => gauss sW
  let put (v : Fin 127 → Mv Fq) : WideInputs G := ⟨update x.wide h (wm, wb), update x.high h v⟩
  (pick (fun v => ∀ c ∈ G.on ρ ∩ G.C, (put v).at (G.t ρ) h c = x.at (G.t ρ) h c) (x.high h)).map put

variable [AddCommGroup S] [Module Fp S] [One S] [Fintype ι] [Fintype κ]
/-- Fresh values. -/
def fresh (ι : Type) [Fintype ι] : Program S (ι → S) := .fresh ι inferInstance .ret
/-- Products. -/
def mul (x y : ι → S) : Program S (ι → S) := .mul ι inferInstance x y .ret
/-- Openings. -/
def open' (v : ι → S) : Program S (ι → Fp) := .tell ι inferInstance v .ret
/-- A test. -/
def need (p : Prop) : Program S Unit := .need p (.ret ())
/-- One product. -/
def mulOne (x y : S) : Program S S := (· ()) <$> mul (fun _ : Unit => x) fun _ => y
/-- One opening. -/
def tellOne (x : S) : Program S Fp := (· ()) <$> open' fun _ : Unit => x
/-- The square root below P / 2. -/
def root (a : Fp) : Fp := epsilon fun s => 2 * s.val < Moulin.P ∧ s * s = a
/-- A sign for each index, from an opened square. -/
def signs (ι : Type) [Fintype ι] : Program S (ι → S) := do
  let a ← fresh ι
  let sq ← open' (← mul a a)
  need (∀ i, sq i ≠ 0)
  pure fun i => (root (sq i))⁻¹ • a i
/-- A bit for each index, from a sign. -/
def bits (ι : Type) [Fintype ι] : Program S (ι → S) := (fun e i => (2 : Fp)⁻¹ • (1 + e i)) <$> signs ι
/-- A primitive cube root of 1. -/
def unity : Fp := 15615747618011
/-- The cube root of a cube that all parties take. -/
def cubeRoot (y : Fp) : Fp := y ^ 3661460056747
/-- A trit for each index, from an opened cube. -/
def trits (ι : Type) [Fintype ι] : Program S (ι → S) := do
  let a ← fresh ι
  let sq ← mul a a
  let y ← open' (← mul a sq)
  need (∀ i, y i ≠ 0)
  pure fun i => (unity - unity ^ 2)⁻¹ • ((cubeRoot (y i))⁻¹ • a i - (cubeRoot (y i))⁻¹ ^ 2 • sq i)
/-- A number of `2 g` bits, with the product of each pair of bits. -/
structure Num (g : ℕ) (S : Type) where (bit : Fin g × Fin 2 → S) (pair : Fin g → S)
/-- A uniform number of `2 g` bits. -/
def num (g : ℕ) : Program S (Num g S) := do
  let b ← bits (Fin g × Fin 2)
  pure ⟨b, ← mul (fun i => b (i, 1)) fun i => b (i, 0)⟩
/-- The value of the bits. -/
def Num.val (x : Num g S) : S := ∑ p, (2 : Fp) ^ (2 * p.1.val + p.2.val) • x.bit p
/-- The bits "less" and "equal" of one pair against the bound `k`. -/
def Num.segment (x : Num g S) (k : ℕ) (i : Fin g) : S × S :=
  let u := x.bit (i, 1); let v := x.bit (i, 0); let w := x.pair i
  let is : Fin 4 → S := ![1 - u - v + w, v - w, u - w, w]
  let c : Fin 4 := .ofNat 4 (k / 4 ^ i.val)
  (∑ d with d < c, is d, is c)
/-- One round of a comparison, which merges neighbouring segments. -/
def joined : List (S × S) → Program S (List (S × S))
  | x :: y :: l => do
    let a ← mulOne x.2 y.1
    let e ← if l = [] then pure 0 else mulOne x.2 y.2
    ((x.1 + a, e) :: ·) <$> joined l
  | l => pure l
/-- The bit "less" after `n` rounds. -/
def rounds : ℕ → List (S × S) → Program S S
  | 0, l => pure (l.headD 0).1
  | n + 1, l => joined l >>= rounds n
/-- The bit `[x < k]`, in five rounds. -/
def Num.less (x : Num g S) (k : ℕ) : Program S S := rounds 5 ((List.finRange g).reverse.map (x.segment k))
/-- A number of 44 bits, kept if it lies below `P`. -/
def candidate : Program S (Option (Num 22 S)) := do
  let x ← num 22
  pure (if (← tellOne (← x.less Moulin.P)) = 1 then some x else none)
/-- `T` is the union of a subset of `A` and a subset of `B`, neither of them empty. -/
def Joins (A B T : Finset (Fin 7)) : Prop := T ⊆ A ∪ B ∧ (T ∩ A).Nonempty ∧ (T ∩ B).Nonempty
/-- The products of such unions, from the products `p` made so far. -/
def join (A B : Finset (Fin 7)) (p : Finset (Fin 7) → S) : Program S (Finset (Fin 7) → S) := do
  let r ← mul (fun T : {T // Joins A B T} => p (T.1 ∩ A)) fun T => p (T.1 ∩ B)
  pure fun T => if h : Joins A B T then r ⟨T, h⟩ else p T
/-- The one-hot bits of the cell of `r`, from its top seven bits. -/
def Num.hot (x : Num 22 S) : Program S (Fin 120 → S) := do
  let p (T : Finset (Fin 7)) : S := if T = ∅ then 1 else if T = {1, 2} then x.pair 19 else if T = {3, 4} then x.pair 20
    else if T = {5, 6} then x.pair 21 else ∑ j ∈ T, x.bit (.ofNat 22 ((37 + j) / 2), .ofNat 2 (37 + j))
  let p ← join {5, 6} {3, 4} p >>= join {1, 2} {0} >>= join {3, 4, 5, 6} {0, 1, 2}
  pure fun j => let ones : Finset (Fin 7) := {i | j.val.testBit i}; ∑ T with ones ⊆ T, (-1 : Fp) ^ #(T \ ones) • p T
/-- The bit `[v ≤ cap]`, from `v` opened under a uniform mask. -/
def Num.atMost (x : Num 22 S) (v : S) (cap : ℕ) : Program S S := do
  let o ← tellOne (v + x.val)
  pure ((← x.less (o.val + 1)) - (← x.less (o - cap).val) + if o.val < cap then 1 else 0)

/-- A MAC row: the opened ties, the masks, the key and the products of key and masks. -/
structure Row (ι S : Type) where (tie : ι → Fp) (mask : ι → S) (key : Fin 3 → S) (prod : Fin 3 → ι → S)
/-- A map on each shared value of a row. -/
def Row.map (φ : S → S') (r : Row ι S) : Row ι S' := ⟨r.tie, φ ∘ r.mask, φ ∘ r.key, fun l k => φ (r.prod l k)⟩
/-- One MAC row for each index, on these masks. -/
def rows (tie : κ → ι → Fp) (mask : κ → ι → S) : Program S (κ → Row ι S) := do
  let key ← fresh (κ × Fin 3)
  let prod ← mul (fun p : κ × Fin 3 × ι => key (p.1, p.2.1)) fun p => mask p.1 p.2.2
  pure fun b => ⟨tie b, mask b, fun l => key (b, l), fun l k => prod (b, l, k)⟩
/-- Opens each value less a fresh mask. -/
def ties (v : κ → ι → S) : Program S ((κ → ι → Fp) × (κ → ι → S)) := do
  let mask ← fresh (κ × ι)
  pure (curry (← open' (uncurry v - mask)), curry mask)
/-- Rows whose masks are tied to the values `v`. -/
def tied (v : κ → ι → S) : Program S (κ → Row ι S) := do let (tie, mask) ← ties v; rows tie mask
/-- Rows on fresh masks. -/
def untied (κ ι : Type) [Fintype κ] [Fintype ι] : Program S (κ → Row ι S) := do rows 0 (curry (← fresh (κ × ι)))
/-- Rows with masks tied to `v`, and three more masks `a` that are not tied. -/
def tiedBeside (v : κ → ι → S) (a : κ → Fin 3 → S) : Program S (κ → Row (ι ⊕ Fin 3) S) := do
  let (tie, mask) ← ties v
  rows (fun b => Sum.elim (tie b) 0) fun b => Sum.elim (mask b) (a b)

/-- The key vector: `s`, `Γ'` and two zeros, read as 982 elements of the cubic field. -/
abbrev KeyVec (S : Type) := Fin 982 → Fin 3 → S
/-- Value `i` of the key vector. -/
def KeyVec.«at» (v : KeyVec S) (i : ℕ) : S := nth v (i / 3) (.ofNat 3 i)
/-- The first 2,816 values. -/
def KeyVec.s (v : KeyVec S) : Both S := (fun i => v.at i, fun i => v.at (1280 + i))
/-- The next 128 values. -/
def KeyVec.gm (v : KeyVec S) : Fin 128 → S := fun i => v.at (2816 + i)
/-- The key vector from `s` and `Γ'`, with two zeros. -/
def KeyVec.of (s : Both S) (gm : Fin 128 → S) : KeyVec S := fun b a => let i := 3 * b.val + a.val
  if i < 1280 then nth s.1 i else if i < 2816 then nth s.2 (i - 1280) else nth gm (i - 2816)
/-- The places of the key vector, its MAC key and its tags. -/
abbrev Spot := (Fin 982 × Fin 3) ⊕ Fin 3 ⊕ (Fin 982 × Fin 3)
/-- The key vector, its MAC key and its tags. -/
abbrev Auth (S : Type) := Spot → S
instance : Fintype (Auth Fp) := inferInstance
/-- The key vector. -/
def Auth.v (k : Auth S) : KeyVec S := fun b a => k (.inl (b, a))
/-- The MAC key. -/
def Auth.tk (k : Auth S) : Fin 3 → S := fun a => k (.inr (.inl a))
/-- The tags. -/
def Auth.tg (k : Auth S) : KeyVec S := fun b a => k (.inr (.inr (b, a)))
/-- The three together. -/
def Auth.of (v : KeyVec S) (tk : Fin 3 → S) (tg : KeyVec S) : Auth S := Sum.elim (uncurry v) (Sum.elim tk (uncurry tg))
/-- The products of the MAC key with the 982 elements, from the products of their values. -/
def tags (tk : Fin 3 → S) (v : KeyVec S) : Program S (KeyVec S) := do
  let p ← mul (fun x : Fin 3 × Fin 982 × Fin 3 => tk x.1) fun x => v x.2.1 x.2.2
  pure fun b c => ∑ a, ∑ a', coords (Y ^ (a.val + a'.val)) c • p (a, b, a')
/-- Slot `255 - k` at place `k`, which gives the slots of the conjugate. -/
def turned (v : Vec n S) : Vec n S := fun c => v (finProdFinEquiv (c.divNat, c.modNat.rev))
/-- The transform of the weighted sum of `x s*`. -/
def pairing (a b : Fp) (x y : Both S) : Program S (Fin 256 → S) := do
  let p ← mul (ntts x.1) (turned (ntts y.1))
  let p' ← mul (ntts x.2) (turned (ntts y.2))
  pure (a • ∑ j, poly p j + b • ∑ j, poly p' j)
/-- The places of the key's trits: two for each coefficient. -/
abbrev Trit := (Fin (5 * 256) ⊕ Fin (6 * 256)) × Fin 2
/-- Each coefficient of the key is a trit plus three times a trit. -/
def keyOn (e : Trit → S) : Both S :=
  (fun i => e (.inl i, 0) + (3 : Fp) • e (.inl i, 1), fun i => e (.inr i, 0) + (3 : Fp) • e (.inr i, 1))

/-- The places of a dealing: those of the key vector, its MAC key and its tags, and six that mask the test. -/
abbrev Place := Spot ⊕ Fin 6
/-- The toss that tests a dealing: six vectors of weights. -/
abbrev Toss := Fin 6 → Auth Fp
/-- The six weighted sums of a dealing. -/
def said (g : Toss) (v : Place → S) : Fin 6 → S := fun l => v (.inr l) + ∑ p, g l p • v (.inl p)
/-- The opened sums at 0, and the dealt values at the point 0 (`none`) and at each receiver. -/
structure Dealt (G : Setup) (S : Type) where (Y : Fin 6 → Fp) (point : Option (Party G) → Place → S)
/-- Shamir sharings of masks, with the opened sums that test them. -/
def dealing (G : Setup) (t : ℕ) (g : Toss) (k : Auth S) : Program S (Dealt G S) := do
  let β ← fresh (Fin 6)
  let co ← fresh (Fin (t - 1) × Place)
  let f (o : Option (Party G)) (p : Place) : S := p.elim k β + ∑ e, node Fp o ^ (e.val + 1) • co (e, p)
  pure ⟨← open' (said g (f none)), f⟩
/-- The seven rows of share conversion and the four rows of the late seed. -/
structure Conversion (S : Type) where (tie : Fin 7 → Row (Fin (5 * 256) ⊕ Fin 3) S) (ω : Fin 4 → Row (Fin 3) S)
/-- A map on each shared value. -/
def Conversion.map (φ : S → S') (x : Conversion S) : Conversion S' := ⟨fun i => (x.tie i).map φ, fun i => (x.ω i).map φ⟩
/-- The rows of share conversion and of the late seed. -/
def conversion (base : Vec 5 S) : Program S (Conversion S) := do
  pure ⟨← tiedBeside (fun _ => base) (curry (← fresh (Fin 7 × Fin 3))), ← untied (Fin 4) (Fin 3)⟩
/-- The row of the two test bits, and the rows for the image of the key. -/
structure Image (S : Type) where (bits : Row (Fin 2) S) (tz : Fin 256 × Fin 2 → Row (Fin 5 ⊕ Fin 3) S)
/-- A map on each shared value. -/
def Image.map (φ : S → S') (x : Image S) : Image S' := ⟨x.bits.map φ, fun i => (x.tz i).map φ⟩
/-- The values to which the rows for the image are tied: slots of `s₁` and of the rest. -/
def meet (s1 : Vec 5 S) (rest : Vec 6 S) (x : Fin 256 × Fin 2) : Fin 5 ⊕ Fin 3 → S :=
  Sum.elim (fun e => ntt (poly s1 e) x.1) fun a => ntt (poly rest (finProdFinEquiv (x.2, a))) x.1
/-- The outputs of key generation. -/
structure KeygenOut (G : Setup) (S : Type) where (deal : Dealt G S) (Δ : Auth Fp) (move : Conversion S) (tee : Image S)
/-- **Key generation.** -/
def keygen (G : Setup) (ρ : ℕ) (g : Toss) : Program S (KeygenOut G S) := do
  let r := (G.cls ρ).row
  let k ← fresh Spot
  let deal ← dealing G (G.t ρ) g k
  let s := keyOn (← trits Trit)
  let move ← conversion s.1
  let slots ← pairing 1 16 s s
  let gm : Fin 128 → S := fun i => nth (intt slots) i
  let tk ← fresh (Fin 3)
  let tg ← tags tk (.of s gm)
  let good := (List.ofFn (← each 6 fun _ => candidate)).reduceOption
  need (2 ≤ good.length)
  let sq ← mul (fun i : Fin 127 => gm i.succ) fun i => gm i.succ
  let b0 ← (good.getD 0 ⟨0, 0⟩).atMost (gm 0) r.cap0
  let b1 ← (good.getD 1 ⟨0, 0⟩).atMost (∑ i, sq i) r.cap1
  let row ← tied fun _ : Unit => ![b0, b1]
  let qb ← bits (Fin (6 * 256) × Fin 20)
  let tz ← tied (meet s.1 fun c => s.2 c + (q : Fp) • ∑ j, (2 : Fp) ^ j.val • qb (c, j))
  pure ⟨deal, ← open' (Auth.of (.of s gm) tk tg - k), move, row (), tz⟩
/-- The masks for the key, and the rows that test its MACs. -/
structure Loading (S : Type) where (k : Auth S) (key : Fin 982 → Row ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) S)
/-- A map on each shared value. -/
def Loading.map (φ : S → S') (x : Loading S) : Loading S' := ⟨φ ∘ x.k, fun b => (x.key b).map φ⟩
/-- Masks for the key, with the rows that test its MACs at loading. -/
def loading : Program S (Loading S) := do
  let k : Auth S ← fresh Spot
  let p ← tags k.tk k.v
  pure ⟨k, ← tiedBeside (fun b => Sum.elim k.tk (p b - k.tg b)) k.v⟩
/-- The outputs of a resharing. -/
structure ReshareOut (G : Setup) (S : Type) where (deal : Dealt G S) (entry : Loading S) (move : Conversion S)
/-- **Resharing.** -/
def reshare (G : Setup) (ρ : ℕ) (g : Toss) : Program S (ReshareOut G S) := do
  let e ← loading
  pure ⟨← dealing G (G.t ρ) g e.k, e, ← conversion e.k.v.s.1⟩

/-- The nonces of a block of four attempts. -/
def block : Program S (Fin 11264 → S) := do
  let e ← signs (Fin 11264 × Fin 14)
  let b ← bits (Fin 11264 × Fin 7)
  let sg ← signs (Fin 11264)
  let half (w : Fin 14 → ℤ) (g : Fin 11264) : S := (2 : Fp)⁻¹ • ∑ i, (w i : Fp) • e (g, i)
  let p ← mul (half V) fun g => ∑ i, b (g, i)
  mul sg fun g => ∑ g', (Hd g g' : Fp) • (half M g' + p g')
/-- The noise `E`. -/
def noise : Program S S := do
  let U ← each 12 fun _ => num 23
  let nb ← bits (Fin 124)
  let lt ← each 13 fun k => (U (.ofNat 12 (min k 11))).less (th k)
  pure (∑ k, (2 : Fp) ^ (31 + min k.val 11) • lt k + ∑ j, (2 : Fp) ^ (j.val % 31) • nb j)
/-- The element `i + 1`. -/
def spot (i : ℕ) : Fp := (i + 1 : ℕ)
/-- The value at `x` of the polynomial of degree 2 through three given values. -/
def ext (a : Fin 3 → S) (x : Fp) : S := ∑ b : Fin 3, (∏ c ∈ univ.erase b, (x - spot c) / (spot b - spot c)) • a b
/-- The masks of the row for the rejection test: for the nonce, for its product with the key mask, for the mask of `Γ'`,
and for the noise with its mask. -/
abbrev TestMask := (Fin (5 * 256) ⊕ Fin (6 * 256)) ⊕ Fin 256 ⊕ Fin 128 ⊕ Unit
/-- The rows of an attempt that is not void. -/
structure Attempt (S : Type) where
  (test : Row TestMask S) (cell : Row (Fin 120) S) (digit : Fin 256 → Row (Fin 3) S) (cover : Fin 429 → Row Unit S)
/-- A map on each shared value. -/
def Attempt.map (φ : S → S') (y : Attempt S) : Attempt S' :=
  ⟨y.test.map φ, y.cell.map φ, fun i => (y.digit i).map φ, fun i => (y.cover i).map φ⟩
/-- The values to which that row is tied. -/
def tested (x : Both S) (u : Fin 256 → S) (gm : Fin 128 → S) (z : S) : TestMask → S :=
  Sum.elim (Sum.elim (ntts x.1) (ntts x.2)) (Sum.elim u (Sum.elim gm fun _ => z))
/-- The 429 cover rows. The masks of the first three are `φ`. -/
def covering : Program S (Fin 429 → Row Unit S) := do
  let vl ← fresh (Fin 3)
  let (tie, mask) ← ties fun (i : Fin 426) (_ : Unit) => ext vl (spot (i + 3))
  rows (Fin.append (0 : Fin 3 → Unit → Fp) tie) (Fin.append (fun l _ => vl l) mask)
/-- One attempt, which is void if both candidates for `r` fail. -/
def attempt (r : Proof.Row) (m : KeyVec S) (x : Both S) : Program S (Option (Attempt S)) := do
  let gn ← noise
  let some c := (← candidate).or (← candidate) | pure none
  let u ← pairing r.sc1 r.sc2 x m.s
  let gate ← tied fun _ : Unit => tested x u m.gm (gn + c.val)
  let hot ← c.hot
  let cell ← tied fun _ : Unit => hot
  pure (some ⟨gate (), cell (), ← untied (Fin 256) (Fin 3), ← covering⟩)
/-- An attempt, by its block and its place there. -/
abbrev Tn := Fin 8 × Fin 4
/-- The outputs of a batch. -/
structure Batch (S : Type) where (entry : Loading S) (attempts : Tn → Option (Attempt S))
/-- A map on each shared value. -/
def Batch.map (φ : S → S') (b : Batch S) : Batch S' := ⟨b.entry.map φ, fun i => (b.attempts i).map (Attempt.map φ)⟩
/-- **A batch** of `nb` blocks. -/
def batch (r : Proof.Row) (nb : ℕ) : Program S (Batch S) := do
  let e ← loading
  let tries ← each 8 fun b => if b.val < nb then do
      let x ← block
      each 4 fun i => attempt r e.k.v (Proof.slice x i)
    else pure fun _ => none
  pure ⟨e, uncurry tries⟩

/-- A value for each place, at each party and at the point 0. -/
abbrev Points (G : Setup) := Option (Party G) → Place → Fp
/-- The dealt values at 0, and what each party holds, with the errors `off`. -/
def Dealt.holds (d : Dealt G (Sh G)) (P : Finset (Party G)) (off : Party G → Place → Fp) : Points G :=
  fun o p => value P (d.point o p) + o.elim 0 (off · p)
/-- Each sum that an honest receiver announced is true on what it holds. -/
def Says (ρ : ℕ) (g : Toss) (v : Points G) (y : Party G → Fin 6 → Fp) : Prop := ∀ i ∈ G.on ρ \ G.C, said g (v (some i)) = y i
/-- What the adversary names for key generation or resharing. -/
structure Named (G : Setup) where
  (ρ : ℕ) (x : Script G) (loose : WideInputs G) (g : Toss) (off : Party G → Place → Fp) (offq : Party G → Mv Fq)
  (y : Party G → Fin 6 → Fp) (rid : Dig)
/-- The script is true on the program, and the announced sums are true. -/
def Named.Fits {α : Type} (N : Named G) (P : Finset (Party G)) (c : Program (Sh G) α) (deal : α → Dealt G (Sh G))
    (x : Script G) : Prop := x.True P c ∧ ∃ o ∈ x.out c, Says N.ρ N.g ((deal o).holds P N.off) N.y
/-- The new draw, which also keeps what `h` dealt to corrupt receivers. -/
def Named.again {α : Type} (N : Named G) (P : Finset (Party G)) (h : Party G) (c : Program (Sh G) α) (deal : α → Dealt G (Sh G))
    (o : α) : PMF α := (N.x.redraw h fun x' => N.Fits P c deal x' ∧ ∀ o' ∈ x'.out c, ∀ i ∈ G.on N.ρ ∩ G.C, ∀ p,
      share P h ((deal o').point (some i) p) = share P h ((deal o).point (some i) p)).map fun x' => (x'.out c).getD o
/-- The new draw in a batch. -/
def Script.again {α : Type} (x : Script G) (P : Finset (Party G)) (h : Party G) (c : Program (Sh G) α) (o : α) : PMF α :=
  (x.redraw h (·.True P c)).map fun x' => (x'.out c).getD o
end MoulinUnaided.Box
