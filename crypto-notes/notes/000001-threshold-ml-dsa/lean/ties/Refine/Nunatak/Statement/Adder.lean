import Refine.Nunatak.Statement.Values
/-!
# The adder

The crate holds the bits of 64 coordinates in a word, and plane p of a value holds bit p of each coordinate. Each claim
reads one coordinate c at a time, in the terms of Statement.Adder of the model. An evaluator's calls are the model's local
steps on every half that the peer may send. If all three parties follow the code, its messages are those of Adder.run,
and its output is the rounding. A side has under 2^20 words a plane.
-/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Adder
open nunatak.adder (Side Planes Draw Shares Evaluator)

/-! ## Planes -/

/-- The places of a side: n in all, b below the output, and a first digit of three. -/
def shape : Side → Shape
  | .Nonce => ⟨19, 16, 3⟩ | .Commit => ⟨18, 14, 3⟩ | .BandNonce => ⟨20, 17, 3⟩ | .BandCommit => ⟨20, 16, 3⟩
/-- Coordinate c of one plane. -/
def laneAt (v : List U64) (c : ℕ) : Bit := bit (v[c / 64]!).val (c % 64)
/-- Coordinate c of plane p. It is 0 beyond the last plane. -/
def bitAt (P : Planes) (p c : ℕ) : Bit := bit (P.data.val[p * P.words.val + c / 64]!).val (c % 64)
def Shaped (P : Planes) (count words : ℕ) : Prop := P.words.val = words ∧ P.data.val.length = count * words
/-- The first k planes are zero. -/
def Blank (P : Planes) (k : ℕ) : Prop := ∀ j < k * P.words.val, (P.data.val[j]!).val = 0
/-- The n planes hold the low n bits of the number v c of each coordinate c. -/
def Sliced (P : Planes) (n words : ℕ) (v : ℕ → ℕ) : Prop :=
  Shaped P n words ∧ ∀ p < n, ∀ c < 64 * words, bitAt P p c = bit (v c) p
/-- Planes first to first + count - 1 as bytes, eight to a word, low byte first. -/
def planeBytes (P : Planes) (first count : ℕ) : Bytes :=
  ((P.data.val.drop (first * P.words.val)).take (count * P.words.val)).flatMap fun x => le 8 x.val

/-! ## Seeds, dealt bits and halves -/

/-- The bit of each slot of coordinate c. -/
def slots {n : ℕ} (carry product mask masked : Planes) (c : ℕ) : Slot n → Bit
  | .carry i => bitAt carry i c
  | .first j => bitAt product j c
  | .mask i => bitAt mask i c
  | .prod i => bitAt masked i c
def seedA {n : ℕ} (d : Draw) (c : ℕ) : Seed n := slots d.carry d.product d.mask d.masked c
def seedB {n : ℕ} (m : Planes) (c : ℕ) : Seed n | .mask i => bitAt m i c | _ => 0
def dealtAt {n : ℕ} (d : nunatak.adder.Dealt) (c : ℕ) : Slot n → Bit
  | .mask _ => 0
  | l => slots d.carry d.product d.masked d.masked c l
variable (side : Side) (words : ℕ)
def DrawOk (d : Draw) : Prop := Shaped d.carry (shape side).n words ∧ Shaped d.product 4 words ∧
  Shaped d.mask (shape side).b words ∧ Shaped d.masked (shape side).b words ∧ Blank d.carry 1
def DealtOk (d : nunatak.adder.Dealt) : Prop := Shaped d.carry (shape side).n words ∧ Shaped d.product 4 words ∧
  Shaped d.masked (shape side).b words ∧ Blank d.carry 1 ∧ Blank d.masked 3
def dealtBytes (d : nunatak.adder.Dealt) : Bytes := planeBytes d.carry 1 ((shape side).n - 1) ++
  planeBytes d.product 0 4 ++ planeBytes d.masked 3 ((shape side).b - 3)
/-- The dealt bits of one coordinate. -/
def dealtCount : ℕ := (shape side).n - 1 + 4 + ((shape side).b - 3)
/-- The halves hold what the model's evaluator L c reads for each coordinate c. -/
def HoldsLocal (L : ℕ → Local (shape side).n) (s : Shares) : Prop :=
  Shaped s.a (shape side).n words ∧ Shaped s.product 4 words ∧ Shaped s.mask (shape side).b words ∧
  Shaped s.masked (shape side).b words ∧ ∀ c < 64 * words, (∀ i < (shape side).n, bitAt s.a i c = (L c).a i) ∧
    (∀ j : Fin 4, bitAt s.product j c = (L c).half (.first j)) ∧ ∀ i, 3 ≤ i → i < (shape side).b →
      bitAt s.mask i c = maskAt (L c).half i ∧ bitAt s.masked i c = prodAt (L c).half i
/-- An evaluator of the side with the halves of L and the public numbers r. After done openings it stands at place 3 + done. -/
structure At (L : ℕ → Local (shape side).n) (r : ℕ → ℕ) (e : Evaluator) : Prop where
  kind : e.side = side
  one : ∀ c, (L c).one = if e.first then 1 else 0
  shares : HoldsLocal side words L e.shares
  known : Sliced e.r (shape side).n words r
  carry : e.carry.val.length = words
  opened : Shaped e.opened ((shape side).n - 3) words
  done : e.done.val ≤ (shape side).n - 3
/-- The share of the carry out of place p, once x is opened there. -/
def nextCarry {n : ℕ} (S : Shape) (L : Local n) (r : ℕ → Bit) (p : ℕ) (x c : Bit) : Bit :=
  if p < S.b then L.step r p x else L.topCarry r p x c

/-! ## The whole adder on the code -/

/-- Two evaluators exchange k openings. The list holds the halves that the first and the second send. -/
def exchange : ℕ → Evaluator → Evaluator → Result ((Evaluator × Evaluator) × List (List U64 × List U64))
  | 0, e₁, e₂ => ok ((e₁, e₂), [])
  | k + 1, e₁, e₂ => do
    let h₁ ← e₁.share; let h₂ ← e₂.share
    let (_, e₁) ← e₁.open h₂.deref; let (_, e₂) ← e₂.open h₁.deref
    let (e, l) ← exchange k e₁ e₂
    ok (e, (h₁.val, h₂.val) :: l)
/-- The dealer deals, and both evaluators run to their outputs. -/
def whole (ia ib r : Planes) (d : Draw) (m : Planes) :
    Result (nunatak.adder.Dealt × List (List U64 × List U64) × List U32 × List U32) := do
  let dealt ← nunatak.adder.deal side ia ib d m
  let s₁ ← Shares.first side ia d; let s₂ ← Shares.second side ib dealt m
  let e₁ ← Evaluator.new side true s₁ r; let e₂ ← Evaluator.new side false s₂ r
  let (e, l) ← exchange ((shape side).n - 3) e₁ e₂
  let o₁ ← e.1.output; let o₂ ← e.2.output
  let v₁ ← o₁.unslice; let v₂ ← o₂.unslice
  ok (dealt, l, v₁.val, v₂.val)
/-- The inputs of a run on the indices iA, iB and iC. -/
def Inputs (iA iB iC : ℕ → ℕ) (ia ib r : Planes) (d : Draw) (m : Planes) : Prop := 0 < words ∧ words < 2 ^ 20 ∧
  Sliced ia (shape side).n words iA ∧ Sliced ib (shape side).n words iB ∧
  Sliced r (shape side).n words (fun c => iC c + 1) ∧ DrawOk side words d ∧ Shaped m (shape side).b words
/-- Both outputs hold the number y c at each coordinate c. -/
def Outputs (u v : List U32) (y : ℕ → ℕ) : Prop :=
  u.length = 64 * words ∧ v.length = 64 * words ∧ ∀ c < 64 * words, (u[c]!).val = y c ∧ (v[c]!).val = y c

/-- **The adder.** -/
structure Adds : Prop where
  sizes : ∀ side, (Side.precision side ⦃ r => r.val = (shape side).b ⦄ ∧ Side.width side ⦃ r => r.val = (shape side).n ⦄ ∧
    Side.top side ⦃ r => r.val = (shape side).n - (shape side).b ⦄ ∧ Side.steps side ⦃ r => r.val = (shape side).b - 3 ⦄ ∧
    Side.openings side ⦃ r => r.val = (shape side).n - 3 ⦄ ∧ Side.dealt side ⦃ r => r.val = dealtCount side ⦄) ∧
    ∀ words : Usize, words.val < 2 ^ 20 →
      nunatak.adder.Dealt.bytes side words ⦃ r => r.val = 8 * dealtCount side * words.val ⦄
  reads : ∀ e : Evaluator, Evaluator.impl.done e = ok e.done ∧ Evaluator.impl.opened e = ok e.opened ∧
    Evaluator.impl.shares e = ok e.shares ∧ Evaluator.impl.r e = ok e.r
  slice : ∀ (v : Slice U32) (width : Usize) words, v.val.length = 64 * words → words < 2 ^ 20 → width.val ≤ 32 →
    Planes.slice v width ⦃ P => Sliced P width.val words fun c => (v.val[c]!).val ⦄
  unslice : ∀ P count words, Shaped P count words → 0 < words → words < 2 ^ 20 → count ≤ 32 → Planes.unslice P ⦃ v =>
    v.val.length = 64 * words ∧ ∀ c < 64 * words, (v.val[c]!).val = ∑ p ∈ Finset.range count, (bitAt P p c).val * 2 ^ p ⦄
  put : ∀ P n words (first count : Usize) (out : alloc.vec.Vec U8), Shaped P n words → first.val + count.val ≤ n → n ≤ 64 →
    out.val.length + 8 * count.val * words ≤ Usize.max →
    Planes.put P first count out ⦃ r => bytes r.val = bytes out.val ++ planeBytes P first.val count.val ⦄
  take : ∀ P n words (first count : Usize) (x : Slice U8) (a : Usize), Shaped P n words → first.val + count.val ≤ n →
    n ≤ 64 → a.val + 8 * count.val * words ≤ Usize.max → Planes.take P first count x a ⦃ e P' =>
      if a.val + 8 * count.val * words ≤ x.val.length then e.map (·.val) = some (a.val + 8 * count.val * words) ∧
        Shaped P' n words ∧ planeBytes P' first.val count.val = ((bytes x.val).drop a.val).take (8 * count.val * words) ∧
        ∀ j, j < first.val * words ∨ (first.val + count.val) * words ≤ j → P'.data.val[j]! = P.data.val[j]!
      else e = none ∧ P' = P ⦄
  drawFirst : ∀ side (words : Usize) s f i, words.val < 2 ^ 20 → Mldsa.Gives s f i → Draw.first side words s ⦃ d s' =>
    let k := 8 * (dealtCount side + ((shape side).b - 3)) * words.val
    DrawOk side words.val d ∧ Blank d.mask 3 ∧ Blank d.masked 3 ∧ Mldsa.Gives s' f (i + k) ∧
      planeBytes d.carry 1 ((shape side).n - 1) ++ planeBytes d.product 0 4 ++ planeBytes d.mask 3 ((shape side).b - 3) ++
        planeBytes d.masked 3 ((shape side).b - 3) = Mldsa.read f i k ⦄
  drawSecond : ∀ side (words : Usize) s f i, words.val < 2 ^ 20 → Mldsa.Gives s f i → Draw.second side words s ⦃ m s' =>
    let k := 8 * ((shape side).b - 3) * words.val
    Shaped m (shape side).b words.val ∧ Blank m 3 ∧ Mldsa.Gives s' f (i + k) ∧
      planeBytes m 3 ((shape side).b - 3) = Mldsa.read f i k ⦄
  encode : ∀ side words d (out : alloc.vec.Vec U8), DealtOk side words d →
    out.val.length + 8 * dealtCount side * words ≤ Usize.max →
    nunatak.adder.Dealt.encode d side out ⦃ r => bytes r.val = bytes out.val ++ dealtBytes side d ⦄
  decode : ∀ side (words : Usize) (x : Slice U8) (a : Usize), words.val < 2 ^ 20 →
    a.val + 8 * dealtCount side * words.val ≤ Usize.max → nunatak.adder.Dealt.decode side words x a ⦃ r =>
      let k := 8 * dealtCount side * words.val
      match r with
      | some (d, e) => e.val = a.val + k ∧ a.val + k ≤ x.val.length ∧ DealtOk side words.val d ∧
        dealtBytes side d = ((bytes x.val).drop a.val).take k
      | none => x.val.length < a.val + k ⦄
  deal : ∀ side words iA iB ia ib d m, words < 2 ^ 20 → Sliced ia (shape side).n words iA →
    Sliced ib (shape side).n words iB → DrawOk side words d → Shaped m (shape side).b words →
    nunatak.adder.deal side ia ib d m ⦃ x => DealtOk side words x ∧ ∀ c < 64 * words, ∀ iC,
      dealtAt x c = (run (shape side) (iA c) (iB c) iC (seedA d c) (seedB m c)).dealer ⦄
  first : ∀ side words iA ia d, words < 2 ^ 20 → Sliced ia (shape side).n words iA → DrawOk side words d →
    Shares.first side ia d ⦃ s => HoldsLocal side words (fun c => ⟨bit (iA c), seedA d c, 1⟩) s ∧
      s.mask = d.mask ∧ s.masked = d.masked ⦄
  second : ∀ side words iB ib x m, words < 2 ^ 20 → Sliced ib (shape side).n words iB → DealtOk side words x →
    Shaped m (shape side).b words → Shares.second side ib x m ⦃ s =>
      HoldsLocal side words (fun c => ⟨bit (iB c), slots x.carry x.product m x.masked c, 0⟩) s ∧
      s.mask = m ∧ s.masked = x.masked ⦄
  new : ∀ side words L r (first : Bool) s P, words < 2 ^ 20 → (∀ c, (L c).one = if first then 1 else 0) →
    HoldsLocal side words L s → Sliced P (shape side).n words r → Evaluator.new side first s P ⦃ e =>
      At side words L r e ∧ e.first = first ∧ e.shares = s ∧ e.r = P ∧ e.done.val = 0 ∧ Blank e.opened ((shape side).n - 3) ∧
      ∀ c < 64 * words, laneAt e.carry.val c = (L c).firstDigit (bit (r c)) 3 ⦄
  share : ∀ side words L r e, At side words L r e → e.done.val < (shape side).n - 3 → e.share ⦃ v =>
    v.val.length = words ∧ ∀ c < 64 * words,
      laneAt v.val c = (L c).sends (bit (r c)) (shape side) (3 + e.done.val) (laneAt e.carry.val c) ⦄
  «open» : ∀ side words L r e (other : Slice U64), At side words L r e → e.open other ⦃ b e' =>
    if other.val.length = words ∧ e.done.val < (shape side).n - 3 then b = true ∧ At side words L r e' ∧
      e'.first = e.first ∧ e'.shares = e.shares ∧ e'.r = e.r ∧ e'.done.val = e.done.val + 1 ∧ ∀ c < 64 * words,
        let p := 3 + e.done.val
        let x := (L c).sends (bit (r c)) (shape side) p (laneAt e.carry.val c) + laneAt other.val c
        laneAt e'.carry.val c = nextCarry (shape side) (L c) (bit (r c)) p x (laneAt e.carry.val c) ∧
        ∀ j < (shape side).n - 3, bitAt e'.opened j c = if j = e.done.val then x else bitAt e.opened j c
    else b = false ∧ e' = e ⦄
  output : ∀ side words L r e, At side words L r e → e.output ⦃ o => Shaped o ((shape side).n - (shape side).b) words ∧
    ∀ j < (shape side).n - (shape side).b, ∀ c < 64 * words, bitAt o j c = bitAt e.opened ((shape side).b - 3 + j) c ⦄
  /-- All that is sent is what Adder.run sends, and both outputs are its value. -/
  runs : ∀ side words iA iB iC ia ib r d m, Inputs side words iA iB iC ia ib r d m → whole side ia ib r d m ⦃ y =>
    let ρ (c : ℕ) := run (shape side) (iA c) (iB c) (iC c) (seedA d c) (seedB m c)
    y.2.1.length = (shape side).n - 3 ∧ Outputs words y.2.2.1 y.2.2.2 (fun c => (ρ c).value (shape side)) ∧
    ∀ c < 64 * words, dealtAt y.1 c = (ρ c).dealer ∧ ∀ p : Fin (shape side).n, 3 ≤ p.val →
      laneAt (y.2.1[p.val - 3]!).1 c = (ρ c).fromE₁ p ∧ laneAt (y.2.1[p.val - 3]!).2 c = (ρ c).fromE₂ p ⦄
  /-- On the indices of three pieces of a nonce, the output is the rounding g. -/
  rounds : ∀ words (x₁ x₂ x₃ : ℕ → ZMod (8 * q)) ia ib r d m, Inputs .Nonce words (fun c => index 8 16 (x₁ c))
    (fun c => index 8 16 (x₂ c)) (fun c => index 8 16 (x₃ c)) ia ib r d m → whole .Nonce ia ib r d m ⦃ y =>
      Outputs words y.2.2.1 y.2.2.2 fun c => (rnd 8 16 (x₁ c) (x₂ c) (x₃ c)).val ⦄
  /-- On the indices of three pieces of a commitment, with η_A and η_B in the top bits, the output is w₁ + η_A + η_B. -/
  masks : ∀ words (x₁ x₂ x₃ : ℕ → ZMod (16 * q)) (ηA ηB : ℕ → ZMod 16) ia ib r d m,
    Inputs .Commit words (fun c => index 16 14 (x₁ c) + 2 ^ 14 * (ηA c).val)
      (fun c => index 16 14 (x₂ c) + 2 ^ 14 * (ηB c).val) (fun c => index 16 14 (x₃ c)) ia ib r d m →
    whole .Commit ia ib r d m ⦃ y => Outputs words y.2.2.1 y.2.2.2 fun c => (rnd 16 14 (x₁ c) (x₂ c) (x₃ c) + ηA c + ηB c).val ⦄

end Refine.Nunatak
