import MoulinCores.Proof.Engine.Plan

/-! # What the programs compute on true replies, and how their secrets are distributed -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
namespace Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} (C' : Sets p.Party p.f) (o : F.Order) (t : F.Streams)

/-- The values of all sources: the sums of their pieces. -/
def tot : F.Sources where
  xi c := ∑ U : Sets p.Party p.f with o.dealer c ∉ U.1, (t U).1.xi c
  dither a h i b := ∑ U : Sets p.Party p.f with F.holder o.crew i h ∉ U.1, (t U).1.dither a h i b
  bits a i b := ∑ U, (t U).1.bits a i b
  roots a i b := ∑ U, (t U).1.roots a i b
  sign a i := ∑ U, (t U).1.sign a i
  r a c := ∑ U, (t U).1.r a c
  coin a b := ∑ U, (t U).1.coin a b
  beta a b := ∑ U, (t U).1.beta a b
  mask a := ∑ U, (t U).1.mask a
def nonceBits (a : F.Index) (i : Entry) : Option (Fin F.nonce.drawn) → Bit
  | none => parity (n := 16) ((tot o t).sign a i) | some b => (tot o t).bits a i b
def nonceX (a : F.Index) : Vec 5 ℤ := fun i => F.nonce.value (nonceBits o t a i)
/-- The true values of the open places, under the key part `s₁`. -/
def shown (s₁ : Vec 5 ℤ) : F.Values
  | .square a i b => if o.Has .nonces a then square ((tot o t).roots a i b) else 0
  | .sign a i => if o.Has .nonces a then square ((tot o t).sign a i) else 0
  | .lifted a i b => if o.Has .nonces a then
      (F.nonce.out b).value () (F.nonce.gates.wires () (nonceBits o t a i)) + parity ((tot o t).roots a i b) else 0
  | .cover a c => if o.Has .nonces a then ((cross (nonceX o t a) s₁ c : Short) - (tot o t).r a c : Short) else 0
  | .root a b => if o.Has .kits a then square ((tot o t).beta a b) else 0
  | .difference a => if o.Has .kits a then
      (((∑ U, down ((t U).1.mask a) : ℕ) : ZMod (2 ^ 41)) - number fun b => parity ((tot o t).beta a b) : ZMod (2 ^ 41)) else 0
  | _ => 0
def nonceOf (s₁ : Vec 5 ℤ) (a : F.Index) : Nonce :=
  ⟨⟨spread (C' := C') fun U => (t U).1.r a, fun c => shown o t s₁ (.cover a c)⟩, nonceX o t a, (t C').1.r a⟩
def kitOf (a : F.Index) : Kit := ⟨spread (C' := C') fun U => (t U).1.mask a, (t C').1.mask a, number (F.kit.coinBits ((tot o t).coin a))⟩
/-- The dither of the hidden holder. -/
def hiddenDither (a : F.Index) : Dither := fun i => (∑ h with o.Hidden (C' := C') i h, number ((tot o t).dither a h i) : ℕ)
variable (named : F.Values)
/-- The bits that a dealer has entered. -/
def inputBits (c : F.Column) (i : Digit) : Bit := if o.dealer c ∈ C'.1 then
  ∑ U : Sets p.Party p.f with o.dealer c ∉ U.1, (t U).2 (.input c i) + named (.input c i) else spell (larger ((tot o t).xi c)) i
/-- The own claims and ties of the dealers in `C⁺` hold. -/
def Ties : Prop := ∀ c : F.Column, o.New c.1 (F.home c.2.1) → o.dealer c ∈ C'.1 →
  ∃ B, inputBits C' o t named c = spell B ∧ (tie B : Fq) = (tot o t).xi c
/-- The words of all dealers of an attempt, as the translator names them. -/
def wordsOf (a : F.Index) : F.e.Words := (o.dealt (C' := C') t a (some named)).enter fun g d => (tot o t).xi (a, g, d)
/-- The words at the birth of the blocks. -/
def firstWords (a : F.Index) : F.e.Words := (o.dealt (C' := C') t a none).enter fun g d => (tot o t).xi (a, g, d)
/-- The kept bits at a place, from the words of its block. -/
def keptOf (ω : F.e.Words) (i : Place) (n : Fin F.core.kept) : Bit := F.core.keptBits (fun d => spell (ω (F.e.seat i).1 d)) (F.e.seat i).2 n
/-- The true stream and that of the copy agree in all that shows. -/
structure Link (s₁ : Vec 5 ℤ) (t' : F.Streams) : Prop where
  known : ∀ U, U ≠ C' → t U = t' U
  shown : shown o t s₁ = shown o t' 0
  dither : ∀ a h i, o.Has .attempts a → ¬ o.Hidden (C' := C') i h → (tot o t).dither a h i = (tot o t').dither a h i
variable {C'} in
/-- A hand of values whose lasting wires hold `s₁`. -/
def Fair (P : (F.setting C C').Program) (s₁ : Vec 5 ℤ) (h : (F.setting C C').Hand) : Prop :=
  P.Values h ∧ ∀ i, h.las (.short ⟨16, by omega⟩) i = F.short.alg (s₁ i.2)

/-! ## Tags -/
omit C' t in
/-- The place is a tag in use. -/
def Tagging : F.Spot → Prop | .tagLow a v | .tagTop a v => o.Tags a v | _ => False
omit C' o t in
/-- The place is a tag. -/
def IsTag : F.Spot → Prop | .tagLow .. | .tagTop .. => True | _ => False
omit o t in
variable {C'} in
/-- The hands differ at most in pieces of the masks of tags and in tag keys. -/
structure Untagged (h h' : (F.setting C C').Hand) : Prop where
  sources : ∀ U, (h.t U).1 = (h'.t U).1
  masks : ∀ U y, ¬ IsTag y → (h.t U).2 y = (h'.t U).2 y
  (vals : h.vals = h'.vals) (car : h.car = h'.car)
  las : ∀ n l, h.las (.short n) l = h'.las (.short n) l

/-! ## The draws of the vault -/
def nonceDraw (s₁ : Vec 5 ℤ) (known : Pieces (Fin 256 → Short)) : PMF Nonce := do
  let x ← table; let r ← unif (Fin 256 → Short)
  pure ⟨⟨known, (fun i => (cross x s₁ i : Short)) - ∑ U, known U - r⟩, x, r⟩
def kitDraw (k : ℕ) (known : Pieces Fp) : PMF Kit := do let r ← unif Fp; let E ← coin k; pure ⟨known, r, E⟩
def coreDraw (v : p.Named) : PMF (Core p) := do let ξ ← unif (Vec 6 Fq); let ω ← p.coins v ξ; pure ⟨v, ξ, ω⟩
/-- The block has the residues and coins of the words `ω`. -/
def BlockIs (c : Core p) (ω : F.e.Words) : Prop := c.residue = F.e.residues ω ∧ c.coins = F.coins ω
/-- The stream of the copy, once the piece of `r` is set for the values `e`. -/
def patch (e : F.Index → Fin 256 → Short) : F.Sources × F.Values :=
  ({ (t C').1 with r := fun a => -e a - ∑ U with U ≠ C', (t U).1.r a }, (t C').2)
end Over
open Over

/-- **Open places and public values.** -/
def ValuesShown : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (o : F.Order)
  (s₁ : Vec 5 ℤ) h x named r, Given X → o.size ≤ F.most → let P := o.program' (X.layout o); Fair P s₁ h →
  (∀ y how, P.Opens y how → P.round y ≤ r + 1 → P.truth h x (P.run h x named r) y = shown o h.t s₁ y) ∧ (∀ y, P.Loose y ↔ Tagging o y) ∧
  (∀ y, P.pub (P.run h x named r) y = if P.round y ≤ r then (if ∃ how, P.Opens y how then shown o h.t s₁ y else P.pub named y) else 0) ∧
  ∀ y, ¬ P.Formed y → P.run h x named r y = if 1 ≤ P.round y ∧ P.round y ≤ r then named y else 0
/-- **Claims, ties, terms and lists.** -/
def ValuesTerms : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (o : F.Order)
  (s₁ : Vec 5 ℤ) h x named, Given X → o.size ≤ F.most → let P := o.program' (X.layout o); Fair P s₁ h →
  (∀ r, P.depth ≤ r → (((∀ c, P.Holds h (P.run h x named r) c) ∧ (P.Linked → P.gap h (P.run h x named r) = 0)) ↔ Ties C' o h.t named)) ∧
  (∀ a i e, P.wire (o.coreWire a i) none h e =
    if o.New a (p.slot i) then F.e.residues (wordsOf C' o h.t named a) i else h.car .residue (a, i)) ∧
  (∀ a e, o.Has .attempts a → P.summed h e (.terms a) = fun i => -16⁻¹ * P.wire (o.coreWire a i) none h e) ∧
  (∀ a j w e, o.Has .attempts a → P.privately j (P.own j h w) e () (.terms a) =
    w a + fun i => ((∑ l with F.holder o.crew i l = j, number ((tot o h.t).dither a l i) : ℕ) : Fq) * 16⁻¹) ∧
  ∀ c i e, o.New c.1 (F.home c.2.1) → P.truth h x e (.input c i) =
    spell (larger ((tot o h.t).xi c)) i - ∑ U : Sets p.Party p.f with o.dealer c ∉ U.1, (h.t U).2 (.input c i)
/-- **Outputs,** on a whole run. For attempts, `ω b` holds the words of the block in slot `b`. -/
def ValuesOut : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (o : F.Order)
  (s₁ : Vec 5 ℤ) h x named r, Given X → o.size ≤ F.most → let P := o.program' (X.layout o); Fair P s₁ h → o.depth ≤ r →
  let value (s : Sort') (n : F.Made s) := (o.out s n).map fun u => P.wire u.wire none h (P.run h x named r)
  ∀ a, (o.Has .nonces a → (∀ i, value (.short ⟨16, by omega⟩) (a, i) = some (F.short.alg (nonceX o h.t a i))) ∧
      ∀ c, value .wide (a, some c) = some ((nonceOf C' o h.t s₁ a).product c)) ∧
    (o.Has .kits a → value .wide (a, none) = some (kitOf C' o h.t a).mask ∧
      ∀ c, value .bit (.inr (.inr (a, c))) = some (if c.val = (kitOf C' o h.t a).cell then (1 : F.E) else 0)) ∧
    (o.Has .attempts a → Ties C' o h.t named → (∀ i, Order.reply a named i < 2 ^ p.r₂) → ∀ ω : p.Slot → F.e.Words,
      (∀ g, o.New a (F.home g) → ω (F.home g) g = wordsOf C' o h.t named a g) →
      (∀ i, ¬ o.New a (p.slot i) → h.car .residue (a, i) = F.e.residues (ω (p.slot i)) i ∧
        ∀ n, h.car .bit (a, i, n) = F.bits.up (keptOf (ω (p.slot i)) i n)) → ∀ i,
      let J := Order.sumOfCells a named; let x' := F.e.residues (ω (p.slot i)) i + 16 * p.moved J i
      let arc : ZMod 16 := hiddenDither C' o h.t a i + o.others (C' := C') h.t (fun _ => True) a i -
        F.e.liftOf p.r p.r₂ (ω (p.slot i) (F.e.seat i).1) (F.e.seat i).2 (J i) x'
      value .residue (true, a, i) = some x' ∧
      (∀ b, value .bit (.inr (.inl (a, i, b))) = some (F.bits.up (bitAt (arc - (J i / 2 ^ (p.r - 4) : ℕ)).val b))) ∧
      (o.New a (p.slot i) → value .residue (false, a, i) = some (F.e.residues (ω (p.slot i)) i) ∧
        ∀ n, value .bit (.inl (a, i, n)) = some (F.bits.up (keptOf (ω (p.slot i)) i n))))

/-- **Tags.** Their replies and masks, and what does not read them. -/
def ValuesTags : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (o : F.Order),
  F.Ok → let P := o.program' (X.layout o)
  (∀ y, P.Loose y ↔ Tagging o y) ∧
  (∀ a v, o.Tags a v → ∀ y, y = .tagLow a v ∨ y = .tagTop a v →
    P.target y = some v ∧ P.round y = o.ready + F.core.carry.depth + 1 ∧ P.round y ≤ o.depth ∧ o.sends < P.round y) ∧
  (∀ h x e a v, o.Tags a v →
    P.truth h x e (.tagLow a v) = ∑ m, h.las .low (v, m) * ∑ i, F.sumLow m i * F.embQ (P.wire (o.coreWire a i) none h e) -
      ∑ U, (h.t U).2 (.tagLow a v) ∧
    P.truth h x e (.tagTop a v) = ∑ s, ∑ m, h.las .high (s, v, m) * ∑ y : Place × Fin 4 with o.bitSlot a y.1 = s,
      F.sumTop m y * F.embE (P.wire (o.topWire a y.1 y.2) none h e) - ∑ U, (h.t U).2 (.tagTop a v)) ∧
  (∀ h x e a v χ, o.Tags a v → (∀ m, h.las .low (v, m) = F.keyLow χ m) → (∀ s m, h.las .high (s, v, m) = F.keyTop χ m) →
    P.truth h x e (.tagLow a v) = ∑ i, F.weighLow χ i * F.embQ (P.wire (o.coreWire a i) none h e) - ∑ U, (h.t U).2 (.tagLow a v) ∧
    P.truth h x e (.tagTop a v) = ∑ y, F.weighTop χ y * F.embE (P.wire (o.topWire a y.1 y.2) none h e) - ∑ U, (h.t U).2 (.tagTop a v)) ∧
  (∀ h x e y, P.Loose y → (∀ l, h.las .low l = 0) → (∀ l, h.las .high l = 0) → P.truth h x e y = -∑ U, (h.t U).2 y) ∧
  (∀ h e a v, (o.out .low (a, v)).map (P.wire ·.wire none h e) = (if o.Tags a v then some (∑ U, (h.t U).2 (.tagLow a v)) else none) ∧
    (o.out .high (a, v)).map (P.wire ·.wire none h e) = if o.Tags a v then some (∑ U, (h.t U).2 (.tagTop a v)) else none) ∧
  ∀ h h', Untagged h h' →
    (∀ x e y, ¬ P.Loose y → P.truth h x e y = P.truth h' x e y) ∧ (∀ x named r, P.run h x named r = P.run h' x named r) ∧
    (∀ e y, P.summed h e y = P.summed h' e y) ∧ (∀ j w e u, P.privately j (P.own j h w) e u = P.privately j (P.own j h' w) e u) ∧
    (∀ e c, P.Holds h e c ↔ P.Holds h' e c) ∧ (∀ e, P.gap h e = P.gap h' e) ∧
    (∀ e s n u, s ≠ .low → s ≠ .high → o.out s n = some u → P.wire u.wire none h e = P.wire u.wire none h' e) ∧
    (h.las = h'.las → ∀ x e y, P.Loose y → P.truth h x e y + ∑ U, (h.t U).2 y = P.truth h' x e y + ∑ U, (h'.t U).2 y)

/-- **A batch of nonces.** A uniform hidden stream gives the vault's nonces beside a uniform stream of the copy. -/
def LawNonces : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (o : F.Order) (s₁ : Vec 5 ℤ)
  (k : F.Streams), p.Ok → F.Ok → o.program = .nonces → let t := fun a => pick (G := F.setting C C') a k
  Coupled (fun a (r : (F.Sources × F.Values) × (F.Index → Nonce)) =>
      Link C' o (t a) s₁ (t r.1) ∧ ∀ i, o.Has .nonces i → r.2 i = nonceOf C' o (t a) s₁ i) 1 0 (unif _) do
    let a ← unif (F.Sources × F.Values)
    let n ← each F.most fun i => if i.val < o.size then nonceDraw s₁ (spread (C' := C') fun U => (k U).1.r i) else pure ⟨⟨0, 0⟩, 0, 0⟩
    pure (patch C' (t a) fun i => if i.val < o.size then (n i).reply else 0, n)
/-- **A pool of kits.** -/
def LawKits : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (o : F.Order) (s₁ : Vec 5 ℤ)
  (k : F.Streams), p.Ok → F.Ok → o.program = .kits → let t := fun a => pick (G := F.setting C C') a k
  Coupled (fun a (r : (F.Sources × F.Values) × (F.Index → Kit)) =>
      Link C' o (t a) s₁ (t r.1) ∧ ∀ i, o.Has .kits i → r.2 i = kitOf C' o (t a) i) 1 0 (unif _) do
    let a ← unif (F.Sources × F.Values)
    pure (a, ← each F.most fun i => if i.val < o.size then kitDraw p.k (spread (C' := C') fun U => (k U).1.mask i) else pure ⟨0, 0, 0⟩)
/-- **New blocks and dithers.** -/
def LawCores : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (o : F.Order) (s₁ : Vec 5 ℤ)
  (k : F.Streams), p.Ok → F.Ok → o.program = .attempts → let t := fun a => pick (G := F.setting C C') a k
  Coupled (fun a (r : (F.Sources × F.Values) × (F.Index → (p.Slot → Core p) × Dither)) => Link C' o (t a) s₁ (t r.1) ∧
      ∀ i, o.Has .attempts i → (r.2 i).2 = hiddenDither C' o (t a) i ∧ ∀ b, o.New i b →
        ∃ ω, BlockIs ((r.2 i).1 b) ω ∧ ∀ g, F.home g = b → ω g = firstWords C' o (t a) i g) 1 0 (unif _) do
    let a ← unif (F.Sources × F.Values)
    pure (a, ← each F.most fun i => if i.val < o.size then do
      let c ← each p.slots fun b => if o.New i b then coreDraw (F.named (o.dealt (C' := C') (t a) i none)) else pure ⟨default, 0, default⟩
      pure (c, ← unif Dither) else pure (fun _ => ⟨default, 0, default⟩, 0))

end MoulinCores.Run
