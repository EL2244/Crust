import OutsideTables.Proof.Engine.Draws
import OutsideTables.Proof.Engine.Basic
import MoulinCores.Proof.Cells
import Common.KeyOnly.Proof.Whole

/-! # From the functionality to ideal batches: three programs on one family of oracles, the values of a batch, and the steps -/
noncomputable section
namespace OutsideTables.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinCores (Sim Under)
open MoulinTables (Name Row Short Dial Fp Nonce Kit prime scaled scaledSum product)
open MoulinCores.Circuits (Bit number square)
namespace Over
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (Cs : Finset p.Holder) (cap : ℕ) (X : F.Rules C C') {α : Type}

/-! ## Oracles -/
variable (F C C') in
abbrev O := F.Code (F.setting C C').Hash (Hash.Ans _)
variable (F C C') in
abbrev Z := ((F.setting C C').Hash ⊕ Bytes) ⊕ Wire.Table F.R
variable (F C C') in
abbrev ZV : Z F C C' → Type := Two (Two (Hash.Ans (F.setting C C')) fun _ => Out) Table.Val
def ν : (z : Z F C C') → PMF (ZV F C C' z) | .inl (.inl z) => Setting.Hash.law _ z | .inl (.inr _) => unif Out | .inr z => z.law
variable (F C C') in
abbrev Move' := F.Turn C C' (F.setting C C').Adv
/-- A whole game, from the code for the moves, the first state, the book that the state holds and the event. -/
def whole {σ : Type} (P : F.RunPlayer C C' (Bytes × Sig)) (key : Key) (k : (x : Move' F C C') → σ → O F C C' (x.Reply ℕ (Adv.Ans _) × σ))
    (book : σ → Book p) (won : σ → Prop → Prop) (s : σ) : O F C C' Prop := do
  let r ← P.serve (σ := σ) (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => k x s) s
  pure (won r.2 ((← accepts hashed 55 key.pub.pk r.1.1 r.1.2) ∧ (book r.2).key ≠ none ∧ r.1.1 ∉ (book r.2).signed))

/-! ## The left side -/
def serveRuns (c : F.Code (F.setting C C').Both (Both.Ans _) α) (f : (F.setting C C').Func) : O F C C' (α × (F.setting C C').Func) :=
  c.serve (fun
    | .inl (.inl (.inl u)), f => port (user X.profile u f)
    | .inl (.inl (.inr z)), f => port (adversary matching z f)
    | .inl (.inr z), f => (·, f) <$> hashed z
    | .inr z, f => (·, f) <$> look z) f
/-- The moves of the left side. If `trim` holds, enrolment reads no screen and no factor. -/
def trimmed (trim : Bool) {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B) (key : Key) (υ : F.Dg → F.Rounds) :
    (x : F.Turn C C' Z) → F.Home → F.Code Q A (x.Reply β B × F.Home)
  | .late (.enrol a S), s => if trim then (if a ∉ C ∧ s.desk.book.key ≠ none ∧ #S = p.T then do
        let m := (truth key {} (← look .locks) 0).fill C'.1 0 (fun l => { toKeyPart := s.desk.key l }) a
        (fun u => (some u, s)) <$> enrol Cs m a S
      else pure (none, s)) else turnBy Cs cap E key υ (.late (.enrol a S)) s
  | x, s => turnBy Cs cap E key υ x s
def left (trim : Bool) (key : Key) (υ : F.Dg → F.Rounds) (x : Move' F C C') (s : F.Home × (F.setting C C').Func) :
    O F C C' (x.Reply ℕ (Adv.Ans _) × F.Home × (F.setting C C').Func) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> serveRuns X (trimmed Cs cap trim (F.runPorts C C') key υ x s.1) s.2
def first (t : F.Dg → F.Sources × F.Values) : (F.setting C C').Func :=
  ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none,
    fun _ _ => False, fun _ _ _ => none⟩
def gameL (trim : Bool) (won : Prop → Prop → Prop) (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : O F C C' Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); let υ ← sample (unif (F.Dg → F.Rounds)); let t ← sample (unif (F.Dg → F.Sources × F.Values))
  whole (P w) key (left Cs cap X trim key υ) (·.1.desk.book) (won ·.1.clash) ({}, first t)

/-- A screen with its factors, by parts. -/
def guardAt {R : Rings p} (g : GuardP R) : Part p → R.L | none => g.1 | some (t, b) => if b then (g.2 t).2 else (g.2 t).1
def keyAt {R : Rings p} (g : Guard2 R) : Part p → R.K | none => g.1 | some (t, b) => g.2 t b
/-- The hidden stream `h` with its pieces of screens and factors set so that the sums take the values `gk`. -/
def keyed (C' : Sets p.Helper p.h) (k : F.Streams) (gk : F.Index → GuardP F.R × Guard2 F.R) (h : F.Sources × F.Values) : F.Sources × F.Values :=
  ({ h.1 with
    key := fun a x => keyAt (gk a).2 x - ∑ U with U ≠ C', (k U).1.key a x
    guard := fun a x => guardAt (gk a).1 x - ∑ U with U ≠ C', (k U).1.guard a x }, h.2)
/-- The name of an item. -/
abbrev item (rid : F.Dg) (a : F.Index) : Name := nameOf (F.number rid) a
variable (F C C') in
abbrev Left := F.Home × (F.setting C C').Func × (F.Dg → Option F.Rounds)
/-- The streams under a name are drawn when it first appears. -/
def touchL (s : Left F C C') (rid : F.Dg) : O F C C' (Left F C C') := if (s.2.2 rid).isSome then pure s else do
  let gk ← each p.most fun a => look (.guards (item rid a))
  let h ← sample (unif (F.Sources × F.Values)); let υ ← sample (unif F.Rounds)
  pure (s.1, { s.2.1 with
    hid := update s.2.1.hid rid (keyed C' (under s.2.1 rid) gk h)
    known := s.2.1.known.map fun n P => update (n P) rid (withRounds (n P rid) υ) }, update s.2.2 rid (some υ))
def lateLeft (key : Key) : (x : Move' F C C') → Left F C C' → O F C C' (x.Reply ℕ (Adv.Ans _) × Left F C C')
  | .fix k, s => pure ((), { s.1 with fixed := True }, { s.2.1 with known := some (s.2.1.known.getD fun _ => k.src) }, s.2.2)
  | .read rid, s => if s.1.fixed ∧ s.1.desk.book.key ≠ none then (fun s => (s.2.2 rid, s)) <$> touchL s rid else pure (none, s)
  | .start j x, s => do
    let r ← left Cs cap X true key 0 (.start j x) (s.1, s.2.1)
    match (r.1 : Option (F.Dg × ℕ)) with
    | some b => (some b, ·) <$> touchL (r.2.1, r.2.2, s.2.2) b.1
    | none => pure (none, r.2.1, r.2.2, s.2.2)
  | x, s => (fun r => (r.1, r.2.1, r.2.2, s.2.2)) <$> left Cs cap X true key 0 x (s.1, s.2.1)
def firstLeft : Left F C C' := ({}, first fun _ => (default, 0), fun _ => none)
def gameLL (won : Prop → Prop → Prop) (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : O F C C' Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); whole (P w) key (lateLeft Cs cap X key) (·.1.desk.book) (won ·.1.clash) firstLeft

/-! ## The right side -/
variable (F C C') in
abbrev Right := F.Copy C C' × Desk F.R × Vault p
def serveWire (key : Key) (c : F.Relay C C' α) (w : Desk F.R × Vault p) : O F C C' (α × Desk F.R × Vault p) :=
  c.serve (fun
    | .inl (.inl z), w => (·, w) <$> hashed z
    | .inl (.inr x), w => (moveBy C C'.1 Cs cap key x w).via fun | .inl z => hashed z | .inr z => look z
    | .inr z, w => (·, w) <$> port (call z)) w
def right (key : Key) (x : Move' F C C') (s : Right F C C') : O F C C' (x.Reply ℕ (Adv.Ans _) × Right F C C') :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> serveWire Cs cap key (Copy.move X x s.1) s.2
def firstRight : Right F C C' := ({ func := first fun _ => (default, 0) }, {}, {})
def gameR (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : O F C C' Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); whole (P w) key (right Cs cap X key) (·.2.1.book) (fun _ => id) firstRight

/-! ## The values of a batch -/
section Values
variable (C') (t : F.Streams)
def rootOf (r : F.Root) : ZMod (2 ^ (r.size.val + 1)) := ∑ U, (t U).1.root r
def wideBits (a : F.Index) (i : Fin (5 * 256)) : Option (Fin F.wide.drawn) → Bit
  | none => parity (rootOf t (.sign a (.inl i))) | some b => ∑ U, (t U).1.wide a i b
def narrowBits (a : F.Index) (i : Fin (6 * 256)) : Option (Fin F.narrow.drawn) → Bit
  | none => parity (rootOf t (.sign a (.inr i))) | some b => ∑ U, (t U).1.narrow a i b
def coinBits (a : F.Index) : Fin F.kit.drawn → Bit := ∑ U, (t U).1.coin a
def nonceX (a : F.Index) : Pair := (fun i => F.wide.value (wideBits t a i), fun i => F.narrow.value (narrowBits t a i))
def liftedBit : F.Lifted → Bit
  | .wide a i b => (F.wide.out b).value () (F.wide.gates.wires () (wideBits t a i))
  | .narrow a i b => (F.narrow.out b).value () (F.narrow.gates.wires () (narrowBits t a i))
  | .low a b => (F.kit.low b).value () (F.kit.toss.wires () (coinBits t a))
/-- The true values of the open places under the key `s`, at all indices. -/
def shown (s : Pair) : F.Values
  | .square r => square (rootOf t r)
  | .lifted l => liftedBit t l + parity (rootOf t (.mask l))
  | .cover a c => ((product (nonceX t a) s c : Short) - ∑ U, (t U).1.r a c : Short)
  | .difference a => ((number fun b => parity (rootOf t (.cell a b)) : ℕ) - ((F.kit.coin (coinBits t a)).1 : ℕ) -
      (∑ U, scaled ((t U).1.mask a, (t U).1.round a) : ℕ) : Dial)
  | _ => 0
def nonceOf (s : Pair) (μ : Vec 5 Fq) (a : F.Index) : Nonce p.seeds :=
  ⟨⟨spread (C' := C') fun U => (t U).1.r a, fun c => shown t s (.cover a c)⟩, nonceX t a, (t C').1.r a, μ⟩
def kitOf (a : F.Index) : Kit p.seeds := ⟨⟨fun i => (spread (C' := C') (fun U => (t U).1.mask a) i, spread (C' := C') (fun U => (t U).1.round a) i),
  shown t 0 (.difference a)⟩, ((t C').1.mask a, (t C').1.round a), F.kit.coin (coinBits t a)⟩
omit C' in
/-- Screens and factors have the values of the table. -/
def Keys (a : F.Index) (g : GuardP F.R × Guard2 F.R) : Prop := ∀ x, ∑ U, (t U).1.guard a x = guardAt g.1 x ∧ ∑ U, (t U).1.key a x = keyAt g.2 x
/-- The true streams and those of the copy agree in all that shows. -/
def Mirrors (s : Pair) (t' : F.Streams) : Prop := (∀ U, U ≠ C' → t U = t' U) ∧ shown t s = shown t' 0
end Values
/-- A hand whose lasting wires hold the key `s`. -/
def Fair (s : Pair) (h : (F.setting C C').Hand) : Prop := ∀ l, h.las (.ring 16) l = ((Sum.elim s.1 s.2 l.2 : ℤ) : F.words.R)
def nonceDraw (s : Pair) (known : Fin p.seeds → Fin 256 → Short) : PMF (Nonce p.seeds) := do
  let x ← Row.three.table; let r ← unif (Fin 256 → Short); let μ ← unif (Vec 5 Fq)
  pure ⟨⟨known, (fun i => (product x s i : Short)) - ∑ U, known U - r⟩, x, r, μ⟩
def kitDraw (known : Fin p.seeds → Fp) : PMF (Kit p.seeds) := do
  let υ ← unif (Fin p.seeds → Fp); let hidden ← unif (Fp × Fp); let E ← Row.three.coin; let o ← unif Dial
  pure ⟨⟨fun U => (known U, υ U), o - E.1 - scaledSum (fun U => (known U, υ U)) hidden⟩, hidden, E⟩
/-- The pieces `υ_U` and the hidden stream of the copy, as `Copy.touch` forms them. -/
def copied (C' : Sets p.Helper p.h) (k : F.Streams) (n : F.Index → Nonce p.seeds) (w : F.Index → Kit p.seeds) (h : F.Sources × F.Values)
    (u : F.Index → Fp) : F.Rounds × (F.Sources × F.Values) :=
  let υ : F.Rounds := fun U a => if U = C' then u a else gather (C' := C') (fun i => ((w a).known i).2) U
  let t : F.Streams := fun U => if U = C' then h else withRounds k υ U
  (υ, ({ h.1 with
    r := fun a => -(n a).reply - ∑ U with U ≠ C', (k U).1.r a
    mask := fun a => ((prime * (opening (C' := C') t a - (w a).reply).val + 2 ^ 22 - 1) / 2 ^ 22 : ℕ), round := 0 }, h.2))
end Over
open Over

/-- What the steps may take for granted. -/
structure Given {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (X : F.Rules C C') (ε ε' : ℝ) : Prop where
  (profile : p.Ok) (rings : F.R.Ok ε ε') (frame : F.Ok) (rules : X.Ok) (within : C ⊆ C'.1)

/-- **Open places and public values.** -/
def ValuesShown : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (L : F.Layout C C') (o : F.Order)
  (s : Pair) h x named r, F.Ok → let P := o.program L; (0 < o.attempts → Fair s h) →
  (∀ y how, P.Opens y how → P.round y ≤ r + 1 → P.truth h x (P.run h x named r) y = shown h.t s y) ∧ (∀ y, ¬ P.Loose y) ∧
  ∀ y, P.pub (P.run h x named r) y = if P.round y ≤ r ∧ ∃ how, P.Opens y how then shown h.t s y else 0
/-- **Outputs,** on a whole run. -/
def ValuesOut : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (L : F.Layout C C') (o : F.Order)
  (s : Pair) h x named r, F.Ok → p.seeds + 1 = Fintype.card (Sets p.Helper p.h) → let P := o.program L; (0 < o.attempts → Fair s h) → P.depth ≤ r →
  let value {k : Sort'} (w : F.Line C C' k) := P.wire w none h (P.run h x named r)
  ∀ a : F.Index, (a.val < o.attempts → (∀ i, F.down₁ (value (nonceWire a 16 1 (.inl i))) = (nonceX h.t a).1 i) ∧
      (∀ i, F.down₂ (value (nonceWire a 15 1 (.inr i))) = (nonceX h.t a).2 i) ∧
      ∀ c u, o.out .wide (a, some c) = some u → value u.wire = (nonceOf C' h.t s 0 a).second c) ∧
    (a.val < o.kits → (∀ u, o.out .wide (a, none) = some u → value u.wire = (kitOf C' h.t a).mask) ∧
      ∀ b u, o.out .bit (a, b) = some u → F.embE (value u.wire) = if (kitOf C' h.t a).Passes .three b.val then 1 else 0)
/-- **The draw at the first appearance of a name.** -/
def LawTouch : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (s : Pair) (k : F.Streams) gk, F.Ok →
  let t (h : F.Sources × F.Values) (υ : F.Rounds) : F.Streams := Setting.pick (G := F.setting C C') h (withRounds k υ)
  Coupled (fun (l : (F.Sources × F.Values) × F.Rounds)
      (r : (F.Index → Nonce p.seeds) × (F.Index → Kit p.seeds) × (F.Sources × F.Values) × (F.Index → Fp)) =>
      let c := copied C' k r.1 r.2.1 r.2.2.1 r.2.2.2; let u := t (keyed C' k gk l.1) l.2
      c.1 = l.2 ∧ Mirrors C' u s (t c.2 c.1) ∧ ∀ a, r.1 a = nonceOf C' u s (r.1 a).mask a ∧ r.2.1 a = kitOf C' u a ∧ Keys u a (gk a)) 1 0
    (do pure (← unif (F.Sources × F.Values), ← unif F.Rounds)) do
    let n ← each p.most fun a => nonceDraw s (spread (C' := C') fun U => (k U).1.r a)
    let w ← each p.most fun a => kitDraw (spread (C' := C') fun U => (k U).1.mask a)
    pure (n, w, ← unif (F.Sources × F.Values), ← unif (F.Index → Fp))

/-- A claim for all frames, sets and players. -/
def All (S : ∀ {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h}, Finset p.Holder → ℕ → F.Rules C C' →
    (Draws.W → F.RunPlayer C C' (Bytes × Sig)) → Prop) : Prop :=
  ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder) (cap : ℕ) (X : F.Rules C C')
    (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)), S Cs cap X P
/-- Both games in the form of `whole`. -/
def Normal : Prop := All fun {_ _ C C'} Cs cap X P => onRunsBy Cs cap X P = (lazy ν (gameL Cs cap X false Or P) (fun _ => none) True).toReal ∧
    Pr (gameBy C C'.1 Cs cap fun w => Frame.translate X (P w)) = (lazy ν (gameR Cs cap X P) (fun _ => none) True).toReal
/-- Enrolment reads no screen and no factor. -/
def StepTrim : Prop := All fun Cs cap X P => ∀ won g, fixed g (gameL Cs cap X false won P) = fixed g (gameL Cs cap X true won P)
/-- Streams are drawn late, with screens and factors from the table. -/
def StepLate : Prop := All fun Cs cap X P => ∀ won,
  lazy ν (gameL Cs cap X true won P) (fun _ => none) True ≤ lazy ν (gameLL Cs cap X won P) (fun _ => none) True
/-- Two requests under one name are a collision of the hash. -/
def StepClash : Prop := All fun {_ F _ _} Cs cap X P => ∀ n, (∀ w, Names (P w) n) →
  lazy ν (gameL Cs cap X true (fun c _ => c) P) (fun _ => none) True ≤ .ofReal (n ^ 2 / Fintype.card F.Dg)
/-- Under fixed oracles the two sides agree until two requests get one name. -/
def StepSim : Prop := All fun Cs cap X P => ∀ (ε ε' : ℝ) g, Given X ε ε' →
  fixed g (gameLL Cs cap X (fun c y => ¬ c ∧ y) P) True ≤ fixed g (gameR Cs cap X P) True

end OutsideTables.Run
