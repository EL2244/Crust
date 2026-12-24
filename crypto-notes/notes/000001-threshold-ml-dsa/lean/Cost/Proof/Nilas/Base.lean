import Cost.Statement.Nilas
import Cost.Proof.Short.Rows
import Cost.Proof.EachServe
/-! # Nilas on the machine: codes, ports and the way values are held -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
variable {IK : Type} [Data IK] [Faithful IK] {b L : ℕ} {P : Params}

/-! ## Codes are one to one -/
instance : Faithful (stock L).PK := inferInstanceAs (Faithful Instance)
instance : Faithful (stock L).SK := inferInstanceAs (Faithful ((Rho × Mat) × Pair))
instance : Faithful (stock L).Sig := inferInstanceAs (Faithful Sig)
instance : Faithful Abort := ⟨fun x y e => by cases x <;> cases y <;> first | rfl | cases e⟩
instance : Faithful Terms := ⟨fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by simpa using code_inj (α := ℕ × ℕ × Bytes) e⟩
instance : Faithful (Committee IK) := ⟨fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by simpa using code_inj (α := ℕ × ℕ × ℕ × List IK) e⟩
instance : Faithful Opened := ⟨fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ e => by
  simpa using code_inj (α := List ℕ × List Dig × Salt × Vec 6 Fq × Terms × Dig × (Fin 128 → ZMod 512)) e⟩
instance : Faithful (Binding b) := ⟨fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e => by
  simpa using code_inj (α := Bytes × Salt × List Dig × Pad b × (Fin 128 → ZMod 512)) e⟩
instance : Faithful (Nonce b) := ⟨fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by simpa using code_inj (α := Pair × Seed × Dig × Option (Binding b)) e⟩
instance : Faithful (Point IK b) := ⟨fun x y e => by
  cases x <;> cases y <;> first
    | (have h : (_ : ℕ) = _ := num.inj (pair.inj e).1; simp at h; done)
    | (have h := code_inj (pair.inj e).2; simp only [Prod.mk.injEq] at h; simp [h])⟩
instance : Faithful (Priv IK b) := ⟨fun x y e => by
  cases x <;> cases y <;> first
    | (have h : (_ : ℕ) = _ := num.inj (pair.inj e).1; simp at h; done)
    | (have h := code_inj (pair.inj e).2; simp only [Prod.mk.injEq] at h; simp [h])⟩
instance : ∀ x : Point IK b, Faithful x.Ans := fun x => by cases x <;> exact ⟨fun _ _ e => code_inj e⟩
instance : ∀ x : Priv IK b, Faithful x.Ans := fun x => by cases x <;> exact ⟨fun _ _ e => code_inj e⟩
instance : ∀ x : Move P (stock L), Faithful (Seen x) := fun x => by cases x <;> exact ⟨fun _ _ e => code_inj e⟩
instance : ∀ x : Point IK b, Nonempty x.Ans := fun x => by cases x <;> infer_instance
instance : ∀ x : Priv IK b, Nonempty x.Ans := fun x => by cases x <;> infer_instance

/-! ## One library, and ports whose fees are tolls -/
/-- Runs read no toll, so one library serves all prices. -/
abbrev lib : Library := (prices 0).library
theorem run_lib (O : Oracles) (c : Code) : run O.library c = run lib c := by
  induction c with
  | pair f g ih ih' | comp f g ih ih' | serve f g ih ih' => funext v; simp only [run, ih, ih']
  | ite c t e ih ih' ih'' => funext v; simp only [run, ih, ih', ih'']
  | loop c ih => funext v; simp only [run, ih]
  | draw j | keep j => funext v; cases j <;> rfl
  | _ => rfl
theorem ex_lib {Q α : Type} {R : Q → Type} {J : Port Q R} {v p} {r : Rep α} {c n} (O : Oracles) :
    Ex O.library 0 J v p r c n ↔ Ex lib 0 J v p r c n := ⟨fun h => ⟨run_lib O c ▸ h.out⟩, fun h => ⟨(run_lib O c).symm ▸ h.out⟩⟩
abbrev toll (g n : ℕ) : ℕ := (prices g).toll n
theorem pad_size (hb : b ≤ 16) (x : Pad b) : (code x).size ≤ 29185 := by
  have := code_of_many (b := 18) (many_code (r := sized 18) (l := List.ofFn x) fun y _ => ⟨rfl, Nat.succ_le_succ (Nat.size_le.2
    ((ZMod.val_lt y).trans_le (Nat.pow_le_pow_right (by decide) (by omega))))⟩)
  rw [List.length_ofFn] at this; exact this.2
theorem dig_size (x : Dig) : (code x).size ≤ 514 := Small.out x
theorem vec_size (x : Vec 6 Fq) : (code x).size ≤ 40000 := (Small.out x).trans (by decide +kernel)
theorem turns_size (x : Fin 128 → ZMod 512) : (code x).size ≤ 1600 := (Small.out x).trans (by decide +kernel)
variable (L) in
/-- `H` and the protocol's hash, and `H` and the private functions. -/
def points (hb : b ≤ 16) (g : ℕ) : Oracles where
  Z := Point (stock L).PK b
  V := Point.Ans
  query_inj := Faithful.inj
  answer_inj _ := Faithful.inj
  ρ := 2 ^ 16
  g := g
  hash_fits := by decide
  fits
    | .h _, r => (out_size r).le.trans (by decide) | .list _, r | .key .., r => (dig_size r).trans (by decide)
    | .turn _, r | .spin .., r => (turns_size r).trans (by decide)
    | .share .., r => by have := dig_size r.1; have := vec_size r.2; change (code r.1).size + (code r.2).size + 1 ≤ _; omega
    | .nonce .., r => by have := dig_size r.1; have := pad_size hb r.2; change (code r.1).size + (code r.2).size + 1 ≤ _; omega
variable (L) in
def privates (hb : b ≤ 16) (g : ℕ) : Oracles where
  Z := Priv (stock L).PK b
  V := Priv.Ans
  query_inj := Faithful.inj
  answer_inj _ := Faithful.inj
  ρ := 2 ^ 16
  g := g
  hash_fits := by decide
  fits
    | .list _, r | .key .., r | .shareDig .., r | .nonceDig .., r => (dig_size r).trans (by decide)
    | .turn _, r | .spin .., r => (turns_size r).trans (by decide)
    | .sharePad .., r => (vec_size r).trans (by decide) | .noncePad .., r => (pad_size hb r).trans (by decide)
/-- A call of the protocol's hash, with `H` on the left. -/
def onO : (x : Point (stock L).PK b) → Prog (Bytes ⊕ Point (stock L).PK b) (Plain L b) x.Ans
  | .h y => call (R := Plain L b) (.inl y) | x => call (R := Plain L b) (.inr x)
variable (L b) in
abbrev Asks := Two (Plain L b) fun _ : ℕ × Bytes => Option Sig
/-- The calls of the game's host: these oracles, and requests to an identity key. -/
def onFull : (x : Point (stock L).PK b ⊕ ℕ × Bytes) →
    Prog ((Bytes ⊕ Point (stock L).PK b) ⊕ ℕ × Bytes) (Asks b L) (Two Point.Ans (fun _ => Option (stock L).Sig) x)
  | .inl x => (onO x).via fun y => call (R := Asks b L) (.inl y) | .inr y => call (R := Asks b L) (.inr y)
variable (L b) in
/-- A request of `j` bits to an identity key is charged `σ j` beside the price of its bits. -/
def fullPort (g : ℕ) (σ : ℕ → ℕ) : Port ((Bytes ⊕ Point (stock L).PK b) ⊕ ℕ × Bytes) (Asks b L) where
  call x u := u = .inl (code x)
  reply x r w := w = code r ∧ w.size ≤ 2 ^ 16
  fee | .inl y => toll g (code y).size | .inr y => σ (code y).size + 2 * toll g (code y).size + 2 ^ 5 * (code y).size
variable (L b) in
abbrev Lows := Two (ShortLived.Move.Reply (X := Pad b) (Off := Mat × Pad b)) (Priv.Ans (IK := (stock L).PK) (b := b))
variable (L b) in
/-- The calls of `toCore`. A move of the one signer is charged `γ` beside the price of its bits. -/
def lowPort (g γ : ℕ) : Port (ShortLived.Move (Pad b) (Mat × Pad b) ⊕ Priv (stock L).PK b) (Lows b L) where
  call x u := u = .inl (code x)
  reply x r w := w = code r ∧ w.size ≤ 2 ^ 17
  fee | .inl (.hash y) => toll g (code y).size | .inl y => γ + toll g (code y).size | .inr y => toll g (code y).size

/-! ## Parameters and invariants -/
/-- The ranges of the rows, with code for the two samplers. -/
class Ok (P : Params) : Prop where
  (T : P.T ≤ 128) (cap : P.cap ≤ 8192) (B : P.B ≤ 2 ^ 20) (b : 0 < P.b ∧ P.b ≤ 16) (R : |P.R| < 2 ^ 18)
  share : Made 30000 fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) v, Ex lib 0 J v (sample P.share) (pairOf 24) c (2 ^ 30)
  nonce : Made 30000 fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) v, Ex lib 0 J v (sample P.nonce) (pairOf 24) c (2 ^ 30)
abbrev Party (P : Params) (L : ℕ) := _root_.Nilas.Run (stock L).PK P.b
def Little (k : ℕ) (s : Pair) : Prop := (∀ i, (code (s.1 i)).size ≤ k) ∧ ∀ i, (code (s.2 i)).size ≤ k
def GoodNonce (T : ℕ) (e : Nonce b) : Prop := Little 24 e.y ∧ ∀ β ∈ e.bound, β.mu.length = 64 ∧ β.ds.length = T
/-- What the tests of the steps leave true of each run. It bounds the size of each field. -/
structure Good (r : Party P L) : Prop where
  (p : r.p < 2 ^ 32) (list : r.L.Ok ∧ r.L.t = P.T) (i : 1 ≤ r.i ∧ r.i ≤ 128) (s : Little 24 r.s)
  opened : ∀ o ∈ r.opened, SignerSet P.T r.L o.S r.i ∧ o.ds.length = P.T ∧ o.terms.notBefore ≤ o.terms.notAfter ∧
    o.terms.notAfter ≤ r.L.last ∧ o.terms.free.length ≤ 255
  (counts : r.made ≤ P.cap ∧ r.count ≤ P.cap ∧ r.answered ≤ r.count) (ledger : ∀ j, r.ledger j ≤ P.B * 2 ^ 32)
  (tidy : r.Tidy) (spent : r.spent.length + #{k ∈ range r.made | (r.nonces k).isSome} ≤ r.made)
  (nonces : ∀ k, ∀ e ∈ r.nonces k, GoodNonce P.T e) (used : ∀ e ∈ r.spent, GoodNonce P.T e)
/-- A run is held as the code of its fields beside the table of its nonces. -/
def party : Rep (Party P L) := fun r w => w.fst = code (view r).1 ∧ table asCode r.nonces w.snd ∧ Good r
/-- The seed and matrix, as a code and as tables. -/
def world : Rep (Rho × Mat) := fun a w => w.fst = code a ∧ mat a.2 w.snd
def keyPair : Rep ((stock L).PK × (stock L).SK) := fun k w => w = code k ∧ Little 12 k.2.2
def keyring : Rep (List ((stock L).PK × (stock L).SK)) := fun l w => table (maybe keyPair) (fun p : ℕ => l[p]?) w ∧ l.length < 2 ^ 32
/-- The state of the game but its log, which no reduction reads. No run has a number from `U` on. -/
def state (U : ℕ) : Rep (State P (stock L)) := fun g w => keyring g.keys w.fst ∧ asSet g.corrupt w.snd.fst ∧
  table (maybe party) g.runs w.snd.snd.fst ∧ w.snd.snd.snd = num (min g.next U) ∧ ∀ ℓ, U ≤ ℓ → g.runs ℓ = none
/-- The bits of a reply. -/
def replyBits (U : ℕ) (x : Move P (stock L)) : ℕ := 2 ^ 19 + if isCorrupt x then U * ((P.cap + 1) * 2 ^ 27) else 0
/-- The game's host, which refuses Offers after the first `U`. -/
def capped (U : ℕ) (a : Rho × Mat) (x : Move P (stock L)) (g : State P (stock L)) : Full P (stock L) (x.Reply × State P (stock L)) :=
  match x with
  | .offer p C i => if U ≤ g.next then pure (.error .state, g) else host P (stock L) a (.offer p C i) g
  | x => host P (stock L) a x g
/-- A table of cells, as the routine for queries reads it. -/
def cells {X : Type} [Data X] (k : ℕ) : Rep (Dig × ℕ × Seed → Option (Dig × X)) := fun f w =>
  table asCode f w ∧ (∀ key : Val, (padded k).Holds (w.get key.path)) ∧ ∀ y, f y ≠ none → y.2.1 < 256

/-! ## Budgets, for a request of `j` bits -/
def stepFee (g j : ℕ) : ℕ := 2 ^ 33 + 2 ^ 8 * toll g (2 ^ 11) + 4 * toll g (j + 2 ^ 19) + 2 ^ 11 * j
def hostFee (g : ℕ) (σ : ℕ → ℕ) (j : ℕ) : ℕ := 2 ^ 34 + σ (j + 2 ^ 16) + 2 ^ 9 * toll g (2 ^ 11) + 2 ^ 4 * toll g (j + 2 ^ 19) + 2 ^ 13 * j
def signFee (g L : ℕ) : ℕ := L * (2 ^ 30 + 2 * toll g (2 ^ 13)) + 2 ^ 29 + 2 * toll g (2 ^ 14)
def coreFee (g γ L j : ℕ) : ℕ := 2 ^ 36 + L * (2 ^ 30 + 2 ^ 22 + 2 ^ 3 * toll g (2 ^ 13)) + 2 * γ + 2 ^ 12 * toll g (2 ^ 11) + 2 ^ 7 * toll g (j + 2 ^ 19) + 2 ^ 15 * j
end Cost.Nilas
