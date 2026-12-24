import Ogive.Statement
import Common.Hops.Main
/-! # Three signers: cells, and the calls that read a secret

All games between the real one and the core run on one family of cells. The vault reads them through calls Sec. In the plain mode a call reads the oracles as the parties
do. In the late mode a cell whose input holds a hidden value is a cell of its own, and its value is written at its point when this opens. In the split mode the draws of
a hidden group are read in parts. -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front
variable {Γ : Setting} {α : Type}

/-- The place of the draws of a group for an attempt: pid, the group, the toss and the index. -/
abbrev Spot (Γ : Setting) := Hash × Finset Γ.Party × Hash × ℕ
/-- The oracles, hidden streams, the toss, the coins and the noise of known groups, Commits, shifts, shut masks, hidden common masks, the number E of a place, and for
a hidden group whether a draw fails, coins and noise given that none fails, and both given that one fails. -/
inductive Cell (Γ : Setting)
  | ora (z : Ora .three Γ) | str (pid : Hash) (G : Finset Γ.Party) (x : Use Γ) | toss (pid : Hash)
  | coins₀ (pid : Hash) (G : Finset Γ.Party) (j : ℕ) | noise₀ (pid : Hash) (G : Finset Γ.Party) (j : ℕ)
  | cmt (pid : Hash) (a K : ℕ) (i : Γ.Party) | shf (pid : Hash) (S : Seats Γ) (d₁ : Hash) (k : ℕ)
  | msk (pb : Hash) (S : Seats Γ) (p : Fin 3) (lb : Hash) | bld (S : Seats Γ) (pid lb : Hash) | num (d₁ : Hash) (k : ℕ)
  | fail (A : Mat) (y : Spot Γ) | coins (A : Mat) (y : Spot Γ) | noise (y : Spot Γ) | junk (A : Mat) (y : Spot Γ)
abbrev Cell.Ans : Cell Γ → Type
  | ora z => z.Ans | str _ _ x => x.Ans | toss _ => Hash | coins₀ .. | coins .. => Γ.D.Coins | noise₀ .. | noise _ => Option Γ.D.Noise
  | cmt .. => Hash × Pads Γ | shf .. => Option (Vec 5 ℤ) | msk .. | bld .. => Resp | num .. => ℕ | fail .. => Bool
  | junk .. => Γ.D.Coins × Option Γ.D.Noise
/-- If even holds, shut masks and hidden common masks are uniform. -/
def Cell.law (even : Bool) : (z : Cell Γ) → PMF z.Ans
  | ora z => z.law | str _ _ x => x.law | toss _ => unif _ | coins₀ .. => Γ.D.coins | noise₀ .. => Γ.D.noise | cmt .. => commitLaw Γ
  | shf .. => Γ.D.shift | msk .. | bld .. => if even then unif _ else maskLaw | num .. => Γ.D.kit | fail A _ => Ogive.Front.failLaw .three Γ A
  | coins A _ => given Γ.D.coins fun x => (Γ.D.nonce A x).isSome | noise _ => given Γ.D.noise (·.isSome)
  | junk A _ => given (do pure (← Γ.D.coins, ← Γ.D.noise)) fun x => (Γ.D.nonce A x.1).isNone ∨ x.2.isNone
abbrev L (Γ : Setting) := Prog (Cell Γ) Cell.Ans
def cell (z : Cell Γ) : L Γ z.Ans := call z
abbrev Entries (Γ : Setting) := List ((x : Point .three Γ) × x.Ans)

/-- look is a call of honest code and pub a public call. toss, reveal, opening and unmask open cells. coin and guess compare with a value that has not shown. note
names a digest that was sent to an honest party. cell and write serve the later games. -/
inductive Sec (Γ : Setting)
  | look (z : Ora .three Γ) | pub (z : Ora .three Γ) | toss (pid : Hash) (S : Seats Γ) (J : ℕ) | cmt (pid : Hash) (a K : ℕ) (i : Γ.Party)
  | gated (i : Γ.Party) (P : Pool Γ) (pid : Hash) (a K : ℕ) (ct : Hash) | reveal (pid : Hash) (S : Seats Γ) (a K : ℕ)
  | opening (pid : Hash) (S : Seats Γ) (d₁ : Hash) (L : ℕ) | coin (pid : Hash) (S : Seats Γ) (p : Fin 3) (d₁ : Hash) (coin : Fin 3 → Key)
  | mask (pb : Hash) (S : Seats Γ) (p : Fin 3) (lb : Hash) | unmask (S : Seats Γ) (lb : Hash) (l : List (Hash × Fin 3))
  | blind (S : Seats Γ) (pid lb : Hash) | guess (S : Seats Γ) (p : Fin 3) (lb : Hash) (value : Key) | note (d : Hash)
  | cell (z : Cell Γ) | write (l : Entries Γ)
abbrev Sec.Ans : Sec Γ → Type
  | look z | pub z => z.Ans | toss .. => Hash | cmt .. => Hash × Pads Γ | gated .. => Salt × (Fin 3 → Salt) | reveal .. | note _ | write _ | opening .. => Unit
  | coin .. | guess .. => Bool | mask .. | blind .. => Resp | unmask .. => Fin 3 → Key | cell z => z.Ans
inductive Mode | plain | late | split
  deriving DecidableEq

section
variable (m : Mode) (A : Mat) (w : Written Γ)
def pub : (z : Ora .three Γ) → L Γ z.Ans
  | .inr (.inl x) => (w x).elim (cell (.ora (.inr (.inl x)))) pure
  | z => cell (.ora z)
/-- The stream of a hidden group. -/
def hidden (pid : Hash) (G : Finset Γ.Party) : Mode → (x : Use Γ) → L Γ x.Ans
  | .plain, x => do cell (.ora (.inr (.inl (.stream (← cell (.ora (.inr (.inr (.pool G pid))))) pid G x))))
  | .split, .nonce toss j => do
      if ← cell (.fail A (pid, G, toss, j)) then (·.1) <$> cell (.junk A (pid, G, toss, j)) else cell (.coins A (pid, G, toss, j))
  | .split, .noise toss j => do
      if ← cell (.fail A (pid, G, toss, j)) then (·.2) <$> cell (.junk A (pid, G, toss, j)) else cell (.noise (pid, G, toss, j))
  | _, x => cell (.str pid G x)
def look : (z : Ora .three Γ) → L Γ z.Ans
  | .inr (.inl (.stream key pid G x)) => if Γ.u ∈ G then pub w (.inr (.inl (.stream key pid G x))) else hidden A pid G m x
  | .inr (.inr (.pool G pid)) => if Γ.u ∈ G then cell (.ora (.inr (.inr (.pool G pid)))) else pure 0
  | z => pub w z
def low (p : Three.Code Γ α) : L Γ α := p.via (look m A w)
/-- In the plain mode nothing is written. -/
def writes (l : L Γ (Entries Γ)) : L Γ (Written Γ) := if m = .plain then pure w else put w <$> l
/-- The lists of entries that a finite family of programs gives. -/
def gather {n : ℕ} (l : Fin n → L Γ (Entries Γ)) : L Γ (Entries Γ) := (fun x => (List.ofFn x).flatten) <$> each n l
/-- **The answers to Sec.** -/
def serveSec : (c : Sec Γ) → Written Γ → L Γ (c.Ans × Written Γ)
  | .look z, w => (·, w) <$> look m A w z
  | .pub z, w => (·, w) <$> pub w z
  | .toss pid S J, w => do
      let toss ← cell (.toss pid)
      (toss, ·) <$> writes m w (gather fun j : Fin J => gather fun g : Fin 3 => if Hidden S g then pure [] else do
        let key ← cell (.ora (.inr (.inr (.pool (S.group g) pid))))
        pure [⟨.stream key pid (S.group g) (.nonce toss j), ← cell (.coins₀ pid (S.group g) j)⟩,
          ⟨.stream key pid (S.group g) (.noise toss j), ← cell (.noise₀ pid (S.group g) j)⟩])
  | .cmt pid a K i, w => (·, w) <$> if m = .plain then low m A w (do H (.commit pid a K i (← sdOf i pid a K))) else cell (.cmt pid a K i)
  | .gated i P pid a K ct, w => (·, w) <$> low m A w (gated i P pid a K ct)
  | .reveal pid S a K, w => ((), ·) <$> writes m w (gather fun l : Fin 3 => if S l = Γ.u then pure [] else do
      pure [⟨.commit pid a K (S l) (← low m A w (sdOf (S l) pid a K)), ← cell (.cmt pid a K (S l))⟩])
  | .opening pid S d₁ L, w => ((), ·) <$> writes m w (do
      let coin ← low m A w (each 3 (halves pid S d₁))
      gather fun k : Fin L => do pure [⟨.shift coin d₁ k, ← cell (.shf pid S d₁ k)⟩])
  | .coin pid S p d₁ coin, w => (·, w) <$>
      if m = .plain then (fun real => decide (update coin (p + 1) 0 = real)) <$> low m A w (own p (halves pid S d₁)) else pure false
  | .mask pb S p lb, w => (·, w) <$> if m = .plain then low m A w (do H (.mask pb (S p) (← sealOf S p lb))) else cell (.msk pb S p lb)
  | .unmask S lb l, w => do
      let sealed ← low m A w (each 3 fun q => sealOf S q lb)
      (sealed, ·) <$> writes m w (l.mapM fun y => do pure ⟨.mask y.1 (S y.2) (sealed y.2), ← cell (.msk y.1 S y.2 lb)⟩)
  | .blind S pid lb, w => (·, w) <$> if m = .plain then low m A w (do H (.blind (← F (.common (univ.image S) pid)) lb)) else cell (.bld S pid lb)
  | .guess S p lb value, w => (·, w) <$> if m = .plain then (fun real => decide (value = real)) <$> low m A w (sealOf S p lb) else pure false
  | .note _, w => pure ((), w)
  | .cell z, w => (·, w) <$> cell z
  | .write l, w => pure ((), put w l)
end
abbrev C (Γ : Setting) := Prog (Sec Γ) Sec.Ans
def sec (c : Sec Γ) : C Γ c.Ans := call c
/-- Honest code, and code on public calls. -/
def run (p : Three.Code Γ α) : C Γ α := p.via fun z => sec (.look z)
def open' (p : Three.Code Γ α) : C Γ α := p.via fun z => sec (.pub z)
end Ogive.Three.Proof
