import Refine.Seed.Statement.Table

/-!
# The model's bounds hold for the game played with the code's calls

The code's hashes H(key; ·), H(pad; ·) and H(seed; ·) are random oracles. The model's sessions are a finite type S,
and run names each by its run's digest, one to one; the sessions and their runs are fixed before the draw. extOf runs
the code with the draw ω of the model's game in place of the three hashes on those runs, and with any functions for
its other outside calls. Then the code's opening of T passing fields gives another value than P_v(0) only where the
model's event OtherValue holds, and the code's seed of a tested view is the model's challenge, so the game in which
the code computes the real seed is the model's game. The claims carry the bounds of uniqueness and secrecy of
Seed.Setup.Claim (proved as Seed.game_claim) to these games.

What stays the model's. (1) Only Row::open, Row::open_seed and table::seed are the code's; a vote in the game shows
the derived key of every place, of which the code's field shows one for a dealer and f + 1 for a missing party
(Votes), and the tests of tails are the model's. (2) The head and the rows are assumed to hold the model's table
(HeadIs, RowHolds), and no opening succeeds where the hash of roots fails; the root, paths and Table::from_bytes are not in these games, and the dealing and the record of
files are the model's ideal ones. (3) Runs are fixed before the draw; the code's run hashes joins that corrupt parties
choose in play, so a run picked after oracle calls is outside. (4) All sessions share one setup st (n, f, T, plan and
numbering). (5) n counts every call of H(pad; ·), a verifier's too: up to T (f + 1) for one opening.
-/

namespace Refine.Seed

open Aeneas Aeneas.Std Aeneas.Std.WP Finset varve Classical

/-- A value as a word. -/
def word (x : F) : U16 := ⟨BitVec.ofNat 16 x.val⟩
/-- Pad, then mask, as words. -/
def wordsOf {tl : ℕ} (y : ((Fin 21 → F) × (Fin tl → F)) × (Fin 21 → F)) : List U16 :=
  (padList y.1 ++ List.ofFn y.2).map word
/-- 32 bytes as an array. -/
def keyArr (k : Key) : Array U8 32#usize := Rust.arr 32#usize fun i => k ⟨i.val, by have := i.isLt; simp at this; omega⟩
/-- A digest as an array. -/
def digArr (s : Dig) : Array U8 48#usize := Rust.arr 48#usize fun i => s ⟨i.val, by have := i.isLt; simp at this; omega⟩

section Code
variable (S : Type) (run : S → Dig) (st : setup.Setup) (base : varve.Ext)

/-- The code's outside calls with the draw ω in place of H(key; ·), H(pad; ·) and H(seed; ·) on the runs of S, and base
elsewhere. -/
noncomputable abbrev extOf (ω : (setupOf S st).Draws Key Key) : varve.Ext := by
  classical
  exact { base with
    hash_key := fun r u j h κ => if hs : ∃ s, run s = dig r then
        .ok (keyArr (ω.key hs.choose (r32 u.val) (fv j) (fv h) (key κ))) else base.hash_key r u j h κ
    hash_pad := fun r u j h κ n => if hs : ∃ s, run s = dig r then
        (let l := wordsOf (ω.pad hs.choose (r32 u.val) (fv j) (fv h) (key κ))
        if hn : n.val = padLen st.plan u.val + 21 ∧ l.length ≤ Usize.max then .ok (alloc.vec.Vec.from l hn.2)
        else base.hash_pad r u j h κ n)
      else base.hash_pad r u j h κ n
    hash_seed := fun r view b => if hs : ∃ s, run s = dig r then
        (match unpack12 (Rust.nats b.val) 21 with
        | some vs => .ok (keyArr (ω.seed hs.choose (v64 view.val) fun i => (vs.getD i.val 0 : F)))
        | none => base.hash_seed r view b)
      else base.hash_seed r view b }

/-- The code's seed of view u in session s, computed on P_v(0) for the row v that u reads (row 0 if it reads none), under the draw ω. -/
noncomputable def codeSeed (ω : (setupOf S st).Draws Key Key) (s : S) (u : ViewN) (D : (setupOf S st).Deal) : Key := by
  classical
  exact
    let l := (padList (_root_.Seed.Setup.point ω s D ((setupOf S st).row u) 0)).map word
    if h : l.length ≤ Usize.max then
      if ho : ∃ o, @table.seed (extOf S run st base ω) (digArr (run s)) ⟨BitVec.ofNat 64 u.val⟩ (Slice.from l h) = .ok o
      then key ho.choose else 0
    else 0

/-- The model's answer to a call, but the real seed of a tested view is the code's. -/
noncomputable def replyCode (σ : (setupOf S st).State Key) (real : Bool) (ω : (setupOf S st).Draws Key Key) :
    (x : (setupOf S st).Call Key) → x.Reply Key
  | .testSeed s u => (σ.deal s).bind fun D => if (s, u) ∈ σ.seedTests then
      some (if real then codeSeed S run st base ω s u D else ω.freshSeed s u) else none
  | x => _root_.Seed.Setup.reply σ real ω x

/-- The game played with the code's seed. -/
noncomputable def playCode [Fintype S] (rule : (setupOf S st).State Key → S → RowN → Bool → Prop) (real : Bool)
    {α : Type} (𝒜 : (setupOf S st).Adversary Key Key α)
    (E : α → (setupOf S st).Draws Key Key → (setupOf S st).State Key → Prop) : ℝ :=
  _root_.Seed.chance (fun ω x σ => (replyCode S run st base (_root_.Seed.Setup.step σ rule x) real ω x,
    _root_.Seed.Setup.step σ rule x)) {} 𝒜 E

/-- In a sound session, the code opens, from T fields whose keys were asked of H(pad; ·), a value other than the words
of P_v(0) for the row v that the view reads, or a seed other than the code's seed of P_v(0). -/
def CodeOther (σ : (setupOf S st).State Key) (ω : (setupOf S st).Draws Key Key) : Prop :=
  ∃ s ∈ σ.sound, ∃ D ∈ σ.deal s, ∃ X ∈ σ.fix s,
    ∃ (hd : table.Head) (rw : table.Row) (view : U64) (voters : Slice U16) (fields : Slice (alloc.vec.Vec U8))
      (y : alloc.vec.Vec U16),
      dig hd.run = run s ∧ HeadIs st hd ω s D X ∧ RowHolds st hd rw ω s D X ∧
      (∀ k < voters.length, ∀ J ∈ decodeField st hd voters.val[k]! (fields.val[k]!).val, ∀ h ∈ J.1,
        (s, rowN rw, pt voters.val[k]!, h, J.2 h) ∈ σ.asked) ∧
      ((@table.Row.open (extOf S run st base ω) rw st hd view voters fields = .ok (some y) ∧
        y.val ≠ (padList (_root_.Seed.Setup.point ω s D ((setupOf S st).row (v64 view.val)) 0)).map word) ∨
       ∃ o, @table.Row.open_seed (extOf S run st base ω) rw st hd view voters fields = .ok (some o) ∧
        key o.1 ≠ codeSeed S run st base ω s (v64 view.val) D)
end Code

/-! ## The claims -/

/-- The code under extOf reads the draw's oracles on every run of S. -/
def OraclesOf : Prop := ∀ (S : Type) (run : S → Dig), Function.Injective run → ∀ (st : setup.Setup)
  (base : varve.Ext) (ω : (setupOf S st).Draws Key Key) (s : S) (r : Array U8 48#usize), run s = dig r →
  @Oracles (extOf S run st base ω) S st run r ω s

/-- The code's event implies the model's: an opening of another value or seed gives OtherValue. -/
def CodeOtherIs : Prop := ∀ (S : Type) (run : S → Dig), Function.Injective run → ∀ (st : setup.Setup)
  (base : varve.Ext) (σ : (setupOf S st).State Key) (ω : (setupOf S st).Draws Key Key), SetupOk st →
  CodeOther S run st base σ ω → _root_.Seed.Setup.OtherValue σ ω

/-- The code's seed of a tested view is the model's challenge, and the game played with it is the model's game. -/
def SeedIs : Prop := ∀ (S : Type) [Fintype S] (run : S → Dig), Function.Injective run → ∀ (st : setup.Setup)
  (base : varve.Ext), SetupOk st →
  (∀ (ω : (setupOf S st).Draws Key Key) (s : S) (u : ViewN) (D : (setupOf S st).Deal),
    codeSeed S run st base ω s u D = ω.seed s u (_root_.Seed.Setup.point ω s D ((setupOf S st).row u) 0).1) ∧
  ∀ rule real {α : Type} (𝒜 : (setupOf S st).Adversary Key Key α) E,
    playCode S run st base rule real 𝒜 E = (setupOf S st).play rule real 𝒜 E

/-- Uniqueness on the code, with the model's bound. -/
def CodeUnique : Prop := ∀ (S : Type) [Fintype S] (run : S → Dig), Function.Injective run → ∀ (st : setup.Setup)
  (base : varve.Ext) (N : ℕ) (ε : ℝ), SetupOk st → (setupOf S st).Ok N ε →
  ∀ rule real (𝒜 : (setupOf S st).Adversary Key Key Unit) (n : ℕ), 𝒜.Calls (· matches .hashPad ..) n →
    playCode S run st base rule real 𝒜 (fun _ ω σ => CodeOther S run st base σ ω) ≤
      (n + Fintype.card S * Fintype.card RowN * N ^ 2) * ε

/-- Secrecy on the code: the game whose real seed is the code's has the model's bound. -/
def CodeHidden : Prop := ∀ (S : Type) [Fintype S] (run : S → Dig), Function.Injective run → ∀ (st : setup.Setup)
  (base : varve.Ext) (N : ℕ) (ε : ℝ), SetupOk st → (setupOf S st).Ok N ε →
  ∀ (𝒜 : (setupOf S st).Adversary Key Key Bool) (n m : ℕ),
  𝒜.Calls (· matches .hashKey .. | .hashPad ..) n → 𝒜.Calls (· matches .hashSeed ..) m →
  |playCode S run st base _root_.Seed.Setup.Safe true 𝒜 (fun b _ _ => b = true) -
      playCode S run st base _root_.Seed.Setup.Safe false 𝒜 (fun b _ _ => b = true)| ≤
    (n + Fintype.card S * N ^ 2) / Fintype.card Key + m / Fintype.card F ^ 21

/-- The bounds mean something: with one session, at most 128 parties, and the Hankel MAC's ε = 3329^-21, the bound of
uniqueness is below 2^-150 times the calls plus one. -/
def BoundsSmall : Prop := ∀ n N : ℕ, N ≤ 128 →
  ((n + 1 * Fintype.card RowN * N ^ 2 : ℕ) : ℝ) * (1 / 3329 ^ 21) ≤ (n + 1) / 2 ^ 150

/-- The premise of the bounds holds for the code's setup with the Hankel MAC's ε = 3329^-21. -/
def OkAt : Prop := ∀ (S : Type) (st : setup.Setup), SetupOk st → (setupOf S st).Ok st.n.val (1 / 3329 ^ 21)

/-- The bound of secrecy means something too: with one session and at most 128 parties, it is below 2^-200 times the
calls plus one. -/
def HiddenSmall : Prop := ∀ n m N : ℕ, N ≤ 128 →
  ((n + 1 * N ^ 2 : ℕ) : ℝ) / Fintype.card Key + m / Fintype.card F ^ 21 ≤ (n + m + 1) / 2 ^ 200

/-- The premises HeadIs and RowHolds can be met: a dealing whose base is its T lowest dealers and a record of files
that the game admits are held by a head of the setup's name and by a row for each row of the plan, with any digest d of a head. So OfHead is
met too where the digest returns. -/
def TablesExist : Prop := ∀ (S : Type) (run : S → Dig) (st : setup.Setup) (ω : (setupOf S st).Draws Key Key) (s : S)
  (D : (setupOf S st).Deal) (X : (setupOf S st).Fix Key), SetupOk st →
  D.dealers ⊆ (setupOf S st).committee s → (setupOf S st).T s ≤ #D.dealers →
  D.base ⊆ D.dealers → (∀ j ∈ D.base, ∀ i ∈ D.dealers \ D.base, j.val < i.val) → #D.base = (setupOf S st).T s →
  X.listed ⊆ (setupOf S st).committee s → #X.listed = 2 * (setupOf S st).f s + 1 →
  ∃ hd : table.Head, (hd.sid = st.sid ∧ dig hd.run = run s) ∧ HeadIs st hd ω s D X ∧
    ∀ u d, 1 ≤ u → u ≤ rowsOf st.plan → ∃ rw : table.Row, (rw.u.val = u ∧ rw.head = d) ∧ RowHolds st hd rw ω s D X

end Refine.Seed
