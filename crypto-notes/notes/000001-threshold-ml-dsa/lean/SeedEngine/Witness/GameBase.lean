import SeedEngine.Statement.Simulator
import Common.Tools.StatDist
import Common.Tools.OracleTable
/-! # Controls in the game: variants of the engine, and all uses of the functionality

A *variant* is the engine with one rule dropped. A *use* of the functionality is any simulator, with any state, that makes calls
on the side of the adversary only. It may also answer the environment's calls of the hash as it likes. An environment *wins*
against a variant if its event is sure there and never comes in any use of the functionality, on a setting and a profile that
meet all premises of the theorem and at counts for which the bound is under one half. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen]

variable (G) in
/-- Code for the honest parties. -/
abbrev Engine := (c : G.Call) → G.Real → Prog G.Hash (Hash.Ans G) (Call.Ans G c × G.Real)

/-- The real world with other code for the honest parties. -/
def realWith (X : G.Profile) (eng : Engine G) : Env G.Call (Call.Ans G) :=
  ⟨G.Real × G.oracle.σ, (real X).start, under G.oracle.answer eng⟩

theorem realWith_engine (X : G.Profile) : realWith X (engine X) = real X := rfl

variable (G) in
/-- A use of the functionality. -/
structure Use where
  σ : Type
  first : σ
  act : (c : G.Bare) → σ → G.Acts (Bare.Ans G c × σ)
  hash : (z : G.Hash) → σ → G.Acts (Hash.Ans G z × σ)

/-- The answers of the ideal world with this use, as in `front`. -/
def frontWith (S : Use G) : (c : G.Call) → S.σ → Prog G.Both (Both.Ans G) (Call.Ans G c × S.σ)
  | .hash z, s => acts (S.hash z s)
  | .fix k, s => acts (S.act (.fix k) s)
  | .store k l v y, s => (·, s) <$> call (Sum.inl (User.store k l v y))
  | .draw i, s => (·, s) <$> call (Sum.inl (User.draw i))
  | .start i x priv, s => do
    let a : Option (G.Dg × ℕ) ← call (Sum.inl (User.start i x priv))
    match a with
    | none => pure (none, s)
    | some (rid, n) => (fun o => (some (rid, o.1), o.2)) <$> acts (S.act (.started i n x rid) s)
  | .join i n y entry, s => do
    let _ ← call (Sum.inl (User.give i n entry))
    acts (S.act (.join i n y) s)
  | .reply i n e entry, s => do
    let _ ← call (Sum.inl (User.give i n fun _ => entry))
    acts (S.act (.reply i n e) s)
  | .aside i n p y, s => acts (S.act (.aside i n p y) s)
  | .verdict i n y, s => acts (S.act (.verdict i n y) s)
  | .result i n, s => (·, s) <$> call (Sum.inl (User.result i n))
  | .peek i n late, s => (·, s) <$> call (Sum.inl (User.peek i n late))

/-- The ideal world with this use. -/
def idealWith (X : G.Profile) (M : G.Program → G.Matching) (S : Use G) : Env G.Call (Call.Ans G) :=
  (func X M).served (frontWith S) S.first

/-- The simulator of the theorem is a use. -/
def ownUse (X : G.Profile) (M : G.Program → G.Matching) : Use G :=
  ⟨G.Sim, ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩, simulator X M,
    fun z s => (·, s) <$> call (Adv.hash z)⟩

theorem idealWith_own (X : G.Profile) (M : G.Program → G.Matching) : idealWith X M (ownUse X M) = ideal X M := by
  have : frontWith (ownUse X M) = front X M := by
    funext c s
    cases c <;> rfl
  exact congrArg (fun k => (func X M).served k _) this

/-- The environment `A` wins against the code `eng`. -/
structure Wins (X : G.Profile) (M : G.Program → G.Matching) (eng : Engine G) (A : Prog G.Call (Call.Ans G) Prop) : Prop where
  setting : G.Ok
  profile : X.Ok M
  unlinked : ∀ x y, X.parse x = some y → ¬ y.prog.Linked
  small : ∃ (N : Counts) (k : ℕ), N.Bound A ∧ 1 ≤ k ∧ (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) ∧ bound X N k 0 < 1 / 2
  real : (realWith X eng).law A True = 1
  ideal : ∀ S : Use G, (idealWith X M S).law A True = 0

/-- The claim of the theorem for a variant. -/
def RealizesWith (V : (G : Setting) → [G.Chosen] → G.Profile → Engine G) : Prop :=
  ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A →
    statDist ((realWith X (V G X)).law A) ((ideal X M).law A) ≤ bound X N k link

theorem realizesWith_engine : RealizesWith (fun _ _ X => engine X) ↔ Realizes := Iff.rfl

/-- A win shows that the theorem fails for the variant. -/
theorem Wins.not_realizes {V : (G : Setting) → [G.Chosen] → G.Profile → Engine G} {X : G.Profile} {M : G.Program → G.Matching}
    {A : Prog G.Call (Call.Ans G) Prop} (h : Wins X M (V G X) A) : ¬ RealizesWith V := fun k => by
  obtain ⟨N, n, b, one, res, lt⟩ := h.small
  have a := k G h.setting X M h.profile n 0 one res (.inr h.unlinked) _ A N b
  have c := abs_apply_sub_le ((realWith X (V G X)).law A) ((Setting.ideal X M).law A) True
  rw [h.real, ← idealWith_own, h.ideal, idealWith_own] at c
  have := (c.trans a).trans_lt lt
  norm_num at this

/-! ## The variants -/

/-- The live or joining run that a call names. -/
def runOf (s : G.Real) : G.Call → Option G.Live
  | .join i n .. | .reply i n .. | .verdict i n _ =>
    match s.runs i n with
    | .joining L | .live L => some L
    | _ => none
  | _ => none

/-- The engine on streams under other labels: each run reads the table through `F`, given its name. -/
def relabel (F : G.Dg → G.Table → G.Table) (X : G.Profile) : Engine G := fun c s =>
  match runOf s c with
  | some L => (fun r => (r.1, { r.2 with hid := s.hid, known := s.known })) <$>
      engine X c { s with hid := F L.view.rid (s.table L.req.prog), known := some fun _ => F L.view.rid (s.table L.req.prog) }
  | none => engine X c s

/-- The tests of a request, where a carried wire need only be held. -/
def Loosely (y : G.Request) (i : G.H) (priv : G.Priv) (s : G.Real) : Prop :=
  i ∈ y.prog.targets ∧ s.salt i = some (y.salt i) ∧ y.prog.allowed i priv ∧ (∀ k l, y.prog.needs k l → (s.stood i k l).isSome) ∧
  (∀ k c, (y.prog.reads k c).isSome → (s.memory i (y.source k c).1 k (y.source k c).2).isSome) ∧
  ∀ k c c', (y.prog.reads k c).isSome → (y.prog.reads k c').isSome → y.source k c = y.source k c' → c = c'

/-- **No test on addresses.** A party takes a carried wire that it holds under any address. -/
def noAddress (G : Setting) [G.Chosen] (X : G.Profile) : Engine G
  | .start i x priv, s =>
    match X.parse x with
    | none => pure (none, s)
    | some y =>
      if Loosely y i priv s then do
        let rid : G.Dg ← call (Hash.name x)
        let held (k : G.S) (c : G.Car k) := (y.prog.reads k c).bind fun _ => s.memory i (y.source k c).1 k (y.source k c).2
        let L : G.Live := ⟨y, priv, fun k c => (held k c).bind (·.value), fun k c => ((held k c).map (·.point)).getD 0,
          s.store.at (some i), ⟨rid, []⟩, 0, fun _ => none⟩
        pure (some (rid, fun v => if v ∈ y.prog.targets ∧ v ≠ i then (s.table y.prog).join rid i v else 0),
          { s with salt := update s.salt i none, runs := put s.runs i (s.count i) (.joining L) })
      else pure (none, s)
  | c, s => engine X c s

/-- **No own salt.** A party takes a request whatever salt stands at its place. -/
def noSalt (G : Setting) [G.Chosen] (X : G.Profile) : Engine G
  | .start i x priv, s =>
    match X.parse x with
    | none => pure (none, s)
    | some y => engine X (.start i x priv) (if i ∈ G.corrupt then s else { s with salt := update s.salt i (some (y.salt i)) })
  | c, s => engine X c s

/-- **No test of Join.** A party goes on after any reply to Join. -/
def noJoin (G : Setting) [G.Chosen] (X : G.Profile) : Engine G
  | .join i n y entry, s =>
    match s.runs i n with
    | .joining L => engine X (.join i n (∑ j ∈ L.req.prog.targets.erase i, (s.table L.req.prog).join L.view.rid j i) entry) s
    | _ => engine X (.join i n y entry) s
  | c, s => engine X c s

/-- **No digest in the pads of Verdict.** They read the name in its place. -/
def noDigest (G : Setting) [G.Chosen] : G.Profile → Engine G := relabel fun rid t => { t with verdict := fun _ => t.verdict rid }

/-- **No own pads.** The pads of Verdict between a target and the others are left out. -/
def noOwnPads (G : Setting) [G.Chosen] : G.Profile → Engine G :=
  relabel fun _ t => { t with verdict := fun g w a => if w ∈ a then 0 else t.verdict g w a }

/-- **No test of the own lists.** A party takes a reply in which its own list was changed. -/
def noOwnLists (G : Setting) [G.Chosen] (X : G.Profile) : Engine G
  | .reply i n e entry, s =>
    match s.runs i n with
    | .live L => engine X (.reply i n e entry) { s with runs := put s.runs i n (.live { L with
        sent := ((X.read L.req.prog (L.view.len + 1) e).map (L.req.prog.keep (L.view.len + 1))).getD L.sent }) }
    | _ => engine X (.reply i n e entry) s
  | c, s => engine X c s

/-- **One blind for all targets.** All targets get the blinds of the least holder. -/
def sharedBlind (G : Setting) [G.Chosen] : G.Profile → Engine G :=
  relabel fun _ t => { t with blind := fun n U w => t.blind n U (univ.min' ⟨w, mem_univ w⟩) }

end SeedEngine.Witness
