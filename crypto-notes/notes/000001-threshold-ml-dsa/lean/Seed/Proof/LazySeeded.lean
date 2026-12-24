import Seed.Statement.LazySession
import Seed.Proof.LazyReads
import Seed.Proof.SessionSeeded
/-! # The simulator for expanded seeds is local -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz
open Classical Common Function Finset Seed.Session Seed.Session.Real

theorem via_kept {Q Q' κ α : Type} {R : Q → Type} {R' : Q' → Type} (g : κ → (x : Q) → Prog Q' R' (R x)) (k : κ)
    (t : Prog Q R α) : t.via (g k) = t.serve (fun x u => (·, u) <$> g u x) k >>= fun r => pure r.1 := by
  induction t using Prog.induction_do with
  | hp a => rfl
  | hs β l f ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, bind_assoc, ih]
  | hc x f ih => simp only [via_bind, via_call, serve_seq, serve_call, bind_map_left, bind_assoc, ih]

variable {D F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Sd Cn EK Ct : Type} {k : ℕ} {Y : Type}
  [Fintype L] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn] {cells : Cells D} {Ss O Rn Sg Gs Lg : Type} [Fintype Ss] [Nonempty Ss] [Fintype Gs] [Nonempty Gs]
  [Fintype Lg] [Nonempty Lg]

theorem brief_ifRead {β : Type} (a : Option (Pr ⊕ P)) (v : β) {q : Pr ⊕ P → Ss → SProg w Dg Y Ss O Rn Sg (Option β)}
    (h : ∀ a s, Brief 2 (q a s)) : Brief 3 (ifRead a v q) := by
  cases a with
  | none => exact brief_pure _
  | some a =>
    refine brief_bind (b := 2) (brief_call _) fun o => ?_
    cases o with
    | none => exact brief_pure _
    | some s => exact brief_map (h a s) _
theorem reads_ifRead {β : Type} (a : Option (Pr ⊕ P)) {v : D → β} (hv : Knows cells 1 v)
    {q : Pr ⊕ P → Ss → SProg w Dg Y Ss O Rn Sg (Option β)} (h : ∀ a s, Brief 2 (q a s)) :
    Reads cells 4 fun d => ifRead a (v d) q :=
  hv.use (f := fun v _ => ifRead a v q) fun v => reads_const (brief_ifRead a v h)

theorem seeded : SeededLazy w Dg Y Ss O Rn Sg Gs Lg := fun α => by
  let cells := (Cells.table Pr (.one Gs)).prod <| (Cells.table P (.one Lg)).prod (expandCells w Ss Gs Lg)
  have h1 : ∀ π, Knows cells 1 fun e => e.1 π := fun π => ((knows_one Gs).row π).fst
  have h2 : ∀ a, Knows cells 1 fun e => e.2.1 a := fun a => ((knows_one Lg).row a).fst.snd
  have first : Knows cells (Fintype.card Pr + Fintype.card P) fun e => (e.1, e.2.1) := by
    simpa only [mul_one] using (knows_all h1).pair (knows_all h2)
  refine ⟨?_, fun 𝒜 n => ⟨fun h => Nat.one_mul n ▸ toSigned_calls 0 1 (fun x => by cases x <;> exact le_rfl)
    (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ => Nat.zero_le _) h,
    fun h => toSigned_calls 1 3 (by simp) (by simp) (by simp) (by simp) h⟩⟩
  refine local_of ⟨(Pr → Gs) × (P → Lg), fun e => pure (e.1, e.2.1),
    fun e x u => (·, u) <$> seededHost u.1 u.2 e.2.2 x, fun _ r => pure r.1, fun _ => True, fun 𝒜 => ?_,
    ⟨Classical.arbitrary _, trivial⟩, fun _ => trivial, fun _ _ _ _ => leaves_true _, first _ _,
    fun x u _ => Reads.map ?_ _, fun _ => reads_pure _⟩
  · exact congrArg (sample _ >>= ·) (funext fun e =>
      via_kept (fun u : (Pr → Gs) × (P → Lg) => seededHost u.1 u.2 e.2.2) (e.1, e.2.1) 𝒜)
  cases x with
  | signed y => exact reads_const (a := 4) (Brief.mono (brief_call _) (by omega))
  | pre s i g =>
    exact reads_ifRead _ (((((knows_one (Sd × Ss)).row g).row i).row s).fst.of _).snd.snd fun _ _ => brief_ask _ _
  | lasting l =>
    refine reads_ifRead _ (((knows_one (Sd × K)).row l).snd.snd.of _).snd.snd fun a _ =>
      brief_bind (b := 1) (brief_call _) fun _ => brief_bind (b := 0) ?_ fun _ => brief_pure _
    cases a
    exacts [brief_pure _, brief_call _]
  | coins r i g j t =>
    exact reads_ifRead _ (((((((knows_one Cn).row t).row j).fst.row g).row i).row r).fst.snd.of _).snd.snd
      fun _ _ => brief_ask _ _
  | part r i g =>
    exact reads_ifRead _ (((((knows_one (p.Coin × Blind (F := F) w.τ)).snd.row g).row i).row r).fst.snd.of _).snd.snd
      fun _ _ => brief_ask _ _
  | processSeed π =>
    exact reads_const (a := 4) (Brief.mono (brief_ifRead (some (.inl π)) none fun _ _ => brief_pure _) (by omega))
  | longTerm a =>
    exact reads_const (a := 4) (Brief.mono (brief_ifRead (some (.inr a)) none fun _ _ => brief_pure _) (by omega))
end Seed.Lz
