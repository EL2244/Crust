import Seed.Proof.EpochRealBase
import Seed.Proof.EpochRealSteadySession
import Seed.Proof.EpochRealSteadyTools
import Seed.Proof.KeysSimBase
/-! # The session's state along the calls, and the hosts of the simulated games -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.EpochReal.World.Drift
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Go Seed.Go.Drift
open Session.Real (XCall xAnswer sState expand said Steady Grows Off withSecrets onSeeds)
variable {w : World} (y : w.Seeds)

abbrev fr := withSecrets w.seed (expand y.2).1.1 (onSeeds w.kem)
abbrev zz : Session.Real.Draws (fr y) w.Dg w.Y := (expand y.2).1.2.to _
def st (xs : List w.SeedCall) : Session.Real.State (fr y) w.Dg :=
  sState (signing (phaseKeys y.1)) w.kem (expand y.2) (xs.filterMap XCall.signed?)
def ans (xs : List w.SeedCall) (u : w.SeedCall) : u.Reply w.Y w.Ss :=
  xAnswer (signing (phaseKeys y.1)) true w.kem y.2 xs u
/-- Two lists of calls that leave the same state and the same signed messages. -/
def Eqv (xs xs' : List w.SeedCall) : Prop :=
  st y xs = st y xs' ∧ said (xs.filterMap XCall.signed?) = said (xs'.filterMap XCall.signed?)
variable {y} {xs xs' : List w.SeedCall}
theorem said_cons' (u) (l : List (Session.Real.SCall w.seed w.Dg _ w.Rn w.Sg)) (l') (e : said l = said l') :
    said (O := w.S × Zp × w.Root ⊕ w.O) (u :: l) = said (u :: l') := by
  cases u <;> first | exact e | exact congrArg (_ :: ·) e
theorem Eqv.cons (h : Eqv y xs xs') (u : w.SeedCall) : ans y xs u = ans y xs' u ∧ Eqv y (u :: xs) (u :: xs') := by
  obtain ⟨h1, h2⟩ := h
  unfold st at h1
  cases u with
  | signed u =>
    refine ⟨?_, ?_, said_cons' u _ _ h2⟩
    · simp only [ans, xAnswer, Session.Real.sAnswer, h1, h2]
    · exact congrArg (fun s => Session.Real.sStep _ _ _ _ s u) h1
  | _ => exact ⟨by simp only [ans, xAnswer, h1], h1, h2⟩
theorem st_step (h : Steady (st y xs)) (u : w.SeedCall) : (Steady (st y (u :: xs)) ∧ Grows (st y xs) (st y (u :: xs))) ∧
    ((∀ r v, u ≠ onGame (.testTail r v)) → (st y (u :: xs)).book.tailTests = (st y xs).book.tailTests) := by
  rcases u with u | _ | _ | _ | _ | _ | _ <;> try exact ⟨⟨h, .refl _⟩, fun _ => rfl⟩
  change (Steady (Session.Real.sStep _ _ _ _ (st y xs) u) ∧ Grows _ (Session.Real.sStep _ _ _ _ (st y xs) u)) ∧
    (_ → (Session.Real.sStep _ _ _ _ (st y xs) u).book.tailTests = _)
  generalize st y xs = σ at h ⊢
  have keep : ∀ {σ'}, σ'.mem = σ.mem → σ'.record = σ.record → σ'.book = σ.book → ∀ {A : Prop},
      (Steady σ' ∧ Grows σ σ') ∧ (A → σ'.book.tailTests = σ.book.tailTests) := fun a b c _ =>
    ⟨h.book_step a b (.inl c), fun _ => by rw [c]⟩
  cases u with
  | kem u =>
    rcases u with u | _ | _ | _ | _ <;> try exact keep rfl rfl rfl
    simp only [Session.Real.sStep]
    split_ifs with hb
    · exact keep rfl rfl rfl
    have bk : ∀ {σ'} c, σ'.mem = σ.mem → σ'.record = σ.record → σ'.book = σ.book.step Session.Frame.Safe c →
        ∀ {A : Prop}, (A → ∀ r v, c ≠ .testTail r v) →
        (Steady σ' ∧ Grows σ σ') ∧ (A → σ'.book.tailTests = σ.book.tailTests) := fun c a b e _ n =>
      ⟨h.book_step a b (.inr ⟨c, e⟩), fun t => by rw [e]; exact (Session.Real.steady_grows _ c).2.2.2 (n t)⟩
    cases u with
    | hash i => cases i <;> refine keep ?_ ?_ ?_ <;> rfl
    | corrupt a => refine bk (.corrupt a) ?_ ?_ ?_ (fun _ => nofun) <;> rfl
    | erase a b => refine bk (.erase a b) ?_ ?_ ?_ (fun _ => nofun) <;> rfl
    | vote a b c d e => refine bk (.vote a b c d e) ?_ ?_ ?_ (fun _ => nofun) <;> rfl
    | tail a b => refine bk (.tail a b) ?_ ?_ ?_ (fun _ => nofun) <;> rfl
    | testSeed a b => refine bk (.testSeed a b) ?_ ?_ ?_ (fun _ => nofun) <;> rfl
    | testTail r v => refine bk (.testTail r v) ?_ ?_ ?_ (fun a => absurd rfl (a r v)) <;> rfl
    | round => exact absurd trivial hb
    | fix => exact absurd trivial hb
    | _ => refine keep ?_ ?_ ?_ <;> rfl
  | round π x sg c =>
    simp only [Session.Real.sStep]
    split
    · rename_i m o ho
      unfold Session.Real.sOut at ho
      exact ⟨h.round_step (Option.ite_none_right_eq_some.1 ho).2 rfl rfl rfl, fun _ => rfl⟩
    · exact keep rfl rfl rfl
  | fix t sg =>
    simp only [Session.Real.sStep]
    split_ifs <;> refine keep ?_ ?_ ?_ <;> rfl
  | _ => exact keep rfl rfl rfl
theorem steady_st (xs : List w.SeedCall) : Steady (st y xs) := by
  induction xs with
  | nil => exact Session.Real.steady_start
  | cons u xs ih => exact (st_step ih u).1.1
theorem grows_st (u : w.SeedCall) : Grows (st y xs) (st y (u :: xs)) := (st_step (steady_st xs) u).1.2
variable {r : w.Run}
theorem eqv_idle {u : Session.Real.Call w.seed w.Dg} (e : st y (onGame u :: xs) = st y xs) :
    Eqv y xs (onGame u :: xs) := ⟨e.symm, rfl⟩
theorem st_game {u : Session.Real.Call w.seed w.Dg} (h : ¬ Session.Real.KCall.Bare (.game u)) : st y (onGame u :: xs) =
    Session.Real.step (zz y) (st y xs) Session.Frame.Safe (u.to _) := if_neg h
theorem ans_game {u : Session.Real.Call w.seed w.Dg} (h : ¬ Session.Real.KCall.Bare (.game u)) : ans y xs (onGame u) =
    some (Session.Real.answerAt (fr y) true (expand y.2).1.2 (st y xs) (.game u)) := if_neg h
theorem st_test (v) : st y (onGame (.testTail r v) :: xs) =
    { st y xs with book := (st y xs).book.step Session.Frame.Safe (.testTail r v) } := st_game id
theorem st_tail (v) : st y (onGame (.tail r v) :: xs) =
    { st y xs with book := (st y xs).book.step Session.Frame.Safe (.tail r v) } := st_game id
theorem st_point (j) : st y (onGame (.tailPoint r j) :: xs) = st y xs := st_game id
theorem st_standing (j) : st y (onGame (.standing r j) :: xs) = st y xs := st_game id
variable (y xs r) in
/-- The true points of the keyed views' tails. -/
def trueAt (j : Zp) : w.R × Fin 205 → Zp :=
  (((st y xs).record r).map fun D => tails fun v => (Session.Real.column (st y xs) r D 0 j v).1.2).getD 0
variable (y xs r) in
def holders : Finset Zp := {j ∈ parties r | (Session.Real.kept (zz y) (st y xs) r j).isSome}
theorem ans_test (v) : ans y xs (onGame (.testTail r v)) = some (((st y xs).record r).bind fun D =>
    if (r, v) ∈ (st y (onGame (.testTail r v) :: xs)).book.tailTests then
      some (Session.Real.column (st y xs) r D 0 0 v).1.2 else none) := by
  rw [ans_game id, st_test]
  exact congrArg (fun f => some (Option.bind _ f)) (funext fun D => if_congr Iff.rfl rfl rfl)
theorem ans_tail (v) : ans y xs (onGame (.tail r v)) = some (((st y xs).record r).bind fun D =>
    if (r, v) ∈ (st y (onGame (.tail r v) :: xs)).book.tails then
      some (Session.Real.column (st y xs) r D 0 0 v).1.2 else none) := by
  rw [ans_game id, st_tail]
  exact congrArg (fun f => some (Option.bind _ f)) (funext fun D => if_congr Iff.rfl rfl rfl)
theorem ans_point (j) : ans y xs (onGame (.tailPoint r j)) = some (((st y xs).record r).bind fun D =>
    if j ∈ (fr y).exposedIn (st y xs).book.exposedTail r then
      some fun v => (Session.Real.column (st y xs) r D 0 j v).1.2 else none) := by
  rw [ans_game id]
  exact congrArg (fun f => some (Option.bind _ f))
    (funext fun D => @ite_congr _ _ _ _ _ _ _ (_) (_) rfl (fun _ => rfl) fun _ => rfl)
variable (y xs r) in
/-- The answer to the call standing. -/
def stand (j : Zp) : Bool × Bool × Bool × Bool := (ans y xs (onGame (.standing r j)) : Option _).getD default
theorem stand_iff (j) : ((stand y xs r j).1 ↔ j ∈ (fr y).exposedIn (st y xs).book.exposedTail r) ∧
    ((stand y xs r j).2.1 ↔ ∃ π ∈ (st y xs).book.cleared,
      w.seed.attempt π = r.1 ∧ w.seed.point π = j ∧ r.2 j = some ((fr y).keys π)) ∧
    ((stand y xs r j).2.2.1 ↔ w.p.party r.1 j ∈ (st y xs).book.corrupt) ∧
    (stand y xs r j).2.2.2 = (Session.Real.kept (zz y) (st y xs) r j).isSome := by
  rw [stand, ans_game id]
  exact ⟨@decide_eq_true_iff _ (_), @decide_eq_true_iff _ (_), @decide_eq_true_iff _ (_), rfl⟩
theorem left_eq : left r (phaseKeys y.1) y.2 xs = (parties r \ Session.dom (p := w.p) r.1 r.2,
    fun j => ((Session.Real.kept (zz y) (st y xs) r j).map tails).getD (trueAt y xs r j), holders y xs r) := rfl

variable {N B B' L : ℕ} {ε η η' γ : ℝ} (hw : w.Ok N B B' L ε η η' γ)
include hw
theorem left_true (n : ¬ Off (st y xs) r) : (left r (phaseKeys y.1) y.2 xs).2.1 = trueAt y xs r := funext fun j => by
  rw [left_eq]
  dsimp only
  cases a : Session.Real.kept (zz y) (st y xs) r j with
  | none => rfl
  | some t =>
    obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 (Session.Real.kept_mem (steady_st xs) a).2
    rw [Session.Real.kept_true (w := fr y) (fun n M b => (hw.seed.low n M b).1) (steady_st xs) n hD a, trueAt, hD]
    rfl
theorem true_stays (g : Grows (st y xs) (st y xs')) (n : ¬ Off (st y xs') r) (hf : w.p.f r.1 < #(holders y xs r)) :
    trueAt y xs' r = trueAt y xs r := funext fun j => by
  obtain ⟨i, hi⟩ := card_pos.1 (Nat.zero_lt_of_lt hf)
  obtain ⟨t, a⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hi).2
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 (Session.Real.kept_mem (steady_st xs) a).2
  rw [trueAt, trueAt, hD, g.record r D hD, Option.map_some, Option.map_some,
    Session.Real.column_stays (w := fr y) (fun n M b => (hw.seed.low n M b).1) (steady_st xs) (steady_st xs') g n hD hf]
omit hw in
theorem low_true (hf : w.p.f r.1 = w.f) : Phase.Low w.f (trueAt y xs r) := by
  unfold trueAt
  cases (st y xs).record r with
  | none => exact Phase.low_const 0
  | some D =>
    refine Phase.low_pi fun q => ?_
    simp only [Option.map_some, Option.getD_some, tails, Setup.tail205]
    split_ifs
    · exact Phase.Low.mono (d := w.p.f r.1) (Session.poly_apply (Session.poly_snd (Session.poly_fst (Session.poly_apply
        (Session.Real.poly_column' (σ := st y xs) (r := r) (D := D) 0) _))) _) hf.le
    · exact Phase.low_const 0
end Seed.EpochReal.World.Drift
