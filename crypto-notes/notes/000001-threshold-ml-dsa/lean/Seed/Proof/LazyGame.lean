import Seed.Proof.LazyReads
/-! # An answer of the seed's game reads few cells -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz
open Classical Common Function Finset Seed.Setup
variable {D F S U V P K Y : Type} [Field F] {p : Setup F S U V P} {cells : Cells D} {m N : ℕ}

/-- Each entry of the draws ω d costs m reads. -/
structure Drawn (cells : Cells D) (m : ℕ) (ω : D → p.Draws K Y) : Prop where
  secret : ∀ n, Knows cells m fun d => (ω d).secret n
  part : ∀ s i, Knows cells m fun d => (ω d).part s i
  coef : ∀ s i, Knows cells m fun d => (ω d).coef s i
  key : ∀ s v j h κ, Knows cells m fun d => (ω d).key s v j h κ
  pad : ∀ s v j h κ, Knows cells m fun d => (ω d).pad s v j h κ
  seed : ∀ s u y, Knows cells m fun d => (ω d).seed s u y
  freshSeed : ∀ s u, Knows cells m fun d => (ω d).freshSeed s u
  freshTail : ∀ s v, Knows cells m fun d => (ω d).freshTail s v

/-- The records of a reached state name parties of the committee alone. -/
structure Inside (σ : p.State K) : Prop where
  deal : ∀ s, ∀ E ∈ σ.deal s, E.dealers ⊆ p.committee s ∧ E.base ⊆ E.dealers
  fix : ∀ s, ∀ X ∈ σ.fix s, X.listed ⊆ p.committee s ∧ #X.listed = 2 * p.f s + 1
theorem inside_init : Inside ({} : p.State K) := ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
theorem Inside.move {σ : p.State K} (h : Inside σ) (x : p.Call K) : Inside (move σ x) := by
  cases x with
  | deal s E =>
    simp only [Setup.move]
    split_ifs with c
    · refine ⟨fun s' E' hE => ?_, h.fix⟩
      by_cases e : s' = s
      · subst e
        obtain rfl : E = E' := by simpa using hE
        exact ⟨c.2.1, c.2.2.1⟩
      · exact h.deal s' E' (by simpa [update_of_ne e] using hE)
    · exact h
  | fix s X =>
    simp only [Setup.move]
    split_ifs with c <;> first
      | exact h
      | refine ⟨h.deal, fun s' X' hX => ?_⟩
        by_cases e : s' = s
        · subst e
          obtain rfl : X = X' := by simpa using hX
          exact ⟨c.2.2.1, c.2.2.2.1⟩
        · exact h.fix s' X' (by simpa [update_of_ne e] using hX)
  | _ => simp only [Setup.move]; (try split_ifs) <;> exact ⟨h.deal, h.fix⟩
theorem Inside.step {σ : p.State K} (h : Inside σ) (rule) (x : p.Call K) : Inside (step σ rule x) := by
  unfold Setup.step
  split_ifs
  exacts [h.move x, h]

/-- Two draws agree on the polynomials and pads of a session's committee. -/
def Alike (s : S) (ω ω' : p.Draws K Y) : Prop := (∀ i ∈ p.committee s, honest ω s i = honest ω' s i) ∧
  ∀ j ∈ p.committee s, ∀ h ∈ p.committee s, ∀ v, truePad ω s v j h = truePad ω' s v j h
section Alike
variable {s : S} {ω ω' : p.Draws K Y} (e : Alike s ω ω') {E : p.Deal}
  (hE : E.dealers ⊆ p.committee s ∧ E.base ⊆ E.dealers)
include e
theorem Alike.dealt {i : F} (hi : i ∈ p.committee s) : dealt ω s E i = dealt ω' s E i := by
  funext x; simp only [Setup.dealt, e.1 i hi]
include hE
theorem Alike.coin : coin ω s E = coin ω' s E :=
  funext fun x => sum_congr rfl fun i hi => by rw [e.dealt (hE.1 hi)]
theorem Alike.column : column ω s E = column ω' s E := by
  funext v j x
  exact sum_congr rfl fun i hi => by simp only [e.dealt (hE.1 (hE.2 hi))]
theorem Alike.check : check ω s E = check ω' s E := by funext v y; simp only [Setup.check, e.coin hE]
theorem Alike.point : point ω s E = point ω' s E := by funext v j; simp only [Setup.point, e.column hE]
end Alike

variable [Fintype V] {ω : D → p.Draws K Y} (hω : Drawn cells m ω)
include hω
theorem knows_trueKey (s v j h) : Knows cells (m + m) fun d => trueKey (ω d) s v j h :=
  (hω.secret (p.name s j h)).bind (f := fun κ d => (ω d).key s v j h κ) fun κ => hω.key s v j h κ
theorem knows_truePad (s v j h) : Knows cells (m + m + m) fun d => truePad (ω d) s v j h :=
  (knows_trueKey hω s v j h).bind (f := fun κ d => (ω d).pad s v j h κ) fun κ => hω.pad s v j h κ
theorem knows_honest (s i) : Knows cells (Fintype.card V * (m + m + m) + (m + m)) fun d => honest (ω d) s i :=
  ((knows_all (g := fun d v => truePad (ω d) s v i 0) fun v => knows_truePad hω s v i 0).pair
    ((hω.part s i).pair (hω.coef s i))).of_fixes fun d d' e => by
      simp only [Prod.mk.injEq] at e
      funext x
      simp only [honest, e.1, e.2.1, e.2.2]
theorem knows_derived (s X v j h) : Knows cells (m + m) fun d => derived (ω d) s X v j h := by
  unfold derived
  split
  · exact (hω.key s v j h _).mono (by omega)
  · exact knows_trueKey hω s v j h

variable (hN : ∀ s, #(p.committee s) ≤ N)
include hN
/-- What the polynomials and pads of a session's committee fix is known, with 3 m reads to spare. -/
theorem knows_alike (s : S) {β : Type} {g : D → β} (h : ∀ d d', Alike s (ω d) (ω d') → g d = g d') :
    Knows cells (m * gameReads V N - 3 * m) g := by
  refine (((knows_on (p.committee s) (g := fun d i => honest (ω d) s i) fun i _ => knows_honest hω s i).pair
    (knows_on (p.committee s) (g := fun d j h =>
      if h ∈ p.committee s then some fun v => truePad (ω d) s v j h else none)
      fun j _ => knows_on (p.committee s) (g := fun d h v => truePad (ω d) s v j h) fun h _ =>
        knows_all fun v => knows_truePad hω s v j h)).of_fixes fun d d' e => h d d' ⟨fun i hi => ?_,
      fun j hj i hi v => ?_⟩).mono ?_
  · simpa [hi] using congrFun (congrArg Prod.fst e) i
  · have := congrFun (congrArg Prod.snd e) j
    simp only [hj, if_true, Option.some.injEq] at this
    have := congrFun this i
    simp only [hi, if_true, Option.some.injEq] at this
    exact congrFun this v
  · refine Nat.le_sub_of_add_le ?_
    have := hN s
    calc _ ≤ N * (Fintype.card V * (m + m + m) + (m + m)) + N * (N * (Fintype.card V * (m + m + m))) + 3 * m := by
          gcongr
      _ ≤ _ := by unfold gameReads; nlinarith [Nat.zero_le (m * Fintype.card V * N), Nat.zero_le (m * N * N),
        Nat.zero_le (m * N), Nat.zero_le (m * Fintype.card V)]
omit hω hN in
theorem spare : 3 * m ≤ m * gameReads V N ∧ (N + 1) * (m + m + m) ≤ m * gameReads V N := by
  unfold gameReads
  constructor <;> nlinarith [Nat.zero_le (m * Fintype.card V * N * N), Nat.zero_le (m * N * N), Nat.zero_le (m * N),
    Nat.zero_le (m * Fintype.card V), Nat.zero_le (m * Fintype.card V * N)]
theorem knows_point (s : S) {E : p.Deal} (hE : E.dealers ⊆ p.committee s ∧ E.base ⊆ E.dealers) (v j) :
    Knows cells (m * gameReads V N - 3 * m) fun d => point (ω d) s E v j :=
  knows_alike hω hN s fun _ _ e => by rw [e.point hE]

theorem knows_reply {σ : p.State K} (hσ : Inside σ) (real : Bool) (x : p.Call K) :
    Knows cells (m * gameReads V N) fun d => reply σ real (ω d) x := by
  have l := spare (V := V) (m := m) (N := N)
  cases x with
  | hashKey s v j h κ => exact (hω.key s v j h κ).mono (by omega)
  | hashPad s v j h κ => exact (hω.pad s v j h κ).mono (by omega)
  | hashSeed s u y => exact (hω.seed s u y).mono (by omega)
  | corrupt a => exact knows_const _
  | erase s h all => exact knows_const _
  | secret n => exact ((hω.secret n).map fun κ => if Known σ n then some κ else none).mono (by omega)
  | inspect s h =>
    refine (((knows_alike hω hN s (g := fun d i => if i ∈ p.committee s then honest (ω d) s i h else 0)
      fun _ _ e => funext fun i => ?_).pair ((hω.coef s h).pair (hω.part s h))).of_fixes fun d d' e => ?_).mono
        (by omega)
    · split_ifs with hi
      exacts [by rw [e.1 i hi], rfl]
    · simp only [Prod.mk.injEq] at e
      have : (fun i => if i ∈ p.committee s then tailsOf (honest (ω d) s i h) else 0) =
          fun i => if i ∈ p.committee s then tailsOf (honest (ω d') s i h) else 0 := funext fun i => by
        have := congrFun e.1 i
        split_ifs at this ⊢ with hi
        exacts [by rw [this], rfl]
      simp only [reply, e.1, e.2.1, e.2.2, this]
  | deal s E' =>
    refine (knows_alike hω hN s fun d d' e => ?_).mono (by omega)
    simp only [reply]
    cases hd : σ.deal s with
    | none => rfl
    | some E =>
      refine congrArg some (funext fun v => funext fun j => funext fun h => ?_)
      dsimp only
      split_ifs with c
      exacts [by rw [trueFile, trueFile, e.column (hσ.deal s E hd), e.2 j (mem_sdiff.1 c.1).1 h c.2], rfl]
  | fix s X' =>
    refine (knows_alike hω hN s fun d d' e => ?_).mono (by omega)
    simp only [reply]
    cases hd : σ.deal s with
    | none => rfl
    | some E =>
      have hE := hσ.deal s E hd
      simp only [Option.bind_some, e.coin hE, e.column hE, e.check hE]
      congr 1
      funext _
      congr 1
      funext v j x
      split_ifs with c
      exacts [by rw [e.dealt (hE.1 c)], rfl, rfl]
  | vote s v j =>
    simp only [reply]
    cases hd : σ.deal s with
    | none => exact knows_const fun _ => none
    | some E =>
      cases hx : σ.fix s with
      | none => exact knows_const fun _ => none
      | some X =>
        refine ((knows_on (places E X j) (g := fun d h => derived (ω d) s X v j h) fun h _ =>
          knows_derived hω s X v j h).of_fixes fun d d' e => funext fun h => ?_).mono ?_
        · have := congrFun e h
          simp only [Option.bind_some]
          split_ifs with c
          exacts [by simpa [c.2] using this, rfl]
        · have : #(places E X j) ≤ N + 1 := by
            unfold places
            split_ifs
            exacts [by simp, ((card_le_card (hσ.fix s X hx).1).trans (hN s)).trans (Nat.le_succ _)]
          exact (Nat.mul_le_mul this (by omega)).trans l.2
  | tail s v =>
    simp only [reply]
    cases hd : σ.deal s with
    | none => exact knows_const _
    | some E =>
      exact ((knows_point hω hN s (hσ.deal s E hd) v 0).map fun y => if (s, v) ∈ σ.tails then some y.2 else none).mono
        (by omega)
  | testSeed s u =>
    simp only [reply]
    cases hd : σ.deal s with
    | none => exact knows_const _
    | some E =>
      refine Knows.mono ((((knows_point hω hN s (hσ.deal s E hd) (p.row u) 0).bind (f := fun y d => (ω d).seed s u y.1)
        fun y => hω.seed s u y.1).pair (hω.freshSeed s u)).map fun y =>
          if (s, u) ∈ σ.seedTests then some (if real then y.1 else y.2) else none) ?_
      omega
  | testTail s v =>
    simp only [reply]
    cases hd : σ.deal s with
    | none => exact knows_const _
    | some E =>
      exact (((knows_point hω hN s (hσ.deal s E hd) v 0).pair (hω.freshTail s v)).map fun y =>
        if (s, v) ∈ σ.tailTests then some (if real then y.1.2 else y.2) else none).mono (by omega)
omit hN in
theorem knows_hash (σ : p.State K) (real : Bool) {x : p.Call K} (hx : isHash x) :
    Knows cells m fun d => reply σ real (ω d) x := by
  cases x with
  | hashKey s v j h κ => exact hω.key s v j h κ
  | hashPad s v j h κ => exact hω.pad s v j h κ
  | hashSeed s u y => exact hω.seed s u y
  | _ => cases hx
theorem knows_cost {σ : p.State K} (hσ : Inside σ) (real : Bool) (x : p.Call K) :
    Knows cells (if !isHash x then m * gameReads V N else m) fun d => reply σ real (ω d) x := by
  cases hx : isHash x
  exacts [knows_reply hω hN hσ real x, knows_hash hω σ real hx]
omit hω hN

theorem Drawn.fst {D' : Type} {cells' : Cells D'} (h : Drawn cells m ω) : Drawn (cells.prod cells') m fun d => ω d.1 :=
  ⟨fun n => (h.secret n).fst, fun s i => (h.part s i).fst, fun s i => (h.coef s i).fst,
    fun s v j i κ => (h.key s v j i κ).fst, fun s v j i κ => (h.pad s v j i κ).fst, fun s u y => (h.seed s u y).fst,
    fun s u => (h.freshSeed s u).fst, fun s v => (h.freshTail s v).fst⟩
variable [Fintype F] [Fintype S] [Fintype U] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
theorem drawn : Drawn (gameCells K Y p) 1 fun ω => ω where
  secret n := ((knows_one K).row n).fst.of _
  part s i := (((knows_one p.Coin).row i).row s).fst.snd.of _
  coef s i := (Knows.at (cs := fun s => .table F (.one (Fin (p.f s) → p.Row))) s
    ((knows_one (Fin (p.f s) → p.Row)).row i)).fst.snd.snd.of _
  key s v j h κ := ((((((knows_one K).row κ).row h).row j).row v).row s).fst.snd.snd.snd.of _
  pad s v j h κ := ((Knows.at (cs := fun v => .table F (.table F (.table K (.one (p.Pair v))))) v
    ((((knows_one (p.Pair v)).row κ).row h).row j)).row s).fst.snd.snd.snd.snd.of _
  seed s u y := ((((knows_one Y).row y).row u).row s).fst.snd.snd.snd.snd.snd.of _
  freshSeed s u := (((knows_one Y).row u).row s).fst.snd.snd.snd.snd.snd.snd.of _
  freshTail s v :=
    ((Knows.at (cs := fun v => .one (p.Tail v)) v (knows_one (p.Tail v))).row s).snd.snd.snd.snd.snd.snd.snd.of _
end Seed.Lz
