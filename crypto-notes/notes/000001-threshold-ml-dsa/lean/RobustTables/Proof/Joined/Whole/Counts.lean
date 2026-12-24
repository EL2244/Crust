import RobustTables.Proof.Joined.Whole.CountsDeed

/-! # The calls of the simulator, and the signatures of a forger -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Sworn.Counting (signs forger_calls)
namespace Counting
variable (X : Rules F C C') (many : ℕ)

/-- Costs of the calls of the simulator. -/
structure Rated (c : Lower E J → ℕ) (a b r d e u : ℕ) : Prop where
  early : ∀ z, c (.inl (.inr (.batch (.move (.ask z))))) ≤ a
  late : ∀ z, c (.inl (.inr (.batch (.move (.late (.ask z)))))) ≤ a
  chain : ∀ z, c (.inl (.inr (.run (.ask z)))) ≤ a
  masks : ∀ y, c (.inl (.inr (.batch (.move (.late (.masks y)))))) ≤ b
  told : ∀ j y, c (.inl (.inr (.told j y))) ≤ b
  holds : ∀ j n l, c (.inl (.inr (.batch (.move (.late (.sign j n l)))))) ≤ b
  read : ∀ i S, c (.inl (.inr (.batch (.read i S)))) ≤ r
  key : ∀ n n', c (.inl (.inr (.batch (.key n')))) ≤ c (.inl (.inr (.batch (.key n))))
  keys : c (.inr (.inr ())) = 0
  step : ∀ i g y, c (.inr (.inl (.step i g y))) = 0
  name : ∀ j y, c (.inr (.inl (.name j y))) ≤ d
  sketch : ∀ j y, c (.inr (.inl (.sketch j y))) ≤ d
  summary : ∀ z, c (.inr (.inl (.summary z))) ≤ e
  extra : ∀ z, c (.inr (.inl z)) ≤ u
  tries : a ≤ u
variable {c : Lower E J → ℕ} {a b r d e u : ℕ}
theorem pays_play (x : Chain.Act E J.R) {n} (h : c (.inl (.inr x)) ≤ n) : Pays c (play x) n := ⟨h, fun _ => trivial⟩
theorem pays_asking (x : Y.firm.Move) (no) {n} (h : c (.inl (.inr (.batch (.move x)))) ≤ n) : Pays c (asking x no) n := (pays_play _ h).map
theorem pays_own (z : Added J C) {n} (h : c (.inr z) ≤ n) : Pays c (own (V := Added.Val) z : Prog (Lower E J) Lower.Val _) n := ⟨h, fun _ => trivial⟩
theorem Rated.priced (h : Rated c a b r d e u) (L : Book' C C' J) : Priced (falsePorts (E := E) L) c a b r d e u where
  early z := pays_asking _ _ (h.early z)
  late z := pays_asking _ _ (h.late z)
  extra z := by
    cases z with
    | pad l y k =>
      exact (pays_own _ h.keys.le).bind (fun _ => Pays.ite (pays_asking _ _ ((h.late (.known l)).trans h.tries)).map (pays_own _ (h.extra _))) (zero_add _).le
    | _ => exact pays_own _ (h.extra _)
  keys := pays_own _ h.keys.le
  name j y := pays_own _ (h.name j y)
  sketch j y := pays_own _ (h.sketch j y)
  summary z := pays_own _ (h.summary z)
  world src side := (pays_own _ h.keys.le).bind (fun _ => (Pays.foldlM (fun _ y => (pays_asking _ _ (h.masks y)).map) _ _).bind
    (fun _ => (Pays.mapM (fun _ => (pays_play _ (h.read ..)).map) _).bind (b := 0) (fun _ => trivial) le_rfl) le_rfl) (zero_add _).le
  told j y := pays_play _ (h.told j y)
  holds j n l := pays_asking _ _ (h.holds j n l)
  chain z := pays_play _ (h.chain z)
/-- The cost of the simulator, from costs c' of the calls of its adversary. -/
theorem pays_core (h : Rated c a b r d e u) {α : Type} {c' : Bytes ⊕ Deed E J → ℕ} (h₀ : ∀ z, c (.inl (.inl z)) ≤ c' (.inl z))
    (h₁ : ∀ x, c (.inl (.inr x)) + (if Chains x then a else 0) ≤ c' (.inr (.move x)))
    (h₂ : ∀ x : Deed E J, (∀ y, x ≠ .move y) → ((if x.Tries then u else a + (J.Y.most + 2) * b + d + e) + if Asks x then many * r + 0 else 0) ≤ c' (.inr x))
    {A : Player E J α} {n} (hA : Pays c' A n) : Pays c (core X many A) n := by
  refine (Pays.sample _ 0).bind (fun k => Pays.bind (a := n) (b := 0) (pays_lowered (fun i g y => pays_own _ (h.step i g y).le) (Pays.serve ?_ hA _) _ _)
    (fun _ => trivial) le_rfl) (zero_add _).le
  have rest (x : Deed E J) (hx : ∀ y, x ≠ .move y) (L : Book' C C' J) (O) : Pays (atop J C c 0) ((fun v => (v.1, L, v.2)) <$> deed X many (falsePorts (E := E) L) L O True x) (c' (.inr x)) :=
    ((pays_deed (h.priced L) X many L O 0 True x).le (h₂ x hx)).map
  rintro (z | x) ⟨L, O⟩
  · exact (pays_port (x := call _) ⟨h₀ z, fun _ => trivial⟩).map
  · cases x with
    | move x => exact (pays_port ((pays_moving (h.priced L) X L (k := fun y => c (.inl (.inr y))) (fun y => (pays_play y le_rfl).map) h.key () x).le (h₁ x))).map
    | _ => exact rest _ (fun _ e => by cases e) L O

/-- The weight v for calls of oracles, w for other moves, and k more for accounts, answers and signatures. -/
def onDeed (v w k : ℕ) : Bytes ⊕ Deed E J → ℕ
  | .inl _ => 0 | .inr (.move (.batch (.hash _))) => 0 | .inr x => (if x.Tries then v else w) + if Asks x then k else 0
theorem onDeed_deed (v w k : ℕ) {x : Deed E J} (h : ∀ y, x ≠ .move y) : onDeed v w k (.inr x) = (if x.Tries then v else w) + if Asks x then k else 0 := by
  cases x <;> first | rfl | exact (h _ rfl).elim
theorem weighed {α : Type} {A : Player E J α} {h h' h'' m b a g : ℕ} (hA : A.Calls h h' h'' m b a g) (v w k : ℕ) : Pays (onDeed v w k) A (v * h' + w * m + k * g) :=
  ((((pays_iff.2 hA.2.1).times v).add ((pays_iff.2 hA.2.2.2.1).times w)).add ((pays_iff.2 hA.2.2.2.2.2.2).times k)).mono (by
    rintro (z | x)
    · exact Nat.zero_le _
    · cases x
      case move x =>
        cases e : x.Tries <;> rcases x with x | x | x
        case false.batch => cases x <;> simp [onDeed, Asks, Deed.Tries, e]
        case true.batch => cases x <;> simp [onDeed, Asks, Deed.Tries, e]
        all_goals simp [onDeed, Asks, Deed.Tries, e]
      all_goals simp [onDeed, Asks, Deed.Tries]) le_rfl
/-- A mark on moves of the game below that no port meets is counted as it is. -/
theorem calls_plain {α : Type} {A : Player E J α} {o : Bytes ⊕ Chain.Act E J.R → Bool} {o' : Bytes ⊕ Deed E J → Bool} {n}
    (h : Rated (Sum.elim (fun z => (o z).toNat) fun _ => 0) 0 0 0 0 0 0) (h₀ : ∀ z, o (.inl z) = o' (.inl z)) (h₁ : ∀ x, o (.inr x) = o' (.inr (.move x)))
    (hA : Prog.Calls o' A n) : Prog.Calls o (aside Added.law (core X many A)) n :=
  pays_iff.1 (Pays.beside _ (pays_core X many h (fun z => (congrArg Bool.toNat (h₀ z)).le) (fun x => by simp [h₁]) (fun x _ => by simp) (pays_iff.2 hA)))
theorem unsworn_calls {α : Type} {A : Player E J α} {h h' h'' m b a g : ℕ} (hA : A.Calls h h' h'' m b a g) :
    (unsworn X many A).Calls h (h' + m) h'' ((J.Y.most + 2) * m + many * g) (b + many * g) a := by
  rw [unsworn_eq]
  refine ⟨calls_plain X many ?_ (fun _ => rfl) (fun _ => rfl) hA.1,
    pays_iff.1 (Pays.beside _ ((pays_core X many (a := 1) (b := 0) (r := 0) (d := 0) (e := 0) (u := 1) ?_ ?_ ?_ ?_ (weighed hA 1 1 0)).le (by omega))),
    calls_plain X many ?_ (fun _ => rfl) ?_ hA.2.2.1,
    pays_iff.1 (Pays.beside _ ((pays_core X many (a := 0) (b := 1) (r := 1) (d := 0) (e := 0) (u := 0) ?_ ?_ ?_ ?_ (weighed hA 0 (J.Y.most + 2) many)).le (by omega))),
    pays_iff.1 (Pays.beside _ ((pays_core X many (a := 0) (b := 0) (r := 1) (d := 0) (e := 0) (u := 0) ?_ ?_ ?_ ?_
      ((pays_iff.2 hA.2.2.2.2.1).add (weighed hA 0 0 many))).le (by omega))),
    calls_plain X many ?_ (fun _ => rfl) ?_ hA.2.2.2.2.2.1⟩
  · constructor <;> intros <;> simp
  · constructor <;> intros <;> simp [Chain.Act.Tries, Move.Tries, Step.Tries]
  · exact fun _ => le_rfl
  · intro x
    cases e : x.Tries <;> rcases x with x | x | x
    case false.batch => cases x <;> simp [onDeed, Asks, Chains, Deed.Tries, e]
    case true.batch => cases x <;> simp_all [onDeed, Asks, Chains, Deed.Tries, Chain.Act.Tries]
    case false.run => cases x <;> simp [onDeed, Asks, Chains, Deed.Tries, e]
    case true.run => cases x <;> simp_all [onDeed, Asks, Chains, Deed.Tries, Chain.Act.Tries]
    all_goals simp [onDeed, Asks, Chains, Deed.Tries, e]
  · intro x hx; rw [onDeed_deed _ _ _ hx]; simp
  · constructor <;> intros <;> simp
  · rintro (x | x | x)
    · cases x <;> rfl
    all_goals rfl
  · constructor <;> intros <;> simp [Chain.Act.Tries, Move.Tries, Step.Tries]
  · exact fun _ => le_rfl
  · intro x
    cases e : x.Tries <;> rcases x with x | x | x
    case false.batch => cases x <;> simp [onDeed, Asks, Deed.Tries, e]
    case true.batch => cases x <;> simp [onDeed, Asks, Deed.Tries, e]
    all_goals simp [onDeed, Asks, Deed.Tries, e]
  · intro x hx; rw [onDeed_deed _ _ _ hx]; simp
  · constructor <;> intros <;> simp
  · exact fun _ => le_rfl
  · rintro (x | x | x)
    · cases x <;> simp
    all_goals simp
  · intro x hx; rw [onDeed_deed _ _ _ hx]; simp
  · constructor <;> intros <;> simp
  · rintro (x | x | x)
    · cases x
      case move x => cases x <;> rfl
      all_goals rfl
    all_goals rfl

/-! ## Signatures -/
variable (N : ℕ) (code : F.Dg → Bytes)
theorem true_priced (key w t) (s : Inside E J.toJoint) (L : Book' C C' J) : Priced (truePorts X key w t s L) (fun _ => 0) 0 0 0 0 0 0 :=
  ⟨fun _ => Pays.zero .., fun _ => Pays.zero .., fun _ => Pays.zero .., Pays.zero .., fun _ _ => Pays.zero .., fun _ _ => Pays.zero ..,
    fun _ => Pays.zero .., fun _ _ => Pays.zero .., fun _ _ => Pays.zero .., fun _ _ _ => Pays.zero .., fun _ => Pays.zero ..⟩
theorem pays_host (key υ w t) {α : Type} {A : Player E J α} {h h' h'' m b a g : ℕ} (hA : A.Calls h h' h'' m b a g) (s) :
    Pays (atop J C (fun _ => 0) 1) (A.serve (host X N many code key υ w t) s) g := by
  refine (Pays.serve ?_ (weighed hA 0 0 1) _).le (by omega)
  have rest (x : Deed E J) (hx : ∀ y, x ≠ .move y) (s : Inside E J.toJoint) (L O) : Pays (atop J C (fun _ => 0) 1)
      ((fun v => (v.1, s, L, v.2)) <$> deed X many (truePorts X key w t s L) L O False x) (onDeed 0 0 1 (.inr x)) :=
    ((pays_deed (true_priced X key w t s L) X many L O 1 False x).le (by rw [onDeed_deed _ _ _ hx]; simp)).map
  rintro (z | x) ⟨s, L, O⟩
  · exact (pays_port (Pays.zero ..)).map
  · cases x with
    | move x => exact (pays_port (Pays.zero ..)).map
    | _ => exact rest _ (fun _ e => by cases e) s L O
theorem pays_whole {A : KeyShown → Player E J (Bytes × Sig)} {h h' h'' m b a g : ℕ} (hA : ∀ w, (A w).Calls h h' h'' m b a g) :
    Pays (Sum.elim (fun _ => 0) (signs J.Y 1)) (whole X N many code A) g := by
  have drawn {γ : Type} (l : PMF γ) {f : γ → Prog (Oracle E J ⊕ J.Y.Γ.Call p.N) (Two Oracle.Val (Scheme.Call.Reply J.Y.Γ p.N)) Prop}
      (hf : ∀ y, Pays (Sum.elim (fun _ => 0) (signs J.Y 1)) (f y) g) : Pays (Sum.elim (fun _ => 0) (signs J.Y 1)) (sample l >>= f) g :=
    (Pays.sample l 0).bind hf (zero_add _).le
  refine drawn _ fun key => drawn _ fun v => drawn _ fun υ => drawn _ fun w => drawn _ fun t => drawn _ fun e => drawn _ fun k => ?_
  refine Pays.bind (a := g) (b := 0) (Pays.via ?_ (pays_host X many N code key υ w t (hA v) _)) (fun _ => Pays.map (Pays.via ?_ (Pays.zero ..))) le_rfl
  · rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, y⟩)
    · exact Pays.call le_rfl
    · exact Pays.ite (Pays.talk (flat C S) (fun r g e => (Pays.zero ..).lift) (fun _ => Pays.pure _ 0) ..) trivial
    · trivial
  · exact fun _ => (Pays.zero ..).lift
end Counting
open Counting

theorem counts : Counts := fun _ _ _ _ _ _ _ _ _ X code N many _ _ _ _ _ _ _ _ _ _ _ hA =>
  ⟨fun w => unsworn_calls X many (hA w), forger_calls (pays_whole X many N code hA).costs⟩

end RobustTables.Whole.Knit.Hop
