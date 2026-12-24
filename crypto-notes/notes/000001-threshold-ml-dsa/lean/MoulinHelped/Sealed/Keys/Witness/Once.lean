import MoulinHelped.Sealed.Keys.Witness.Making
import MoulinHelped.Sealed.Keys.Witness.Zero
/-! # A key generation stores once, and the table of the runs -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions (types pairOf holding)
open MoulinHelped.Witness hiding honest Keys Ready Signs Hands Stored Named
open Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

/-- The steps never store. -/
def Dry : PostCommit G β → Prop
  | .send _ k => ∀ r l, Dry (k r l)
  | .ask x k => (∀ key sh, x ≠ .store key sh) ∧ ∀ y, Dry (k y)
  | _ => True
/-- After a store the steps send a message before they store again. -/
def Once : PostCommit G β → Prop
  | .send _ k => ∀ r l, Once (k r l)
  | .ask (.store ..) k => (k () matches .send ..) ∧ Once (k ())
  | .ask _ k => ∀ y, Once (k y)
  | _ => True
theorem Dry.bind {p : PostCommit G α} {f : α → PostCommit G β} (h : Dry p) (h' : ∀ a, Dry (f a)) : Dry (p >>= f) := by
  show Dry (p.bind f)
  induction p with
  | done a => exact h' a
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Dry.once {p : PostCommit G α} {f : α → PostCommit G β} (h : Dry p) (h' : ∀ a, Once (f a)) : Once (p >>= f) := by
  show Once (p.bind f)
  induction p with
  | done a => exact h' a
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => cases x <;> first | exact (h.1 _ _ rfl).elim | exact fun y => ih y (h.2 y)
theorem dry_fitted (s f l) : Dry (fitted s f l : PostCommit G _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem dry_require (p : Prop) : Dry (require p : PostCommit G _) := by unfold require; split <;> trivial
theorem Once.last {p : PostCommit G α} (h : Once p) (b : β) : Once (p >>= fun _ => pure b) := by
  show Once (p.bind _)
  induction p with
  | done a | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih =>
    cases x with
    | store key sh => exact ⟨by have := h.1; dsimp only; cases u : k () <;> first | rfl | (rw [u] at this; cases this), ih _ h.2⟩
    | _ => exact fun y => ih y (h y)
theorem once_key (t : Task G) (D₀ j) : Once (keyQ t D₀ j) := by
  have lst (s e x z) : Dry (listing j s e x z : PostCommit G _) := fun _ _ => trivial
  have ex (m) : Dry (exchange m : PostCommit G _) := fun _ _ => trivial
  have ak (x) (h : ∀ key sh, x ≠ .store key sh) : Dry (ask x : PostCommit G _) := ⟨h, fun _ => trivial⟩
  have opn (x z) : Dry (openChecked t j x z) := (lst _ _ _ _).bind fun _ => (dry_fitted ..).bind fun _ => trivial
  refine Once.last (p := keygenFinish t j _ _ _) ?_ none
  unfold keygenFinish
  refine Dry.once (ex _) fun ⟨_, _⟩ => Dry.once (opn _ _) fun _ => Dry.once (ak _ nofun) fun _ => Dry.once (ak _ nofun) fun _ => Dry.once ?_ fun ⟨_, _⟩ =>
    (dry_require _).once fun _ => (dry_require _).once fun _ => Dry.once ?_ fun _ => ⟨rfl, fun _ _ _ => trivial⟩
  swap
  · have one (x z) : Dry (do pure ((← fitted t.testers (t.degree true) (← listing j t.testers t.testers x z)) 0) : PostCommit G Vals) :=
      (lst _ _ _ _).bind fun _ => (dry_fitted ..).bind fun _ => trivial
    unfold tagTest
    exact (one _ _).bind fun _ => (one _ _).bind fun _ => (one _ _).bind fun _ => (one _ _).bind fun _ => dry_require _
  exact Dry.bind (ex _) fun ⟨_, _⟩ => (dry_fitted ..).bind fun _ => (lst _ _ _ _).bind fun _ => (dry_fitted ..).bind fun _ => trivial
theorem Once.served (g own) {p : PostCommit G β} (h : Once p) : Once (servedLog g p).2 ∧
    ∀ key sh, Ask.store key sh ∈ (servedLog g p).1 → firstStore own (servedLog g p).1 = some (key, sh own) := by
  induction p with
  | ask x k ih =>
    cases x with
    | store key sh =>
      refine ⟨(ih _ h.2).1, fun key' sh' m => ?_⟩
      have e : (servedLog g (k ())).1 = [] := by have := h.1; cases u : k () <;> first | rfl | (rw [u] at this; cases this)
      simp only [servedLog, e, List.mem_singleton] at m ⊢
      cases m; rfl
    | spend | offsets => exact ⟨h, nofun⟩
    | _ => exact ⟨(ih _ (h _)).1, fun key sh m => (List.mem_cons.1 m).elim nofun ((ih _ (h _)).2 key sh)⟩
  | _ => exact ⟨h, nofun⟩
theorem once_late (g) (t : Task G) (S u D₀ j own) : ∀ n, Once (lateAt g t S u (keyQ t D₀) n j).2 ∧
    ∀ key sh, Ask.store key sh ∈ (lateAt g t S u (keyQ t D₀) n j).1 → firstStore own (lateAt g t S u (keyQ t D₀) n j).1 = some (key, sh own)
  | 0 => (once_key t D₀ j).served g own
  | n + 1 => by
    have ih := (once_late g t S u D₀ j own n).1
    rw [lateAt]; split
    · rename_i e; rw [e] at ih; exact (ih _ _).served g own
    · exact ⟨ih, nofun⟩
theorem first_mem {own l y} (h : y ∈ firstStore own l) : ∃ sh, Ask.store y.1 sh ∈ l ∧ y.2 = sh own := by
  obtain ⟨x, m, e⟩ := List.exists_of_findSome?_eq_some h
  cases x <;> cases e; exact ⟨_, m, rfl⟩
/-- H and ExpandA from g; the identifier 0 for a key generation and 1 else; the identifier as run key; the streams T under the run key 0 and
T' else; dithers, wide integers and halves 0; and some answer at each other point. -/
def table (g : Oracles) (T T' : Table G) : Tables G
  | .inl (.inl z) => g z
  | .inl (.inr (.hash (.rid t _))) => if t matches .keygen _ then 0 else 1
  | .inl (.inr (.keyed _ (.run rid _))) => rid
  | .inl (.inr (.streams k a b)) => if k = 0 then T a b else T' a b
  | .inl (.inr (.dither ..)) => fun _ => OnBytes.Witness.tbWide
  | .inl (.inr x) => x.law.support_nonempty.some
  | .inr (.half ..) => 0
  | .inr (.wide _) => fun _ => OnBytes.Witness.tbWide
  | .inr x => x.law.support_nonempty.some
theorem one_ne : (1 : Dig) ≠ 0 := fun e => absurd (congrFun e 0) (by decide)
/-- H and ExpandA from g, and the table p at all other points. -/
def laid (g : Oracles) (p : Tables G) : Tables G | .inl (.inl z) => g z | z => p z
variable {g : Oracles} {T T' : Table G} {o : Tables G}
theorem akin_over (h : Akin (table g T T') o) : ∃ p, o = laid g p :=
  ⟨o, funext fun z => by rcases z with (z | z) | z; exacts [h _ trivial, rfl, rfl]⟩
theorem akin_flat (h : Akin (table g T T') o) : Flat o := fun k a b x => h (.inr (.half k a b x)) trivial
theorem akin_wide (h : Akin (table g T T') o) (x) : wideOf (o (.inr (.wide x))) = 0 := (congrArg wideOf (h (.inr (.wide x)) trivial)).trans wideOf_zero
theorem akin_name (h : Akin (table g T T') o) (t u) : o (.inl (.inr (.hash (.rid t u)))) = (if t matches .keygen _ then 0 else 1 : Dig) :=
  h (.inl (.inr (.hash (.rid t u)))) trivial
theorem akin_streams (h : Akin (table g T T') o) (k rid q a b) :
    o (.inl (.inr (.streams (o (.inl (.inr (.keyed k (.run rid q))))) a b))) = (if rid = 0 then T a b else T' a b : PairStreams) := by
  rw [show o (.inl (.inr (.keyed k (.run rid q)))) = rid from h _ trivial]; exact h (.inl (.inr (.streams rid a b))) trivial
end MoulinHelped.Sealed.Keys.Seen
