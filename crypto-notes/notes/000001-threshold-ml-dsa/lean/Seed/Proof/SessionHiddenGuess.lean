import Seed.Proof.SessionHiddenSame
import Seed.Proof.HiddenGuess
import Seed.Proof.TimelockTools
/-! # A call of H(pad; ·) on a true key that was not shown is a guess -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

/-- The true key of the address may be read: its secret is open, or its party has voted on the row. -/
def Shown (b : w.Book) (r : w.τ.Run) (v : V) (j h : F) : Prop :=
  p.party r.1 j ∈ b.corrupt ∨ h ∈ w.exposedIn b.exposed r ∨ (r, v, j) ∈ b.votes
theorem Shown.mono (h : ys <:+ xs) {v : V} {j i : F} (z : w.Draws Y) (hs : Shown (bookAfter rule ys) r v j i) :
    Shown (bookAfter rule xs) r v j i := by
  have l := le_after (rule := rule) (z := z) h
  rw [← book_after (z := z)] at hs ⊢
  exact hs.imp (l.corrupt ·) (.imp (exposedIn_mono l.exposed ·) (l.votes ·))
theorem shown_of_open {v : V} {j i : F} (h : ¬ HidesKey σ r j i (w.secret r j i)) : Shown σ.book r v j i := by
  by_contra hn
  exact h ⟨rfl, fun a => hn (.inl a), fun a => hn (.inr (.inl a))⟩

variable (rule) in
/-- The call holds a true key that was not shown. -/
def Early (z : w.Draws Y) (xs : List w.Call) : w.Call → Prop
  | .hashPad r v j h κ => ¬ Shown (bookAfter rule xs) r v j h ∧ κ = trueKey z r v j h
  | _ => False
variable (rule) in
def NoEarly (z : w.Draws Y) (xs : List w.Call) : Prop := ∀ x ys, x :: ys <:+ xs → ¬ Early rule z ys x

/-- The draws with a second pad for each address. -/
abbrev More (w : Frame p Pr A K G Col k) (Y : Type) := w.Draws Y × (w.τ.Run → (v : V) → F → F → p.Pair v)
instance : Finite (More w Y) := by
  have h3 : ∀ v : V, Finite (F → F → p.Pair v) := fun _ => inferInstance
  have : Finite ((v : V) → F → F → p.Pair v) := Pi.finite
  have : Finite (w.τ.Run → (v : V) → F → F → p.Pair v) := Pi.finite
  exact Finite.instProd
instance : Fintype (More w Y) := .ofFinite _
/-- H(pad; ·) with each second pad at the true key. -/
def patch (y : More w Y) : w.Draws Y :=
  { y.1 with pad := fun r v j h κ => if κ = trueKey y.1 r v j h then y.2 r v j h else y.1.pad r v j h κ }
def swap (y : More w Y) : More w Y := (patch y, fun r v j h => y.1.pad r v j h (trueKey y.1 r v j h))
theorem swap_swap (y : More w Y) : swap (swap y) = y := by
  refine Prod.ext ?_ (funext fun r => funext fun v => funext fun j => funext fun h => if_pos rfl)
  obtain ⟨⟨a, b, c, d, e, f, g, i, l⟩, y⟩ := y
  simp only [swap, patch, Draws.mk.injEq, true_and, and_true]
  funext r v j h κ
  by_cases hk : κ = c r v j h (w.secret r j h) <;> simp [trueKey, hk]
variable (rule) in
/-- The game in which honest processes read the second pads. -/
def ideal (real : Bool) : Tree.Rep (More w Y) w.Call (Call.Reply Y)
  | y, xs, .hashPad r v j h κ =>
    if Shown (bookAfter rule xs) r v j h then (patch y).pad r v j h κ else y.1.pad r v j h κ
  | y, xs, x => rep rule real (patch y) xs x

/-- The draws with the true key g at one address. -/
def setKey (r : w.τ.Run) (v : V) (j h : F) (y : More w Y) (g : K) : More w Y :=
  ({ y.1 with key := fun r' v' j' h' κ =>
    if (r', v', j', h', κ) = (r, v, j, h, w.secret r j h) then g else y.1.key r' v' j' h' κ }, y.2)
theorem ideal_of_ne (real : Bool) (y : More w Y) {x : w.Call} (h : ∀ r v j h κ, x ≠ .hashPad r v j h κ) :
    ideal rule real y xs x = rep rule real (patch y) xs x := by
  cases x <;> first | exact absurd rfl (h _ _ _ _ _) | simp only [ideal]
theorem reply_same (h0 : ∀ π, w.point π ≠ 0) {z' : w.Draws Y} (same : Same z z') (h1 : z'.seed = z.seed)
    (h2 : z'.freshSeed = z.freshSeed) (h3 : z'.freshTail = z.freshTail) (real : Bool) {x : w.Call}
    (hp : ∀ r v j h κ, x ≠ .hashPad r v j h κ)
    (hk : ∀ r v j h κ, x = .hashKey r v j h κ → ¬ HidesKey σ r j h κ → z'.key r v j h κ = z.key r v j h κ)
    (hv : ∀ r v j h c, x = .vote r v j h c → (r, v, j) ∈ σ'.book.votes → z'.key r v j h = z.key r v j h) :
    reply z' σ real σ' x = reply z σ real σ' x := by
  cases x with
  | hashPad => exact absurd rfl (hp _ _ _ _ _)
  | hashKey r v j h κ => exact ite_congr rfl (fun _ => rfl) fun a => congrArg some (hk _ _ _ _ _ rfl a)
  | vote r v j h c => exact ite_congr rfl (fun a => congrArg some (congrFun (hv _ _ _ _ _ rfl a) _)) fun _ => rfl
  | round π x => simp only [reply, same.out h0]
  | carry π => simp only [reply, same.carry]
  | standing r j => simp only [reply, kept, same.carry]
  | _ => simp only [reply, same.part, same.blind, same.stream, same.weigh, h1, h2, h3]
theorem ideal_setKey (h0 : ∀ π, w.point π ≠ 0) (real : Bool) {v : V} {j h : F}
    (hs : ¬ Shown (bookAfter rule xs) r v j h) (y : More w Y) (g : K) {x : w.Call} (hx : x :: ys <:+ xs) :
    ideal rule real (setKey r v j h y g) ys x = ideal rule real y ys x := by
  have same : Same (patch y) (patch (setKey r v j h y g)) :=
    ⟨rfl, rfl, rfl, rfl, fun r' j' h' => funext fun v' => (if_pos rfl).trans (if_pos rfl).symm⟩
  have hy : ys <:+ xs := (List.suffix_cons x ys).trans hx
  by_cases hp : ∀ r v j h κ, x ≠ .hashPad r v j h κ
  · rw [ideal_of_ne real _ hp, ideal_of_ne real _ hp, rep, rep, same.after h0, same.after h0]
    refine reply_same h0 same rfl rfl rfl real hp (fun r' v' j' h' κ _ a => if_neg fun e => hs ?_)
      fun r' v' j' h' c _ a => funext fun κ => if_neg fun e => hs ?_
    · cases e
      have := shown_of_open (v := v) a
      rw [book_after] at this
      exact this.mono hy y.1
    · obtain ⟨rfl, rfl, rfl, rfl, -⟩ : r' = r ∧ v' = v ∧ j' = j ∧ h' = h ∧ _ := by simpa only [Prod.mk.injEq] using e
      rw [book_after] at a
      exact Shown.mono hx y.1 (.inr (.inr a))
  · push Not at hp
    obtain ⟨r', v', j', h', κ, rfl⟩ := hp
    simp only [ideal]
    split_ifs with a
    · have : trueKey (setKey r v j h y g).1 r' v' j' h' = trueKey y.1 r' v' j' h' :=
        if_neg fun e => hs (by cases e; exact a.mono hy y.1)
      exact ite_congr (congrArg (κ = ·) this) (fun _ => rfl) fun _ => rfl
    · rfl

theorem ideal_early_le (h0 : ∀ π, w.point π ≠ 0) (real : Bool) (𝒜 : w.Adversary Y α) (n : ℕ)
    (hn : 𝒜.Calls (· matches .hashPad ..) n) :
    Tree.prob (ideal rule real) 𝒜 (fun _ y xs => ¬ NoEarly rule y.1 xs) ≤ n * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  have main := Tree.hits_le (ideal (w := w) (Y := Y) rule real) (fun y => Early rule y.1) (fun _ _ => False)
    (fun _ => 0) (· matches .hashPad ..) (Fintype.card K : ℝ≥0∞)⁻¹ (fun xs x B hB => ?_) (fun xs B _ => by simp) 𝒜 n hn
  · refine le_trans (Tree.prob_mono _ _ fun _ y xs hz => ?_) (main.trans (by simp))
    by_contra hc
    exact hz fun x ys hs he => hc (.inr ⟨x, ys, hs, he⟩)
  · cases x with
    | hashPad r v j h κ =>
      by_cases hs : Shown (bookAfter rule xs) r v j h
      · simp [Early, hs]
      · have := Setup.Hide.card_eq_le (fun y : More w Y => trueKey y.1 r v j h) (setKey r v j h) (fun _ _ => if_pos rfl)
          (fun y => ?_) (fun y g g' => ?_) B (fun y hy g => hB y hy _ fun x ys hx => ideal_setKey h0 real hs y g hx) κ
        · simpa [Early, hs] using this
        · refine Prod.ext ?_ rfl
          obtain ⟨⟨a, b, c, d, e, f, g, i, l⟩, y⟩ := y
          simp only [setKey, Draws.mk.injEq, true_and, and_true]
          funext r' v' j' h' κ
          split_ifs with e
          · cases e; rfl
          · rfl
        · refine Prod.ext ?_ rfl
          simp only [setKey, Draws.mk.injEq, true_and, and_true]
          funext r' v' j' h' κ
          split_ifs <;> rfl
    | _ => rw [filter_false_of_mem (by exact fun _ _ h => h)]; simp

/-- The event Guess. -/
theorem guess_le (h0 : ∀ π, w.point π ≠ 0) (real : Bool) (𝒜 : w.Adversary Y α) (n : ℕ)
    (hn : 𝒜.Calls (· matches .hashPad ..) n) :
    (Tree.prob (rep rule real) 𝒜 fun _ z xs => ¬ NoEarly rule z xs).toReal ≤ n / Fintype.card K := by
  rw [← Tree.prob_comp (Equiv.refl (More w Y)) (rep rule real) 𝒜]
  refine (Tree.bad_le_on (rep := fun y : More w Y => rep rule real y.1) (ideal := ideal rule real)
    (good := fun y xs => NoEarly rule y.1 xs) (F := fun y xs => ¬ NoEarly rule y.1 xs) (fun _ => swap)
    (fun _ => Function.LeftInverse.injective swap_swap) (fun xs y hy x ys hx => ?_)
    (fun xs y hy hn => hn fun x ys hx he => hy x ys hx (by cases x <;> exact he)) 𝒜).trans ?_
  · by_cases hp : ∀ r v j h κ, x ≠ .hashPad r v j h κ
    · exact (ideal_of_ne real y hp).symm
    · push Not at hp
      obtain ⟨r, v, j, h, κ, rfl⟩ := hp
      simp only [ideal, rep, reply]
      split_ifs with a
      · rfl
      · exact if_neg fun e => hy _ _ hx ⟨a, e⟩
  · have k0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    refine (ENNReal.toReal_mono (by finiteness) (ideal_early_le h0 real 𝒜 n hn)).trans_eq ?_
    simp [div_eq_mul_inv]
end Seed.Session.Frame
