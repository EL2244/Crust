import RobustTables.Proof.PassesJoined.Orders
import RobustTables.Proof.PassesJoined.WalkList

/-! # Blame with joined accounts and the run on messages: all steps of the coordinator run alike -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Blame (Pair' Twin Twins twins_raise twins_raise' twins_does twins_orders twins_round twins_round' coupled_supp)
open MoulinCores (coupled_binds)
namespace Walking
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false

section General
variable {Z σ τ α : Type} {V : Z → Type} {H : Pair' V σ τ} {I : σ → τ → Prop} {K : α → σ → τ → Prop} {c : Prog Z V α}
/-- A fact on the left side may stand beside the relation. -/
theorem beside {F : σ → Prop} {G : α → σ → Prop} (h : Twin H I c K) (k : ∀ s t, I s t → F s → ∀ r ∈ (lawWith H.left c s).support, H.Bad r.2 ∨ G r.1 r.2) :
    Twin H (fun s t => I s t ∧ F s) c fun a s t => K a s t ∧ G a s := fun s t i =>
  (coupled_supp (h s t i.1)).mono (fun r _ e => e.1.elim .inl fun a => (k s t i.1 i.2 r e.2.1).imp_right fun b => ⟨a.1, a.2, b⟩) le_rfl le_rfl
theorem safely_inv {h : (x : Z) → σ → PMF (V x × σ)} {ok : Z → Prop} {P : α → Prop} {F : σ → Prop} (k : ∀ x s, ok x → F s → ∀ r ∈ (h x s).support, F r.2)
    (safe : Safely ok P c) {s : σ} (i : F s) : ∀ r ∈ (lawWith h c s).support, F r.2 := by
  induction c generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact i
  | draw l f ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (safe b) i r hr
  | ask x f ih => intro r hr; obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y.1 (safe.2 _) (k x s safe.1 i y hy) r hr
/-- A draw gives a value of its support. -/
theorem twin_sample (l : PMF α) : Twin H I (Common.sample l) fun a s t => a ∈ l.support ∧ I s t := fun _ _ i =>
  coupled_binds l fun _ hb => .pure (.inr ⟨rfl, hb, i⟩)
end General

theorem subsets_sub {A K : Finset ℕ} {n : ℕ} (h : K ∈ (subsets A n).support) : K ⊆ A := by
  unfold subsets at h
  split at h
  · exact (mem_powersetCard.1 ((PMF.mem_support_uniformOfFinset_iff ..).1 h)).1
  · rw [(PMF.mem_support_pure_iff ..).1 h]; exact empty_subset _
/-- The order ends no batch and carries out no run. -/
def Unsettled (x : Bytes ⊕ X.Order) : Prop := ∀ n K, x ≠ .inr (.settle n K)
theorem Soft.unsettled {x : Bytes ⊕ X.Order} (h : Soft x) : Unsettled x := by rintro n K rfl; exact h
theorem Soft.easy {x : Bytes ⊕ X.Order} (h : Soft x) : Easy x := by
  refine ⟨?_, by rintro n K rfl; exact h, by rintro S n K rfl; exact h⟩
  rcases x with z | x
  · trivial
  cases x with
  | late z => cases z <;> first | trivial | exact h
  | round S r => cases r <;> first | trivial | exact h
  | _ => first | trivial | exact h
theorem uns {x : X.Order} (h : ∀ n K, x ≠ .settle n K := by intro _ _ e; cases e) : Safely Unsettled (fun _ => True) (order x) :=
  Safely.call fun n K e => h n K (Sum.inr.inj e)
theorem safe_apart (d : X.Dispute) (ψ i j) : Safely Unsettled (fun _ => True) (apart d ψ i j).run := by
  have bind {α β : Type} {c : X.Work α} {f : α → X.Work β} (h : Safely Unsettled (fun _ => True) c.run) (k : ∀ a, Safely Unsettled (fun _ => True) (f a).run) :
      Safely Unsettled (fun _ => True) (c >>= f).run := by
    rw [ExceptT.run_bind]
    exact h.bind fun a _ => by cases a; exacts [trivial, k _]
  have does' {α : Type} {c : X.Office α} (h : Safely Unsettled (fun _ => True) c) : Safely Unsettled (fun _ => True) (Firm.does c).run := h.map fun _ _ => trivial
  refine bind (bind (does' uns) fun _ => bind ?_ fun _ => trivial) fun _ => bind (does' uns) fun _ => bind (does' ?_) fun _ => trivial
  · unfold raise; split <;> trivial
  · exact (Safely.mapM fun _ _ => Safely.map uns fun _ _ => trivial).map fun _ _ => trivial

variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {Z : J.Cheats C} {b : Keys J.Y}
theorem Fresh.mono {D D' : Set Name} {u : Sim J C} (h : Fresh D u) (e : D ⊆ D') : Fresh D' u := fun n hn => h n fun c => hn (e c)
theorem near_mono {D D' : ℤ} {u : Sim J C} {v : Ideal X} (h : Near D u v) (e : D ≤ D') : Near D' u v := ⟨h.state, h.hash, h.tries, h.others.trans (by omega)⟩
/-- Fewer moves to spare, and no list. -/
theorem tied_weaken {l l' : Option (Listing p)} {k k' : ℕ} {σ τ} (h : Tied U w key g Z b l k σ τ) (e : k' ≤ k) (e' : ∀ x ∈ l', x ∈ l) : Tied U w key g Z b l' k' σ τ :=
  ⟨h.inv, h.ready, near_mono h.near (by omega), h.own, h.held, h.front, h.named, h.off, h.begun, fun x hx => h.laid x (e' x hx)⟩
theorem tied_filed {l k σ τ} (h : Tied U w key g Z b l k σ τ) : Filed σ.1 σ.2 := ⟨h.front, h.named, h.begun, h.off.1⟩
variable (U w Q key g Z b) in
/-- The two runs as a pair of hosts for orders. -/
def orderPair (h : ∀ x (u : Sim J C) r u', Step U w Q key g x u r u' → u.Bad → u'.Bad) :
    Pair' (Two (fun _ : Bytes => Out) (Order.Reply (X := X))) (Left' Z) (Right' U w g Z b) :=
  ⟨simOrder U w Q key Z g, idealOrder U w Q key Z g b, fun σ => σ.2.Bad, fun x σ e r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact lawWith_inv (Inv := Sim.Bad) (fun x u e r hr => h x u r.1 r.2 hr e) _ e y hy⟩
theorem twin {h} {α : Type} {pre} {c : X.Office α} {post} (a : Alike U w Q key g Z b pre c post) : Twin (orderPair U w Q key g Z b h) pre c post := a
attribute [local irreducible] Twin Twins
variable (U w key g Z b) in
/-- The relation, while the batches outside `D` have not begun. -/
def Both' (D : Set Name) (l : Option (Listing p)) (k : ℕ) (σ : Left' Z) (τ : Right' U w g Z b) : Prop := Tied U w key g Z b l k σ τ ∧ Fresh D σ.2

section
variable (plain : Plain) (requests : Requests) (account : Account) (apart' : Apart) (stages : Stages) (settle' : Settle) (opens : Opens)
  (fine : X.Fine C U.1 ε) (ok : J.Ok C) (stays : ∀ x (u : Sim J C) r u', Step U w Q key g x u r u' → u.Bad → u'.Bad)
include stages fine ok in
theorem kept {α : Type} {D} {c : X.Office α} {P} (safe : Safely Unsettled P c) {I K} (h : Twin (orderPair U w Q key g Z b stays) I c K) :
    Twin (orderPair U w Q key g Z b stays) (fun s t => I s t ∧ Fresh D s.2) c fun a s t => K a s t ∧ Fresh D s.2 :=
  beside h fun _ _ _ f r hr => .inr (safely_inv (F := fun s : Left' Z => Fresh D s.2)
    (fun x s n f r hr => (stages p X J C U w Q ε key g fine ok Z s D f).1 x n r hr) safe f r hr)
include plain requests account apart' stages fine ok in
theorem known (D : Set Name) : Known (orderPair U w Q key g Z b stays) (Both' U w key g Z b D) where
  weaken i e e' := ⟨tied_weaken i.1 e e', i.2⟩
  plain x l k e := kept stages fine ok stays (Safely.call e.unsettled) (twin (plain p X J C U w Q ε key g fine ok Z b x l k e.easy))
  list k l e := (kept stages fine ok stays uns (twin ((requests p X J C U w Q ε key g fine ok Z b k).1 l e))).mono (fun _ _ => id)
    fun _ _ _ i => ⟨⟨i.1.1, i.2⟩, fun a => ⟨i.1.2 a, i.2⟩⟩
  step k l S n toss M more e := kept stages fine ok stays uns (twin ((requests p X J C U w Q ε key g fine ok Z b k).2 l S n toss M more e))
  account S c l k e := kept stages fine ok stays uns (twin (account p X J C U w Q ε key g fine ok Z b S c l k e))
  apart d ψ i j l k e e' := kept stages fine ok stays (safe_apart d ψ i j) (twin (apart' p X J C U w Q ε key g fine ok Z b d ψ i j l k e e'))
include plain requests account apart' stages settle' opens fine ok
/-- One batch. -/
theorem prepares {D : Set Name} {n : Name} (new : n ∉ D) (room : J.Roomy C n) (A : Mat) (size : ℕ) :
    Twins (orderPair U w Q key g Z b stays) (Both' U w key g Z b D none 0) (prepare A n size) (fun _ => Both' U w key g Z b (insert n D) none 0)
      (Both' U w key g Z b (insert n D) none 0) := by
  have h := known (b := b) (Z := Z) plain requests account apart' stages fine ok stays D
  have h' := known (b := b) (Z := Z) plain requests account apart' stages fine ok stays (insert n D)
  have up {s t} (i : Both' U w key g Z b D none 0 s t) : Both' U w key g Z b (insert n D) none 0 s t := ⟨i.1, Fresh.mono i.2 (Set.subset_insert ..)⟩
  have st := stages p X J C U w Q ε key g fine ok Z
  have easy : Easy (X := X) (.inr (.settle n none)) := ⟨trivial, fun _ _ => nofun, fun _ _ _ => nofun⟩
  have a₁ : Twin (orderPair U w Q key g Z b stays) (Both' U w key g Z b D none 0) (order (.settle n none)) fun r s t =>
      Tied U w key g Z b none 0 s t ∧ Fresh (insert n D) s.2 ∧ (r = none → Fresh D s.2) :=
    beside (G := fun r (s : Left' Z) => Fresh (insert n D) s.2 ∧ (r = none → Fresh D s.2)) (twin (plain p X J C U w Q ε key g fine ok Z b _ none 0 easy)) fun s _ _ f r hr =>
      .inr ((st s D f).2.1 n r (by rwa [order, lawWith_call] at hr))
  have a₂ : Twin (orderPair U w Q key g Z b stays) (Both' U w key g Z b D none 0) (order (.round (X.crew n) (.lock n))) fun r s t =>
      Both' U w key g Z b D none 0 s t ∧ ((∀ j ∈ X.crew n, r j ≠ none) → Staged (C := C) n .locked s.2.state) :=
    (beside (F := fun _ => True) (G := fun (r : p.Party → Option Dig) (s : Left' Z) => (∀ j ∈ X.crew n, r j ≠ none) → Staged (C := C) n .locked s.2.state) (ord h (l := none) (k := 0)) fun s _ i _ r hr =>
      ((st s D i.2).2.2 n i.1.inv (tied_filed i.1)).1 r (by rwa [order, lawWith_call] at hr)).mono (fun _ _ i => ⟨i, trivial⟩) fun _ _ _ => id
  have a₃ : Twin (orderPair U w Q key g Z b stays) (fun s t => Both' U w key g Z b D none 0 s t ∧ Staged (C := C) n .locked s.2.state)
      (order (.notice (X.crew n) (.ready n))) fun _ s t => Both' U w key g Z b D none 0 s t ∧ Staged (C := C) n .ready s.2.state ∧ n ∈ s.2.state.1.live :=
    beside (G := fun _ (s : Left' Z) => Staged (C := C) n .ready s.2.state ∧ n ∈ s.2.state.1.live) (ord h (l := none) (k := 0)) fun s _ i f r hr =>
      ((st s D i.2).2.2 n i.1.inv (tied_filed i.1)).2 new f r (by rwa [order, lawWith_call] at hr)
  have a₄ (K : Finset Name) : Twin (orderPair U w Q key g Z b stays) (fun s t => Poised U w key g Z b n K s t ∧ Fresh (insert n D) s.2)
      (order (.round (X.crew n) (.opens n K))) fun _ => Both' U w key g Z b (insert n D) none 0 :=
    kept stages fine ok stays uns (twin (opens p X J C U w Q ε key g fine ok Z b n K))
  unfold prepare
  refine (twins_orders (ord h)).bind fun _ => Twins.bind (J := fun _ => Both' U w key g Z b D none 0) ?_ fun _ => ?_
  · refine (twins_orders a₁).bind fun r => ?_
    cases r
    exacts [.pure fun _ _ i => ⟨i.1, i.2.2 rfl⟩, .throw fun _ _ i => ⟨i.1, i.2.1⟩]
  refine (twins_round (K := fun s t => Both' U w key g Z b D none 0 s t ∧ Staged (C := C) n .locked s.2.state) a₂ (fun _ _ _ i => up i.1)
    fun _ _ _ a i => ⟨i.1, i.2 a⟩).bind fun _ => (twins_orders a₃).bind fun _ => (twins_does (twin_sample _)).bind fun K => .given fun hK => ?_
  refine Twins.bind (J := fun _ s t => Poised U w key g Z b n K s t ∧ Fresh (insert n D) s.2) ?_ fun _ => ?_
  · refine (twins_orders (Twin.mono (twin (settle' p X J C U w Q ε key g fine ok Z b n K D new room (subsets_sub hK)))
      (fun _ _ i => And.intro i.1.1 (And.intro i.1.2 i.2)) fun _ _ _ => id)).bind fun r => ?_
    cases r
    exacts [.pure fun _ _ i => ⟨i.2, i.1⟩, .throw fun _ _ i => ⟨i.2, i.1⟩]
  exact (twins_round' (a₄ K) fun _ _ => id).bind fun o => (twins_does (.sample _)).bind fun _ => (rounded h').bind fun _ =>
    (Twins.forM fun _ _ => examines h' ..).bind fun _ => (twins_does (.each fun _ => roots h' ..)).bind fun _ => (raises h' _).bind fun _ =>
    .mapM fun _ _ => (ords h').bind fun _ => Walking.fine
theorem sessions (pk : Public) {next : Books p → Turn p} (room : J.Room C next) (n : ℕ) (B : Books p) :
    Twin (orderPair U w Q key g Z b stays) (Both' U w key g Z b {c | c ∈ B.batches.map (·.1)} none 0) (session pk Q next n B) fun _ => Tied U w key g Z b none 0 := by
  induction n generalizing B with
  | zero => exact .pure fun _ _ i => i.1
  | succ n ih =>
    unfold session
    dsimp only
    split
    next a =>
      revert a
      cases e : next B with
      | batch c size =>
        intro a
        refine Twin.bind (J := fun B' => Both' U w key g Z b {c | c ∈ B'.batches.map (·.1)} none 0) (.map ?_) fun _ => ih _
        refine (prepares plain requests account apart' stages settle' opens fine ok stays a.1 (room B c size e) _ size).run.mono (fun _ _ => id) fun r _ _ i => ⟨i.1, Fresh.mono i.2 ?_⟩
        rintro y (rfl | hy) <;> cases r <;> simp_all [Books.afterBatch]
      | list x plan =>
        intro a
        refine Twin.bind (J := fun B' => Both' U w key g Z b {c | c ∈ B'.batches.map (·.1)} none 0) (.map ?_) fun _ => ih _
        refine (serves (known plain requests account apart' stages fine ok stays _) pk _ x plan a.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.1).mono (fun _ _ => id) fun r _ _ i => ?_
        have : (B.afterList x r).batches = B.batches := by cases r <;> rfl
        rwa [this]
      | rest => exact fun a => a.elim
    next => exact Twin.bind (J := fun B' => Both' U w key g Z b {c | c ∈ B'.batches.map (·.1)} none 0) (.pure fun _ _ => id) fun _ => ih _
end
end Walking

theorem walk_of (plain : Plain) (requests : Requests) (account : Account) (apart' : Apart) (stages : Stages) (settle' : Settle) (opens : Opens) (recorded : Recorded) : Walk :=
  fun p X J _ _ _ C U w Q ε key g fine ok Z b k _ n B room => by
    have := Walking.sessions (Z := Z) (b := b) plain requests account apart' stages settle' opens fine ok
      (fun x u r u' s => (recorded p X J C U w Q ε key g fine ok x u r u' s).2.1) k room n B
    unfold Blame.Twin at this
    exact this

end RobustTables.Passes.Onward
