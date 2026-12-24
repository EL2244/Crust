import RobustTables.Proof.PassesJoined.OrdersMake

/-! # Blame with joined accounts and the run on messages: rounds and notices -/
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
namespace Ordering
open MoulinCores (coupled_seq coupled_binds)
open RobustTables.Blame (until_bind coupled_supp coupled_left mem_path)
set_option linter.unusedSectionVars false
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {u u' u'' : Sim J C} {v : Ideal X} {α β γ δ : Type} {D : ℤ}
variable {Z : J.Cheats C} {b : Keys J.Y} {N : J.Net Z.σ} {N' : X.Net (cheats U w Z (extras g) b).σ}

/-- Code of honest parties whose moves both runs make alike. -/
abbrev Open' (c : X.Player α) : Prop := Safely Passed (fun _ => True) c
theorem passed_of {x : X.Move} (h : ¬ Ledger.Gone x) (h₁ : ∀ y m n, x ≠ .name y m n := by intro _ _ _ e; cases e) (h₂ : ∀ j b K, x ≠ .pass j b K := by intro _ _ _ e; cases e)
    (h₃ : ∀ a k n, x ≠ .late (.call (.nonce a k) n) := by intro _ _ _ e; cases e) : Passed (.inr x) :=
  ⟨⟨h, h₁⟩, fun _ _ _ e => h₂ _ _ _ (Sum.inr.inj e), fun _ _ _ e => h₃ _ _ _ (Sum.inr.inj e)⟩
theorem open_play {x : X.Move} (h : Passed (.inr x)) : Open' (Firm.play x) := Safely.call h
theorem open_map {c : X.Player α} {f : α → β} (h : Open' c) : Open' (f <$> c) := h.map fun _ _ => trivial
theorem open_seq {c : X.Player α} {f : α → X.Player β} (h : Open' c) (h' : ∀ a, Open' (f a)) : Open' (c >>= f) := h.bind fun a _ => h' a
theorem open_round (j : p.Party) {r : X.Round} (hr : ∀ d ψ o, r ≠ .sign d ψ o) (hr' : ∀ n K, r ≠ .opens n K) : Open' (r.honest j) := by
  cases r with
  | sign d ψ o => exact (hr d ψ o rfl).elim
  | lock | single | lanes | places => exact open_play (passed_of id)
  | list | step | dispute => exact open_map (open_play (passed_of id))
  | sums => exact open_map (Safely.mapM fun _ _ => open_map (open_play (passed_of id)))
  | opens n K => exact (hr' n K rfl).elim
theorem open_notice (j : p.Party) (x : X.Notice) : Open' (x.honest j) := by
  cases x with
  | ready => exact open_seq (open_play (passed_of id)) fun _ => Safely.forM fun y _ => by cases y; exacts [trivial, open_play (passed_of id), open_play (passed_of id)]
  | _ => exact open_map (open_play (passed_of id))
theorem Mid.honest (k : Kit J C U ε) {c : X.Player (Option α)} (h : Open' c) (m : Mid key D N u N' v) :
    Pair U w Q key g (Option.join <$> passed c) c u v fun a u' a' v' => a = a' ∧ Mid key D N u' N' v' ∧ Grows u u' :=
  Pair.left ((m.outer k h).mono fun _ _ _ _ e => ⟨by rw [e.1]; rfl, e.2⟩)

/-- A round, with a fact on each honest answer. -/
theorem Mid.round (k : Kit J C U ε) {S : Finset p.Party} {r : X.Round} (hr : ∀ d ψ o, r ≠ .sign d ψ o) (hr' : ∀ n K, r ≠ .opens n K) {P : p.Party → Option r.Answer → Sim J C → Prop}
    (stays : ∀ j a u u', P j a u → Grows u u' → P j a u') (m : Mid key D N u N' v)
    (h : ∀ j ∈ S \ C, ∀ u₁ a u', Upheld U w key g u₁ → Grows u u₁ → Upheld U w key g u' → Acts U w Q key g (Option.join <$> passed (r.honest j)) u₁ a u' → P j a u') :
    Pair U w Q key g (Knit.network Z (.inr (.round S r)) N) (Firm.network C (cheats U w Z (extras g) b) (.inr (.round S r)) N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' ∧ ∀ j ∈ S \ C, P j (a.1 j) u' := by
  have e : Knit.network Z (.inr (.round S r)) N = (do
      let a ← each p.N fun j => if j ∈ S \ C then Option.join <$> passed (r.honest j) else pure none
      let y ← Knit.tell Z (.word (.round S r a)) N
      pure (fun j => if j ∈ S ∩ C then y.1 j else a j, Joint.noted r (fun j => if j ∈ S ∩ C then y.1 j else a j) y.2)) := by
    cases r <;> first | exact (hr _ _ _ rfl).elim | simp only [Knit.network, Knit.gather, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rw [e]
  refine (Pair.each k (I := fun u₁ v₁ => Mid key D N u₁ N' v₁ ∧ Grows u u₁) (P := fun j a u' => j ∈ S \ C → P j a u')
    (fun j a u u' e l hj => stays j a u u' (e hj) l) (fun j u₁ v₁ ⟨m₁, l₁⟩ => ?_) ⟨m, grows_refl _⟩).bind k ?_
  · by_cases hj : j ∈ S \ C
    · simp only [if_pos hj]
      exact (m₁.honest k (open_round j hr hr')).path.mono fun a u' _ _ ⟨⟨e, m₂, l₂⟩, s⟩ =>
        ⟨e, ⟨m₂, grows_trans l₁ l₂⟩, l₂, fun _ => h j hj u₁ a u' m₁.inv l₁ m₂.inv s⟩
    · simp only [if_neg hj]
      exact .pure ⟨rfl, ⟨m₁, l₁⟩, grows_refl _, fun c => (hj c).elim⟩
  rintro a u₁ _ v₁ ⟨rfl, ⟨m₁, l₁⟩, -, facts⟩
  refine (m₁.clerk k (x := .round S r a) (f := fun y => (fun j => if j ∈ S ∩ C then y.1 j else a j, Joint.noted r (fun j => if j ∈ S ∩ C then y.1 j else a j) y.2))
    (by cases r <;> first | exact (hr _ _ _ rfl).elim | rfl) (k.fits (.word (.round S r a)) N u₁.state _)).bind k ?_
  rintro ⟨c, M⟩ u₂ ⟨c', M'⟩ v₂ ⟨⟨o, T, rfl⟩, rfl, e₂, e₃, i, n, l, f, -⟩
  refine .pure ⟨funext fun j => ?_, ?_, grows_trans l₁ l, fun j hj => ?_⟩
  · dsimp only
    by_cases c : j ∈ C
    · rw [if_pos c]
    · rw [if_neg c, if_neg fun x => c (mem_inter.1 x).2]
  · cases r <;> exact ⟨i, n, e₂, e₃.trans m₁.fixed, f ▸ m₁.front, f ▸ m₁.named, m₁.off, fun c hc => begun_later m₁.inv i l (m₁.begun c hc)⟩
  · dsimp only
    rw [if_neg fun x => (mem_sdiff.1 hj).2 (mem_inter.1 x).2]
    exact stays _ _ _ _ (facts j hj) l
theorem Mid.notice (k : Kit J C U ε) (S : Finset p.Party) (x : X.Notice) (m : Mid key D N u N' v) :
    Pair U w Q key g (Knit.network Z (.inr (.notice S x)) N) (Firm.network C (cheats U w Z (extras g) b) (.inr (.notice S x)) N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' := by
  refine (Pair.forM k (I := fun u₁ v₁ => Mid key D N u₁ N' v₁) (fun j u₁ v₁ m₁ => Pair.left ((m₁.outer k (open_notice j x)).mono fun _ _ _ _ e => e.2)) m).bind k ?_
  rintro _ u₁ _ v₁ ⟨m₁, l₁⟩
  exact (m₁.tell k (x := .notice S x) rfl).mono fun _ _ _ _ e => ⟨e.1, e.2.1, grows_trans l₁ e.2.2⟩
theorem Mid.settle (k : Kit J C U ε) (n : Name) (m : Mid key D N u N' v) :
    Pair U w Q key g (Knit.network Z (.inr (.settle n none)) N) (Firm.network C (cheats U w Z (extras g) b) (.inr (.settle n none)) N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' := by
  refine (m.tell k (x := .settle n none) rfl).bind k ?_
  rintro ⟨r, M⟩ u₁ ⟨_, M'⟩ v₁ ⟨rfl, m₁, l₁⟩
  dsimp only
  split
  · exact (m₁.move k (x := .spoil n) (passed_of id)).bind k fun _ _ _ _ e => .pure ⟨rfl, e.2.1, grows_trans l₁ e.2.2.1⟩
  · exact .pure ⟨rfl, m₁, l₁⟩
/-- All orders that need no more than the relation. -/
theorem Mid.easy (k : Kit J C U ε) (marg : Marginal) {x : Bytes ⊕ X.Order} (hx : Easy x) (keyed : u.state.2.1.desk.book.key ≠ none) (m : Mid key D N u N' v) :
    Pair U w Q key g (Knit.network Z x N) (Firm.network C (cheats U w Z (extras g) b) x N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' := by
  have one {y : X.Move} (h : Passed (.inr y)) {β : Type} (d : y.Reply) : Pair U w Q key g ((fun r : Option y.Reply => (r.getD d, N)) <$> Knit.does (.move (.inl y)))
      ((·, N') <$> Firm.play y) u v fun a u' a' v' => a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' :=
    .map ((m.move k h).mono fun _ _ _ _ e => ⟨by rw [e.1]; rfl, e.2.1, e.2.2.1⟩)
  rcases x with z | x
  · have e : Knit.network Z (.inl z) N = (fun r : Option Out => (r.getD 0, N)) <$>
        passed (call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (.inl z)) := rfl
    rw [e]
    exact .map ((m.outer k (c := call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (.inl z)) ⟨⟨trivial, nofun, nofun⟩, fun _ => trivial⟩).mono fun _ _ _ _ e => ⟨by rw [e.1]; rfl, e.2⟩)
  cases x with
  | key | account | pair | pads => exact hx.1.elim
  | plus κ l i => exact .map ((m.signers k (.plus κ l i) fun _ _ e => by cases e).mono fun _ _ _ _ e => ⟨e.1, e.2.1, e.2.2.1⟩)
  | early z => exact one (y := .ask z) (passed_of id) (β := Unit) _
  | late z => exact one (y := .late (.ask z)) (passed_of (by cases z <;> first | exact id | exact hx.1.elim)) (β := Unit) _
  | hash z => exact one (y := .late (.hash z)) (passed_of id) (β := Unit) _
  | make n => exact m.make k marg n keyed
  | settle n K =>
    cases K with
    | none => exact m.settle k n
    | some K => exact (hx.2.1 n K rfl).elim
  | notice S x => exact m.notice k S x
  | round S r =>
    exact (m.round k (P := fun _ _ _ => True) (by rintro _ _ _ rfl; exact hx.1) (by rintro _ _ rfl; exact hx.2.2 _ _ _ rfl) (fun _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ _ _ _ => trivial).mono
      fun _ _ _ _ e => ⟨e.1, e.2.1, e.2.2.1⟩

end Ordering

end RobustTables.Passes.Onward
