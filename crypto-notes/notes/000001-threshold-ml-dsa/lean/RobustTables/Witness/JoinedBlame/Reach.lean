import RobustTables.Witness.JoinedBlame.ReachOrders
import RobustTables.Witness.JoinedBlame.Beside
import RobustTables.Witness.JoinedBlame.Reader
import RobustTables.Witness.Joined.Met
import RobustTables.Witness.Rows.Rule

/-! # Blame with joined accounts: the coordinator reaches the run beside a cheater -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit Bench
open Firm.Joint (Net Dossier ending noted fails Adds Gathers)
open RobustTables.Knitting (Fns Hid)
open RobustTables.Sworn (Keys)
set_option linter.unusedSectionVars false
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party} {α β : Type}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {ε : ℝ} {n : Name} {K : Finset Name}
open Adaptive.Records (Scheme)
namespace Clerk
open RobustTables.Witness.Run (blankKnown blankOffer)
variable {Z : J.Cheats C} {N : J.Net Z.σ}

/-! ## The record of begun runs -/
section Begun
variable {c : Name} (h : c ∈ N.begun)
theorem begun_gather {S f k} (hk : ∀ a, Leaves (c ∈ ·.2.begun) (k a)) : Leaves (c ∈ ·.2.begun) (Knit.gather (β := β) Z S f k) :=
  lv_bind (lv_true _) fun a _ => lv_bind (hk a) fun _ e => e
theorem begun_onward [Inhabited α] {f k} {nx : (p.Party → α) → J.Net Z.σ → J.Player C ((Event p ⊕ β) × J.Net Z.σ)} (hk : ∀ a, Leaves (c ∈ ·.2.begun) (k a))
    (hn : ∀ m M, c ∈ M.begun → Leaves (c ∈ ·.2.begun) (nx m M)) : Leaves (c ∈ ·.2.begun) (onward Z n f k nx) :=
  lv_bind (begun_gather hk) fun _ e => by dsimp only; split; exacts [e, hn _ _ e]
include h
theorem begun_talks (k u said m) : Leaves (c ∈ ·.2.begun) (talks Z n K k u said m N) := by
  induction k generalizing u said m N with
  | zero =>
    rw [talks]
    exact lv_bind (lv_true _) fun _ _ => begun_onward (fun _ => lv_bind (lv_true _) fun _ _ => h) fun _ _ e => lv_bind (lv_true _) fun _ _ =>
      begun_onward (fun _ => lv_bind (lv_true _) fun _ _ => e) fun _ _ e => lv_bind (lv_true _) fun _ _ => e
  | succ k ih =>
    rw [talks]
    exact lv_bind (lv_true _) fun _ _ => begun_onward (fun _ => lv_bind (lv_true _) fun _ _ => h) fun _ _ e => ih e ..
theorem begun_verdict (j x m) : Leaves (c ∈ ·.2.begun) (verdict Z j x m N) := by
  rw [verdict]
  split
  · exact h
  refine lv_bind (lv_true _) fun _ _ => lv_bind (lv_true _) fun _ _ => lv_bind (lv_true _) fun t _ => ?_
  cases t
  · exact h
  refine lv_bind (lv_true _) fun _ _ => lv_bind (lv_true _) fun _ _ => ?_
  split
  exacts [lv_bind (begun_gather fun _ => lv_bind (lv_true _) fun _ _ => h) fun _ e => e, h]
theorem begun_accounts (S x) : Leaves (c ∈ ·.2.begun) (accounts Z S x N) := by
  refine lv_bind (begun_gather fun _ => lv_bind (lv_true _) fun _ _ => h) fun r e => ?_
  dsimp only
  generalize S.toList = l
  generalize hs : ((fun _ => none, r.2) : (p.Party → Option Prop) × J.Net Z.σ) = s
  replace e : c ∈ s.2.begun := hs ▸ e
  clear hs
  induction l generalizing s with
  | nil => exact e
  | cons j l ih =>
    rw [List.foldlM_cons]
    refine lv_bind (P := (c ∈ ·.2.begun)) ?_ ih
    cases r.1 j
    exacts [e, lv_bind (begun_verdict e ..) fun _ e => e]
end Begun
theorem run_begun : Leaves (n ∈ ·.2.begun) (Knit.run Z n K N) := by
  refine lv_bind (lv_true _) fun o _ => lv_bind (lv_true _) fun _ _ => lv_bind (P := (n ∈ ·.2.begun))
    (begun_onward (fun _ => lv_bind (lv_true _) fun _ _ => Set.mem_insert ..) fun _ _ e => lv_bind (lv_true _) fun _ _ => begun_talks e ..) ?_
  rintro ⟨e | y, M⟩ h
  · exact h
  refine lv_bind (lv_true _) fun _ _ => ?_
  split
  exacts [h, lv_bind (begun_accounts h ..) fun _ e => e]
theorem lv_law {Q' σ : Type} {R' : Q' → Type} {P : α → Prop} {A : Prog Q' R' α} (h : Leaves P A) (f : (x : Q') → σ → J.Over C (J.Oracle C) Oracle.Val (R' x × σ)) (s) :
    Leaves (fun r => P r.1) (A.serve f s) := by
  induction A generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask z k ih => exact lv_bind (lv_true (f z s)) fun r _ => ih r.1 (h r.1) r.2
theorem ends_leaves {P : α → Prop} {A : J.Player C α} (l : Leaves P A) (u b) : Ends U w Q key g t (fun a _ _ => P a) A u b :=
  fun y hy => lawWith_leaves (lv_law l _ u) _ y (run_eq A u ▸ hy)

/-! ## One step of the coordinator -/
/-- The items of a batch. -/
abbrev itemsOf (X : Firm p) (n : Name) : Set Item := ∅ ∪ {y | y ∈ X.items n}
section Step
variable (m : Meek Z n) (ok : X.Ok ε) {flag : Bool} {S : State J C → Keys J.Y → Prop} {P : J.Net Z.σ → State J C → Prop}
  (stays : ∀ x N u b, x = .make n ∨ x = .round (X.crew n) (.lock n) ∨ x = .notice (X.crew n) (.ready n) → S u b → Ends U w Q key g t (fun _ => S) (network Z (.inr x) N) u b)
  (h : ∀ K ⊆ (X.attempts n).toFinset, ∀ M, Blank Z (itemsOf X n) M → ∀ u b, S u b → Unoffered key n (outOf u.1) →
    Ends U w Q key g t (fun r u _ => (∃ j ∈ X.crew n ∩ C, r.1 = some (j, flag)) ∧ P r.2 u) (Knit.run Z n K M) u b)
include m ok stays h
/-- A batch up to the order on the set `K`, which ends in an event. The orders before it keep `S`. -/
theorem prepare_ends (hN : Blank Z ∅ N) (A : Mat) (a : ℕ) {u b} (s : S u b) (k : Laid key ∅ (outOf u.1) ∧ u.1.1.1.1.stage = fun _ _ => .fresh) :
    Ends U w Q key g t (fun r u _ => (∃ j ∈ X.crew n ∩ C, r.1 = .error (if flag then { named := {j} } else { late := {j} })) ∧ P r.2 u)
      ((Firm.prepare A n a).run.serve (network Z) N) u b := by
  have all : ∀ y ∈ X.items n, y ∈ itemsOf X n := fun _ => .inr
  refine ends_order ((stock_goes m (ok.items n).1 (D := ∅) (by simp) hN u b k).and (stays _ N u b (.inl rfl) s)) fun r₁ u₁ b₁ ⟨⟨n₁, k₁⟩, s₁⟩ => ?_
  refine ends_work (mid := fun r u b => r = (.ok (), r₁.2) ∧ u = u₁ ∧ b = b₁) (ends_order (mid := fun r u b => r = (none, r₁.2) ∧ u = u₁ ∧ b = b₁) ?_ ?_) ?_
    fun _ _ _ _ e => nomatch congrArg (·.1) e.1
  · rw [Knit.network, m.settle, pure_bind]
    dsimp only
    rw [if_neg (by simp)]
    exact ends_pure ⟨rfl, rfl, rfl⟩
  · exact fun r _ _ e => by rw [e.1]; exact ends_pure ⟨rfl, e.2⟩
  rintro _ M _ _ ⟨e, rfl, rfl⟩
  obtain rfl : M = r₁.2 := congrArg (·.2) e
  refine ends_work (mid := fun r u b => (∃ x, r.1 = .ok x) ∧ (Blank Z (itemsOf X n) r.2 ∧ Laid key (itemsOf X n) (outOf u.1) ∧
      ∀ j ∈ X.crew n \ C, u.1.1.1.1.stage j n = .locked) ∧ S u b)
    (ends_order ((lock_goes m all n₁ _ _ k₁).and (stays _ _ _ _ (.inr (.inl rfl)) s₁)) fun r _ _ e => ?_) (fun _ M u₂ b₂ ⟨_, ⟨n₂, k₂⟩, s₂⟩ => ?_) fun _ _ _ _ e => e.1.elim nofun
  · have none' : ¬ (Event.all { late := {j ∈ X.crew n | r.1 j = none} } : Finset p.Party).Nonempty := fun ⟨j, hj⟩ => by
      simp only [Event.all, empty_union, mem_filter] at hj
      exact e.1.1 j hj.1 hj.2
    rw [raise, if_neg none']
    exact ends_pure ⟨⟨_, rfl⟩, e.1.2, e.2⟩
  refine ends_order ((ready_goes m all _ _ k₂).and (stays _ _ _ _ (.inr (.inr rfl)) s₂)) fun r₃ u₃ b₃ ⟨⟨e₃, k₃⟩, s₃⟩ => ?_
  rw [e₃]
  refine ends_work (mid := fun r u b => (∃ K ⊆ (X.attempts n).toFinset, r = (.ok K, M)) ∧ u = u₃ ∧ b = b₃) ?_ ?_
    fun _ _ _ _ e => e.1.elim fun _ c => nomatch congrArg (·.1) c.2
  · refine ends_map (f := fun K => (Except.ok K, M)) (ends_sample.mono fun K _ _ e => ⟨⟨K, ?_, rfl⟩, e.2⟩)
    have := e.1
    unfold subsets at this
    split at this
    · exact (mem_powersetCard.1 ((PMF.mem_support_uniformOfFinset_iff ..).1 this)).1
    · rw [(PMF.mem_support_pure_iff ..).1 this]; exact empty_subset _
  rintro K M' _ _ ⟨⟨_, sub, e⟩, rfl, rfl⟩
  cases e
  refine ends_work (mid := fun r u _ => (∃ j ∈ X.crew n ∩ C, r.1 = .error (if flag then { named := {j} } else { late := {j} })) ∧ P r.2 u)
    (ends_order (h K sub M n₂ _ _ s₃ k₃) fun r _ _ ⟨⟨j, hj, e⟩, k⟩ => ?_) (fun _ _ _ _ e => e.1.elim fun _ c => nomatch c.2)
    fun _ _ _ _ ⟨⟨j, hj, e⟩, k⟩ => ⟨⟨j, hj, by cases e; rfl⟩, k⟩
  rw [e]
  exact ends_pure ⟨⟨j, hj, rfl⟩, k⟩
/-- The first step of the coordinator and the cheaters together. -/
theorem together_ends (hk : KeyTest key.2) {next : Books p → Turn p} {a : ℕ} (e : next {} = .batch n a) (adm : Books.Admits {} X Q (.batch n a)) {b : Keys J.Y}
    (start : Ends U w Q key g t (fun _ => S) (network Z (.inr .key) { own := Z.start }) (State.first J C) b) :
    Ends U w Q key g t (fun r u _ => (∃ j ∈ X.crew n ∩ C, r.1.batches = [(n, .inl (if flag then { named := {j} } else { late := {j} }))]) ∧ P r.2 u)
      (together Z Q next 1) (State.first J C) b := by
  rw [Knit.together, coordinator, serve_seq, Firm.order, serve_call]
  refine ends_then ((key_goes m hk ⟨rfl, id⟩ _ b rfl).and start) fun r u b ⟨⟨e₁, n₁, k⟩, s⟩ => ?_
  rw [e₁, Option.elim_some, session, e, if_pos adm, serve_seq]
  dsimp only
  rw [serve_map]
  refine ends_seq (ends_map ((prepare_ends m ok stays h n₁ _ a s k).mono ?_))
  rintro r _ _ ⟨⟨j, hj, e⟩, c⟩
  exact ends_pure ⟨⟨j, hj, by rw [e]; rfl⟩, c⟩
end Step
/-- The same, for an order on `K` that is played on the game below alone. -/
theorem together_goes (m : Meek Z n) (ok : X.Ok ε) (hk : KeyTest key.2) {next : Books p → Turn p} {a : ℕ} (e : next {} = .batch n a) (adm : Books.Admits {} X Q (.batch n a))
    {flag : Bool} (h : ∀ K ⊆ (X.attempts n).toFinset, ∀ M μ, Goes U w Q key g t (Run.Prepared key n μ) (Knit.run Z n K M) fun r v =>
      (∃ j ∈ X.crew n ∩ C, r.1 = some (j, flag)) ∧ r.2.off = M.off ∪ X.crew n ∩ C ∧ (r.2.stalled ↔ M.stalled) ∧ ¬ v.1.2.2) (b : Keys J.Y) :
    Ends U w Q key g t (fun r u _ => (∃ j ∈ X.crew n ∩ C, r.1.batches = [(n, .inl (if flag then { named := {j} } else { late := {j} }))]) ∧
      n ∈ r.2.begun ∧ r.2.off = X.crew n ∩ C ∧ ¬ r.2.stalled ∧ ¬ u.1.1.2.2) (together Z Q next 1) (State.first J C) b := by
  refine together_ends (S := fun _ _ => True) (P := fun M u => n ∈ M.begun ∧ M.off = X.crew n ∩ C ∧ ¬ M.stalled ∧ ¬ u.1.1.2.2) m ok (fun _ _ _ _ _ _ _ _ => trivial)
    (fun K sub M bM u b _ k => ((from_unoffered (m.offer M) (h K sub M) u b k).and (ends_leaves run_begun u b)).mono fun _ _ _ c =>
      ⟨c.1.1, c.2, ?_, fun s => bM.2.2 (c.1.2.2.1.1 s), c.1.2.2.2⟩) hk e adm fun _ _ => trivial
  rw [c.1.2.1, bM.2.1, empty_union]
/-- The orders of the coordinator from the key up to the order on `K`, carried out by the network. -/
def leadUp (Z : J.Cheats C) (n : Name) : J.Player C (J.Net Z.σ) := do
  let (_, N) ← network Z (.inr .key) { own := Z.start }
  let (_, N) ← network Z (.inr (.make n)) N
  let (_, N) ← network Z (.inr (.settle n none)) N
  let (_, N) ← network Z (.inr (.round (X.crew n) (.lock n))) N
  Prod.snd <$> network Z (.inr (.notice (X.crew n) (.ready n))) N
/-- These orders end in the state before the offer. -/
theorem leadUp_goes (m : Meek Z n) (ok : X.Ok ε) (hk : KeyTest key.2) :
    Goes U w Q key g t (· = Run.World.first J.R C) (leadUp Z n) fun M v => Blank Z (itemsOf X n) M ∧ Unoffered key n v := by
  have all : ∀ y ∈ X.items n, y ∈ itemsOf X n := fun _ => .inr
  refine Goes.bind (key_goes m hk ⟨rfl, id⟩) fun r₀ => Goes.fact fun v₀ ⟨_, b₀, k₀⟩ => Goes.bind
    ((stock_goes m (ok.items n).1 (D := ∅) (by simp) (s := (fun _ => default, r₀.2)) b₀).mono (fun _ e => e ▸ k₀) fun _ _ => id) fun r₁ => Goes.fact fun v₁ ⟨b₁, k₁⟩ => ?_
  dsimp only
  rw [Knit.network, m.settle, pure_bind]
  dsimp only
  rw [if_neg (by simp), pure_bind]
  refine Goes.bind ((lock_goes m all b₁).mono (fun _ e => e ▸ k₁) fun _ _ => id) fun r₂ => Goes.fact fun v₂ ⟨_, b₂, k₂⟩ => ?_
  exact Goes.map ((ready_goes m all).mono (fun _ e => e ▸ k₂) fun _ _ e => ⟨e.1 ▸ b₂, e.2⟩)
/-- These orders, and then the order on `K`. -/
theorem from_key (m : Meek Z n) (ok : X.Ok ε) (hk : KeyTest key.2) {P} (h : ∀ M, Blank Z (itemsOf X n) M → ∀ μ, Goes U w Q key g t (Run.Prepared key n μ) (Knit.run Z n K M) P) (b : Keys J.Y) :
    Ends U w Q key g t (fun a u _ => P a (outOf u.1)) (leadUp Z n >>= network Z (.inr (.settle n (some K)))) (State.first J C) b :=
  Goes.bind (leadUp_goes m ok hk) (fun M => Goes.fact fun _ e => (from_unoffered (m.offer M) (h M e.1)).mono (fun _ c => c ▸ e.2) fun _ _ => id) _ b rfl
theorem meek_mute : Meek (rooted (mute J C)) n := by constructor <;> intros <;> rfl
theorem meek_liar (h : J.R.Dg) : Meek (rooted (liar C h)) n := by constructor <;> intros <;> rfl
theorem meek_fellow : Meek (rooted (Fellow.fellow J C U)) n := by constructor <;> intros <;> rfl
end Clerk
open Clerk Fellow
variable (fine : X.Fine C U.1 ε) (hk : KeyTest key.2) (some' : (X.crew n ∩ C).Nonempty) {next : Books p → Turn p} {a : ℕ} (first : next {} = .batch n a)
  (admits : Books.Admits {} X Q (.batch n a)) (w : Hid J C) (g : Fns J C) (t : J.Streams C) (b : Keys J.Y)

include fine hk some' first admits in
/-- **The coordinator reaches the run and counts a silent cheater as late.** The rule names first a batch with a corrupt preparer, and the empty books admit it. The cheaters name zeros,
give a root at the lock and then answer nothing. After one step the run on the batch has begun, and the books hold the batch with an event on one late cheater. Just the corrupt
preparers are noted, there is no stall, and the run is not broken. -/
theorem joined_together_late : ∀ y ∈ (Bench.run U w Q key g t (together (rooted (mute J C)) Q next 1) (State.first J C) b).support,
    (∃ j ∈ X.crew n ∩ C, y.1.1.1.batches = [(n, .inl { late := {j} })]) ∧ n ∈ y.1.1.2.begun ∧ y.1.1.2.off = X.crew n ∩ C ∧ ¬ y.1.1.2.stalled ∧ ¬ y.1.2.1.1.2.2 := fun y hy => by
  obtain ⟨a, c⟩ := together_goes (flag := false) meek_mute fine.ok hk first admits (fun _ _ M _ => by rw [run_rooted]; exact silent_goes some') b y hy
  exact ⟨a, c⟩
include fine hk some' first admits in
/-- **The coordinator reaches the run and names a cheater whose reveal is false.** The batch has no fold. The cheaters name zeros, give a root at the lock, send zeros in the run, commit to a
digest that their reveal does not open, and reveal. After one step the run has begun, and the books hold the batch with an event on one named cheater. Just the corrupt preparers are
noted, there is no stall, and the run is not broken. -/
theorem joined_together_names (flat : J.R.blocks n = none) (h : J.R.Dg) (off : Unopened w g h) :
    ∀ y ∈ (Bench.run U w Q key g t (together (rooted (liar C h)) Q next 1) (State.first J C) b).support,
      (∃ j ∈ X.crew n ∩ C, y.1.1.1.batches = [(n, .inl { named := {j} })]) ∧ n ∈ y.1.1.2.begun ∧ y.1.1.2.off = X.crew n ∩ C ∧ ¬ y.1.1.2.stalled ∧ ¬ y.1.2.1.1.2.2 := fun y hy => by
  obtain ⟨a, c⟩ := together_goes (flag := true) (meek_liar h) fine.ok hk first admits (fun _ sub M _ => by rw [run_rooted]; exact lie_goes some' off flat sub) b y hy
  exact ⟨a, c⟩
include fine hk in
/-- **The order on `K` makes its own offer and passes beside cheaters.** The network carries out the orders of the coordinator from the key up to *ready*, on a batch with no fold, which all
holders prepare. The cheaters name zeros, give a root at the lock and send what their zeros give. The order on a set `K` of attempts then reports no event and notes nobody, the run has
begun and is not broken, and all honest preparers have passed with `K`. -/
theorem joined_passes_from_key (ok : J.R.Ok) (flat : J.R.blocks n = none) (sub : K ⊆ (X.attempts n).toFinset) (Q : ℕ) : let Z := rooted (fellow J C U)
    ∀ y ∈ (Bench.run U w Q key g t (leadUp Z n >>= network Z (.inr (.settle n (some K)))) (State.first J C) b).support, let F := y.1.2.1.1.1.1
      y.1.1.1 = none ∧ n ∈ y.1.1.2.begun ∧ y.1.1.2.off = ∅ ∧ ¬ y.1.1.2.stalled ∧ ¬ y.1.2.1.1.2.2 ∧ F.chosen n = some K ∧ ∀ j ∈ X.crew n \ C, F.stage j n = .passed := fun y hy => by
  obtain ⟨a, a', c, d, h⟩ := from_key (P := fun r v => r.1 = none ∧ n ∈ r.2.begun ∧ r.2.off = ∅ ∧ ¬ r.2.stalled ∧ Run.Passed n (fun _ => K) (X.crew n \ C) v) meek_fellow fine.ok hk
    (fun M e μ => by
      rw [run_rooted]
      refine (beside_goes fine ok flat sub).mono (fun _ => id) ?_
      rintro _ _ ⟨⟨s, rfl⟩, c⟩
      exact ⟨rfl, Set.mem_insert .., e.2.1, e.2.2, c⟩) b y hy
  obtain ⟨j₀, h₀⟩ := card_pos.1 (show 0 < #(X.crew n \ C) by
    have := Passes.wide fine.ok U.2 (b := n); have := le_card_sdiff C (X.crew n); have := card_le_card fine.sub; have := fine.card; omega)
  obtain ⟨K₁, e⟩ := Option.ne_none_iff_exists'.1 (h.done j₀ h₀).1
  obtain ⟨_, -, rfl⟩ := h.first K₁ e
  exact ⟨a, a', c, d, fun c => (h.broken.1 c).elim fun _ x => x.2 e, e, fun j hj => (h.done j hj).2 e⟩
/-- **The premises of these runs are met** among 4 holders with one cheater and a stock key, for each scheme and length of digests, under the rule of the witnesses and each cap of 36 attempts or more,
with the joined account on some bundles with a reader and caps of five levels. -/
theorem joined_together_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (key : Key), p.N = 4 ∧ p.f = 1 ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧
    ∀ (Γ : Scheme) (d : ℕ), ∃ (C : Finset p.Party) (U : Sets p.Party p.f) (J : X.Knit) (r : J.Reader) (n : Name), KnitFits J r.bundles C U Γ d ∧ J.R.blocks n = none ∧ X.crew n = univ ∧ #C = 1 ∧
      (X.attempts n).length = 36 ∧ (∀ k ≥ 1, ∀ msg, rule X k msg {} = .batch n 1) ∧ (∀ Q ≥ 36, Books.Admits {} X Q (.batch n 1)) ∧
      (1 < Fintype.card J.R.Dg → ∃ (g : Fns J C) (h : J.R.Dg), ∀ w, Unopened w g h) := by
  obtain ⟨p, d, X, _, _, e, h, all⟩ := knit_met _ List.mem_cons_self
  simp only [Prod.mk.injEq] at e
  obtain ⟨s, hs, hk, -⟩ := MoulinTables.Witness.stock_key
  refine ⟨p, X, ‹_›, ‹_›, (0, s), e.1, e.2.1, hs, hk, fun Γ d => ?_⟩
  have whole : #(univ : Finset p.Party) = 4 := by simp [e.1]
  have active : ({} : Books p).active = univ := by simp [Books.active]
  have hn : X.crew (Rows.fresh X {}) = univ := active ▸ (Rows.fresh_mem h.laid (by rw [active, h.ok.holders.2.1]; omega)).2
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset p.Party)) (n := 1) (by omega)
  obtain ⟨U, J₀, most, all⟩ := all Γ d C (by omega)
  have fits := all (fun _ => singles J₀) fun _ => by rw [(singles_cover h.ok).2.2.2, most]
  let J : X.Knit := ⟨J₀, Joint.joinedRun fun _ => singles J₀⟩
  have len : (X.attempts (Rows.fresh X {})).length = 36 := by simp [h.laid.attempts]
  refine ⟨C, U, J, singleReader h.ok fits.ok.course rfl, _, fits, by rw [fits.run.folds, if_neg (by rw [hn]; omega)], hn, hC, len,
    fun k k1 msg => if_neg fun c => by have := c.1; simp [Rows.serving] at this; omega,
    fun Q hQ => ⟨by simp, by rw [active]; exact subset_univ _, by omega, by rw [len]; exact (zero_add _).trans_le hQ⟩, fun two => ?_⟩
  obtain ⟨a, b, ne⟩ := Fintype.exists_pair_of_one_lt_card two
  let g₀ : Fns J C := fun z => (Knitting.laws J C (fun _ => unif Out, fun _ => .pure 0) z).support_nonempty.some
  exact ⟨fun | .inl (.inr (.inr _)) => a | z => g₀ z, b, fun _ _ _ => ne⟩

end RobustTables.Witness.Knitted
