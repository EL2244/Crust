import RobustTables.Proof.Run.World

/-! # The run for `u`: the steps of the proof, as claims -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

/-! ## What holds in the inner game while no two calls of the chain have given one digest -/
/-- The table leads from a name of the batch to this view. -/
def Reach (P : Pub Y C) (b : Name) (u : Y.Sight) : Prop := ∃ x, Proof.Chain.Leads P.ch (b, x) u.name u.last u.said
def Pub.Clean (P : Pub Y C) : Prop := Proof.Chain.Clean P.ch
def Priv.Foul (S : Priv Y C) : Prop := S.wl.foul ∨ S.tl.foul
/-- A pass on a false `e_u`, or two passes of a batch with different sets. -/
def Pub.Broken (P : Pub Y C) : Prop := ∃ b u, (b, u) ∈ P.passes ∧
  ((∃ G, P.ground b = some G ∧ ∃ a ∈ X.attempts b, u.first.1 a ≠ reply G.under a) ∨ ∃ u', (b, u') ∈ P.passes ∧ u'.first.2 ≠ u.first.2)
section
variable (U : Sets p.Party p.f) (val : Under → Under) (P : Pub Y C) (S : Priv Y C)
/-- The table holds a whole view with a false `e_u` on which all tested wires are zero. -/
def Fooled : Prop := ∃ b u G, P.ground b = some G ∧ Reach P b u ∧ u.said.length = Sight.rounds Y b ∧
  (∃ a ∈ X.attempts b, u.first.1 a ≠ reply (val G.under) a) ∧ wires u (val G.under) (S.masks b) b = 0
structure Good : Prop where
  names : ∀ b x, P.ch (.name (b, x)) ≠ none → P.offers b ≠ none
  offers : ∀ b, P.offers b ≠ none → P.known ≠ none
  runs : ∀ j b u ph, P.runs j b = some (u, ph) → j ∈ X.crew b \ C ∧ P.offers b ≠ none ∧ Reach P b u ∧ u.said.length ≤ Sight.rounds Y b ∧
    (ph = .talking → u.said.length < Sight.rounds Y b ∧ Fair u b) ∧
    (ph = .committed → u.said.length = Sight.rounds Y b ∧ Fair u b ∧ P.cs.seat u.last j ≠ none)
  sent : ∀ g l y, S.wl.sent g l = some y → ∃ b u G, P.ground b = some G ∧ Reach P b u ∧ u.label = g ∧ u.said.length < Sight.rounds Y b ∧ Fair u b ∧
    y.1 = u.frame b ∧ y.2.1 = (u.sending C U.1 (S.fill val b G) b l).t ∧ ∃ u' ph, P.runs l b = some (u', ph) ∧ Before u u'
  earlier : ∀ j b u' ph u, P.runs j b = some (u', ph) → Reach P b u → Before u u' → (u.said.length < u'.said.length ∨ ph = .talking) →
    S.wl.sent u.label j ≠ none
  made : ∀ κ l y, S.tl.made κ l = some y → ∃ b u G ph, P.ground b = some G ∧ P.runs l b = some (u, ph) ∧ ph ≠ .talking ∧ u.last = κ ∧
    u.said.length = Sight.rounds Y b ∧ Fair u b ∧ y.1 = tallyFrame C b u ∧ y.2.1 = u.entering C (S.fill val b G) b l U
  seats : ∀ κ l, (P.cs.seat κ l).map (fun x => (x.frame, x.m)) = (S.tl.made κ l).map fun y => (y.1, y.2.2)
  shut : (∀ g, S.tl.shown g = none) ∧ ∀ g, ¬ P.cs.freed g
  tight : ∀ κ, P.cs.tight κ → ∃ b u G, P.ground b = some G ∧ Reach P b u ∧ u.last = κ ∧ wires u (val G.under) (S.masks b) b = 0
  passes : ∀ b u, (b, u) ∈ P.passes → ∃ G, P.ground b = some G ∧ Reach P b u ∧ u.said.length = Sight.rounds Y b ∧
    wires u (val G.under) (S.masks b) b = 0 ∧ ∀ l ∈ X.crew b \ C, ∃ ph, ph ≠ .talking ∧ P.runs l b = some (u, ph)
  fair : ¬ S.Foul
end

/-! ## The simulated tools beside any host -/
variable (Y C) in
/-- The two tables and the state of the simulated tools. -/
structure Tools where
  ch : ChainTab Y := fun _ => none
  hs : HashTab Y C := fun _ => none
  wl : (Y.words C).Log := .start _
  cs : Seats Y C := .start _
  tl : (Y.tallying C).Log := .start
def Tools.Foul (τ : Tools Y C) : Prop := τ.wl.foul ∨ τ.tl.foul
section
variable {Q β : Type} {A : Q → Type}
def machine (g : (z : Q) → β → PMF (A z × β)) :
    (z : (Q ⊕ Y.Extra C) ⊕ Y.Tool C) → β × Tools Y C → PMF (Two (Two A Extra.Val) Tool.Reply z × β × Tools Y C)
  | .inl (.inl z), s => (g z s.1).map fun r => (r.1, r.2, s.2)
  | .inl (.inr (.inl z)), s => (chainRo z s.2.ch).map fun r => (r.1, s.1, { s.2 with ch := r.2 })
  | .inl (.inr (.inr z)), s => (hashRo z s.2.hs).map fun r => (r.1, s.1, { s.2 with hs := r.2 })
  | .inr (.inl c), s => (Wording.ideal c s.2.wl).map fun r => (r.1, s.1, { s.2 with wl := r.2 })
  | .inr (.inr x), s => (lawWith hashRo
      (Tallying.steps Tallying.ideal (fun L κ j a d => L.Others κ a.P j ∧ (L.goal κ a d).Tight a.rings) True x (s.2.cs, s.2.tl)) s.2.hs).map
        fun r => (r.1.1, s.1, { s.2 with cs := r.1.2.1, tl := r.1.2.2, hs := r.2 })
/-- The counts of a tally, for code over the tools. -/
def Counted {α : Type} (B : Y.Over C Q A α) (n : Committing.Counts) : Prop :=
  Law.Calls (fun | .inl (.inr (.inr (.commit ..))) | .inr (.inr (.hash (.commit ..))) => true | _ => false) B n.leaves ∧
  Law.Calls (fun | .inl (.inr (.inr (.root ..))) | .inr (.inr (.hash (.root ..))) => true | _ => false) B n.tops ∧
  Law.Calls (fun | .inr (.inr (.commit ..)) => true | _ => false) B n.commits ∧ Law.Calls (fun | .inr (.inr (.root ..)) => true | _ => false) B n.roots ∧
  Law.Calls (fun | .inr (.inr (.list ..)) => true | _ => false) B n.lists
end

/-! ## All else, as a caller of the inner game -/
/-- What answers all oracles of the holders. -/
abbrev Base (X : Firm p) (β : Type) := (z : Oracle X) → β → PMF (Oracle.Val z × β)
section
variable {β : Type} (U : Sets p.Party p.f) (N : ℕ) (key : Key) (g : Base X β)
def outer : (x : Y.Calls C) → (X.State × β) × Prop → Caller Y C (x.Reply × (X.State × β) × Prop) :=
  let play (x : X.Move) (s : X.State × β) : Caller Y C (x.Reply × X.State × β) :=
    (fun r => (r.1.1, r.1.2, r.2)) <$> sample (lawWith g (move C U.1 N key x s.1) s.2)
  fun
  | .inl z, s => (fun r => (r.1, (s.1.1, r.2), s.2)) <$> sample (g (.inl (.inl (.inl z))) s.1.2)
  | .inr (.inl x), s => (fun r => (r.1, r.2, s.2)) <$> moved Y play x s.1
  | .inr (.inr x), (s, broken) => do
    let r : x.Reply × Passed Y ← call (R := Ask.Ans) ⟨s.1.1, trueUnder key s.1.2.2, x⟩
    r.2.elim (pure (r.1, s, broken)) fun y => (fun t => (r.1, t.2, broken ∨ Breaks s.1 y.2.1 y.2.2)) <$> play (.pass y.1 y.2.1 y.2.2.first.2) s
/-- The adversary with the holders, the oracles and the vault. -/
def caller {α : Type} (P : Y.Player C α) (t : β) : Caller Y C (α × (X.State × β) × Prop) := P.serve (outer U N key g) ((({}, {}, {}), t), False)
end
/-- The calls that may call the chain. -/
def Ask.Chains (c : Ask Y C) : Bool := match c.x with | .ask (.inl _) | .start .. | .reply .. => true | _ => false
/-- The record that the simulator keeps of a state. -/
def noteOf (s : X.State) : Notebook X :=
  ⟨{ s.1 with formed := 0, summed := ∅, told := fun _ => ∅ }, s.2.1.desk.book.made, s.2.1.desk.book.key ≠ none, fun a => (s.2.2.nonces a).reply⟩
/-- What all moves keep. -/
structure Kept (C : Finset p.Party) (key : Key) (s : X.State) : Prop where
  reply : ∀ a, (s.2.2.nonces a).reply = reply (trueUnder key s.2.2) a
  named : ∀ y, s.1.names (some y) ≠ none → y ∈ s.2.1.desk.book.made
  crew : ∀ j b, s.1.stage j b = .locked ∨ s.1.stage j b = .ready → j ∈ X.crew b \ C
/-- What a move leaves standing. -/
structure Stays (x : X.Move) (s s' : X.State) : Prop where
  names : ∀ y m, s.1.names y = some m → s'.1.names y = some m
  nonces : ∀ a, .attempt a ∈ s.2.1.desk.book.made → s'.2.2.nonces a = s.2.2.nonces a
  chosen : s'.1.chosen = s.1.chosen ∨ ∃ j b K, x = .pass j b K ∧ s'.1.chosen = update s.1.chosen b (some K)

/-! ## The claims -/
variable (Y C) (U : Sets p.Party p.f)
/-- The premises. -/
structure Fit : Prop where (fine : ∃ ε, X.Fine C U.1 ε) (ok : Y.Ok) (least : 0 < Y.least)

/-- Messages and entries read the values and names of the attempts of their batch only. -/
def Reads : Prop := ∀ (G G' : Y.Ground) (b : Name) (j : p.Party) (u : Y.Sight),
  (∀ a ∈ X.attempts b, G.under.x a = G'.under.x a ∧ G.under.r a = G'.under.r a ∧ G.named a = G'.named a) → G.under.s = G'.under.s →
  G.known = G'.known → G.offer = G'.offer → G.masks = G'.masks →
  u.sending C U.1 G b j = u.sending C U.1 G' b j ∧ u.entering C G b j U = u.entering C G' b j U
/-- The terms of a member of `C⁺` read named points only. -/
def Named : Prop := ∀ (G : Y.Ground) (v : Under) (μ : Y.Masks) (b : Name) (u : Y.Sight), ∀ j ∈ U.1,
  u.sending C U.1 { G with under := v, masks := μ } b j = u.sending C U.1 (plain G) b j ∧
  u.entering C { G with under := v, masks := μ } b j U = u.entering C (plain G) b j U
/-- What the terms of all preparers decode or add to. -/
def Sums : Prop := Fit Y C U → ∀ (G : Y.Ground) (b : Name) (u : Y.Sight),
  (∀ x, (u.frame b (.inl x)).P ≠ ∅ → ∀ s ∈ Y.zone b,
    Y.slots₁.decode (X.crew b) (fun j => (u.sending C U.1 G b j).t (.inl x)) s = slotted Y (reply G.under) b x s) ∧
  (∀ m, (u.frame b (.inr (.inl m))).P ≠ ∅ →
    ∑ j ∈ X.crew b, (u.sending C U.1 G b j).t (.inr (.inl m)) = maskAt (opens u G.under G.masks b) (u.said.length - 1) m) ∧
  ∀ s, (u.frame b (.inr (.inr s))).P ≠ ∅ → ∑ j ∈ X.crew b, (u.sending C U.1 G b j).t (.inr (.inr s)) = (opens u G.under G.masks b).2 s
/-- The factors of the honest preparers add to the tested wires, and the known parts of all entries add to a member of their ideal. -/
def Tallied : Prop := Fit Y C U → ∀ (G : Y.Ground) (b : Name) (u : Y.Sight),
  (∀ i, ∑ j ∈ X.crew b \ C, (u.entering C G b j U).e () i = wires u G.under G.masks b i) ∧
  ∑ j ∈ X.crew b, (u.entering C G b j U).t () ∈ Ideal.span (Set.range (wires u G.under G.masks b))
/-- The ideal of the tested wires follows from the true `e_u` and the values that were shown. -/
def Spanned : Prop := Fit Y C U → ∀ (u : Y.Sight) (v : Under) (μ o : Y.Masks) (b : Name),
  (Y.blocks b ≠ none → (∀ n < (levels Y b).length, part Y (some n) o = part Y (some n) (opens u v μ b)) ∧ part Y none o = part Y none (opens u v μ b)) →
  Ideal.span (Set.range (wires u v μ b)) = Ideal.span (Set.range (gens u b (reply v) o))
/-- What a round shows reads the replies before it, its own masks and those of Open, and its own masks hide it. -/
def Masked : Prop := Fit Y C U → ∀ (u : Y.Sight) (v : Under) (b : Name), u.said ≠ [] → u.said.length < Sight.rounds Y b →
  (∀ u' μ, Before u u' → part Y (cell u b) (opens u v μ b) = part Y (cell u b) (opens u' v μ b)) ∧
  (∀ μ μ', part Y (cell u b) μ = part Y (cell u b) μ' → part Y none μ = part Y none μ' →
    part Y (cell u b) (opens u v μ b) = part Y (cell u b) (opens u v μ' b)) ∧
  (Fair u b → Hides (part Y) (cell u b) fun μ => opens u v μ b)
/-- Masks that serve once give uniform values. -/
def Cells : Prop := ∀ (B K D M : Type) [AddCommGroup M] [Fintype M] (part : K → M →+ M) (fn : D → M → M),
  (∀ k δ, part k (part k δ) = part k δ) → (∀ k k' δ, k ≠ k' → part k (part k' δ) = 0) → ∀ (α : Type) (x : Prog (Cell B K D) (Cell.Val M) α),
  (lawWith (eager part fn) x (0, ∅)).map Prod.fst = (lawWith (late part) x ()).map Prod.fst
/-- The table of the chain grows, and each step keeps the invariant if the table stays clean. -/
def GoodStep : Prop := Fit Y C U → ∀ (val : Under → Under), Good U val ({} : Pub Y C) {} ∧ ∀ (c : Ask Y C) (s : Pub Y C × Priv Y C),
  ∀ r ∈ (world U val c s).support, (r.2.1.Clean → s.1.Clean) ∧ (Good U val s.1 s.2 → r.2.1.Clean → Good U val r.2.1 r.2.2)
/-- A broken run needs a lucky view. -/
def BrokenFooled : Prop := Fit Y C U → ∀ (P : Pub Y C) (S : Priv Y C), Good U id P S → P.Broken → Fooled id P S
/-- Collisions and lucky views are rare. -/
def Rare : Prop := Fit Y C U → ∀ (val : Under → Under) (α : Type) (A : Caller Y C α) (n : ℕ), Law.Calls Ask.Chains A n →
  mean (lawWith (world U val) A ({}, {})) (fun r => ind (¬ r.2.1.Clean ∨ Fooled val r.2.1 r.2.2)) ≤
    n * (14 / Y.least) + 2 * n ^ 2 / Fintype.card Y.Dg
/-- While the table is clean, the simulated tools read opened values only. -/
def Bared : Prop := Fit Y C U → ∀ (val : Under → Under), (∀ v, reply (val v) = reply v) → ∀ (α : Type) (A : Caller Y C α) (F : α → ℝ≥0∞),
  mean (lawWith (world U val) A ({}, {})) (fun r => if r.2.1.Clean then F r.1 else 0) =
    mean (lawWith (bareWorld U val) A ({}, {}, 0, ∅)) fun r => if r.2.1.Clean then F r.1 else 0
/-- **The inner game.** -/
def Inner : Prop := Fit Y C U → ∀ (α : Type) (A : Caller Y C α) (n : ℕ) (F : α → ℝ≥0∞), Law.Calls Ask.Chains A n → (∀ a, F a ≤ 1) →
  mean (lawWith (world U id) A ({}, {})) (fun r => if r.2.2.Foul ∨ r.2.1.Broken then 1 else F r.1) ≤
    mean (lawWith (world U blank) A ({}, {})) (fun r => F r.1) + (n * (14 / Y.least) + 2 * n ^ 2 / Fintype.card Y.Dg)
/-- From the true tools to their simulations, beside any host. -/
def ToolsHop : Prop := Fit Y C U → ∀ (Q β α : Type) (A : Q → Type) (g : (z : Q) → β → PMF (A z × β)) (B : Y.Over C Q A α) (t₀ : β)
  (n : Committing.Counts) (F : α × β → ℝ≥0∞), Counted B n → (∀ a, F a ≤ 1) →
  mean ((wordStreams (Y.words C)).bind fun w => (tallyStreams (Y.tallying C)).bind fun t => lawWith g (tooled (trueTools w t) (.start _, ()) B) t₀) F ≤
    mean (lawWith (machine g) B (t₀, {})) (fun r => if r.2.2.Foul then 1 else F (r.1, r.2.1)) + (Y.tallying C).commits.bound n
/-- The simulated tools are this host. -/
def DrawnLaw : Prop := ∀ (Q β α : Type) (A : Q → Type) (g : (z : Q) → β → PMF (A z × β)) (B : Y.Over C Q A α) (t₀ : β),
  lawWith g (tooled drawnTools (.start _, .start _, .start) B) t₀ = (lawWith (machine g) B (t₀, {})).map fun r => (r.1, r.2.1)
/-- The counts of all programs in the proof. -/
def Counts : Prop := ∀ (β α : Type) (N : ℕ) (key : Key) (g : Base X β) (P : Y.Player C α) (t : β) (h h' m : ℕ), P.Calls h h' m →
  (unrun U P).Calls h h' m ∧ Law.Calls Ask.Chains (caller U N key g P t) (h' + m) ∧
  Counted (P.serve (host U N key) (({}, {}, {}), {}, False)) ⟨h', h', m, m, m⟩
variable (X) in
/-- The record of the simulator follows the state of the holders. -/
def Noted : Prop := ∀ (β : Type) (g : Base X β) (C' : Finset p.Party) (N : ℕ) (key : Key), Kept C key (({}, {}, {}) : X.State) ∧
  ∀ (x : X.Move) (s : X.State) (t : β), Kept C key s → ∀ r ∈ (lawWith g (move C C' N key x s) t).support,
    Kept C key r.1.2 ∧ Stays x s r.1.2 ∧ noteOf r.1.2 = (noteOf s).after x r.1.1
/-- The game with true values and simulated tools is the inner game of its caller. -/
def FoldTrue : Prop := ∀ (β α : Type) (N : ℕ) (key : Key) (g : Base X β) (P : Y.Player C α) (t : β) (F : α × X.State × β → ℝ≥0∞), (∀ a, F a ≤ 1) →
  mean (lawWith (machine g) (P.serve (host U N key) (({}, {}, {}), {}, False)) (t, {}))
      (fun r => if r.2.2.Foul ∨ r.1.2.2.2 then 1 else F (r.1.1, r.1.2.1, r.2.1)) ≤
    mean (lawWith (world U id) (caller U N key g P t) ({}, {})) fun r => if r.2.2.Foul ∨ r.2.1.Broken then 1 else F (r.1.1, r.1.2.1)
/-- The game of the simulator is the inner game of the same caller on the values of the simulator. -/
def FoldBlank : Prop := ∀ (β α : Type) (N : ℕ) (key : Key) (g : Base X β) (P : Y.Player C α) (t : β),
  (lawWith (world U blank) (caller U N key g P t) ({}, {})).map (fun r => (r.1.1, r.1.2.1)) =
    (lawWith g (played C U.1 N key (unrun U P)) t).map fun r => (r.1.1, r.1.2, r.2)

end RobustTables.Run
