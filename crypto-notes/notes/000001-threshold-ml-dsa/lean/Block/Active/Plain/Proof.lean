import Block.Active.Plain.Statement
import Block.Active.Proof.Game.Board
import Block.Plain.Proof.Engine
import MoulinUnaided.Refused.Engine.Mono
/-! # The line of a key stays on fit committees, on real messages -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.Active.Plain
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Block Block.Joined
open Common.Threshold.Refused.Proof
open MoulinUnaided (Octets)
open Block.Plain (Named Good target ideal_named kept)
open Block.Late (started_add noted_add corrupt_add)
set_option linter.unusedSectionVars false
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {ok : (x : Q) → R x → Prop} {ok' : (x : Q') → R' x → Prop} {P : α → Prop}
/-- The results meet `P` if all answers meet `ok`. -/
def Given (ok : (x : Q) → R x → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Given ok P (k b)
  | .ask x k => ∀ r, ok x r → Given ok P (k r)
theorem Given.bind {U : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Given ok P p) (k : ∀ a, P a → Given ok U (f a)) :
    Given ok U (p >>= f) := by
  induction p with
  | ret a => exact k a h
  | draw d _ ih => exact fun b => ih b (h b)
  | ask x _ ih => exact fun r q => ih r (h r q)
theorem Given.all (p : Prog Q R α) : Given ok (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw d _ ih => exact ih
  | ask x _ ih => exact fun r _ => ih r
theorem Given.via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, Given ok' (ok x) (g x)) {p : Prog Q R α} (h : Given ok P p) : Given ok' P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw d _ ih => exact fun b => ih b (h b)
  | ask x _ ih => exact (hg x).bind fun r q => ih r (h r q)
theorem Given.serve {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (hg : ∀ x s, Given ok' (fun r => ok x r.1) (g x s)) {p : Prog Q R α}
    (h : Given ok P p) (s) : Given ok' (fun r => P r.1) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw d _ ih => exact fun b => ih b (h b) s
  | ask x _ ih => exact (hg x s).bind fun r q => ih r.1 (h r.1 q) r.2
theorem Given.leaves {I : σ → Prop} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (hg : ∀ x s, I s → Leaves (fun r => ok x r.1 ∧ I r.2) (g x s))
    {p : Prog Q R α} (h : Given ok P p) (s) (i : I s) : Leaves (fun r => P r.1 ∧ I r.2) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact ⟨h, i⟩
  | draw d _ ih => exact fun b => ih b (h b) s i
  | ask x _ ih => exact Leaves.bind (hg x s i) fun r q => ih r.1 (h r.1 q.1) r.2 q.2
end
variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {α : Type}
/-- A fetch that gets an answer names a fit task. -/
def fits (C : Finset ℕ) : (y : Want Q T.engine) → Want.Ans Q T.engine y → Prop
  | .fetch _ t _, r => r.isSome → t.Fit (· ∈ C) | _, _ => True
def onCalls {O Y : Type} {RO : O → Type} {RY : Y → Type} (C : Finset ℕ) :
    (y : (O ⊕ Want Q T.engine) ⊕ Y) → Two (Two RO (Want.Ans Q T.engine)) RY y → Prop
  | .inl (.inr y), r => fits C y r | _, _ => True
def onWired {O Y : Type} {RO : O → Type} {RY : Y → Type} (C : Finset ℕ) :
    (y : O ⊕ Want Q T.engine ⊕ Y) → Two RO (Two (Want.Ans Q T.engine) RY) y → Prop
  | .inr (.inl y), r => fits C y r | _, _ => True
theorem passed {P : α → Prop} {q : Block.Party α} (h : Block.Plain.Under (· ∈ C) P q) : Given (onCalls C) P (q.via (pass Q T.engine)) := by
  induction q with
  | ret a => exact h
  | draw d _ ih => exact fun b => ih b (h b)
  | ask x _ ih =>
    rcases x with (x | _ | _ | _ | _) | x
    exacts [fun r _ => ih r (h r), ih _ (h _), fun r q => ih r (h r q), fun r _ => ih r (h r), ih _ (h _), fun r _ => ih r (h r)]
variable {aim : ℕ → Committee τ → Prop}
theorem stepped {i k x} {m : Block.Machine × Set ℕ} (h : Good (· ∈ C) aim m.1) (new : ∀ cmd, x = .inl cmd → ∀ c ∈ target cmd, aim k c) :
    Given (onCalls C) (fun r => Good (· ∈ C) aim r.2.1 ∧ ∀ y, .key y ∈ r.1.2 → ∃ c, aim k c ∧ Fit (· ∈ C) c) (stepping Q T.engine i k x m) := by
  unfold stepping
  split_ifs
  · exact ⟨h, nofun⟩
  refine (Given.all _).bind fun b _ => ?_
  split_ifs
  exacts [(passed (Block.Plain.step (i := i) h x new)).bind fun _ q => q, ⟨h, nofun⟩]
abbrev Open (Q : Caps) (T : Tools (Z.setup C R)) (L : EngineWire.Limits) (n : ℕ) := Unkeyed (τ := τ) (heard Q T L n) T.suite
abbrev flatLog (w : Log (Open Q T L n)) : Log (heard Q T L n).onBoard := Channels.plain (τ := τ) w
attribute [local irreducible] handed layout enrol in
theorem around_named (x) (w : Store Z C R) (h : Named (· ∈ C) w.1.1) : Leaves (fun r => Named (· ∈ C) r.2.1.1) (around Q Z C R x w) := by
  rcases x with ((_ | _ | _ | _) | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩
  · exact fun _ => h
  iterate 3 exact h
  · show Leaves _ (ite _ _ _)
    split_ifs
    exacts [fun _ => h, h]
  iterate 3 exact h
  · exact fun _ => h
  · show Leaves _ (ite _ (ite _ _ _) _)
    split_ifs
    · have := Block.Plain.named_enrol (Q := Q) h (named v e.t).sid (taskOf (named v e.t).key (Layout.coinOf e.told) e.t)
      exact Leaves.map _ (Leaves.of_forall (fun _ => this) _)
    exacts [h, h]
theorem heard_named (c y) (z : (heard Q T L n).Shared) (h : Named (· ∈ C) z.2.1.1) :
    Leaves (fun r => fits C y r.1 ∧ Named (· ∈ C) r.2.2.1.1) ((heard Q T L n).ideal (· ∈ C) c y z) := by
  rcases y with ⟨sid, t, new⟩ | _ | _ | y | sid
  · exact Leaves.map _ (leaves_via ((ideal_named c (.fetch sid t new) (z.2.1.1, 0) h).mono fun _ q => ⟨q.2 _ _ _ rfl, q.1⟩) _)
  · exact ⟨trivial, h⟩
  · exact ⟨trivial, h⟩
  · dsimp only
    split_ifs
    · exact ⟨trivial, h⟩
    refine Leaves.map _ ((Leaves.serve (B := fun w : Store Z C R => Named (· ∈ C) w.1.1) _ (fun x w q => ?_) _ _ h).mono fun _ q => ⟨trivial, q⟩)
    rcases x with x | x
    exacts [leaves_via (around_named x w q) _, fun _ => q]
  · refine ⟨trivial, ?_⟩
    dsimp only
    split_ifs <;> exact h
theorem open_named (c y) (z : (Open Q T L n).Shared) (h : Named (· ∈ C) z.1.2.1.1) :
    Leaves (fun r => onWired (RO := fun _ : Unit => Unit) C (.inr y) r.1 ∧ Named (· ∈ C) r.2.1.2.1.1) ((Open Q T L n).ideal (· ∈ C) c y z) := by
  rcases y with y | y
  exacts [Leaves.map _ (leaves_via (heard_named c y z.1 h) _), Leaves.map _ (Leaves.of_forall (fun _ => ⟨trivial, h⟩) _)]
theorem open_step {i k x e} {s : (Open Q T L n).State} (h : Good (· ∈ C) aim s.1.1) (new : ∀ cmd, x = .inl cmd → ∀ c ∈ target cmd, aim k c)
    (z : (Open Q T L n).Shared) (N : Named (· ∈ C) z.1.2.1.1) :
    Leaves (fun r => (Good (· ∈ C) aim r.1.2.1.1 ∧ ∀ y, .key y ∈ r.1.1.2 → ∃ c, aim k c ∧ Fit (· ∈ C) c) ∧ Named (· ∈ C) r.2.1.2.1.1)
      (((Open Q T L n).step i k x e s).serve ((Open Q T L n).link (· ∈ C) i) z) := by
  refine Given.leaves (ok := onWired C) (I := fun z : (Open Q T L n).Shared => Named (· ∈ C) z.1.2.1.1)
    (P := fun r : ((Open Q T L n).Out × List (Note τ)) × (Open Q T L n).State => Good (· ∈ C) aim r.2.1.1 ∧ ∀ y, .key y ∈ r.1.2 → ∃ c, aim k c ∧ Fit (· ∈ C) c) (fun y z q => ?_) ?_ z N
  · rcases y with y | y
    · exact fun _ => ⟨trivial, q⟩
    · exact (open_named (some i) y z q).mono fun _ u => ⟨by cases y <;> exact u.1, u.2⟩
  refine (Given.all _).bind fun r _ => Given.bind (Given.serve (ok := onCalls C) (fun y t => ?_) (heard_step i k _ e s.1 ▸ Given.via
    (ok := onCalls C) (fun y => ?_) (stepped h fun cmd q => new cmd ?_)) []) fun r q => (Given.all _).bind fun _ _ => q
  · rcases y with (y | y) | y
    exacts [(Given.all _).bind fun _ _ => trivial, fun _ q => q, trivial]
  · rcases y with (y | y) | y
    exacts [fun _ _ => trivial, fun _ q => q, fun _ _ => trivial]
  · cases x <;> cases q
    rfl
/-- The run was started, and toward no other committee than `c`. -/
def Aims (w : Log (heard Q T L n).onBoard) (i k : ℕ) (c : Committee τ) : Prop :=
  (∃ cmd, w.Started i k cmd) ∧ ∀ cmd, w.Started i k cmd → ∀ c' ∈ target cmd, c' = c
theorem Aims.add {w : Log (heard Q T L n).onBoard} {i k x o l j k' c} (new : x.isLeft → ∀ t, ¬ w.Started i k t) (h : Aims w j k' c) :
    Aims (w.add (.step i k x o l)) j k' c :=
  ⟨h.1.imp fun _ q => started_add.2 (.inl q), fun cmd q => (started_add.1 q).elim (h.2 cmd) fun ⟨a, b, e⟩ =>
    let ⟨_, u⟩ := h.1; absurd (a ▸ b ▸ u) (new (e ▸ rfl) _)⟩
structure Logged (w : Log (heard Q T L n).onBoard) : Prop where
  corrupt : w.Corrupt = (· ∈ C)
  keys : ∀ i k y, w.Noted i k (.key y) → ∃ c, Aims w i k c ∧ Fit (· ∈ C) c
structure Kept (g : Config (Open Q T L n)) : Prop where
  corrupt : g.log.Corrupt = (· ∈ C)
  logged : Logged (flatLog g.log)
  named : Named (· ∈ C) g.shared.1.2.1.1
  good : ∀ i, Good (· ∈ C) (Aims (flatLog g.log) i) (g.state i).1.1
theorem started_plain {w : Log (Open Q T L n)} {i k t} (h : (flatLog w).Started i k t) : w.Started i k t := by
  obtain ⟨o, l, e⟩ := h
  obtain ⟨y, hy, e⟩ := List.mem_map.1 e
  rcases y with ⟨j, k', x | x, o', l'⟩ | j <;> cases e
  exact ⟨_, _, hy⟩
theorem Kept.answer (x : Move (Real (heard Q T L n) T.suite)) (g : Config (Open Q T L n)) (h : Kept g) :
    Leaves (fun r => Kept r.2) ((carry x).serve (wired (board Q T L n)).answer g) := by
  rcases x with z | ⟨i, k, x⟩ | i | ⟨c, y⟩
  · exact fun _ => h
  · rw [carry_step (τ := τ), Model.answer]
    split_ifs with ok
    swap; · exact h
    let W := flatLog g.log
    let x' : Command τ ⊕ In := x.map id (·.1)
    have new : x'.isLeft → ∀ t, ¬ W.Started i k t := fun e t q => ok.2.2 (by cases x; exacts [rfl, nomatch e]) t (started_plain q)
    have same (o l) : Aims (W.add (.step i k x' o l)) = Aims (W.add (.step i k x' none [])) := by
      funext j k c; simp only [Aims, started_add]
    rw [h.corrupt]
    refine Block.Core.leaves_seq _ fun e => Leaves.bind (open_step (aim := Aims (W.add (.step i k x' none [])) i) ((h.good i).mono fun _ _ q => q.add new) (fun cmd e c t => ?_)
      g.shared h.named) fun ⟨⟨y, s⟩, z⟩ ⟨⟨a, b⟩, c⟩ => ?_
    · subst e
      refine ⟨⟨cmd, started_add.2 (.inr ⟨rfl, rfl, rfl⟩)⟩, fun cmd' q c' t' => ?_⟩
      rcases started_add.1 q with q | ⟨-, -, q⟩
      · exact absurd q (new rfl _)
      · cases (Sum.inl.inj q : cmd = cmd'); cases t.symm.trans t'; rfl
    have e : flatLog (g.log.add (.step i k x y.1 y.2)) = W.add (.step i k x' y.1.1 y.2) := rfl
    refine ⟨corrupt_add.trans h.corrupt, ⟨corrupt_add.trans h.logged.corrupt, fun j k key q => ?_⟩, c, fun j => ?_⟩
    · rw [e] at q ⊢
      rw [same]
      rcases noted_add.1 q with t | ⟨rfl, rfl, t⟩
      exacts [(h.logged.keys j k key t).imp fun _ => .imp_left (·.add new), b key t]
    · dsimp only
      rw [e, same]
      by_cases e : j = i
      · subst e; rw [@update_self _ _ (_)]; exact a
      · rw [@update_of_ne _ _ (_) _ _ e]; exact (h.good j).mono fun _ _ q => q.add new
  · exact h
  · rw [carry_ideal (τ := τ), Model.answer]
    split_ifs
    · rw [h.corrupt]
      exact Leaves.map _ ((open_named c y g.shared h.named).mono fun _ q => ⟨h.corrupt, h.logged, q.2, h.good⟩)
    · exact h
variable {w : Log (heard Q T L n).onBoard}
theorem Logged.fit (I : Logged w) {s h₀ h} (b : w.Born h₀) (l : (board Q T L n).Line w s h₀ h) : Fit (· ∈ C) h.com := by
  have one {i k cmd y c} (a : w.Started i k cmd) (q : w.Noted i k (.key y)) (t : c ∈ target cmd) : Fit (· ∈ C) c :=
    let ⟨_, u, f⟩ := I.keys i k y q; u.2 cmd a c t ▸ f
  cases l with
  | first => obtain ⟨_, -, _, -, _, _, a, q⟩ := b.resolve_left id; exact one a q rfl
  | next _ _ _ p => obtain ⟨_, -, _, _, a, q⟩ := p; exact one a q rfl
theorem Logged.new (I : Logged w) {f : Forgery τ} (b : w.Born f.origin) (u : Unsigned w f.msg) :
    (board Q T L n).New w w.Answered true 4 f := fun h l ⟨r, e, en, all, _⟩ => by
  have hon (c) : (board Q T L n).Honest w h c ↔ ¬ w.Corrupt c :=
    ⟨fun q b => q.2 ⟨c, rfl, b, fun z => z.1⟩, fun q => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, b, _⟩ => q (e ▸ b)⟩⟩
  obtain ⟨c, m, k, d⟩ := u r e.2 (by_contra fun no => not_le.2 (I.fit b l).2.2.2 (en.trans (card_le_card fun c hc => by
    rw [@mem_filter _ _ (_)] at hc ⊢
    exact ⟨hc.1, (congrFun I.corrupt c).mp <| not_not.1 fun q => hc.2.elim (fun d => no ⟨c, d⟩) (· ((hon c).2 q))⟩)))
  exact d (all c m ((hon c).2 k))
theorem Logged.early (I : Logged w) (f) :
    Paired (· → ·) (logged (Plain.early _) f w) (logged ((board Q T L n).bearing.unanswered 4) f w) := by
  simp only [logged, onLog, Plain.early, Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact .right _ fun _ => .ret fun q => ⟨⟨q.1, protects_bearing.2 q.2.1⟩, new_bearing.2 (I.new q.2.1 q.2.2)⟩
attribute [local irreducible] EngineWire.constants in
theorem reads {X : Type} {RX : X → Type} (B : Beside (heard Q T L n) T.suite RX (Forgery τ)) :
    Paired (· → ·) (readGame (board Q T L n) C (logged (Plain.early _)) B)
      (readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) B) := by
  refine kept (I := fun r => r.2.1 = (fun _ => (.init, ∅)) ∧ r.2.2.2.1.1 = .empty) (leaves_via (Leaves.bind (Leaves.of_forall (fun _ => trivial) _)
    fun _ _ => by exact ⟨rfl, rfl⟩) _) fun ⟨_, st, sh⟩ ⟨e₁, e₂⟩ => kept (I := fun r => Kept r.2) (Leaves.serve (B := Kept) _ (fun x g q => ?_) _ _ ?_)
      fun ⟨a, g⟩ q => (q.logged.early a).via _
  · rcases x with x | x
    exacts [leaves_via (Kept.answer x g q) _, fun _ => q]
  · dsimp only at e₁ e₂
    subst e₁
    exact ⟨by funext i; simp [Log.Corrupt], ⟨by funext i; simp [Log.Corrupt, flatLog, Channels.plain], fun _ _ _ => by simp [Log.Noted, flatLog, Channels.plain]⟩,
      by dsimp only; rw [e₂]; nofun, fun _ _ => nofun⟩
omit p in
theorem same : Same := fun _ => rfl
omit p in
theorem covered : Covered := fun Q Z C R T L n K₀ X κ σ _ party F₀ Ψ A => by
  unfold forgery chance game
  exact MoulinUnaided.Crossed.chance_mono _ _ _ _ ((reads _).via _) _
theorem inNumbers {c e : ℝ} (h : Active.InNumbers c e) : InNumbers c e :=
  fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s h' m w q d b ε ε' r μ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₀ Y y =>
    (covered Q Z C R T L n K₀ X κ σ party F₀ Ψ A).trans (h Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s h' m w q d b ε ε' r μ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₀ Y y)
omit p in
theorem figure (h : Active.Figure) : Figure := ⟨@inNumbers .small _ _ h.1, @inNumbers .large _ _ h.2⟩
end MoulinBlock.Active.Plain
