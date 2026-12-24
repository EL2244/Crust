import MoulinUnaided.Refused.Plain.Moved.Statement
import MoulinUnaided.Refused.Plain.Moved.Proof.Party
import MoulinUnaided.Refused.Keyed.Proof.Top
import MoulinUnaided.Refused.Engine.Mono
import MoulinUnaided.Proof.Many.Tidy
import Common.Threshold.Refused.Proof.Paired
/-! # The line of a key stays on fit committees, on real messages -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Plain.Moved
open Common Common.Threshold Common.Channels Common.Threshold.Refused.Proof Moulin Finset Classical Function MoulinUnaided.Joined MoulinUnaided.Active
open OneKey (Tools closed)
open EngineWire (Limits)
open JoinedWhole (Want)
open IdealSigner (Oracle)
open Many (started_add noted_add corrupt_add)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α : Type}

theorem lv_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) :
    Leaves P (p.via g) := under_leaves.1 ((under_leaves.2 h).via fun _ => .all _)
/-- Each named task is fit. -/
def Named (C : Finset ℕ) (b : Prep) : Prop := ∀ sid, ∀ x ∈ b.named sid, x.1.Fit (· ∈ C)
theorem Named.name {b : Prep} (h : Named C b) (sid t N) : Named C (b.name Q (· ∈ C) sid t N) := by
  unfold Prep.name; dsimp only
  split_ifs with c
  · intro s x e
    dsimp only at e
    by_cases q : s = sid
    · subst q; rw [update_self] at e; cases e; exact c.2.1
    · exact h s x (by rwa [update_of_ne q] at e)
  · exact h
theorem around_named (x) (w : Store Z C R) (h : Named C w.1.1) : Leaves (fun r => Named C r.2.1.1) (around Q Z C R x w) := by
  rcases x with (⟨_ | _ | _ | _⟩ | ⟨_ | _, _ | _⟩) | ⟨b, l⟩ | ⟨v, e⟩
  · exact fun _ => h
  iterate 3 exact h
  · simp only [Joined.around]; split_ifs; exacts [fun _ => h, h]
  iterate 3 exact h
  · exact fun _ => h
  · simp only [Joined.around]; split_ifs; exacts [fun _ => h.name _ _ _, h]
def wants (C : Finset ℕ) : (y : Want Q T.engine) → y.Ans Q T.engine → Prop
  | .fetch _ t _, r => r.isSome → t.Fit (· ∈ C) | .live .., _ | .crs, _ | .engine _, _ => True
theorem ideal_named (bad c y) (z : (heard Q T L n).Shared) (h : Named C z.2.1.1) :
    Leaves (fun r => wants C y r.1 ∧ Named C r.2.2.1.1) ((heard Q T L n).ideal bad c y z) := by
  cases y with
  | live => exact ⟨trivial, h⟩
  | crs => exact ⟨trivial, h⟩
  | fetch sid t new =>
    refine Leaves.map _ (lv_via ?_ _)
    rcases c with _ | c
    · exact ⟨nofun, h⟩
    show Leaves _ ((Prep.may _ bad c sid t new).elim _ _)
    cases e : Prep.may z.2.1.1 bad c sid t new with
    | none => exact ⟨nofun, h⟩
    | some N =>
      obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
      have fit : t.Fit (· ∈ C) := by
        by_contra no
        rw [if_neg (by rintro ⟨rfl, -⟩; exact no (h sid x hx))] at e; cases e
      exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ => ⟨fun _ => fit, h⟩
  | engine y =>
    dsimp only
    split_ifs
    · exact ⟨trivial, h⟩
    refine Leaves.map _ ((Leaves.serve (B := fun w : Store Z C R => Named C w.1.1) _ ?_ _ _ h).mono fun _ k => ⟨trivial, k⟩)
    rintro (x | x) w k
    exacts [lv_via (around_named x w k) _, fun _ => k]
abbrev Net (Q : Caps) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) := Unkeyed (heard Q T L n) T.suite
def inside (C : Finset ℕ) {O : Type} {RO : O → Type} : (x : (O ⊕ Want Q T.engine) ⊕ Act rounds Val F) → Two (Two RO (Want.Ans Q T.engine)) (Act.Ans rounds) x → Prop
  | .inl (.inr y), r => wants C y r | .inl (.inl _), _ | .inr _, _ => True
def outside (C : Finset ℕ) {O : Type} {RO : O → Type} : (x : O ⊕ Want Q T.engine ⊕ T.suite.Prim) → Two RO (Two (Want.Ans Q T.engine) (Suite.Prim.Ans T.suite)) x → Prop
  | .inr (.inl y), r => wants C y r | .inl _, _ | .inr (.inr _), _ => True
variable {aim : ℕ → Committee τ → Prop}
theorem heard_step (i k x c) (m : Machine × Set ℕ) (h : Good (· ∈ C) aim m.1) (new : ∀ cmd, x = .inl cmd → ∀ c ∈ target cmd, aim k c) :
    Under (inside C) (fun r => Good (· ∈ C) aim r.2.1 ∧ ∀ key, .key key ∈ r.1.2 → ∃ c, aim k c ∧ Fit (· ∈ C) c) ((heard Q T L n).step i k x c m) := by
  refine Under.via (ok := inside (T := T) (RO := Oracle.Answer) C) ?_ ?_
  · dsimp only
    split_ifs
    · exact ⟨h, nofun⟩
    refine .seq _ fun b => ?_
    split_ifs
    · refine Under.bind ((step h x new).via ?_) fun _ q => q
      rintro ((_ | _ | _) | _)
      exacts [fun _ _ => trivial, trivial, fun _ e => e, fun _ _ => trivial]
    · exact ⟨h, nofun⟩
  · rintro ((_ | _) | _) <;> exact fun _ e => e
theorem wired_step (i k x c) (s : (Net Q T L n).State) (h : Good (· ∈ C) aim s.1.1) (new : ∀ cmd, x = .inl cmd → ∀ c ∈ target cmd, aim k c) :
    Under (outside C) (fun r => Good (· ∈ C) aim r.2.1.1 ∧ ∀ key, .key key ∈ r.1.2 → ∃ c, aim k c ∧ Fit (· ∈ C) c) ((Net Q T L n).step i k x c s) := by
  refine .seq _ fun ⟨ok, l⟩ => Under.bind ((heard_step i k _ c s.1 h fun cmd e => new cmd (by cases x <;> cases e; rfl)).serve (I := fun _ => True) ?_ [] trivial)
    fun ⟨⟨y, s'⟩, acts⟩ q => .seq _ fun _ => q.1
  rintro ((_ | _) | _) _ -
  exacts [fun _ _ => ⟨trivial, trivial⟩, fun _ e => ⟨e, trivial⟩, ⟨trivial, trivial⟩]
theorem net_named (bad c y) (z : (Net Q T L n).Shared) (h : Named C z.1.2.1.1) :
    Leaves (fun r => outside (O := Unit) (RO := fun _ => Unit) C (.inr y) r.1 ∧ Named C r.2.1.2.1.1) ((Net Q T L n).ideal bad c y z) := by
  cases y with
  | inl y => exact Leaves.map _ (lv_via (ideal_named bad c y z.1 h) _)
  | inr y => exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨trivial, h⟩) _)
/-- The run was started, and toward no other committee than `c`. -/
def Aims (w : Log (Net Q T L n)) (i k : ℕ) (c : Committee τ) : Prop :=
  (∃ cmd, w.Started i k cmd) ∧ ∀ cmd, w.Started i k cmd → ∀ c' ∈ target cmd, c' = c
structure Inv (g : Config (Net Q T L n)) : Prop where
  corrupt : g.log.Corrupt = (· ∈ C)
  named : Named C g.shared.1.2.1.1
  good : ∀ i, Good (· ∈ C) (Aims g.log i) (g.state i).1.1
  keys : ∀ i k key, g.log.Noted i k (.key key) → ∃ c, Aims g.log i k c ∧ Fit (· ∈ C) c
theorem Good.mono {bad} {aim aim' : ℕ → Committee τ → Prop} {m} (h : Good bad aim m) (e : ∀ n c, aim n c → aim' n c) : Good bad aim' m :=
  fun n r q => by
    have := h n r q
    cases r
    case keying => exact fun c t => (this c t).imp_left (e _ _)
    case joining => exact this.imp_left (e _ _)
    all_goals trivial
theorem Aims.add {w : Log (Net Q T L n)} {i m x o l j k c} (new : x.isLeft → ∀ t, ¬ w.Started i m t) (h : Aims w j k c) :
    Aims (w.add (.step i m x o l)) j k c :=
  ⟨h.1.imp fun _ q => started_add.2 (.inl q), fun cmd q => (started_add.1 q).elim (h.2 cmd) fun ⟨a, b, e⟩ =>
    let ⟨_, u⟩ := h.1; absurd (a ▸ b ▸ u) (new (e ▸ rfl) _)⟩
variable (M : Model (heard Q T L n).onBoard) {g : Config (Net Q T L n)}
theorem Inv.step (h : Inv g) (i k x) : Leaves (fun r => Inv r.2) ((wired M).answer (.step i k x) g) := by
  rw [Model.answer]
  by_cases ok : ¬ g.log.Corrupt i ∧ (wired M).allows g.log i k x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i k t)
  swap; · rw [if_neg ok]; exact h
  rw [if_pos ok]
  let w := g.log.add (.step i k x (none, []) [])
  have same (o l) : Aims (g.log.add (.step i k x o l)) = Aims w := by
    funext j k c; simp only [Aims, w, started_add]
  have u (c) := wired_step (L := L) (n := n) i k x c (g.state i) ((h.good i).mono fun _ _ q => q.add (o := (none, [])) (l := []) ok.2.2) fun cmd e c t =>
    ⟨⟨cmd, started_add.2 (.inr ⟨rfl, rfl, e⟩)⟩, fun cmd' q c' t' => by
      rcases started_add.1 q with q | ⟨-, -, q⟩
      · exact absurd q (ok.2.2 (e ▸ rfl) _)
      · cases e.symm.trans q; cases t.symm.trans t'; rfl⟩
  refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun c _ => Leaves.bind (under_leaves.1 ((u c).serve
    (I := fun z : (Net Q T L n).Shared => Named C z.1.2.1.1) ?_ _ h.named)) fun ⟨⟨y, s⟩, z⟩ ⟨⟨a, b⟩, c⟩ => ⟨corrupt_add.trans h.corrupt, c, fun j => ?_, fun j k' key q => ?_⟩
  · rintro (y | y) z e
    · exact fun _ _ => ⟨trivial, e⟩
    · refine under_leaves.2 ((net_named _ (some i) y z e).mono fun r q => ⟨?_, q.2⟩)
      cases y <;> exact q.1
  · rw [same]
    by_cases e : j = i
    · subst e; dsimp only; rw [@update_self _ _ (_)]; exact a
    · dsimp only; rw [@update_of_ne _ _ (_) _ _ e]; exact (h.good j).mono fun _ _ q => q.add ok.2.2
  · rw [same]
    rcases noted_add.1 q with t | ⟨rfl, rfl, t⟩
    exacts [(h.keys j k' key t).imp fun _ => .imp_left (·.add ok.2.2), b key t]
theorem Inv.answer (x) (g : Config (Net Q T L n)) (h : Inv g) : Leaves (fun r => Inv r.2) ((wired M).answer x g) := by
  rcases x with z | ⟨i, k, x⟩ | i | ⟨c, y⟩
  · exact fun _ => h
  · exact h.step M i k x
  · simp only [Model.answer, wired, false_and, if_false]; exact h
  · simp only [Model.answer]
    split_ifs
    · exact Leaves.map _ ((net_named _ c y g.shared h.named).mono fun _ q => ⟨h.corrupt, q.2, h.good, h.keys⟩)
    · exact h
theorem Inv.paired (I : Inv g) (f) : Paired (· → ·) (logged won f (plain g.log)) (logged ((board Q T L n).bearing.unanswered 4) f (plain g.log)) := by
  simp only [logged, onLog, won, Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  refine .right _ fun _ => .ret fun ⟨ok, b, u⟩ => ⟨⟨ok, protects_bearing.2 b⟩, new_bearing.2 fun h l ⟨r, e, en, all, _⟩ => ?_⟩
  have noted {i k y} (q : (plain g.log).Noted i k y) : g.log.Noted i k y := by
    simp only [Log.Noted, Channels.plain, List.mem_map] at q
    obtain ⟨_, _, _, ⟨e, m, q⟩, l⟩ := q
    cases e <;> cases q
    exact ⟨_, _, _, m, l⟩
  have bad (c) : (plain g.log).Corrupt c ↔ c ∈ C := by
    refine Iff.trans ?_ (iff_of_eq (congrFun I.corrupt c))
    simp only [Log.Corrupt, Channels.plain, List.mem_map]
    exact ⟨fun ⟨e, m, q⟩ => by cases e <;> cases q; exact m, fun m => ⟨_, m, rfl⟩⟩
  have one {i k cmd key c} (a : (plain g.log).Started i k cmd) (q : (plain g.log).Noted i k (.key key)) (t : c ∈ target cmd) : Fit (· ∈ C) c :=
    let ⟨_, u, f⟩ := I.keys i k key (noted q); u.2 cmd ((started_plain (τ := τ) g.log i k cmd).1 a) c t ▸ f
  have fit : Fit (· ∈ C) h.com := by
    cases l with
    | first => obtain ⟨_, -, _, -, _, _, a, q⟩ := b.resolve_left id; exact one a q rfl
    | next _ _ _ p => obtain ⟨_, -, _, _, a, q⟩ := p; exact one a q rfl
  have key {h} (l : (board Q T L n).Line (Channels.plain g.log) (strictAt 4) f.origin h) : h.key = f.origin.key := by
    induction l with | first => rfl | next _ _ _ _ ih => exact ih
  have hon (c) : (board Q T L n).Honest (plain g.log) h c ↔ ¬ (plain g.log).Corrupt c :=
    ⟨fun q b => q.2 ⟨c, rfl, b, fun z => z.1⟩, fun q => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, b, _⟩ => q (e ▸ b)⟩⟩
  obtain ⟨c, m, o, d⟩ := u r (e.1 ▸ key l) e.2 (by_contra fun no => not_le.2 fit.2.2.2 (en.trans (card_le_card fun c hc => by
    rw [@mem_filter _ _ (_)] at hc ⊢
    exact ⟨hc.1, (bad c).1 (not_not.1 fun q => hc.2.elim (fun d => no ⟨c, d⟩) (· ((hon c).2 q)))⟩)))
  exact d (all c m ((hon c).2 o))
theorem kept {Z β γ : Type} {V : Z → Type} {I : α → Prop} {U : β → γ → Prop} {p : Prog Z V α} (h : Leaves I p) {f : α → Prog Z V β}
    {g : α → Prog Z V γ} (k : ∀ a, I a → Paired U (f a) (g a)) : Paired U (p >>= f) (p >>= g) := by
  induction p with
  | ret a => exact k a h
  | draw d _ ih => exact .draw d fun b => ih b (h b)
  | ask x _ ih => exact .ask x fun b => ih b (h b)
attribute [local irreducible] EngineWire.constants in
theorem game_paired {K₀ X : Type} {κ : Capsule K₀} {σ : Slots} (A : Player Q T L n κ σ X (Forgery τ)) :
    Paired (· → ·) (game won A) (game ((board Q T L n).bearing.unanswered 4) A) := by
  refine Paired.via ?_ _
  unfold named readGame
  refine kept (I := fun r : Unit × (ℕ → (heard Q T L n).State) × (heard Q T L n).Shared => (r.2.1 = fun _ => (.init, ∅)) ∧ r.2.2.2.1.1 = .empty)
    (lv_via (Leaves.bind (p := EngineWire.constants) (Leaves.of_forall (fun _ => trivial) _) fun _ _ => by exact ⟨rfl, rfl⟩) _) ?_
  rintro ⟨pub, st, z⟩ ⟨rfl, e⟩
  refine kept (I := fun r : Forgery τ × Config (Net Q T L n) => Inv r.2) (Leaves.serve (B := Inv) _ ?_ _ _ ?_) fun r I => (I.paired r.1).via _
  · rintro (x | y) g I
    exacts [lv_via (Leaves.serve (B := Inv) _ (Inv.answer _) _ _ I) _, fun _ => I]
  · exact ⟨by funext i; simp [Log.Corrupt], by dsimp only at e ⊢; rw [e]; nofun, fun _ _ => nofun, fun _ _ _ => by simp [Log.Noted]⟩
theorem covered : Covered := fun Q Z C R T L n K₀ X κ σ _ party F₀ Ψ A =>
  ⟨Crossed.chance_mono _ _ _ _ (game_paired A) _, Paired.pr (.right _ fun (_, _) => ((game_paired _).served _ _).via _) _⟩
theorem figure : Figure := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p ε ε' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ =>
  have c := (covered Q Z C R T L n K₀ X κ σ party F₀ Ψ A).2
  (Keyed.figure Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p ε ε' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂).imp c.trans c.trans
end MoulinUnaided.Plain.Moved
