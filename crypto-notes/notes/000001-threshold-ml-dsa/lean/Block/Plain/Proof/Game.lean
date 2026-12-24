import Block.Plain.Proof.Party
import Block.Late.Proof.Renote
import Common.Threshold.Refused.Proof.Paired
import Common.Threshold.Proof.Adaptive
/-! # The line of a key stays on fit committees -/
noncomputable section
namespace Block.Plain
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Common.Threshold.Refused.Proof
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
open Block.Late (started_add noted_add corrupt_add)
set_option linter.unusedSectionVars false
variable [kit : Kit] {Q : Caps} {bad : ℕ → Prop} {α : Type}

/-- Each named task is fit. -/
def Named (bad : ℕ → Prop) (b : Prep) : Prop := ∀ sid, ∀ x ∈ b.named sid, x.1.Fit bad
theorem Named.name {b : Prep} (h : Named bad b) (sid t N) : Named bad (b.name Q bad sid t N) := by
  unfold Prep.name; dsimp only
  split_ifs with c
  · intro s x e
    dsimp only at e
    by_cases q : s = sid
    · subst q; rw [update_self] at e; cases e; exact c.2.1
    · exact h s x (by rwa [update_of_ne q] at e)
  · exact h
theorem ideal_named (c) (y : Ask) (z : Prep × Pair) (h : Named bad z.1) : Leaves (fun r => Named bad r.2.1 ∧
    ∀ sid t new (e : y = .fetch sid t new), (cast (congrArg Ask.Ans e) r.1).isSome → t.Fit bad) ((protocol Q).ideal bad c y z) := by
  obtain ⟨b, s⟩ := z
  rcases y with ⟨sid, t, N⟩ | ⟨sid, t, new⟩ | sid | sid
  · rcases c with _ | c <;> exact ⟨h.name sid t N, nofun⟩
  · rcases c with _ | c
    · exact ⟨h, by rintro _ _ _ ⟨⟩; nofun⟩
    simp only [Prep.answer]
    cases e : b.may bad c sid t new with
    | none => exact ⟨h, by rintro _ _ _ ⟨⟩; nofun⟩
    | some N =>
      obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
      have fit : t.Fit bad := by
        by_contra no
        rw [if_neg (by rintro ⟨rfl, -⟩; exact no (h sid x hx))] at e; cases e
      exact Core.leaves_seq _ fun _ => ⟨h, by rintro _ _ _ ⟨⟩ _; exact fit⟩
  · rcases c with _ | c <;> refine ⟨?_, nofun⟩ <;> dsimp only <;> split_ifs <;> exact h
  · rcases c with _ | c <;> simp only [Prep.answer] <;> split_ifs <;> first | exact Core.leaves_map _ fun _ => ⟨h, nofun⟩ | exact ⟨h, nofun⟩
theorem shared_named (c) (y : (scheme Q).Ask) (z : (scheme Q).Shared) (h : Named bad z.1.1) :
    Leaves (fun r => Named bad r.2.1.1) ((scheme Q).ideal bad c y z) := by
  rcases y with y | y | y
  · exact Leaves.map _ ((ideal_named c y z.1 h).mono fun _ q => q.1)
  · rcases c with _ | c
    · exact h
    · by_cases b : bad c
      · exact (congrArg (fun r : _ × (scheme Q).Shared => Named bad r.2.1.1) (if_pos b)).mpr h
      · exact (congrArg (fun r : _ × (scheme Q).Shared => Named bad r.2.1.1) (if_neg b)).mpr h
  · exact h
theorem Under.serve {P : α → Prop} {p : Party α} (u : Under bad P p) (i) (z : (scheme Q).Shared) (h : Named bad z.1.1) :
    Leaves (fun r => P r.1 ∧ Named bad r.2.1.1) ((p.via (protocol Q).route).serve ((scheme Q).link bad i) z) := by
  induction p generalizing z with
  | ret a => exact ⟨u, h⟩
  | draw d k ih => exact fun b => ih b (u b) z h
  | ask x k ih =>
    rcases x with (x | ⟨sid, t, N⟩ | ⟨sid, t, new⟩ | sid | sid) | x
    · exact fun r => ih r (u r) z h
    · exact Leaves.bind (shared_named (some i) (.inl (.name sid t N)) z h) fun r q => ih r.1 (u _) r.2 q
    · exact Leaves.bind (Leaves.map (P := fun r => Named bad r.2.1.1 ∧ (r.1.isSome → t.Fit bad)) (fun r => (r.1, r.2, z.2))
        ((ideal_named (some i) (.fetch sid t new) z.1 h).mono fun _ q => ⟨q.1, q.2 _ _ _ rfl⟩)) fun r q => ih r.1 (u _ q.2) r.2 q.1
    · exact Leaves.bind (shared_named (some i) (.inl (.join sid)) z h) fun r q => ih r.1 (u _) r.2 q
    · exact Leaves.bind (shared_named (some i) (.inl (.coin sid)) z h) fun r q => ih r.1 (u _) r.2 q
    · exact Leaves.bind (shared_named (some i) (.inr (.inl x)) z h) fun r q => ih r.1 (u _) r.2 q
/-- The run was started, and toward no other committee than `c`. -/
def Aims (w : Log (scheme Q)) (i n : ℕ) (c : Committee τ) : Prop :=
  (∃ cmd, w.Started i n cmd) ∧ ∀ cmd, w.Started i n cmd → ∀ c' ∈ target cmd, c' = c
structure Inv (bad : ℕ → Prop) (g : Config (scheme Q)) : Prop where
  corrupt : g.log.Corrupt = bad
  named : Named bad g.shared.1.1
  good : ∀ i, Good bad (Aims g.log i) (g.state i)
  keys : ∀ i n k, g.log.Noted i n (.key k) → ∃ c, Aims g.log i n c ∧ Fit bad c
theorem Good.mono {aim aim' : ℕ → Committee τ → Prop} {m} (h : Good bad aim m) (e : ∀ n c, aim n c → aim' n c) : Good bad aim' m :=
  fun n r q => by
    have := h n r q
    cases r
    case keying => exact fun c t => (this c t).imp_left (e _ _)
    case joining => exact this.imp_left (e _ _)
    all_goals trivial
theorem Aims.add {w : Log (scheme Q)} {i n x o l j k c} (new : x.isLeft → ∀ t, ¬ w.Started i n t) (h : Aims w j k c) :
    Aims (w.add (.step i n x o l)) j k c :=
  ⟨h.1.imp fun _ q => started_add.2 (.inl q), fun cmd q => (started_add.1 q).elim (h.2 cmd) fun ⟨a, b, e⟩ =>
    let ⟨_, u⟩ := h.1; absurd (a ▸ b ▸ u) (new (e ▸ rfl) _)⟩
/-- A step keeps the facts, also if its notes are replaced by a list with no other key. -/
theorem Inv.step {g : Config (scheme Q)} (h : Inv bad g) (i n x) : Leaves (fun r => r.1.elim (r.2 = g) fun y => ∀ l, (∀ k, .key k ∈ l → .key k ∈ y.2) →
    Inv bad { r.2 with log := g.log.add (.step i n x y.1 l) } ∧ r.2.log = g.log.add (.step i n x y.1 y.2)) ((model Q).answer (.step i n x) g) := by
  simp only [Model.answer]
  split_ifs with ok
  swap; · rfl
  let w := g.log.add (.step i n x none [])
  have same (o l) : Aims (g.log.add (.step i n x o l)) = Aims w := by
    funext j k c; simp only [Aims, w, started_add]
  have u := Plain.step (i := i) (n := n) ((h.good i).mono fun _ _ q => q.add (o := none) (l := []) ok.2.2) x fun cmd e c t =>
    ⟨⟨cmd, started_add.2 (.inr ⟨rfl, rfl, e⟩)⟩, fun cmd' q c' t' => by
      rcases started_add.1 q with q | ⟨-, -, q⟩
      · exact absurd q (ok.2.2 (e ▸ rfl) _)
      · cases e.symm.trans q; cases t.symm.trans t'; rfl⟩
  rw [h.corrupt]
  refine Core.leaves_seq _ fun _ => Leaves.bind (u.serve i g.shared h.named) fun ⟨⟨y, s⟩, z⟩ ⟨⟨a, b⟩, c⟩ l hl => ?_
  refine ⟨⟨corrupt_add.trans h.corrupt, c, fun j => ?_, fun j k key q => ?_⟩, rfl⟩
  · rw [same]
    by_cases e : j = i
    · subst e; dsimp only; rw [@update_self _ _ (_)]; exact a
    · dsimp only; rw [@update_of_ne _ _ (_) _ _ e]; exact (h.good j).mono fun _ _ q => q.add ok.2.2
  · rw [same]
    rcases noted_add.1 q with t | ⟨rfl, rfl, t⟩
    exacts [(h.keys j k key t).imp fun _ => .imp_left (·.add ok.2.2), b key (hl key t)]
theorem Inv.answer (x) (g : Config (scheme Q)) (h : Inv bad g) : Leaves (fun r => Inv bad r.2) ((model Q).answer x g) := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨c, y⟩
  · exact fun _ => h
  · refine (h.step i n x).mono fun ⟨y, g'⟩ q => ?_
    cases y with
    | none => exact (q : g' = g) ▸ h
    | some y => obtain ⟨a, b⟩ := q y.2 fun _ => id; rw [← show g'.log = _ from b] at a; exact a
  · simp only [Model.answer, model, capped, Model.static, false_and, if_false]; exact h
  · simp only [Model.answer]
    split_ifs
    · exact Leaves.map _ ((shared_named c y g.shared (h.corrupt ▸ h.named)).mono fun _ q => ⟨h.corrupt, h.corrupt ▸ q, h.good, h.keys⟩)
    · exact h
theorem Inv.start (C : Finset ℕ) (s B) : Inv (Q := Q) (· ∈ C) ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), B⟩ :=
  ⟨by funext i; simp [Log.Corrupt], nofun, fun _ _ => nofun, fun _ _ _ => by simp [Log.Noted]⟩
theorem Inv.fit {g : Config (scheme Q)} (I : Inv bad g) {s h₀ h} (b : g.log.Born h₀) (l : (model Q).Line g.log s h₀ h) : Fit bad h.com := by
  have one {i n cmd k c} (a : g.log.Started i n cmd) (q : g.log.Noted i n (.key k)) (t : c ∈ target cmd) : Fit bad c :=
    let ⟨_, u, f⟩ := I.keys i n k q; u.2 cmd a c t ▸ f
  cases l with
  | first => obtain ⟨_, -, _, -, _, _, a, q⟩ := b.resolve_left id; exact one a q rfl
  | next _ _ _ p => obtain ⟨_, -, _, _, a, q⟩ := p; exact one a q rfl
theorem Inv.new {g : Config (scheme Q)} (I : Inv bad g) {did} {f : Forgery τ} (b : g.log.Born f.origin) (u : Unsigned g.log did f.msg) :
    (model Q).New g.log did true 4 f := fun h l ⟨r, e, en, all, _⟩ => by
  have hon (c) : (model Q).Honest g.log h c ↔ ¬ g.log.Corrupt c :=
    ⟨fun q b => q.2 ⟨c, rfl, b, fun z => z.1⟩, fun q => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, b, _⟩ => q (e ▸ b)⟩⟩
  obtain ⟨c, m, n, d⟩ := u r e.2 (by_contra fun no => not_le.2 (I.fit b l).2.2.2 (en.trans (card_le_card fun c hc => by
    rw [@mem_filter _ _ (_)] at hc ⊢
    exact ⟨hc.1, I.corrupt ▸ not_not.1 fun q => hc.2.elim (fun d => no ⟨c, d⟩) (· ((hon c).2 q))⟩)))
  exact d (all c m ((hon c).2 n))
theorem Inv.early {g : Config (scheme Q)} (I : Inv bad g) (f) : Paired (· → ·) (early _ f g) ((model Q).bearing.unanswered 4 f g) := by
  simp only [Plain.early, won, Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact .right _ fun _ => .right _ fun _ => .ret fun q => ⟨⟨q.1, protects_bearing.2 q.2.1⟩, new_bearing.2 (I.new q.2.1 q.2.2)⟩
theorem Inv.late {g : Config (scheme Q)} (I : Inv bad g) (f) : Paired (· → ·) (late _ f g) ((model Q).bearing.unreleased 4 f g) := by
  simp only [Plain.late, won, Model.unreleased, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact .right _ fun _ => .right _ fun _ => .ret fun q => ⟨⟨q.1, protects_bearing.2 q.2.1⟩, fun y => new_bearing.2 (I.new q.2.1 (q.2.2 y))⟩
theorem played (C) (A : Adversary (scheme Q) α) : Leaves (fun r => Inv (· ∈ C) r.2) ((model Q).play C A) :=
  leaves_play (M := model Q) (I := Inv (· ∈ C)) (fun s => Inv.start C s _) Inv.answer A
omit kit in
theorem lined : Lined := fun _ C _ A => (played C A).mono fun _ I _ _ _ => I.fit
omit kit in
theorem covered : Covered := fun _ C A => Prog.Le.pr _ (Prog.Le.bind_leaves (played C A) fun r I => (I.early r.1).le)
end Block.Plain
