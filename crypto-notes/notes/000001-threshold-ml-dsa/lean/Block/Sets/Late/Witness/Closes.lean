import Block.Sets.Late.Witness.Parts
import Block.Sets.Late.Proof.Exact
/-! # A relay that reads no note never wins once round 4 shows -/
noncomputable section
namespace Block.Sets.Late.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Sets.Witness
open IdealSigner (Oracle)
open MoulinTracked.Signer (lines18)
open Block.Witness (com bad key0 hold0 held load0 sig0 mem_pure mem_of_eq Fresh sent_sum honest_eq)
open Block.Late (renote releases notes fourth started_add noted_add corrupt_add leaves_imp leaves_and)
open Block.Late.Witness (step_log other_log grows lazy_never)
open Common.Threshold.Refused.Proof (new_bearing)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules] (sid : ℕ) (a : Slot) (msg : Bytes)
theorem keeps_sent {α : Type} {p : Prog ((Oracle ⊕ Ask) ⊕ Act rounds Val F) (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds)) α} (h : p.Calls fourth 0) (b i) (x : rounds.At)
    (hx : ∀ v, fourth (.inr (.send x v)) = true) (z) :
    Leaves (fun r => r.2.2.sent x = z.2.sent x) ((p.via (protocol caps).route).serve ((scheme caps).link b i) z) := by
  induction p generalizing z with
  | ret => exact rfl
  | draw d k ih => exact fun y => ih y (h y) z
  | ask y k ih =>
    have one : Leaves (fun r => r.2.2.sent x = z.2.sent x) (((protocol caps).route y).serve ((scheme caps).link b i) z) := by
      rcases y with (y | y) | y
      · exact fun _ => rfl
      · refine Hop.leaves_bind (P := fun r => r.2.2.sent x = z.2.sent x) (Core.leaves_seq _ fun _ => Core.leaves_pure rfl) fun _ => id
      · refine Hop.leaves_bind (P := fun r => r.2.2.sent x = z.2.sent x) ?_ fun _ => id
        refine Core.leaves_pure ?_
        dsimp only
        split_ifs; · rfl
        show (z.2.act b i y).2.sent x = _
        cases y with
        | send x' v =>
          have ne : x ≠ x' := fun e => by have := h.1; rw [← e, hx] at this; simp at this
          simp only [Board.act]; split_ifs
          · unfold Channels.put; exact @update_of_ne _ _ (_) _ _ ne _ _
          · rfl
        | release x' => simp only [Board.act]; split <;> [split_ifs <;> rfl; rfl]
        | passes x' => simp only [Board.act]; split_ifs <;> rfl
        | _ => rfl
    have e : (Prog.ask y k).via (protocol caps).route = (protocol caps).route y >>= fun r => (k r).via (protocol caps).route := rfl
    rw [e, serve_seq]
    exact Hop.leaves_bind one fun r q => leaves_imp (ih r.1 ((h.2 _).mono (Nat.sub_le ..)) r.2) fun _ e => e.trans q
theorem seen_late (p : Place) (c : Config (scheme caps)) :
    Leaves (fun r => r.1 = (c.shared.2.look c.log.Corrupt (.sum p.at)).1.isSome ∧ r.2 = c) (((seen p).via toLate).serve (model caps).answer c) := by
  simp only [seen, via_map, Sets.Witness.look, via_call, toLate, serve_map]
  erw [serve_call]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]
  exact ⟨rfl, rfl⟩
theorem last_leaves (k : Known) (c : Config (scheme caps)) :
    Leaves (fun r => (∀ e ∈ c.log.events, e ∈ r.2.log.events) ∧ r.2.log.Corrupt = c.log.Corrupt ∧ (∀ i n t, r.2.log.Started i n t → c.log.Started i n t) ∧
      (r.2.shared.2.sent (place4 sid a msg k).at = c.shared.2.sent (place4 sid a msg k).at ∨ ∃ y, r.2.log.Noted 0 (sid + 3) (.release y)))
      ((last sid k).serve (model caps).answer c) := by
  rw [last, serve_call]
  simp only [Model.answer]
  split_ifs
  swap; · exact ⟨fun _ => id, rfl, fun _ _ _ => id, .inl rfl⟩
  refine Core.leaves_seq _ fun _ => ?_
  cases e : releases (sid + 3) (.inr (.sum k.σ)) (c.state 0) with
  | none =>
    have H := keeps_sent ((Late.exact 0 (sid + 3) (.inr (.sum k.σ)) (c.state 0)).2.2 e) c.log.Corrupt 0 (place4 sid a msg k).at (fun _ => rfl) c.shared
    erw [serve_map]
    refine Hop.leaves_bind (P := fun r : ((Shown × List (Note τ)) × Machine) × (scheme caps).Shared => r.2.2.sent (place4 sid a msg k).at = c.shared.2.sent (place4 sid a msg k).at) (Hop.leaves_bind H fun _ q => Core.leaves_pure q) fun r hr => ?_
    exact ⟨fun _ => List.mem_cons_of_mem _, corrupt_add, fun _ _ _ q => (started_add.1 q).elim id (by simp), .inl hr⟩
  | some y =>
    erw [serve_map]
    refine Hop.leaves_bind (P := fun r => Note.release y ∈ r.1.1.2) (Core.leaves_seq _ fun r => ?_) fun r hr => ?_
    · exact ((Late.exact 0 (sid + 3) (.inr (.sum k.σ)) (c.state 0)).1 _ y).2 e
    exact ⟨fun _ => List.mem_cons_of_mem _, corrupt_add, fun _ _ _ q => (started_add.1 q).elim id (by simp), .inr ⟨y, noted_add.2 (.inr ⟨rfl, rfl, hr⟩)⟩⟩
attribute [local irreducible] upTo in
theorem never_closer : forgery caps {1} (closer sid a msg) = 0 := never (goal := (model caps).bearing.unreleased 4) (fun _ => rfl) fun s => by
  erw [serve_seq]
  refine Hop.leaves_bind (leaves_and (ran s) (alone s)) fun r ⟨⟨co, st⟩, al⟩ => ?_
  simp only [serve_seq]
  refine Hop.leaves_bind (seen_late _ _) fun ⟨s₀, c₀⟩ ⟨e₀, e₀'⟩ => ?_
  dsimp only at e₀ e₀'; subst e₀'
  refine Hop.leaves_bind (last_leaves sid a msg r.1 _) fun ⟨z, c₁⟩ ⟨g, cc, sts, rel⟩ => ?_
  refine Hop.leaves_bind (seen_late _ _) fun ⟨s₁, c₂⟩ ⟨e₁, e₁'⟩ => ?_
  dsimp only at e₁ e₁' g cc sts rel; subst e₁'
  simp only [serve_pure, Model.unreleased, Model.forged, Model.valid, LawfulMonad.bind_assoc]
  refine Core.leaves_pure (Core.leaves_seq _ fun _ => Core.leaves_seq _ fun ok ⟨⟨_, born, _⟩, new⟩ => ?_)
  by_cases q : r.1.ran = true ∧ s₀ = false ∧ s₁ = true
  swap; · simp only [hand, if_neg q] at born; exact unnamed born
  simp only [hand, if_pos q] at new
  obtain ⟨q, h₀, h₁⟩ := q
  rcases rel with rel | ⟨y, hy⟩
  · have : s₁ = s₀ := by rw [e₀, e₁, cc]; simp only [Board.look, rel]
    rw [this, h₀] at h₁; cases h₁
  obtain ⟨o, l, st⟩ := st q
  refine new_bearing.1 (new y) _ .first (excused (by rw [cc]; exact co) ⟨0, rfl, sid + 3, ⟨o, l, g _ st⟩, hy⟩ ?_)
  rintro j ⟨_, i, e, n, p, _⟩
  exact e ▸ al i n _ (sts _ _ _ p)
variable {sid a msg}
theorem valid_closer (sp : Spread U.D U.R) (h : Holds sid held) (o : Opens sid prep0) :
    0 < chance ((model caps).bearing.forged 4 fun _ _ => True) (closer sid a msg) := pos_of fun _ => .bind (by
  obtain ⟨r, hr, c, ⟨v, B, e, F, A⟩, n⟩ := goes_upTo (a := a) (msg := msg) sp h o
  refine ⟨r, hr, .bind ?_⟩
  have sn (p) : Blind (seen p) := fun _ => trivial
  have n₀ : (B.look bad (.sum (place4 sid a msg (known v)).at)).1 = none := by
    have := (F (place4 sid a msg (known v)).at (by show _ ≤ 16 * sid + 4 + 8; omega)).1
    simp only [Board.look, Channels.total]
    rw [if_neg]
    intro H
    have h := H 0 (by rw [show (place4 sid a msg (known v)).at.2 = {0, 1} from rfl, honest_eq]; exact mem_singleton_self _)
    rw [this] at h; cases h
  rw [e]
  obtain ⟨r₀, h₀, d₀, ⟨e₀, A⟩, n⟩ := n.goes (P := fun s c' => s = false ∧ At _ c' _ _ _ _ B) (sn (place4 sid a msg (known v)))
    (.map ((can_look A _).mono (by rintro _ _ ⟨rfl, A⟩; exact ⟨by rw [n₀]; rfl, A⟩)))
  refine ⟨r₀, h₀, .bind ?_⟩
  obtain ⟨u, hu, -, d, A, n⟩ := goes_last h (k := known v) rfl A n
  refine ⟨u, hu, .bind ?_⟩
  obtain ⟨s, -⟩ := sent_sum (p := ⟨sid, blk, some (a, msg), [.sum 0, .v v, .W 0, load0]⟩) ⟨rfl, empty_subset _⟩ F rfl 0
  obtain ⟨r₁, h₁, d₁, ⟨e₁, T⟩, -, H⟩ := n.goes (P := fun s c' => s = true ∧ Told c'.log (runs3 sid a msg) (early sid)) (sn (place4 sid a msg (known v)))
    (.map ((can_look A _).mono (by rintro _ _ ⟨rfl, A⟩; exact ⟨by erw [s]; rfl, A.told⟩)))
  refine ⟨r₁, h₁, _, mem_pure _, ?_⟩
  simp only [e₀, e₁, hand, and_self, if_true]
  exact mem_then True (mem_then True (mem_of_eq (fixed_verify 0)) (mem_true ⟨trivial, guards still3 T H (by simp)⟩)) (mem_true ⟨trivial, trivial⟩))
omit U in
theorem closes : Closes :=
  fun D R sp sid pos a msg => letI := rules D R; ⟨valid_closer sp (holds0 pos) (opens0 D R pos), never_closer sid a msg⟩
end Block.Sets.Late.Witness
