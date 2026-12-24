import Rime.Witness.OpenForm.Ends
open Rime.OpenForm.Blame
noncomputable section
namespace Rime.Witness.OpenForm
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open Rime.Live (fine)
abbrev V0 := Value two (world true false)
theorem not_holds {r} {p : Prop} (h : ¬ p) : ¬ Holds none r p := fun x => x.elim nofun h
theorem succ_ne : ∀ a : Fin 256, a + 1 ≠ a := by decide +kernel
theorem both {r l n} (lie : V0 → V0) {P P' : Seed → Prop} (h : Ending none lie l n P) (h' : Ending (some r) lie l n P')
    (a : ¬ P f0) (b : ∀ f, P' f) : Some True fun ℓ W τ A => ∃ lie : Lie ℓ W, (∃ s, Ends none lie τ A s ∧ s.guilty ∧ Clean τ s) ∧
      ∀ s, Ends (some r) lie τ A s → s.guilty = false := some_true (fun _ => script l) ⟨lie, h.named a, h'.free b⟩
def onCommit (sw : Index two → Wrap 2) (φ : Digests two → Digests two) : V0 → V0
  | .commit v => .commit (v.1, sw, φ v.2.2.1, v.2.2.2) | x => x
def onReveal (φ : Seed × List Seed × Key × Bytes × Bytes → Seed × List Seed × Key × Bytes × Bytes) : V0 → V0
  | .reveal v => .reveal (φ v) | x => x
def onSign (φ : (Fin 9 → Outcome) → Fin 9 → Outcome) : V0 → V0 | .sign v => .sign (φ v) | x => x
theorem at_commit (off sw) : Ending off (onCommit sw id) (to3 0 0 []) 3 fun f => Holds off .cm ((0 : Seed) 0 = 0) ∧
    Holds off .range (∀ k, (unwrap (sw k)).isSome) ∧ Holds off .sig (((0, ctxOpen, msg true 0 0) : Key × Bytes × Bytes) =
      (0, ctxOpen, signed (tag 6 0 0) 1 (tag 9 0 (bit 0)))) ∧ Holds off .seed (byte false f = byte false f) ∧
    Holds off .nonce (∀ k ∈ audited 9 0, sw k = 0) :=
  end3 (c := id) (.inr rfl) (fun _ => rfl) (fun _ _ => rfl) fun _ => by rw [ite_self]; rfl
theorem at_reveal (off φ sd sig) (c : Fin 256 → Fin 256) (h : ∀ a, φ (0, nsOf a, 0, ctxOpen, msg true 0 0) = (sd, nsOf (c a), sig)) :
    Ending off (onReveal φ) (to3 0 0 []) 3 fun f => Holds off .cm (sd 0 = 0) ∧
    Holds off .range (∀ k, (unwrap ((0 : Index two → Wrap 2) k)).isSome) ∧
    Holds off .sig (sig = (0, ctxOpen, signed (tag 6 0 0) 1 (tag 9 0 (bit 0)))) ∧ Holds off .seed (c (byte false f) = byte false f) ∧
    Holds off .nonce (∀ k ∈ audited 9 0, (0 : Index two → Wrap 2) k = 0) :=
  end3 (.inr rfl) (fun _ => rfl) (fun _ _ => rfl) fun a => by rw [ite_self]; exact congrArg Value.reveal (h a)
theorem at_sign (off φ) (w : Fin 256 → Fin 9 → Outcome) (h : ∀ a, φ (outs a) = w a) : Ending off (onSign φ) (to4 []) 4 fun f =>
    (∀ m, Per off (byte false f) (bit 0) m (w (byte false f) m)) ∧ Holds off .sum (sumTest P0 (answers (w (byte false f)))) :=
  end4 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun a => congrArg Value.sign (h a)
def wide (k : Index two) : Wrap 2 := if k ∈ audited 9 0 then 0 else fun _ => 1024
theorem wide_out : ¬ ∀ k, (unwrap (wide k)).isSome := fun h => by
  have := h j0
  rw [wide, if_neg (show j0 ∉ audited 9 0 from live_not_audited 9 0 0), unwrap, if_neg fun x => absurd (x 0) (by decide)] at this
  cases this
theorem one_in (k : Index two) : (unwrap ((fun _ _ => 1 : Index two → Wrap 2) k)).isSome := by
  rw [unwrap, if_pos fun _ => by show (1 : ZMod (2 ^ bits 2)).val < 1024; decide]; rfl
theorem signed_ne (g i c) : signed g i c ≠ [] := by simp [signed]
def first (x : Outcome) (v : Fin 9 → Outcome) : Fin 9 → Outcome := fun m => if m = 0 then x else v m
theorem first_outs (x a) : first x (outs a) = shape x a := by funext m; unfold first shape outs; split <;> rfl
def bump : Outcome → Outcome | .excuse cs => .excuse (cs + 1) | x => x
theorem bump_outs (a) : (bump ∘ ·) (outs a) = shape (.answer 0) (a + 1) := by
  funext m; show bump (outs a m) = _; unfold shape outs; split <;> rfl
theorem tests : Tests := by
  simp only [Tests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  have z : ∀ {off : Option Rule}, Holds off .nonce (∀ k ∈ audited 9 0, (0 : Index two → Wrap 2) k = 0) := .inr fun _ _ => rfl
  have s1 {off : Option Rule} (c) : Holds off .sum (sumTest P0 (answers (shape (.answer 0) c))) :=
    .inr (by rw [answers_one]; exact Live.sum_one P0 P0_mem)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h off := end2 (off := off) (lie := onCommit 0 fun l k => ((l k).1 + 1, (l k).2)) (sw := 0)
      (list := fun a k => ((listOf a k).1 + 1, (listOf a k).2)) (fun _ => rfl) fun _ _ => rfl
    exact both _ (h _) (h _) (not_holds (succ_ne _)) fun _ => .inl rfl
  · have h off := at_reveal off (fun x => (1, x.2)) 1 _ id fun _ => rfl
    exact both _ (h _) (h _) (fun x => not_holds (by decide) x.1) fun _ => ⟨.inl rfl, .inr range_zero, .inr rfl, .inr rfl, z⟩
  · exact both _ (at_commit _ wide) (at_commit _ wide) (fun x => not_holds wide_out x.2.1) fun _ =>
      ⟨.inr rfl, .inl rfl, .inr rfl, .inr rfl, .inr fun k hk => if_pos hk⟩
  · have h off := at_reveal off (fun x => (x.1, x.2.1, 0, ctxOpen, [])) 0 _ id fun _ => rfl
    exact both _ (h _) (h _) (fun x => not_holds (fun e => signed_ne _ _ _ (congrArg (·.2.2) e).symm) x.2.2.1) fun _ =>
      ⟨.inr rfl, .inr range_zero, .inl rfl, .inr rfl, z⟩
  · have h off := at_reveal off (fun x => (x.1, x.2.1.map (· + 1), x.2.2)) 0 (0, ctxOpen, msg true 0 0) (· + 1) fun a => by
      simp only [nsOf, List.map_map]; rfl
    exact both _ (h _) (h _) (fun x => not_holds (succ_ne _) x.2.2.2.1) fun _ => ⟨.inr rfl, .inr range_zero, .inr rfl, .inl rfl, z⟩
  · obtain ⟨k, hk⟩ := audited_ne
    exact both _ (at_commit _ fun _ _ => 1) (at_commit _ fun _ _ => 1)
      (fun x => not_holds (fun e => absurd (show (1 : ZMod (2 ^ bits 2)) = 0 from congrFun (e k hk) 0) (by decide)) x.2.2.2.2)
      fun _ => ⟨.inr rfl, .inr one_in, .inr rfl, .inr rfl, .inl rfl⟩
  · have h off := at_sign off (fun _ _ => .idle) (fun _ _ => .idle) fun _ => rfl
    exact both _ (h _) (h _) (fun x => not_holds id (x.1 0)) fun _ =>
      ⟨fun _ => .inl rfl, .inr (by rw [answers_none fun _ _ e => by cases e]; exact sum_nil)⟩
  · have h off := at_sign off _ _ (first_outs (.answer long))
    exact both _ (h _) (h _) (fun x => not_holds short_long (x.1 0)) fun _ =>
      ⟨per_shape (.inl rfl) (.inr rfl), .inr (by rw [answers_one]; exact sum_long)⟩
  · have h off := at_sign off _ _ bump_outs
    exact both _ (h _) (h _) (fun x => not_holds (succ_ne _) (x.1 1).1) fun _ =>
      ⟨per_shape (.inr (Live.short_zero _)) (.inl rfl), s1 _⟩
  · have h off := at_sign off (fun v _ => v 1) (fun a => shape (.excuse fun _ => a) a) fun a => by
      funext m; unfold shape; split <;> rfl
    refine both _ (h _) (h _) (fun x => not_holds ?_ (x.1 0).2) fun _ => ⟨per_shape ⟨.inr rfl, .inl rfl⟩ (.inr rfl),
      .inr (by rw [answers_none fun m _ => by unfold shape; split <;> nofun]; exact sum_nil)⟩
    rw [flo_zero, upOf, if_pos ((live_j0 0).2 rfl)]; exact phi_pos
  · have h off := at_sign off _ _ (first_outs (.answer along))
    exact both _ (h _) (h _) (fun x => not_holds (by rw [answers_one]; exact sum_along) x.2) fun _ =>
      ⟨per_shape (.inr short_along) (.inr rfl), .inl rfl⟩
end Rime.Witness.OpenForm
