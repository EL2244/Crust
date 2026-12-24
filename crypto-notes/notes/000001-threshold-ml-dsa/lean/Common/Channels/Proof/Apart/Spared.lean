import Common.Channels.Proof.Apart.Calls
/-! # The simulator makes a cut party no offer -/
noncomputable section
namespace Common.Channels.Apart
open Classical Finset Function Common.Threshold Suite Prog
variable {τ : Types} [LinearOrder τ.Id] {O Q α β : Type} {RO : O → Type} {R : Q → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ}
  {Γ : Suite ρ} (bad : τ.Id → Prop) (k : τ.Id) (a : ρ.At)

/-- The look makes party `k` no offer at `a`. -/
def Spares : Look ρ → Prop | .offer i σ _ => i = k → ∀ y ∈ σ, y.1 ≠ a | _ => True
def Sparing : Move P.onBoard → Prop | .ideal _ (.inr (.inr y)) => Spares k a y | _ => True
theorem again_keeps (i r) : ∀ l (w : Extra Γ), Leaves (·.2.cut = w.cut) (again bad i a r l w : Prog Q R _)
  | [], _ => rfl
  | y :: l, w => by
    rw [again]
    split_ifs
    exacts [(leaves_all _).bind fun z _ => Leaves.map _ (again_keeps i r l { w with tags := z.2 }), Leaves.map _ (again_keeps i r l { w with tags := w.tags })]
theorem remake_cut (i e) (w : Extra Γ) (x m) : Leaves (·.2.cut = w.cut) (remake bad i e w x m : Prog Q R _) := by
  unfold remake
  split
  · split_ifs; exacts [fun _ => rfl, rfl]
  · exact Leaves.map _ (Leaves.of_forall (fun _ => rfl) _)
  · exact Leaves.map _ (Leaves.of_forall (fun _ => rfl) _)
  · exact Leaves.map _ (again_keeps ..)
  · rfl
theorem only_mono {G G' : Q → Prop} {p : Prog Q R β} (h : Only G p) (le : ∀ y, G y → G' y) : Only G' p := by
  induction p with
  | ret => trivial
  | draw d f ih => exact fun b => ih b (h b)
  | ask y f ih => exact ⟨le y h.1, fun r => ih r (h.2 r)⟩
theorem emits_cut (i n e) : ∀ (l : List (Act ρ Unit Unit)) (s : Sim Γ × Extra Γ),
    Only (Spares k a) (emitAll (emit bad i n e) l s) ∧ Leaves (·.2.2.cut = s.2.cut) (emitAll (emit bad i n e) l s)
  | [], _ => ⟨trivial, rfl⟩
  | x :: l, s => by
    refine ⟨Only.bind (Only.bind (only_mono (only_emit ..) fun y h => ?_) fun _ => (only_mono (none_remake ..) fun _ h => h.elim).map _)
      fun _ => (emits_cut i n e l _).1.bind fun _ => .pure _, Leaves.bind (P := (·.2.2.cut = s.2.cut))
      ((leaves_all _).bind fun _ _ => Leaves.map _ (remake_cut ..)) fun r h => (emits_cut i n e l _).2.bind fun _ c => c.trans h⟩
    cases x <;> first | exact h.elim | (cases h.2; trivial) | (cases h; trivial)
variable {bad k a}
theorem answer_spares (b x) (s : Sim Γ × Extra Γ) (hs : Lonely bad s.2.cut k a) :
    Only (Sparing k a) (answer (P := P) bad b x s) ∧ Leaves (Lonely bad ·.2.2.cut k a) (answer (P := P) bad b x s) := by
  have look {β : Type} {p : Looks ρ β} (h : Only (Spares k a) p) : Only (Sparing k a) (looking (P := P) p) :=
    Only.via (fun _ h => by exact ⟨h, fun _ => trivial⟩) h
  have kept {β : Type} {T : β → Prop} {p : Looks ρ β} (h : Leaves T p) : Leaves T (looking (P := P) p) := by
    induction p with
    | ret => exact h
    | draw d f ih => exact fun b => ih b (h b)
    | ask y f ih => exact fun _ => ih _ (h _)
  rcases x with (x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩) | p
  · exact ⟨⟨trivial, fun _ => trivial⟩, fun _ => hs⟩
  · refine ⟨Only.bind (look (Only.bind (only_run ..) fun r => ?_)) fun _ => Only.bind ⟨trivial, fun _ => trivial⟩ fun o => ?_,
      (leaves_all _).bind fun u _ => (leaves_all _).bind fun o _ => ?_⟩
    · refine ⟨fun e y m c => ?_, fun _ => trivial⟩
      subst e c
      generalize x.elim (fun _ => Proof.none) (·.2) = e at m
      split_ifs at m
      swap; · cases m
      unfold screen at m
      split_ifs at m with l
      · cases m
      · cases e <;> cases m
        exact l ⟨_, rfl, hs⟩
    · cases o with
      | none => trivial
      | some o => exact Only.bind (look (Only.bind (only_look (y := .heads) trivial) fun _ => (emits_cut ..).1)) fun _ => .pure _
    · cases o with
      | none => exact hs
      | some o =>
        refine Leaves.bind (kept (T := fun r : List Γ.Msg × Sim Γ × Extra Γ => r.2.2.cut = s.2.cut)
          ((leaves_all _).bind fun _ _ => (emits_cut bad k a _ _ _ _ (u.2, s.2)).2)) fun r e => ?_
        show Lonely bad r.2.2.cut k a
        rwa [e]
  · exact ⟨trivial, hs⟩
  · exact ⟨⟨trivial, fun _ => trivial⟩, fun _ => hs⟩
  · refine ⟨Only.map _ ?_, Leaves.map _ (Leaves.of_forall (fun _ => hs) _)⟩
    rw [Sim.answer]; split_ifs
    exacts [(look (only_run ..)).map _, trivial]
  · exact ⟨trivial, hs.imp fun j h => ⟨h.1, h.2.1, Or.inl h.2.2⟩⟩
theorem serve_spares (b) (p : Prog (Move (Real P Γ) ⊕ Cut Γ) (Two Move.Reply fun _ => Unit) α) (s : Sim Γ × Extra Γ)
    (hs : Lonely bad s.2.cut k a) : Only (Sparing k a) (p.serve (answer (P := P) bad b) s) := by
  have bind {β γ : Type} {T : β → Prop} {p : Moves P β} {f : β → Moves P γ} (h : Only (Sparing k a) p)
      (l : Leaves T p) (c : ∀ b, T b → Only (Sparing k a) (f b)) : Only (Sparing k a) (p.bind f) := by
    induction p with
    | ret b => exact c b l
    | draw d g ih => exact fun b => ih b (h b) (l b)
    | ask y g ih => exact ⟨h.1, fun r => ih r (h.2 r) (l r)⟩
  induction p generalizing s with
  | ret => trivial
  | draw d f ih => exact fun b => ih b s hs
  | ask x f ih => exact bind (answer_spares b x s hs).1 (answer_spares b x s hs).2 fun r hr => ih _ _ hr
end Common.Channels.Apart
