import AllLive.Proof.Solvers.Outer
/-! # The simulator sets few points -/
noncomputable section
namespace AllLive.Proof.Sol
open Classical Common Common.Hop Function Rel Inner
open Finset hiding image
variable {r : Row} (C : Finset r.Party) (qs : ℕ)

theorem encard_put (s : Cover) (y : Fin 8 → Bytes) (o : Fin 8 → Out) : {x | s.put y o x ≠ none}.encard ≤ {x | s x ≠ none}.encard + 8 := by
  refine (Set.encard_le_encard (t := {x | s x ≠ none} ∪ Set.range y) fun x hx => ?_).trans ((Set.encard_union_le ..).trans ?_)
  · by_cases e : ∃ j, y j = x
    · exact .inr e
    · rw [Set.mem_setOf_eq, Cover.put, dif_neg e] at hx; exact .inl hx
  · rw [← Set.image_univ]; gcongr
    exact (Set.encard_image_le ..).trans (by simp)
theorem encard_puts {K : ℕ} (s : Cover) (y : Fin K → Fin 8 → Bytes) (o : Fin K → Fin 8 → Out) :
    {x | s.puts y o x ≠ none}.encard ≤ {x | s x ≠ none}.encard + (8 * K : ℕ) := by
  suffices ∀ (l : List (Fin K)) (s : Cover), {x | (l.foldl (fun s k => s.put (y k) (o k)) s) x ≠ none}.encard ≤
      {x | s x ≠ none}.encard + (8 * l.length : ℕ) by simpa [Cover.puts] using this (List.finRange K) s
  intro l
  induction l with
  | nil => simp
  | cons k l ih =>
    intro s
    refine (ih _).trans ((add_le_add_left (encard_put ..) _).trans_eq ?_)
    push_cast [List.length_cons]; ring
/-- Each set point comes from a complete session, and there are at most `qs` of them. -/
def Points (s : Inner.State r) : Prop := Full C s ∧ done s ≤ qs ∧ {y | s.set y ≠ none}.encard ≤ (8 * r.K * done s : ℕ)
variable {C qs}
theorem Points.kept {s : Inner.State r} (i : Points C qs s) {m : ℕ} {x y : Content r} (h : s.contents[m]? = some x) (e : y.plan = x.plan)
    (w : ∀ j, (x.w j).isSome → (y.w j).isSome) : Points C qs { s with contents := s.contents.set m y } := by
  have := done_set h y; rw [e] at this
  have d : done { s with contents := s.contents.set m y } = done s := Nat.add_right_cancel this
  exact ⟨(Rel.kept (qs := qs) i.1 h e w 0).1, d ▸ i.2.1, d ▸ i.2.2⟩
theorem points_answer (hash : Bytes → P Out) (x : Call r) (s : Inner.State r) (i : Points C qs s) :
    Leaves (fun y => Points C qs y.2) (Inner.answer C qs hash x s) := by
  cases x with
  | f y => exact leaves_map _ fun _ => i
  | start mu =>
    have d : done { s with contents := s.contents ++ [⟨mu, fun _ => none, none, false, fun _ => none, fun _ => none⟩] } = done s := by
      simp [done]
    refine ⟨fun z hz p => ?_, d ▸ i.2.1, d ▸ i.2.2⟩
    rcases List.mem_append.1 hz with a | a
    · exact i.1 z a p
    · rw [List.mem_singleton.1 a] at p; cases p
  | bind m j off =>
    rw [Inner.answer]; split
    · rename_i x h
      split_ifs with ok last
      · have none : x.plan = none := by
          by_contra p
          have := i.1 x (List.mem_of_getElem? h) (Option.isSome_iff_ne_none.2 p) j ok.2.1
          rw [ok.2.2.1] at this; cases this
        have lt : done s < qs := lt_of_le_of_lt (List.countP_mono_left fun z hz p => i.1 z hz p j ok.2.1) ok.2.2.2
        refine leaves_skip fun b => leaves_skip fun t => leaves_ite (fun _ => ⟨fun z hz p k hk => ?_, ?_, ?_⟩) i
        · rcases List.mem_or_eq_of_mem_set hz with u | rfl
          · exact i.1 z u p k hk
          · by_cases kj : k = j
            · subst kj; simp
            · simpa [update_of_ne kj] using last.2 k hk kj
        · simp only [done, done_fill h none]; exact lt
        · simp only [done, done_fill h none]
          refine (encard_puts ..).trans ((add_le_add_left i.2.2 _).trans_eq ?_)
          simp only [done]; push_cast; ring
      · refine leaves_map _ fun w => i.kept h rfl fun k hk => ?_
        by_cases kj : k = j
        · subst kj; simp
        · simpa [update_of_ne kj] using hk
      · exact i
    · exact i
  | flag m j streams =>
    rw [Inner.answer]; split
    · rename_i x h
      exact leaves_ite (fun _ => leaves_map _ fun _ => i.kept h rfl fun _ => id) i
    · exact i
  | respond m j want =>
    rw [Inner.answer]; split
    · rename_i x h
      split_ifs
      · exact i.kept h rfl fun _ => id
      · exact i
    · exact i
theorem calls_message (x : Call r) (hx : ¬ x.isOra) (s : Inner.State r) :
    Law.Calls (fun _ => true) (Inner.answer C qs call x s) (r.K * (9 * 2701)) := by
  cases x with
  | f y => exact absurd rfl hx
  | start mu => exact calls_pure _
  | bind m j off =>
    rw [Inner.answer]; split
    · split_ifs
      · refine zero_bind (calls_sample _) fun b => ?_
        show Law.Calls _ (each _ _ >>= _) _
        exact calls_le (m := 0) (calls_each fun _ => calls_attempt C s _ _ _) (fun _ => calls_ite (calls_pure _) (calls_pure _)) (by omega)
      · exact calls_map _ (calls_sample _)
      · exact calls_pure _
    · exact calls_pure _
  | flag m j streams =>
    rw [Inner.answer]; split
    · exact calls_ite (calls_map _ (calls_sample _)) (calls_pure _)
    · exact calls_pure _
  | respond m j want => rw [Inner.answer]; exact calls_pure _
theorem spends_above {α : Type} {p : P α} {n : ℕ} {E : α → ℕ → Prop} (h : Law.Spends (fun _ => true) p n E) :
    Law.Spends (Sum.elim (fun _ => true) fun _ => true) (upper p) n E := by
  induction p generalizing n with
  | ret x => exact h
  | draw μ k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem calls_above {α : Type} {p : P α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls (Sum.elim (fun _ => true) fun _ => true) (upper p) n := Law.calls_iff.2 (spends_above (Law.calls_iff.1 h))
theorem points_begin (a star x) : Points C qs (Inner.begin C a star x).2 :=
  ⟨by simp [Full, Inner.begin], by simp [done, Inner.begin], by simp [Inner.begin]⟩
theorem host_keeps (x : Call r) (s) (hx : ¬ x.isOra) (i : Points C qs s) : Law.Spends (Sum.elim (fun _ => true) fun _ => true)
    (upper (Inner.answer C qs call x s)) (r.K * (9 * 2701) + 6) fun y _ => Points C qs y.2 :=
  spends_above (spends_of (Law.calls_mono (calls_message x hx s) (by omega)) (points_answer _ x s i))
variable (S : Finset r.Party)
theorem toKey_steps : (toKey C qs S).Steps Call.isOra (Sum.elim (fun _ => true) fun _ => true) (Points C qs) (r.K * (9 * 2701) + 6) :=
  ⟨fun _ _ _ _ _ => points_begin .., host_keeps, fun o s _ => calls_map _ (calls_above (Law.calls_mono (calls_add (n := 4) (m := 2 + 0)
    (calls_accepts (calls_look' _) ..) fun _ => calls_add (calls_digest (calls_look' _) ..) fun _ => calls_pure _) (by omega)))⟩
theorem toTarget_steps : (toTarget C qs S).Steps Call.isOra (Sum.elim (fun _ => true) fun _ => true) (Points C qs) (r.K * (9 * 2701) + 6) :=
  ⟨fun _ _ _ => points_begin .., host_keeps, fun o s _ =>
    calls_map _ (calls_above (Law.calls_mono (calls_recompute (calls_look' _) ..) (by omega)))⟩
theorem host_profile (x : Call r) (s : Inner.State r) (hx : x.isOra) :
    ∃ f, upper (Inner.answer C qs call x s) = (·, s) <$> f ∧ ∀ k, Weigh (fun _ => true) k f k := by
  cases x with
  | f y =>
    refine ⟨upper (look call s.set y), Common.via_map .., fun k => ?_⟩
    unfold look; cases s.set y
    · exact ⟨rfl, le_rfl, fun _ => trivial⟩
    · trivial
  | _ => cases hx
end AllLive.Proof.Sol
