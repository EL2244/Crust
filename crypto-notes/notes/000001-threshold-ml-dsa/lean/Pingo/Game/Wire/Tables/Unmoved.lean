import Pingo.Game.Wire.Tables.Quiet

/-! # Pingo: quiet changes keep the names and the desks -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s s' : Mir Γ} {L L' : Rec Γ} {h : Ghost Γ}

section Record
variable (r : L <:+ L')
include r
@[gcongr] theorem gave_up {p d} : L.Gave p d → L'.Gave p d := (·.mono r)
@[gcongr] theorem turned_up {tr pid Y m} : L.Turned tr pid Y m → L'.Turned tr pid Y m := (·.mono r)
@[gcongr] theorem opens_up {Y m pid b k j v} : L.Opens Y m pid b k j v → L'.Opens Y m pid b k j v := (·.mono r)
@[gcongr] theorem reads_up {Y v p x} : L.Reads Y v p x → L'.Reads Y v p x := (·.mono r)
@[gcongr] theorem digests_up {msg mu} : L.Digests key msg mu → L'.Digests key msg mu := (·.mono r)
@[gcongr] theorem later_up {P} : L.Later P → L'.Later P := (·.mono r)
@[gcongr] theorem twisted_up {Y j pid tr b} : Twisted s L Y j pid tr b → Twisted s L' Y j pid tr b := by
  unfold Twisted; gcongr <;> exact fun m => r.subset m
@[gcongr] theorem block_up {Y j pid tr b u} : BlockOk g s L Y j pid tr b u → BlockOk g s L' Y j pid tr b u := by
  cases u <;> simp only [BlockOk] <;> gcongr <;> exact fun m => r.subset m
theorem stage_up {n Y j u} : StageOk g s L h n Y j u → StageOk g s L' h n Y j u := by
  cases u <;> simp only [StageOk] <;> gcongr <;> exact fun m => r.subset m
theorem names_up (N : Names g C key s L h) : Names g C key s L' h := by
  refine { N with
    layout := ?_, owner := ?_, listed := ?_, ready := ?_, late := ?_, live := ?_, tossed := ?_, content := ?_, bound := ?_, replied := ?_
    closed := ?_, picks := ?_, scored := ?_, viewed := ?_ }
  · have := N.layout; revert this; gcongr <;> exact fun m => r.subset m
  · have := N.owner; revert this; gcongr <;> exact fun m => r.subset m
  · have := N.listed; revert this; gcongr <;> exact fun m => r.subset m
  · have := N.ready; revert this; gcongr <;> exact fun m => r.subset m
  · have := N.late; revert this; gcongr <;> exact fun m => r.subset m
  · have := N.live; revert this; gcongr <;> exact fun m => r.subset m
  · have := N.tossed; revert this; gcongr <;> exact fun m => r.subset m
  · have := N.content; revert this; gcongr <;> exact fun m => r.subset m
  · have := N.bound; revert this; gcongr <;> exact fun m => r.subset m
  · have := N.replied; revert this; gcongr <;> exact fun m => r.subset m
  · have := N.closed; revert this; gcongr <;> exact fun m => r.subset m
  · have := N.picks; revert this; gcongr <;> exact fun m => r.subset m
  · have := N.scored; revert this; gcongr <;> exact fun m => r.subset m
  · have := N.viewed; revert this; dsimp only; gcongr <;> exact fun m => r.subset m
end Record
namespace Quiet
variable (q : Quiet C s L s' L')
include q
theorem lawful (w : ∀ e l, e :: l <:+ s.ledger → ∃ pick, Ledger.Allows C s.truth.tapes l pick e.1) :
    ∀ e l, e :: l <:+ s'.ledger → ∃ pick, Ledger.Allows C s'.truth.tapes l pick e.1 := by
  obtain ⟨l, e, u⟩ := q.ledger
  have r := q.reads
  rw [q.tapes, e]; rw [e] at r; clear e
  induction l with
  | nil => exact w
  | cons x l ih =>
    intro e l' m
    rcases List.suffix_cons_iff.1 m with m | m
    · cases m
      obtain ⟨x, a⟩ := x
      have t := u _ List.mem_cons_self
      refine ⟨fun _ _ _ => none, ?_⟩
      cases x <;> first | exact t.elim | trivial | skip
      refine (r _ _ (has_cons.2 (.inl rfl))).elim (fun ⟨b, m⟩ => ?_) id
      obtain ⟨l₁, l₂, e⟩ := List.append_of_mem m
      exact (w _ l₂ (e ▸ List.suffix_append _ _)).choose_spec
    · exact ih (fun e m => u e (List.mem_cons_of_mem _ m)) (fun G c h => r G c h.cons) e l' m
theorem entries {P : Option (Dig × Place Γ) → Prop} (n : P none) (H : ∀ e ∈ s.ledger, P (Ledger.about s.ledger e.1)) :
    ∀ e ∈ s'.ledger, P (Ledger.about s'.ledger e.1) := by
  rintro ⟨x, a⟩ m
  rw [q.about]
  by_cases t : tries x
  · cases x <;> first | exact n | exact t.elim
  · exact H _ ((q.mem t).1 m)
theorem block {Y j pid tr b u} (B : BlockOk g s L Y j pid tr b u) : BlockOk g s' L' Y j pid tr b u := by
  have B := block_up q.record B
  obtain ⟨t, c, l, d, rfl⟩ := q.form
  cases u <;> simp only [BlockOk, Unbound, Bound, Mute, Leaves, Twisted, q.place, q.scene, q.twist, q.scored, q.proved, q.weighed, q.folded,
    q.has' (.bind ..) id, q.has' (.respond ..) id, q.has' (.part ..) id, q.has' (.leaf ..) id, q.has' (.commit ..) id,
    q.has' (.prove ..) id] <;> exact B
theorem stage {n Y j u} (B : StageOk g s L h n Y j u) : StageOk g s' L' h n Y j u := by
  have bl {pid tr b v} : BlockOk g s L' Y j pid tr b v → BlockOk g s' L' Y j pid tr b v :=
    Quiet.block { q with record := List.suffix_rfl }
  have B := stage_up q.record B
  have desk : s'.book.desk = s.book.desk := by rw [q.book]
  cases u <;> simp only [StageOk, Kappas, q.layout, q.listed, q.tapes, desk, q.has' (.point ..) id, q.got' (.kappa ..) id] at B ⊢
  case started => exact ⟨B.1, B.2.1, B.2.2.1, B.2.2.2.1, q.entries (P := (· ≠ _)) (by simp) B.2.2.2.2⟩
  all_goals revert B; gcongr <;> exact bl
theorem names (N : Names g C key s L h) : Names g C key s' L' h := by
  have N := names_up q.record N
  have lawful := q.lawful N.lawful
  have about := q.entries (P := fun o => ∀ y ∈ o, h.owner y.1 y.2 ≠ none) (by simp) N.about
  obtain ⟨t, c, l, d, rfl⟩ := q.form
  cases N
  constructor <;> first | assumption | simp only [q.layout, q.listed, q.place, q.scene, q.tossed, q.scored, q.proved, q.own,
    q.mem (x := .coins _) id, q.got' (.coins _) id, q.has' (.point ..) id, q.has' (.commit ..) id, q.has' (.bind ..) id,
    q.has' (.gate ..) id, q.has' (.reply ..) id, q.has' (.opens ..) id, q.has' (.respond ..) id, q.has' (.part ..) id] <;> assumption
theorem shut (S : Shut C s) : Shut C s' := by
  obtain ⟨t, c, l, d, rfl⟩ := q.form
  simp only [Shut, q.place]; exact S
theorem vault {r v} (V : VaultOk s r v) : VaultOk s' r v := by
  unfold VaultOk at V ⊢
  simp only [q.att, q.sd, q.has' (.commit ..) id]; exact V
theorem agree {p part c} (M : Match C s p part c) : Match C s' p part c := by
  have v {r v} : VaultOk s r v → VaultOk s' r v := q.vault
  obtain ⟨t, c, l, d, rfl⟩ := q.form
  exact { M with state := fun i n => let ⟨a, b, c, d⟩ := M.state i n; ⟨a, b, c, fun n => v (d n)⟩ }
theorem desks (D : Desks g C s L h) : Desks g C s' L' h := by
  have v {n Y j u} : StageOk g s L h n Y j u → StageOk g s' L' h n Y j u := q.stage
  obtain ⟨t, c, l, d, rfl⟩ := q.form
  exact { D with pool := fun i n r e => let ⟨a, b, c, d, f⟩ := D.pool i n r e; ⟨a, b, c, d, v f⟩ }
end Quiet
theorem unmoved : Unmoved := fun _ _ _ _ _ _ _ q =>
  ⟨q.names, q.shut, fun _ _ _ _ => q.stage, fun _ _ _ _ _ _ => q.block, fun _ => q.agree⟩
end Pingo.Game
