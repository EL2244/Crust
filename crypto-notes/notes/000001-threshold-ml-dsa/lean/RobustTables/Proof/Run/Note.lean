import RobustTables.Proof.Run.NoteMoves

/-! # The run for `u`: the record of the simulator follows the state of the holders -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
namespace Note
variable {p : Profile} {X : Firm p} {C : Finset p.Party} {key : Key} {F F' : X.Front} {made : Set Item} {x : X.Move} {r : x.Reply}

theorem strip_note (F : X.Front) (made : Set Item) (x : X.Move) : strip (F.note made x) = (strip F).note made x := by
  unfold Front.note; split <;> first | rfl | (split_ifs with h h' h' <;> first | rfl | exact absurd h h' | exact absurd h' h)
theorem note_names {y m} (h : F.names y = some m) : (F.note made x).names y = some m := by
  unfold Front.note; split <;> first | exact h | (split_ifs with c <;> first | exact h | skip)
  next z _ _ =>
    show update F.names z _ y = _
    rwa [update_of_ne fun e => by rw [e, c.1] at h; cases h]
theorem note_named {y} (h : (F.note made x).names (some y) ≠ none) : F.names (some y) ≠ none ∨ y ∈ made := by
  revert h
  unfold Front.note; split <;> first | exact .inl | (split_ifs with c <;> first | exact .inl | skip)
  next z _ _ =>
    intro h
    by_cases e : some y = z
    · exact .inr (c.2 y (e ▸ rfl))
    · exact .inl (by rwa [show Front.names _ = update F.names z _ from rfl, update_of_ne e] at h)
theorem move_stage {j j' : p.Party} {b b' : Name} {s t : Firm.Stage} (h : (F.move j b s).stage j' b' = t) : F.stage j' b' = t ∨ (j' = j ∧ b' = b ∧ s = t) := by
  by_cases e : j' = j
  · subst e
    by_cases e' : b' = b
    · subst e'; exact .inr ⟨rfl, rfl, by simpa [Front.move] using h⟩
    · exact .inl (by simpa [Front.move, e'] using h)
  · exact .inl (by simpa [Front.move, e] using h)
theorem note_stage {j b} (h : (F.note made x).stage j b = .locked ∨ (F.note made x).stage j b = .ready) :
    F.stage j b = .locked ∨ F.stage j b = .ready := by
  have mv {j' b' s} (k : s = .locked ∨ s = .ready → F.stage j' b' = .locked)
      (h : (F.move j' b' s).stage j b = .locked ∨ (F.move j' b' s).stage j b = .ready) : F.stage j b = .locked ∨ F.stage j b = .ready := by
    rcases h with h | h <;> rcases move_stage h with g | ⟨rfl, rfl, g⟩
    exacts [.inl g, .inl (k (.inl g)), .inr g, .inl (k (.inr g))]
  revert h
  unfold Front.note; split
  · split_ifs <;> exact id
  · split_ifs <;> exact id
  · split_ifs with c; exacts [mv fun _ => c.1, id]
  · split_ifs; exacts [mv nofun, id]
  · exact mv nofun
  · next j' _ =>
    intro h
    by_cases e : j = j'
    · subst e
      simp only [update_self] at h
      split_ifs at h <;> simp at h
    · simpa only [update_of_ne e] using h
  · exact id
theorem note_chosen : (F.note made x).chosen = F.chosen ∨ ∃ j b K, x = .pass j b K ∧ (F.note made x).chosen = update F.chosen b (some K) := by
  unfold Front.note; split <;> first | exact .inl rfl | (split_ifs <;> first | exact .inl rfl | exact .inr ⟨_, _, _, rfl, rfl⟩)

theorem Fronted.cases (h : Fronted C F F' made x r) : strip F' = strip (F.note made x) ∨
    ∃ j b, F.MayLock C j b ∧ strip F' = strip (F.move j b .locked) := by
  cases x with
  | lock j b => exact h.elim (fun e => .inl (e.2 ▸ rfl)) fun e => .inr ⟨j, b, e.2⟩
  | _ => exact .inl h

variable {B B' : Book p} {V V' : Vault p}
theorem Moved.cases (h : Moved key B B' V V' x r) : B.made ⊆ B'.made ∧ (V'.nonces = V.nonces ∨ ∃ a k e y z μ, .attempt a ∉ B.made ∧
    V'.nonces = update V.nonces a ⟨⟨k, e⟩, y, z, μ⟩ ∧ e = (fun i => (product y key.2 i : Short)) - ∑ U, k U - z) := by
  have same (h : Same B B' V V') : B.made ⊆ B'.made ∧ (V'.nonces = V.nonces ∨ ∃ a k e y z μ, .attempt a ∉ B.made ∧
      V'.nonces = update V.nonces a ⟨⟨k, e⟩, y, z, μ⟩ ∧ e = (fun i => (product y key.2 i : Short)) - ∑ U, k U - z) := ⟨h.made.ge, .inl h.nonces⟩
  cases x with
  | late x =>
    cases x with
    | call y n =>
      cases y with
      | key => exact ⟨h.1.ge, .inl h.2.2⟩
      | coin | kit => exact ⟨by rw [h.1]; split_ifs <;> simp, .inl h.2.2⟩
      | nonce a k =>
        obtain ⟨_ | e, m⟩ := r
        · exact same h
        · obtain ⟨new, md, -, y, z, μ, h⟩ := h
          exact ⟨md ▸ Set.subset_insert _ _, .inr ⟨a, k, e, y, z, μ, new, h⟩⟩
      | _ => exact same h
    | _ => exact same h
  | _ => exact same h

theorem noteOf_eq {s s' : X.State} {n : Notebook X} (f : strip s'.1 = n.front) (m : s'.2.1.desk.book.made = n.made)
    (k : s'.2.1.desk.book.key ≠ none ↔ n.keyed) (e : (fun a => (s'.2.2.nonces a).reply) = n.e) : noteOf s' = n := by
  obtain ⟨_, _, _, _⟩ := n
  dsimp only at f m k e
  subst f m e
  rw [← propext k]; rfl

theorem noted_after {s s' : X.State} (f : Fronted C s.1 s'.1 s.2.1.desk.book.made x r)
    (h : Moved key s.2.1.desk.book s'.2.1.desk.book s.2.2 s'.2.2 x r) : noteOf s' = (noteOf s).after x r := by
  have same {F : X.Front} (h : Same s.2.1.desk.book s'.2.1.desk.book s.2.2 s'.2.2) (f : strip s'.1 = F) : noteOf s' = { noteOf s with front := F } :=
    noteOf_eq (s := s) f h.made (by rw [h.key]; rfl) (by rw [h.nonces]; rfl)
  cases x with
  | lock j b =>
    simp only [Notebook.after]
    rcases f with ⟨e, f⟩ | ⟨e, -, f⟩
    · rw [if_pos e]; exact same h (f ▸ rfl)
    · rw [if_neg e]; exact same h f
  | late x =>
    cases x with
    | call y n =>
      cases y with
      | key => exact noteOf_eq (s := s) f h.1 h.2.1 (by rw [h.2.2]; rfl)
      | coin c =>
        simp only [Notebook.after]
        split_ifs with k
        · exact noteOf_eq (s := s) f (h.1.trans (if_pos k)) (by rw [h.2.1]; rfl) (by rw [h.2.2]; rfl)
        · exact noteOf_eq (s := s) f (h.1.trans (if_neg k)) (by rw [h.2.1]; rfl) (by rw [h.2.2]; rfl)
      | kit κ k =>
        simp only [Notebook.after]
        split_ifs with k
        · exact noteOf_eq (s := s) f (h.1.trans (if_pos k)) (by rw [h.2.1]; rfl) (by rw [h.2.2]; rfl)
        · exact noteOf_eq (s := s) f (h.1.trans (if_neg k)) (by rw [h.2.1]; rfl) (by rw [h.2.2]; rfl)
      | nonce a k =>
        obtain ⟨_ | e, m⟩ := r
        · exact same h f
        · obtain ⟨-, md, ky, y, z, μ, h, -⟩ := h
          refine noteOf_eq (s := s) f md (by rw [ky]; rfl) (funext fun a' => ?_)
          show _ = update (fun a => (s.2.2.nonces a).reply) a e a'
          rw [h]
          by_cases c : a' = a
          · subst c; simp only [update_self]
          · simp only [update_of_ne c]
      | _ => exact same h (f.trans (strip_note ..))
    | _ => exact same h (f.trans (strip_note ..))
  | _ => exact same h (f.trans (strip_note ..))

theorem product_zero (s : Pair) : product 0 s = 0 := by
  have z (m : ℕ) (s : Vec m ℤ) : cross (0 : Vec m ℤ) s = 0 := by
    funext c; simp [cross, Negacyclic.mul, Negacyclic.elt]
  simp [product, z]
end Note
open Note

theorem noted {p : Profile} (X : Firm p) (C : Finset p.Party) : Noted X C := by
  intro β g C' N key
  refine ⟨⟨fun a => ?_, fun _ h => absurd rfl h, fun _ _ h => by simp at h⟩, fun x s t k r hr => ?_⟩
  · funext i; simp [reply, trueUnder, product_zero]
  obtain ⟨f, h⟩ := (move_ends C C' N key x s).law g t r hr
  obtain ⟨grow, non⟩ := h.cases
  have fields {F F' : X.Front} (e : strip F' = strip F) : F'.names = F.names ∧ F'.stage = F.stage ∧ F'.chosen = F.chosen :=
    ⟨congrArg (·.names) e, congrArg (·.stage) e, congrArg (·.chosen) e⟩
  refine ⟨⟨fun a => ?_, fun y hy => ?_, fun j b hj => ?_⟩, ⟨fun y m hy => ?_, fun a ha => ?_, ?_⟩, noted_after f h⟩
  · have old := k.reply a
    simp only [reply, trueUnder] at old ⊢
    rcases non with e | ⟨a', kn, e, y, z, μ, -, e', he⟩
    · rwa [e]
    · rw [e']
      by_cases c : a = a'
      · subst c; simp only [update_self, he, sub_sub]
      · rwa [update_of_ne c]
  · rcases f.cases with e | ⟨j, b, -, e⟩ <;> rw [(fields e).1] at hy
    · exact grow ((note_named hy).elim (k.named y) id)
    · exact grow (k.named y hy)
  · rcases f.cases with e | ⟨j', b', may, e⟩ <;> rw [(fields e).2.1] at hj
    · exact k.crew j b (note_stage hj)
    · rcases hj with hj | hj <;> rcases move_stage hj with hj | ⟨rfl, rfl, -⟩
      exacts [k.crew j b (.inl hj), may.1, k.crew j b (.inr hj), may.1]
  · rcases f.cases with e | ⟨j, b, -, e⟩ <;> rw [(fields e).1]
    exacts [note_names hy, hy]
  · rcases non with e | ⟨a', kn, e, y, z, μ, new, e', -⟩
    · rw [e]
    · rw [e', update_of_ne fun c : a = a' => new (c ▸ ha)]
  · rcases f.cases with e | ⟨j, b, -, e⟩ <;> rw [(fields e).2.2]
    exacts [note_chosen, .inl rfl]

end RobustTables.Run
