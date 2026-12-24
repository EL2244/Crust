import MoulinTables.Proof.Two.Wire.Locks.Rare.Inv

/-! # What a call does to the board and the side, whatever the answers are -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Rare
open Common Common.KeyOnly Finset Function Classical
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {α β : Type}

section General
variable {Q : Type} {A : Q → Type}
theorem leaves_then {P : α → Prop} {P' : β → Prop} {x : Prog Q A α} {f : α → Prog Q A β} (h : Leaves P x) (h' : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (x >>= f) := by
  induction x with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
theorem leaves_any {P' : β → Prop} (x : Prog Q A α) {f : α → Prog Q A β} (h' : ∀ a, Leaves P' (f a)) : Leaves P' (x >>= f) := by
  induction x with
  | ret a => exact h' a
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem leaves_map {P' : β → Prop} (x : Prog Q A α) {f : α → β} (h' : ∀ a, P' (f a)) : Leaves P' (f <$> x) := leaves_any x h'
theorem leaves_all (x : Prog Q A α) : Leaves (fun _ => True) x := by
  induction x with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem leaves_foldlM {P : α → Prop} {f : α → β → Prog Q A α} (h : ∀ a b, P a → Leaves P (f a b)) (l : List β) (a : α) (ha : P a) :
    Leaves P (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih => rw [List.foldlM_cons]; exact leaves_then (h a b ha) ih
end General

theorem leaves_quiet {x : Ops R α} {P : α → Prop} (h : Reads (Quiet C') x) (l : Leaves P x) (S : Side R) :
    Leaves (fun r => P r.1 ∧ r.2 = S) (x.serve (host C C' true) S) := by
  induction x with
  | ret a => exact ⟨l, rfl⟩
  | draw μ k ih => exact fun b => ih b (h b) (l b)
  | ask z k ih =>
    have : Leaves (fun r => r.2 = S) (host C C' true z S) := by
      cases z with
      | hash z => rw [host, if_neg fun c => h.1 c.2.1]; exact leaves_map _ fun _ => rfl
      | name | «open» | test => exact h.1.elim
      | _ => exact leaves_map _ fun _ => rfl
    exact leaves_then this fun r e => by rw [e]; exact ih _ (h.2 _) (l _)
theorem host_names (J : Job R) (l : Label p) (S : Side R) : (names J l).serve (host C C' true) S = pure ((), S.naming J l) := by
  have key (L : List Position) (S : Side R) : (L.forM fun x => op (.name x.attempt (J.setting.named (.attempt x.attempt)))).serve (host C C' true) S =
      pure ((), L.foldl (fun S x => S.name x.attempt (J.setting.named (.attempt x.attempt))) S) := by
    induction L generalizing S with
    | nil => rfl
    | cons x L ih => exact ih _
  cases l; exacts [rfl, key _ S, key _ S]
/-- The notes that the setting of streams leaves as they are. -/
def Same (M M' : Notes R) : Prop := M'.who = M.who ∧ M'.answers = M.answers
theorem same_foldl {f : Notes R → β → Notes R} (h : ∀ M b, Same M (f M b)) (l : List β) (M : Notes R) : Same M (l.foldl f M) := by
  induction l generalizing M with
  | nil => exact ⟨rfl, rfl⟩
  | cons b l ih => exact ⟨(ih _).1.trans (h M b).1, (ih _).2.trans (h M b).2⟩
theorem Same.trans {M M' M'' : Notes R} (a : Same M M') (b : Same M' M'') : Same M M'' := ⟨b.1.trans a.1, b.2.trans a.2⟩
theorem same_put (M : Notes R) (z y) : Same M (M.put z y) := ⟨rfl, rfl⟩
theorem same_path (M : Notes R) (m s a x b g y) : Same M (M.path C C' m s a x b g y) :=
  ((same_foldl (fun _ _ => same_put ..) _ M).trans (same_put ..)).trans (same_put ..)
attribute [local irreducible] each every lift secretsOf List.finRange Notes.path Finset.toList in
theorem same_unlock (σ : Setting R) (v i x z) (M : Notes R) : Leaves (Same M) (unlockO C C' ⟨true, true, true⟩ σ v i x z M) := by
  unfold unlockO
  simp only [↓reduceIte]
  refine leaves_any _ fun s => leaves_then (P := Same M) ?_ fun M' e => ?_
  · refine leaves_any _ fun _ => leaves_any _ fun _ => ?_
    show Same M _
    exact (same_foldl (fun _ _ => same_path ..) _ M).trans (same_foldl (fun _ _ => same_put ..) _ _)
  · show Same M _
    cases z with
    | none => exact e
    | some z =>
      rw [Option.elim_some]
      exact e.trans (Same.trans (M' := { M' with passed := insert (attemptAt v i) M'.passed }) ⟨rfl, rfl⟩ (same_foldl (fun _ _ => same_put ..) _ _))
attribute [local irreducible] unlockO List.finRange in
theorem same_unlocks (σ : Setting R) (M : Notes R) (l : Label p) : Leaves (Same M) (unlocks C C' ⟨true, true, true⟩ σ M l) := by
  cases l with
  | step v =>
    unfold unlocks
    refine leaves_foldlM (fun M' i e => ?_) _ _ ⟨rfl, rfl⟩
    cases M'.answers v i with
    | none => exact e
    | some z =>
      have := leaves_then (same_unlock (C := C) (C' := C') σ v i z.1 z.2 M') fun M'' e' => (show Leaves (Same M) (pure M'') from e.trans e')
      rwa [bind_pure] at this
  | _ => exact ⟨rfl, rfl⟩

variable (C C') in
/-- The board and the side after a call. -/
def Follows (x : Post R) (B : Board R) (S : Side R) (t : Board R × Side R) : Prop :=
  (¬ (B.Allows C x ∧ ¬ B.broken) ∧ t = ({ B with broken := True }, S)) ∨
  (counted x ∧ t.1 = B ∧ (t.2 = S ∨ ∃ g : Guess R, t.2 = { S with log := g :: S.log } ∧ g.1 ∉ S.opened ∧ Named' (R := R) C' g.1)) ∨
  ∃ j l J M, x = .send j l J ∧ (B.Allows C x ∧ ¬ B.broken) ∧ M.who = update B.who l (insert j (B.who l)) ∧
    M.answers = (opening C J B.toNotes j l).answers ∧ t = (B.note C M j l J, (S.naming J l).closing C J M l)
theorem tie_fst (a : Name) (j : p.Party) (b : Bool) (k : Bunch R) : (tieGuess C' a j b k).1 = tieKey R C' a j b := by
  unfold tieGuess tieKey; split_ifs <;> rfl
theorem named_tie {a : Name} {j : p.Party} (h : j ∉ C') (b : Bool) (k : Bunch R) : Named' (R := R) C' (tieGuess C' a j b k).1 := by
  unfold tieGuess; split_ifs with e; exacts [h, ⟨h, e⟩]
theorem named_guess {z : Hash R} (h : (spotOf z).Mine R C') : ∀ g ∈ guesses C' z, Named' (R := R) C' g.1 := fun g hg => by
  cases z with
  | body v i j k =>
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hg; exact named_tie h ..
  | lock v i j k => obtain rfl := List.mem_singleton.1 hg; exact named_tie h ..
  | row => obtain rfl := List.mem_singleton.1 hg; exact h
  | first | last | bundle => obtain rfl := List.mem_singleton.1 hg; exact (mem_sdiff.1 h).2
theorem who_opening (J : Job R) (M : Notes R) (j l) : (opening C J M j l).who = M.who := by cases l <;> rfl

theorem follows (x : Post R) (B : Board R) (S : Side R) : Leaves (fun r => Follows C C' x B S r.2) (full C C' x (B, S)) := by
  by_cases a : B.Allows C x ∧ ¬ B.broken
  swap
  · simp only [full, mix, if_neg a]; exact .inl ⟨a, rfl⟩
  cases x with
  | hash z =>
    simp only [full, mix, if_pos a]
    cases B.set z with
    | some y => exact .inr (.inl ⟨rfl, rfl, .inl rfl⟩)
    | none =>
      simp only [Option.elim_none, serve_map, op, Functor.map_map]
      erw [serve_call]
      refine leaves_then (P := fun r => r.2 = S ∨ ∃ g : Guess R, r.2 = { S with log := g :: S.log } ∧ g.1 ∉ S.opened ∧ Named' (R := R) C' g.1) ?_
        fun r e => .inr (.inl ⟨rfl, rfl, e⟩)
      rw [host]
      split_ifs with c
      · split
        · rename_i g e
          exact leaves_map _ fun _ => .inr ⟨g, rfl, by simpa using List.find?_some e, named_guess c.2.1 g (List.mem_of_find?_eq_some e)⟩
        · exact leaves_any _ fun _ => leaves_map _ fun _ => .inl rfl
      · exact leaves_map _ fun _ => .inl rfl
  | «show» j b k =>
    simp only [full, mix, if_pos a]
    split_ifs with c
    · simp only [serve_map, Functor.map_map]
      exact leaves_then (leaves_quiet (quiet_lift C' (calm_hidden C' b)) (leaves_all _) S) fun r e => .inr (.inl ⟨rfl, rfl, .inl e.2⟩)
    · simp only [serve_map, op, Functor.map_map]
      erw [serve_call]
      refine leaves_then (P := fun r => r.2 = S ∨ ∃ g : Guess R, r.2 = { S with log := g :: S.log } ∧ g.1 ∉ S.opened ∧ Named' (R := R) C' g.1) ?_
        fun r e => .inr (.inl ⟨rfl, rfl, e⟩)
      rw [host]
      split_ifs with d
      · exact .inr ⟨_, rfl, by rw [tie_fst]; exact d.2, named_tie c ..⟩
      · exact leaves_map _ fun _ => .inl rfl
  | send j l J =>
    simp only [full, mix, if_pos a, mixSend, serve_map, serve_seq, host_names, pure_bind, serve_sample, bind_map_left, map_bind, Functor.map_map]
    refine leaves_then (leaves_quiet (quiet_lift C' (calm_secrets C' l)) (leaves_all _) _) ?_
    rintro ⟨s, _⟩ ⟨-, rfl⟩
    refine leaves_any _ fun u => leaves_any _ fun w => leaves_then (leaves_quiet (quiet_dress C C' ..) (leaves_all _) _) ?_
    rintro ⟨r, _⟩ ⟨-, rfl⟩
    cases l with
    | commit b => refine .inr (.inr ⟨j, _, J, _, rfl, a, ?_, ?_, rfl⟩) <;> rfl
    | list l => refine .inr (.inr ⟨j, _, J, _, rfl, a, ?_, ?_, rfl⟩) <;> rfl
    | step v =>
      simp only [serve_seq, map_bind]
      refine leaves_then (leaves_quiet (quiet_unlocks C C' ⟨true, true, true⟩ J.setting _ (.step v)) (same_unlocks J.setting _ (.step v)) _) ?_
      rintro ⟨M, _⟩ ⟨e, rfl⟩
      have key : Follows C C' (.send j (.step v) J) B S (B.note C M j (.step v) J, (S.naming J (.step v)).closing C J M (.step v)) :=
        .inr (.inr ⟨j, _, J, M, rfl, a, e.1, e.2, rfl⟩)
      simp only [Side.closing] at key
      split_ifs at key ⊢ <;> exact key

end MoulinTables.Two.Wire.Locks.Rare
