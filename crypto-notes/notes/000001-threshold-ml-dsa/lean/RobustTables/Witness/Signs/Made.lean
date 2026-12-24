import RobustTables.Witness.Signs.Still
import RobustTables.Statement.Progress

/-! # The nonces and kits of each batch that has begun are made -/
noncomputable section
namespace RobustTables.Witness.Signs
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent
open RobustTables.Ahead RobustTables.Ahead.Keeps
variable {p : Profile} {X : Firm p} {α β : Type} (C F : Finset p.Party) (Q : ℕ) (key : Key)

/-- The key has passed its test, and the nonces and kits in `M` are made. -/
def Has (M : Set Item) (s : X.State) : Prop := s.2.1.desk.book.key ≠ none ∧ ∀ y ∈ M, y ∈ Drawn → y ∈ s.2.1.desk.book.made
/-- Each move keeps the key and the made items. -/
theorem has_holders (M : Set Item) (x : Bytes ⊕ X.Move) (s : X.State) (i : Has M s) : Holds free (fun r => Has M r.2) (holders C F Q key x s) := by
  by_cases h : ∃ y named, x = .inr (.late (.call y named)) ∧ Makes y
  · obtain ⟨y, named, rfl, hy⟩ := h
    obtain ⟨g, e, hg⟩ := host_makes C F Q key hy named s
    rw [e]
    refine holds_of_ends ((ends_lift (ends_lift (ends_booked C F Q key y _ _))).bind fun r u => (hg r).mono fun z v => ?_)
    exact ⟨by rw [v.1, u.keyed i.1]; exact i.1, fun w a b => v.1 ▸ u.made (i.2 w a b)⟩
  · exact holds_of_ends ((still_host C F Q key (fun y named e m => h ⟨y, named, e, m⟩) s).mono fun _ u =>
      ⟨by rw [u.key i.1]; exact i.1, fun w a b => (u.made w b).2 (i.2 w a b)⟩)

/-- Each run of the player from a state that meets `I` ends with `P`. -/
def Goes (I : X.State → Prop) (A : X.Player α) (P : α → X.State → Prop) : Prop := ∀ s, I s → Holds free (fun r => P r.1 r.2) (A.serve (holders C F Q key) s)
variable {C F Q key} {I : X.State → Prop} {A : X.Player α} {P : α → X.State → Prop} {P' : β → X.State → Prop} {M : Set Item}
/-- Two parts in a row. -/
theorem Goes.bind {f : α → X.Player β} (h : Goes C F Q key I A P) (hf : ∀ a, Goes C F Q key (P a) (f a) P') : Goes C F Q key I (A >>= f) P' := fun s i => by
  rw [serve_seq]; exact (h s i).bind fun r hr => hf r.1 r.2 hr
/-- A map on the result. -/
theorem Goes.map {f : α → β} (h : Goes C F Q key I A fun a => P' (f a)) : Goes C F Q key I (f <$> A) P' := fun s i => by
  rw [serve_map]; exact Holds.map (h s i)
/-- A weaker property of the end. -/
theorem Goes.mono {T : α → X.State → Prop} (h : Goes C F Q key I A P) (m : ∀ a s, P a s → T a s) : Goes C F Q key I A T := fun s i => (h s i).mono fun _ => m _ _
/-- No move. -/
theorem Goes.pure {a : α} : Goes C F Q key (P a) (Pure.pure a) P := fun _ i => i
/-- Each player keeps the key and the made items. -/
theorem Goes.keeps (A : X.Player α) : Goes C F Q key (Has M) A fun _ => Has M := fun _ i => holds_kept (has_holders C F Q key M) A i
/-- Fewer items. -/
theorem Has.less {M' : Set Item} {s : X.State} (h : Has M s) (sub : M' ⊆ M) : Has M' s := ⟨h.1, fun y hy => h.2 y (sub hy)⟩

/-- A call that makes an item. -/
theorem goes_makes {x : Call p} {y : Item} (hx : Makes x) (hy : ∀ B : Book p, ∀ k, Ends (fun r => y ∈ r.2.made) (B.act C F Q k x)) :
    Goes C F Q key (Has M) (signers (X := X) x) fun _ => Has (insert y M) := fun s i => by
  rw [signers, play, serve_call]
  have one := has_holders C F Q key M (.inr (.late (.call x fun _ => {}))) s i
  suffices two : Holds free (fun r => y ∈ r.2.2.1.desk.book.made) (holders C F Q key (.inr (.late (.call x fun _ => {}))) s) from
    (holds_and one two).mono fun r h => ⟨h.1.1, fun w hw => hw.elim (fun e _ => e ▸ h.2) (h.1.2 w)⟩
  obtain ⟨g, e, hg⟩ := host_makes C F Q key hx (fun _ => {}) s
  rw [e]
  refine holds_of_ends ((ends_lift (ends_lift (P := fun r => y ∈ r.1.2.made) ?_)).bind fun r u => (hg r).mono fun z v => v.1 ▸ u)
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 i.1
  simp only [booked, Book.step, hk]
  exact ends_serve (hy _ k) _ _
variable {Z : X.Cheats}
/-- The network makes one item. -/
theorem goes_making (y : Item) (N : X.Net Z.σ) : Goes C F Q key (Has M) (making Z y N) fun _ => Has (insert y M) := by
  cases y with
  | coin n => exact (Goes.keeps _).mono fun _ _ h => ⟨h.1, fun w hw d => hw.elim (fun e => (d n e).elim) (h.2 w · d)⟩
  | attempt a =>
    exact (Goes.keeps _).bind fun _ => .map ((goes_makes (x := .nonce ..) trivial fun _ _ => ends_ite id fun _ => ends_map fun _ => .inl rfl).bind fun _ => .keeps _)
  | kit κ =>
    exact (Goes.keeps _).bind fun _ => .map ((goes_makes (x := .kit ..) trivial fun _ _ => ends_ite id fun _ => ends_map fun _ => .inl rfl).bind fun _ => .keeps _)
/-- The network makes all items of a batch. -/
theorem goes_make (b : Name) (N : X.Net Z.σ) : Goes C F Q key (Has M) (network C Z (.inr (.make b)) N) fun _ => Has (M ∪ {y | y ∈ X.items b}) := by
  rw [network]
  generalize X.items b = l
  generalize ((fun _ => default, N) : (Name → X.R.Slot) × X.Net Z.σ) = t
  induction l generalizing M t with
  | nil => exact (Goes.keeps _).mono fun _ _ h => h.less (by simp)
  | cons y l ih =>
    rw [List.foldlM_cons]
    refine Goes.bind ((goes_making y t.2).bind fun _ => .keeps _) fun t => (ih t).mono fun _ _ h => h.less fun w hw => ?_
    simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff] at hw ⊢
    tauto

/-- The items of the batches that have begun. -/
def begun (X : Firm p) (B : Books p) : Set Item := {y | ∃ b ∈ B.batches.map (·.1), y ∈ X.items b}
attribute [local irreducible] Goes in
/-- Each step keeps the items of all batches that have begun. -/
theorem goes_session (k next) (n : ℕ) (B : Books p) (N : X.Net Z.σ) :
    Goes C F Q key (Has (begun X B)) ((session k Q next n B).serve (network C Z) N) fun r => Has (begun X r.1) := by
  induction n generalizing B N with
  | zero => rw [session, serve_pure]; exact Goes.pure (a := (B, N)) (P := fun r => Has (begun X r.1))
  | succ n ih =>
    unfold session
    dsimp only
    split
    · split
      · next b size e =>
        rw [serve_seq, serve_map]
        refine Goes.bind (P := fun r => Has (begun X r.1)) (.map ?_) fun r => ih _ _
        unfold prepare
        rw [orders, does, ExceptT.run_bind_lift, serve_seq, order, serve_call]
        refine (goes_make b N).bind fun _ => (Goes.keeps _).mono fun ⟨r, _⟩ _ h => h.less fun w ⟨c, hc, hw⟩ => ?_
        have : c = b ∨ c ∈ B.batches.map (·.1) := by cases r <;> exact List.mem_cons.1 hc
        exact this.elim (fun e => .inr (e ▸ hw)) fun e => .inl ⟨c, e, hw⟩
      · next l plan e =>
        rw [serve_seq, serve_map]
        refine Goes.bind (P := fun r => Has (begun X r.1)) (.map ((Goes.keeps _).mono fun ⟨r, _⟩ _ h => h.less ?_)) fun r => ih _ _
        cases r <;> exact subset_rfl
      · rw [pure_bind]; exact ih _ _
    · rw [pure_bind]; exact ih _ _
/-- A key that shows has passed its test. -/
theorem goes_key : Goes C F Q key (fun _ => True) (signers (X := X) .key) fun r s => r.1 ≠ none → Has ∅ s := fun (G, W, V) _ => by
  rw [signers, play, serve_call]
  refine holds_of_ends (Ends.map (ends_lift ?_))
  rcases after_booked C F Q key .key (fun _ => {}) W V with ⟨-, e⟩ | ⟨g, e, hg⟩
  · exact (e ⟨trivial, trivial⟩).elim
  rw [e]
  refine (ends_lift (P := fun r : (Option Public × Book p) × Vault p => r.1.1 ≠ none → r.1.2.key ≠ none) ?_).bind fun r u => (hg r).mono fun z v w => ⟨v.2.1 ▸ u (v.1 ▸ w), nofun⟩
  refine ends_serve (P := fun r : Option Public × Book p => r.1 ≠ none → r.2.key ≠ none) ?_ _ _
  unfold Book.step
  split
  · next e => exact fun _ => by rw [e]; nofun
  · exact ends_ite (fun _ e => (e rfl).elim) fun _ => ends_map fun _ => id
/-- At each end of a run, the nonces and kits of each batch that has begun are made. -/
theorem ends_made (H ν next n) : ∀ r ∈ (ends C Z F Q H ν key next n).support, ∀ y ∈ begun X r.1.1, y ∈ Drawn → y ∈ r.2.1.2.1.desk.book.made := by
  unfold ends closed
  refine Holds.fixed _ (Holds.aside _ (Holds.aside _ (Holds.aside _ (Holds.bind
    (P := fun r : (Books p × X.Net Z.σ) × X.State => ∀ y ∈ begun X r.1.1, y ∈ Drawn → y ∈ r.2.2.1.desk.book.made) ?_ fun ⟨_, _⟩ hr => Holds.seq _ fun _ => Holds.pure hr))))
  rw [played_eq]
  refine (?_ : Goes C F Q key (fun _ => True) _ fun (r : Books p × X.Net Z.σ) s => ∀ y ∈ begun X r.1, y ∈ Drawn → y ∈ s.2.1.desk.book.made) _ trivial
  have when {γ : Type} (c : Prop) (A : X.Player γ) : Goes C F Q key (fun s => c → Has ∅ s) A fun _ s => c → Has ∅ s := fun s i => by
    by_cases h : c
    exacts [(Goes.keeps A s (i h)).mono fun _ u _ => u, Holds.any _ fun _ e => (h e).elim]
  rw [together, coordinator, serve_seq, order, serve_call]
  refine Goes.bind (P := fun (r : Option Public × X.Net Z.σ) s => r.1 ≠ none → Has ∅ s) (Goes.bind (P := fun (r : Option Public × X.Net Z.σ) s => r.1 ≠ none → Has ∅ s)
    (goes_key.bind fun _ => (when _ _).bind fun _ _ i => i) fun _ => (when _ _).bind fun _ _ i => i) ?_
  rintro ⟨_ | k, N⟩ s i
  · exact fun y ⟨_, h, _⟩ => nomatch h
  · exact ((goes_session k next n {} N).mono fun _ _ h => h.2) s ((i nofun).less fun _ ⟨_, h, _⟩ => nomatch h)

end RobustTables.Witness.Signs
