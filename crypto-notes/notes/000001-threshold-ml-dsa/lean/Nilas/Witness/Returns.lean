import Nilas.Statement.Returns
/-! # A witness and four controls for the host's count

One origin, one root, two matrices and two requests; each challenge costs one unit. -/
namespace Nilas.Returns.Witness
open Function

abbrev toy (B : ℕ) : Setting := ⟨Unit, Bool, Bool, Unit, Unit, Unit, fun _ => (), fun _ _ _ => 1, 1, B⟩
abbrev tok {B : ℕ} (n : ℕ) : Token (toy B) := ((), (), (), n)
/-- One nonce is answered on two requests. -/
def Twice (R : Rules) (B : ℕ) : Prop := ∃ w : World (toy B), Reached R w ∧ (tok 0, false) ∈ w.answered ∧ (tok 0, true) ∈ w.answered

/-- Under all rules two sessions spend the whole budget, the second in a version to which the host has returned after an Answer. -/
theorem honest : ∃ w : World (toy 2), Reached .all w ∧ (tok 0, false) ∈ w.answered ∧ (tok 1, true) ∈ w.answered := by
  have h0 : Reached (Y := toy 2) .all (start _) := .refl
  have h1 := h0.tail (Step.make (o := ()) false rfl (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h2 := h1.tail (Step.offer 0 () false (Set.mem_singleton _) rfl (fun _ => by simp [Memory.Holds]) (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h3 := h2.tail (Step.raise (o := ()) (j := 0) (.open false) (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h4 := h3.tail (Step.open 0 _ false (Set.mem_insert _ _) rfl rfl (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h5 := h4.tail (Step.commit 0 _ false () (Set.mem_insert _ _) rfl rfl)
  have h6 := h5.tail (Step.raise (o := ()) (j := 1) (.reveal (tok 0) false) (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h7 := h6.tail (Step.reveal 0 _ (tok 0) false (Set.mem_insert _ _) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h8 := h7.tail (Step.answer 0 _ (tok 0) false (Set.mem_insert _ _) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) (by simp [start, World.add, Memory.run, Memory.nonce, update]) (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h9 := h8.tail (Step.commit 0 _ false () (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) rfl rfl)
  have h10 := h9.tail (Step.raise (o := ()) (j := 2) (.reveal (tok 1) true) (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h11 := h10.tail (Step.reveal 0 _ (tok 1) true (Set.mem_insert _ _) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h12 := h11.tail (Step.answer 0 _ (tok 1) true (Set.mem_insert _ _) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) (by simp [start, World.add, Memory.run, Memory.nonce, update]) (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  exact ⟨_, h12, by simp [start, World.add, Memory.run, Memory.nonce, update], by simp [start, World.add, Memory.run, Memory.nonce, update]⟩

/-- If Offer takes a name that the memory holds, a twin passes on two repeated answers and draws the first nonce again. -/
theorem heldNameNeeded : Twice ⟨False, True, True, True⟩ 2 := by
  have h0 : Reached (Y := toy 2) ⟨False, True, True, True⟩ (start _) := .refl
  have h1 := h0.tail (Step.make (o := ()) false rfl (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h2 := h1.tail (Step.offer 0 () false (Set.mem_singleton _) rfl False.elim (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h3 := h2.tail (Step.raise (o := ()) (j := 0) (.open false) (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h4 := h3.tail (Step.open 0 _ false (Set.mem_insert _ _) rfl rfl (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h5 := h4.tail (Step.commit 0 _ false () (Set.mem_insert _ _) rfl rfl)
  have h6 := h5.tail (Step.raise (o := ()) (j := 1) (.reveal (tok 0) false) (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h7 := h6.tail (Step.reveal 0 _ (tok 0) false (Set.mem_insert _ _) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h8 := h7.tail (Step.answer 0 _ (tok 0) false (Set.mem_insert _ _) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) (by simp [start, World.add, Memory.run, Memory.nonce, update]) (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h9 := h8.tail (Step.offer 1 () false (Set.mem_insert _ _) rfl False.elim (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h10 := h9.tail (Step.open 1 _ false (Set.mem_insert _ _) rfl rfl (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h11 := h10.tail (Step.commit 1 _ false () (Set.mem_insert _ _) rfl rfl)
  have h12 := h11.tail (Step.raise (o := ()) (j := 2) (.reveal (tok 0) true) (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h13 := h12.tail (Step.reveal 0 _ (tok 0) true (Set.mem_insert _ _) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h14 := h13.tail (Step.answer 0 _ (tok 0) true (Set.mem_insert _ _) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) (by simp [start, World.add, Memory.run, Memory.nonce, update]) (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  exact ⟨_, h14, by simp [start, World.add, Memory.run, Memory.nonce, update], by simp [start, World.add, Memory.run, Memory.nonce, update]⟩

/-- If a name goes while a nonce stays filed under it, a twin in turn reveals this nonce and then draws it again. -/
theorem erasureNeeded : Twice ⟨True, False, True, True⟩ 2 := by
  have h0 : Reached (Y := toy 2) ⟨True, False, True, True⟩ (start _) := .refl
  have h1 := h0.tail (Step.make (o := ()) false rfl (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h2 := h1.tail (Step.offer 0 () false (Set.mem_singleton _) rfl (fun _ => by simp [Memory.Holds]) (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h3 := h2.tail (Step.raise (o := ()) (j := 0) (.open false) (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h4 := h3.tail (Step.open 0 _ false (Set.mem_insert _ _) rfl rfl (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h5 := h4.tail (Step.commit 0 _ false () (Set.mem_insert _ _) rfl rfl)
  have h6 := h5.tail (Step.erase 0 _ (Set.mem_insert _ _) rfl)
  have h7 := h6.tail (Step.offer 1 () false (Set.mem_insert _ _) rfl (fun _ ⟨ℓ, r, h, _⟩ => by by_cases e : ℓ = 0 <;> simp [Memory.run, Memory.nonce, update, e] at h) (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h8 := h7.tail (Step.open 1 _ false (Set.mem_insert _ _) rfl rfl (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h9 := h8.tail (Step.raise (o := ()) (j := 1) (.reveal (tok 0) false) (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h10 := h9.tail (Step.reveal 1 _ (tok 0) false (Set.mem_insert _ _) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h11 := h10.tail (Step.answer 1 _ (tok 0) false (Set.mem_insert _ _) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) (by simp [start, World.add, Memory.run, Memory.nonce, update]) (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h12 := h11.tail (Step.commit 1 _ false () (Set.mem_insert _ _) rfl rfl)
  have h13 := h12.tail (Step.raise (o := ()) (j := 2) (.reveal (tok 0) true) (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h14 := h13.tail (Step.reveal 1 _ (tok 0) true (Set.mem_insert _ _) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h15 := h14.tail (Step.answer 1 _ (tok 0) true (Set.mem_insert _ _) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) (by simp [start, World.add, Memory.run, Memory.nonce, update]) (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  exact ⟨_, h15, by simp [start, World.add, Memory.run, Memory.nonce, update], by simp [start, World.add, Memory.run, Memory.nonce, update]⟩

/-- With no raise at Reveal, a return to the version after Commit answers a second request, and spends a budget of one unit twice. -/
theorem raiseAtRevealNeeded : Twice ⟨True, True, True, False⟩ 1 := by
  have h0 : Reached (Y := toy 1) ⟨True, True, True, False⟩ (start _) := .refl
  have h1 := h0.tail (Step.make (o := ()) false rfl (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h2 := h1.tail (Step.offer 0 () false (Set.mem_singleton _) rfl (fun _ => by simp [Memory.Holds]) (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h3 := h2.tail (Step.raise (o := ()) (j := 0) (.open false) (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h4 := h3.tail (Step.open 0 _ false (Set.mem_insert _ _) rfl rfl (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h5 := h4.tail (Step.commit 0 _ false () (Set.mem_insert _ _) rfl rfl)
  have h6 := h5.tail (Step.reveal 0 _ (tok 0) false (Set.mem_insert _ _) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) False.elim)
  have h7 := h6.tail (Step.answer 0 _ (tok 0) false (Set.mem_insert _ _) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) (by simp [start, World.add, Memory.run, Memory.nonce, update]) (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h8 := h7.tail (Step.reveal 0 _ (tok 0) true (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) False.elim)
  have h9 := h8.tail (Step.answer 0 _ (tok 0) true (Set.mem_insert _ _) rfl ⟨rfl, _, rfl, rfl⟩ (by simp [start, World.add, Memory.run, Memory.nonce, update]) (by simp [start, World.add, Memory.run, Memory.nonce, update]) (fun _ => by simp [start, World.add, Memory.run, Memory.nonce, update]))
  exact ⟨_, h9, by simp [start, World.add, Memory.run, Memory.nonce, update], by simp [start, World.add, Memory.run, Memory.nonce, update]⟩

/-- With no raise at Open, a return to the version after Offer opens the share on a second request. -/
theorem raiseAtOpenNeeded : ∃ w : World (toy 1), Reached ⟨True, True, False, True⟩ w ∧ ((), false) ∈ w.opened ∧ ((), true) ∈ w.opened := by
  have h0 : Reached (Y := toy 1) ⟨True, True, False, True⟩ (start _) := .refl
  have h1 := h0.tail (Step.make (o := ()) false rfl (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h2 := h1.tail (Step.offer 0 () false (Set.mem_singleton _) rfl (fun _ => by simp [Memory.Holds]) (by simp [start, World.add, Memory.run, Memory.nonce, update]))
  have h3 := h2.tail (Step.open 0 _ false (Set.mem_insert _ _) rfl rfl False.elim)
  have h4 := h3.tail (Step.open 0 _ true (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) rfl rfl False.elim)
  exact ⟨_, h4, by simp [start, World.add, Memory.run, Memory.nonce, update], by simp [start, World.add, Memory.run, Memory.nonce, update]⟩

end Nilas.Returns.Witness
