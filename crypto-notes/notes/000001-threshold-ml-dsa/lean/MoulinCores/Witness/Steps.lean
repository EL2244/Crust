import MoulinCores.Witness.Script

/-! # One lemma for each act of a script, under the small profile -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Finset Function Classical
variable {last : ℕ}

@[simp] theorem names_attempt (ν : Name) (c : Option Name) (n i : ℕ) (y : Item (tiny last)) :
    (oneAttempt ν c).Names n i y ↔ i = 0 ∧ (y = .nonce ν ∨ y = .block (c.getD (n, i), 0)) := by
  simp [Request.Names, oneAttempt, Request.blockAt, exists_slot]
@[simp] theorem names_nonce (n i : ℕ) (y : Item (tiny last)) : oneNonce.Names n i y ↔ i = 0 ∧ y = .nonce (n, i) := by
  simp [Request.Names, oneNonce]
@[simp] theorem names_kit (n i : ℕ) (y : Item (tiny last)) : oneKit.Names n i y ↔ i = 0 ∧ y = .kit (n, i) := by
  simp [Request.Names, oneKit]
@[simp] theorem new_attempt (ν : Name) (c : Option Name) (n : ℕ) (y : Item (tiny last)) :
    (oneAttempt ν c).New n y ↔ c = none ∧ y = .block ((n, 0), 0) := by
  simp [Request.New, oneAttempt, exists_slot]
@[simp] theorem new_nonce (n : ℕ) (y : Item (tiny last)) : oneNonce.New n y ↔ y = .nonce (n, 0) := by simp [Request.New, oneNonce]
@[simp] theorem new_kit (n : ℕ) (y : Item (tiny last)) : oneKit.New n y ↔ y = .kit (n, 0) := by simp [Request.New, oneKit]
@[simp] theorem carries_attempt (ν : Name) (c : Option Name) (y : Item (tiny last)) :
    (oneAttempt ν c).Carries y ↔ y = .nonce ν ∨ ∃ a, c = some a ∧ y = .block (a, 0) := by
  simp [Request.Carries, oneAttempt, exists_slot]
@[simp] theorem carries_nonce (y : Item (tiny last)) : ¬ oneNonce.Carries y := by simp [Request.Carries, oneNonce]
@[simp] theorem carries_kit (y : Item (tiny last)) : ¬ oneKit.Carries y := by simp [Request.Carries, oneKit]

variable {N : Counts} {bad : Seen (tiny last) → Ask (tiny last) → Prop} {K : Item (tiny last) → Prop} {C : Finset (tiny last).Party}
  {l : List (Call (tiny last))} {B : Book (tiny last)} {s : Seen (tiny last)} {n : ℕ} {r : Request (tiny last)}

/-- The call is bad, or it is allowed and `P` holds of the record after it. -/
def Via (N : Counts) (bad : Seen (tiny last) → Ask (tiny last) → Prop) (s : Seen (tiny last)) (x : Ask (tiny last))
    (P : Seen (tiny last) → Prop) : Prop := bad s x ∨ s.Allows N x ∧ P (s.note x (plainReply x))
/-- The book has a key, and `r` is the request of batch `n`. -/
def At (B : Book (tiny last)) (n : ℕ) (r : Request (tiny last)) : Prop := B.key = some 0 ∧ B.requests[n]? = some r

theorem act_eq (h : At B n r) (x : Act (tiny last)) : Book.step C N (.act n x) B = B.act C N (Public.pk 0) n r x := by
  simp [Book.step, h.1, h.2]

theorem at_key (h : ¬ B.keyed) (nx : Hits N bad (rest K C N l { B with key := some 0, keyed := True }) s) :
    Hits N bad (rest K C N (.key :: l) B) s := by
  rw [rest_cons, Book.step, if_neg h]; exact .inr ⟨trivial, nx⟩
theorem at_propose (nx : Hits N bad (rest K C N l { B with requests := B.requests ++ [r] }) s) :
    Hits N bad (rest K C N (.propose r :: l) B) s := by
  rw [rest_cons]; exact nx
theorem at_join (r : Request (tiny last)) (h : At B n r ∧ r.size = 1 ∧ B.status 0 n = .idle ∧ ∀ y, r.Carries y → B.Free 0 () y)
    (nx : Hits N bad (rest K ∅ N l ((B.mark 0 r.Carries (.locked n)).setStatus 0 n .joined)) s) :
    Hits N bad (rest K ∅ N (.act n (.join 0) :: l) B) s := by
  rw [rest_cons, act_eq h.1]
  simp only [Book.act]
  rw [if_pos ⟨by simp, h.2.2.1, fun i i' y a b => by have := a.1; have := b.1; omega, h.2.2.2⟩]
  exact nx
theorem forall_party {P : (tiny last).Party → Prop} : (∀ j, P j) ↔ P 0 := Fin.forall_fin_one
/-- An attempt at index 0 is whole. -/
def Whole (B : Book (tiny last)) (n : ℕ) (r : Request (tiny last)) : Prop :=
  r.program = .attempts ∧ ∀ y, r.Names n 0 y → r.New n y ∨ B.held 0 y = some (.locked n)
/-- The book after the pass of a batch of size one. -/
def passed (B : Book (tiny last)) (n : ℕ) (r : Request (tiny last)) : Book (tiny last) := { B with
  status := update B.status 0 (update (B.status 0) n .passed)
  held := update B.held 0 fun y => if Whole B n r ∧ r.Names n 0 y then some (.bound (n, 0))
    else if r.New n y ∨ B.held 0 y = some (.locked n) then some .free else B.held 0 y
  phase := update B.phase 0 fun a => if a = (n, 0) ∧ Whole B n r then some (.ready, { msg := [] }) else B.phase 0 a
  splits := update B.splits n (some ((B.splits n).getD points)) }
theorem at_pass (r : Request (tiny last)) (h : At B n r ∧ r.size = 1 ∧ B.status 0 n = .joined ∧ n ∉ B.spoiled ∧ (∀ y, r.New n y → y ∈ B.made) ∧
      (r.program = .attempts → (n, 0) ∈ B.rounded))
    (nx : Hits N bad (rest K ∅ N l (passed B n r)) s) :
    Hits N bad (rest K ∅ N (.act n (.pass 0 points) :: l) B) s := by
  rw [rest_cons, act_eq h.1]
  simp only [Book.act]
  rw [if_pos ⟨h.2.2.1, fun j _ => by simp [Subsingleton.elim j 0, h.2.2.1], h.2.2.2.1, h.2.2.2.2.1,
    fun a i hi => by obtain rfl : i = 0 := by have := h.2.1; omega
                     exact h.2.2.2.2.2 a, fun i => by simp [points]⟩]
  have e : passed B n r = { B.pass n r 0 with splits := update B.splits n (some ((B.splits n).getD points)) } := by
    rw [pass_one _ _ _ _ h.2.1]
    simp only [passed, Book.setStatus]
    congr 2 <;> funext y <;> exact if_congr Iff.rfl rfl rfl
  rw [e] at nx
  exact nx
theorem at_nonce (h : At B n oneNonce ∧ (∀ j ∉ C, B.status j n ≠ .idle) ∧ .nonce (n, 0) ∉ B.made)
    (nx : Via N bad s (.nonce (n, 0) 0) (Hits N bad (rest K C N l { B with made := insert (.nonce (n, 0)) B.made }))) :
    Hits N bad (rest K C N (.act n (.nonce 0 0) :: l) B) s := by
  rw [rest_cons, act_eq h.1]
  simp only [Book.act]
  rw [if_pos ⟨fun j hj => h.2.1 j (mem_sdiff.1 hj).2, by simp, h.2.2⟩]
  exact nx
theorem at_kit (h : At B n oneKit ∧ (∀ j ∉ C, B.status j n ≠ .idle) ∧ .kit (n, 0) ∉ B.made)
    (nx : Via N bad s (.kit (n, 0) 0) (Hits N bad (rest K C N l { B with made := insert (.kit (n, 0)) B.made }))) :
    Hits N bad (rest K C N (.act n (.kit 0 0) :: l) B) s := by
  rw [rest_cons, act_eq h.1]
  simp only [Book.act]
  rw [if_pos ⟨fun j hj => h.2.1 j (mem_sdiff.1 hj).2, by simp, h.2.2⟩]
  exact nx
theorem at_block (ν : Name) (h : At B n (oneAttempt ν none) ∧ (∀ j ∉ C, B.status j n ≠ .idle) ∧ .block ((n, 0), 0) ∉ B.made)
    (nx : Via N bad s (.block ((n, 0), 0) ()) (Hits N bad (rest K C N l { B with made := insert (.block ((n, 0), 0)) B.made }))) :
    Hits N bad (rest K C N (.act n (.block 0 0 ()) :: l) B) s := by
  rw [rest_cons, act_eq h.1]
  simp only [Book.act]
  rw [if_pos ⟨fun j hj => h.2.1 j (mem_sdiff.1 hj).2, by simp, h.2.2⟩]
  exact nx
theorem at_start (ν : Name) (c : Option Name) (h : At B n (oneAttempt ν c) ∧ (∀ j ∉ C, B.status j n ≠ .idle) ∧ (n, 0) ∉ B.started ∧
      B.tries < N.tries ∧ .block (c.getD (n, 0), 0) ∈ B.made)
    (nx : Via N bad s (.start (n, 0) ⟨univ \ C, ν, (B.splits ν.1).elim ⟨0, 0⟩ (· ν.2), fun _ => c.getD (n, 0)⟩)
      (Hits N bad (rest K C N l { B with started := insert (n, 0) B.started, tries := B.tries + 1 }))) :
    Hits N bad (rest K C N (.act n (.start 0) :: l) B) s := by
  rw [rest_cons, act_eq h.1]
  simp only [Book.act]
  rw [if_pos ⟨fun j hj => h.2.1 j (mem_sdiff.1 hj).2, rfl, Nat.one_pos, h.2.2.1, h.2.2.2.1, forall_slot.2 h.2.2.2.2⟩]
  exact nx
theorem at_enter (r : Request (tiny last)) (h : At B n r ∧ B.status 0 n = .joined ∧ (n, 0) ∈ B.started ∧ B.entered (n, 0) = ∅)
    (nx : Via N bad s (.enter (n, 0) 0 0 0) (Hits N bad (rest K C N l { B with entered := update B.entered (n, 0) {0} }))) :
    Hits N bad (rest K C N (.act n (.enter 0 0 0 0) :: l) B) s := by
  rw [rest_cons, act_eq h.1]
  simp only [Book.act]
  rw [if_pos ⟨by simp [h.2.1], h.2.2.1, by simp [h.2.2.2]⟩, h.2.2.2]
  exact nx
theorem at_round (r : Request (tiny last)) (h : At B n r ∧ (n, 0) ∈ B.started ∧ B.entered (n, 0) = {0} ∧ (n, 0) ∉ B.rounded)
    (nx : Via N bad s (.round (n, 0) 0 0 ()) (Hits N bad (rest K ∅ N l { B with rounded := insert (n, 0) B.rounded }))) :
    Hits N bad (rest K ∅ N (.act n (.round 0 0 0 ()) :: l) B) s := by
  rw [rest_cons, act_eq h.1]
  simp only [Book.act]
  rw [if_pos ⟨h.2.1, h.2.2.1, h.2.2.2, tiny_grid last⟩]
  exact nx
theorem at_top (r : Request (tiny last)) (h : At B n r ∧ B.phase 0 (n, 0) = some (.ready, { msg := [] }))
    (nx : Via N bad s (.settle (n, 0) []) (Hits N bad (rest K ∅ N l { B.setPhase 0 (n, 0) (some (.topped, { msg := [] })) with
      tops := update B.tops (n, 0) (update (B.tops (n, 0)) 0 (some [])), signed := [] :: B.signed }))) :
    Hits N bad (rest K ∅ N (.act n (.top 0 0 []) :: l) B) s := by
  rw [rest_cons, act_eq h.1]
  simp only [Book.act]
  rw [if_pos (by simp [h.2]), if_pos fun j _ => by simp [Subsingleton.elim j 0]]
  exact nx
theorem at_hear (r : Request (tiny last)) (h : At B n r ∧ B.phase 0 (n, 0) = some (.topped, { msg := [] }))
    (nx : Hits N bad (rest K ∅ N l (B.setPhase 0 (n, 0) (some (.before 0, { msg := [] })))) s) :
    Hits N bad (rest K ∅ N (.act n (.hear 0 0 0) :: l) B) s := by
  rw [rest_cons, act_eq h.1]
  simp only [Book.act, h.2]
  simp only [challengeOf, digest, bind_assoc, pure_bind, hits_hash, spends, Bool.false_eq_true, if_false]
  rw [ball_dull, if_pos fit_zero.1]
  exact nx
theorem at_close (r : Request (tiny last)) (h : At B n r) (nx : Hits N bad (rest K ∅ N l (B.close 0 (n, 0))) s) :
    Hits N bad (rest K ∅ N (.act n (.close 0 0) :: l) B) s := by
  rw [rest_cons, act_eq h]; exact nx

theorem middle_inside (i : Place) : (tiny last).Inside i (middle i) := by
  have : (middle i).val = 4000000 := ZMod.val_natCast_of_lt (a := 4000000) (by norm_num)
  simp [Profile.Inside, this]
  norm_num

section First
variable {bad : Seen (tiny 1) → Ask (tiny 1) → Prop} {K : Item (tiny 1) → Prop} {l : List (Call (tiny 1))} {B : Book (tiny 1)} {s : Seen (tiny 1)}
/-- Stage 0 of two. -/
theorem at_open_first (ν : Name) (c : Option Name) (h : At B n (oneAttempt ν c) ∧ B.phase 0 (n, 0) = some (.before 0, { msg := [] }) ∧
      B.held 0 (.block (c.getD (n, 0), 0)) = some (.bound (n, 0)))
    (nx : Via N bad s (.low (n, 0) univ 0) (Hits N bad (rest K ∅ N l (unspend K
      { (B.mark 0 (· = .block (c.getD (n, 0), 0)) .spent).setPhase 0 (n, 0) (some (.after 0, { msg := [] })) with
        opens := update B.opens (n, 0) (update (B.opens (n, 0)) 0 (update (B.opens (n, 0) 0) 0 (some { msg := [] }))) })))) :
    Hits N bad (rest K ∅ N (.act n (.open 0 0 0) :: l) B) s := by
  rw [rest_cons, act_eq h.1]
  simp only [Book.act, h.2.1]
  rw [if_pos ⟨forall_slot.2 fun _ => h.2.2, by simp⟩]
  rw [if_neg (show ¬ (0 : ℕ) = 1 by decide),
    filter_true_of_mem fun b _ => ⟨rfl, mem_univ _, fun j _ => by simp [Subsingleton.elim j 0]⟩]
  simp only [zero_ne_one, if_false, false_and, or_false, true_and]
  have e (y : Item (tiny 1)) : (∃ b, y = .block ((oneAttempt ν c).blockAt n 0 b)) = (y = .block (c.getD (n, 0), 0)) := propext exists_slot
  simp only [e]
  exact nx
end First

section Only
variable {bad : Seen (tiny 0) → Ask (tiny 0) → Prop} {K : Item (tiny 0) → Prop} {l : List (Call (tiny 0))} {B : Book (tiny 0)} {s : Seen (tiny 0)}
/-- The one stage, with Mask and Check. -/
theorem at_open_only (ν κ : Name) (h : At B n (oneAttempt ν none) ∧ B.phase 0 (n, 0) = some (.before 0, { msg := [] }) ∧
      B.held 0 (.block ((n, 0), 0)) = some (.bound (n, 0)) ∧ B.Free 0 () (.kit κ))
    (nx : Via N bad s (.low (n, 0) univ 0) fun s => Via N bad s (.mask (n, 0) { msg := [], kit := κ }) fun s =>
      Via N bad s (.check (n, 0) { msg := [], kit := κ }) (Hits N bad (rest K ∅ N l (unspend K
      { (B.mark 0 (fun y => y = .block ((n, 0), 0) ∨ y = .kit κ) .spent).setPhase 0 (n, 0) (some (.after 0, { msg := [], kit := κ })) with
        opens := update B.opens (n, 0) (update (B.opens (n, 0)) 0 (update (B.opens (n, 0) 0) 0 (some { msg := [], kit := κ }))) })))) :
    Hits N bad (rest K ∅ N (.act n (.open 0 0 κ) :: l) B) s := by
  rw [rest_cons, act_eq h.1]
  simp only [Book.act, h.2.1]
  rw [if_pos ⟨forall_slot.2 fun _ => h.2.2.1, fun _ => h.2.2.2⟩, if_pos (show (0 : ℕ) = 0 from rfl),
    filter_true_of_mem fun b _ => ⟨rfl, mem_univ _, fun j _ => by simp [Subsingleton.elim j 0]⟩]
  have e : ∀ j ∈ (univ \ ∅ : Finset (tiny 0).Party), update (B.opens (n, 0) 0) 0 (some { msg := [], kit := κ }) j = some { msg := [], kit := κ } :=
    fun j _ => by simp [Subsingleton.elim j 0]
  simp only [true_and, eq_true e, if_true]
  have e (y : Item (tiny 0)) : (∃ b, y = .block ((oneAttempt ν none).blockAt n 0 b)) = (y = .block ((n, 0), 0)) := propext exists_slot
  simp only [e]
  exact nx
theorem at_tell (r : Request (tiny 0)) (κ : Name) {D : Fp} (h : At B n r ∧ B.phase 0 (n, 0) = some (.after 0, { msg := [], kit := κ }))
    (nx : Hits N bad (rest K ∅ N l (B.setPhase 0 (n, 0) (some (.releasing, { msg := [], low := middle, kit := κ, mask := D })))) s) :
    Hits N bad (rest K ∅ N (.act n (.tell 0 0 middle D) :: l) B) s := by
  rw [rest_cons, act_eq h.1]
  simp only [Book.act, h.2]
  rw [if_pos fun i _ => middle_inside i]
  exact nx
theorem at_release (ν : Name) (v : View) (h : At B n (oneAttempt ν none) ∧ B.phase 0 (n, 0) = some (.releasing, v) ∧
      B.held 0 (.nonce ν) = some (.bound (n, 0)))
    (nx : Via N bad s (.truth (n, 0) v) (Hits N bad (rest K ∅ N l (unspend K { (B.mark 0 (· = .nonce ν) .spent).close 0 (n, 0) with
      releases := update B.releases (n, 0) (update (B.releases (n, 0)) 0 (some v)), agreed := update B.agreed (n, 0) (some v) })))) :
    Hits N bad (rest K ∅ N (.act n (.release 0 0) :: l) B) s := by
  rw [rest_cons, act_eq h.1]
  simp only [Book.act, h.2.1]
  rw [if_pos (by exact h.2.2), if_pos fun j _ => by simp [Subsingleton.elim j 0]]
  refine nx.imp id fun g => ⟨g.1, ?_⟩
  have := g.2
  simp only [vault, call, Prog.bind]
  rw [if_pos (show plainReply (.truth (n, 0) v) from trivial)]
  exact this
theorem at_ask (r : Request (tiny 0)) (v : View) (h : At B n r ∧ B.agreed (n, 0) = some v ∧ (n, 0) ∉ B.asked ∧ B.tests < N.tests)
    (nx : Via N bad s (.verdict (n, 0) v) (Hits N bad (rest K ∅ N l { B with asked := insert (n, 0) B.asked, tests := B.tests + 1 }))) :
    Hits N bad (rest K ∅ N (.act n (.ask 0) :: l) B) s := by
  rw [rest_cons, act_eq h.1]
  simp only [Book.act, h.2.1]
  rw [if_pos h.2.2]
  exact nx
end Only

end MoulinCores.Witness
