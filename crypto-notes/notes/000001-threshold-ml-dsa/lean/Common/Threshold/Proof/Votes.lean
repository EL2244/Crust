import Common.Threshold.Proof.Moments
/-! # The list of votes: the logs that can occur

At fixed oracles the state of each machine is a function of the log, and each step says what its state and input fix.
`Tr` collects the logs that can occur. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} (g : (x : Q) → R x) (code : Ballot N → Bytes) (π : Policy N Γ)

/-- The vote verifies. -/
def Valid (pub : Fin N → Γ.PK) (v : Vote N Γ) : Prop := Sure g (Γ.verify (pub v.1) (code v.2.1) v.2.2)
abbrev Input (N : ℕ) (Γ : SigScheme Q R) := Command (VoteTypes N Γ) ⊕ Option (Vote N Γ)
/-- The state after a step. -/
def Desk.next (d : Desk N Γ) (run : ℕ) : Input N Γ → Desk N Γ
  | .inl (.coordinate r) => { d with request := update d.request run (some r) }
  | .inr (some v) => if Valid g code d.pub v then d.take run v else d
  | _ => d
/-- What a step outputs and notes. -/
def Says (d : Desk N Γ) (i : Fin N) (run : ℕ) (x : Input N Γ) (o : Option ((Fin N × ℕ) × Vote N Γ))
    (n : List (Note (VoteTypes N Γ))) : Prop := match x with
  | .inl (.sign r) => if i ∈ r.signers ∧ Sound r then
      ∃ s, o = s.map (fun s => (r.aux, i, ballotOf r, s)) ∧ n = [.release ()] ∧
        s ∈ (fixed g (Γ.sign d.sk (code (ballotOf r)))).support else o = none ∧ n = []
  | .inl (.coordinate r) => o = none ∧ n = (d.next g code run (.inl (.coordinate r))).notes π run false
  | .inl _ => o = none ∧ n = []
  | .inr (some v) => o = none ∧ n = (d.next g code run (.inr (some v))).notes π run false
  | .inr none => o = none ∧ n = d.notes π run true

theorem step_says (hD : ∀ pk m s, NoDraw (Γ.verify pk m s)) (d : Desk N Γ) (i : Fin N) (run : ℕ)
    (x : Input N Γ) (bad : Fin N → Prop) (y : ((Option ((Fin N × ℕ) × Vote N Γ) × List (Note (VoteTypes N Γ))) × Desk N Γ) × Unit)
    (hy : y ∈ (fixed g (((votes code π).step i run x () d).serve ((votes code π).link bad i) ())).support) :
    y.1.2 = d.next g code run x ∧ Says g code π d i run x y.1.1.1 y.1.1.2 := by
  rcases x with t | v
  · cases t with
    | sign r =>
      by_cases h : i ∈ r.signers ∧ Sound r
      · simp only [if_pos h] at hy
        rw [serve_onOracles, Pg.map_eq, mem_support_fixed_bind] at hy
        obtain ⟨s, hs, hy⟩ := hy
        simp only [fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨rfl, by simp only [Says, if_pos h]; exact ⟨s, by trivial, by trivial, hs⟩⟩
      · simp only [if_neg h, Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy; exact ⟨rfl, by simp only [Says, if_neg h]; exact ⟨trivial, trivial⟩⟩
    | _ =>
      simp only [Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact ⟨rfl, rfl, rfl⟩
  · cases v with
    | none =>
      simp only [Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact ⟨rfl, rfl, rfl⟩
    | some v =>
      simp only [] at hy
      rw [serve_onOracles, Pg.map_eq, mem_support_fixed_bind] at hy
      obtain ⟨b, hb, hy⟩ := hy
      simp only [fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      have e : b = Valid g code d.pub v := propext (sure_iff g (hD _ _ _) hb)
      subst e
      exact ⟨rfl, rfl, rfl⟩

variable (pub : Fin N → Γ.PK) (sk : Fin N → Γ.SK)
/-- The state of machine `i` after the events of a log. -/
def deskOf (i : Fin N) : List (Event (votes code π)) → Desk N Γ
  | [] => ⟨pub, sk i, fun _ => none, fun _ _ _ => none⟩
  | .step j run x _ _ :: l => if j = i then (deskOf i l).next g code run x else deskOf i l
  | .corrupt _ :: l => deskOf i l
/-- The step may run. -/
def May (l : List (Event (votes code π))) (i : Fin N) (run : ℕ) (x : Input N Γ) : Prop :=
  ¬ (Log.mk pub l).Corrupt i ∧ (voteModel code π).allows ⟨pub, l⟩ i run x ∧ (x.isLeft → ∀ t, ¬ (Log.mk pub l).Started i run t)
inductive Tr : List (Event (votes code π)) → Prop
  | nil : Tr []
  | corrupt (i) {l} : Tr l → Tr (.corrupt i :: l)
  | step {i run x o n l} : Tr l → May code π pub l i run x → Says g code π (deskOf g code π pub sk i l) i run x o n →
      Tr (.step i run x o n :: l)
/-- What holds of the game's state throughout. -/
structure VoteInv (C : Finset (Fin N)) (c : Config (votes code π)) : Prop where
  keys : ∀ i, (pub i, sk i) ∈ (fixed g Γ.keygen).support
  pub_eq : c.log.pub = pub
  state : ∀ i, c.state i = deskOf g code π pub sk i c.log.events
  tr : Tr g code π pub sk c.log.events
  bad : ∀ i, (Log.mk pub c.log.events).Corrupt i ↔ i ∈ C

variable {g code π pub sk}
theorem next_pub (d : Desk N Γ) (run : ℕ) (x : Input N Γ) : (d.next g code run x).pub = d.pub ∧ (d.next g code run x).sk = d.sk := by
  unfold Desk.next; split
  · exact ⟨rfl, rfl⟩
  · split_ifs <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem desk_pub (i : Fin N) (l : List (Event (votes code π))) :
    (deskOf g code π pub sk i l).pub = pub ∧ (deskOf g code π pub sk i l).sk = sk i := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons e l ih =>
    cases e with
    | corrupt j => exact ih
    | step j run x o n =>
      simp only [deskOf]; split_ifs
      · rw [(next_pub _ _ _).1, (next_pub _ _ _).2]; exact ih
      · exact ih
theorem Tr.tail {e} {l : List (Event (votes code π))} (h : Tr g code π pub sk (e :: l)) : Tr g code π pub sk l := by
  cases h <;> assumption
theorem Tr.suffix {u l : List (Event (votes code π))} (h : Tr g code π pub sk l) (hu : u <:+ l) : Tr g code π pub sk u := by
  induction l with
  | nil => rw [List.suffix_nil.1 hu]; exact .nil
  | cons e l ih =>
    rcases List.suffix_cons_iff.1 hu with rfl | hu
    · exact h
    · exact ih h.tail hu

/-- One step of the game: it is refused, or it runs and says what the state and the input fix. -/
theorem answer_step (hD : ∀ pk m s, NoDraw (Γ.verify pk m s)) {C : Finset (Fin N)}
    {c : Config (votes code π)} (I : VoteInv g code π pub sk C c) (i : Fin N) (run : ℕ) (x : Input N Γ)
    (y : (Move.step (S := votes code π) i run x).Reply × Config (votes code π))
    (hy : y ∈ (fixed g ((voteModel code π).answer (.step i run x) c)).support) :
    VoteInv g code π pub sk C y.2 ∧ ((¬ May code π pub c.log.events i run x ∧ y = (none, c)) ∨
      ∃ o n, y.1 = some (o, n) ∧ y.2.log.events = .step i run x o n :: c.log.events) := by
  obtain ⟨⟨p, l⟩, st, sh⟩ := c
  obtain rfl : p = pub := I.pub_eq
  simp only [Model.answer] at hy
  split_ifs at hy with h
  · rw [sample_bind, fixed_draw, PMF.pure_bind, mem_support_fixed_bind] at hy
    obtain ⟨z, hz, hy⟩ := hy
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    have hs : st i = deskOf g code π p sk i l := I.state i
    have := step_says g code π hD (st i) i run x _ z hz
    subst hy
    refine ⟨⟨I.keys, rfl, fun j => ?_, .step I.tr h (hs ▸ this.2), fun j => ?_⟩, .inr ⟨_, _, rfl, rfl⟩⟩
    · dsimp only [Log.add]
      by_cases e : i = j
      · subst e; rw [@update_self _ _ (_)]; simp only [deskOf, if_true]; rw [this.1, hs]
      · rw [@update_of_ne _ _ (_) _ _ (Ne.symm e)]; simp only [deskOf, if_neg e]; exact I.state j
    · exact (corrupt_step _ _ _ _ _ _ _ _).trans (I.bad j)
  · simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact ⟨I, .inl ⟨h, rfl⟩⟩
theorem answer_inv (hD : ∀ pk m s, NoDraw (Γ.verify pk m s)) {C : Finset (Fin N)}
    (x : Move (votes code π)) (c : Config (votes code π)) (I : VoteInv g code π pub sk C c) :
    ∀ y ∈ (fixed g ((voteModel code π).answer x c)).support, VoteInv g code π pub sk C y.2 := by
  intro y hy
  cases x with
  | step i run x => exact (answer_step hD I i run x y hy).1
  | oracle o =>
    simp only [Model.answer, Pg.map_eq, call_bind, fixed_ask, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact I
  | corrupt i =>
    have : ¬ ((voteModel code π).corruptible c.log i ∧ ¬ c.log.Corrupt i) := fun h => h.1
    simp only [Model.answer, if_neg this, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact I
  | ideal _ x => exact x.elim
/-- The game starts from keys of `Γ`, with the machines of `C` corrupt. -/
theorem play_start {α : Type} (C : Finset (Fin N)) (A : Adversary (votes code π) α) (y : α × Config (votes code π))
    (hy : y ∈ (fixed g ((voteModel code π).play C A)).support) :
    ∃ pub sk c st, (∀ i, (pub i, sk i) ∈ (fixed g Γ.keygen).support) ∧ VoteInv g code π pub sk C c ∧
      c.log.events = C.toList.map (Event.corrupt (S := votes code π)) ∧
      (∀ i ∈ C, ∃ d : Desk N Γ, st.2 i = some d ∧ d.sk = sk i) ∧
      y ∈ (fixed g ((A st).serve (voteModel code π).answer c)).support := by
  simp only [Model.play] at hy
  rw [mem_support_fixed_bind] at hy
  obtain ⟨⟨p, st, sh⟩, h1, h2⟩ := hy
  rw [Pg.map_eq, mem_support_fixed_bind] at h1
  obtain ⟨ks, hks, h1⟩ := h1
  simp only [fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at h1
  cases h1
  have key : ∀ l : List (Fin N), Tr g code π (fun i => (ks i).1) (fun i => (ks i).2) (l.map (Event.corrupt (S := votes code π))) ∧
      ∀ i, deskOf g code π (fun i => (ks i).1) (fun i => (ks i).2) i (l.map (Event.corrupt (S := votes code π))) =
        ⟨fun j => (ks j).1, (ks i).2, fun _ => none, fun _ _ _ => none⟩ := by
    intro l; induction l with
    | nil => exact ⟨.nil, fun _ => rfl⟩
    | cons a l ih => exact ⟨.corrupt a ih.1, ih.2⟩
  refine ⟨_, fun i => (ks i).2, _, _, mem_support_each g _ ks hks, ⟨mem_support_each g _ ks hks, rfl, fun i => ((key _).2 i).symm,
    (key _).1, fun i => ?_⟩, rfl,
    fun i hi => ⟨_, if_pos hi, rfl⟩, h2⟩
  simp [Log.Corrupt]
theorem play_inv (hD : ∀ pk m s, NoDraw (Γ.verify pk m s)) {α : Type} (C : Finset (Fin N)) (A : Adversary (votes code π) α)
    (y : α × Config (votes code π)) (hy : y ∈ (fixed g ((voteModel code π).play C A)).support) :
    ∃ pub sk, VoteInv g code π pub sk C y.2 := by
  obtain ⟨pub, sk, c, st, -, I, -, -, h⟩ := play_start C A y hy
  exact ⟨pub, sk, serve_keeps g _ _ (answer_inv hD) _ c I y h⟩

/-- Each signing step on a sound request that names its machine as a signer gave a valid vote. -/
def VotedWell (g : (x : Q) → R x) (code : Ballot N → Bytes) (π : Policy N Γ) (pub : Fin N → Γ.PK)
    (l : List (Event (votes code π))) : Prop :=
  ∀ i run r o n, Event.step i run (.inl (.sign r)) o n ∈ l → i ∈ r.signers → Sound r →
    ∃ s, o = some (r.aux, i, ballotOf r, s) ∧ Valid g code pub (i, ballotOf r, s)
theorem VotedWell.suffix {u l : List (Event (votes code π))} (h : VotedWell g code π pub l) (hu : u <:+ l) :
    VotedWell g code π pub u := fun i run r o n e => h i run r o n (hu.subset e)
/-- A signer that always signs and verifies votes well. -/
theorem votedWell_of_signs (hs : Signs Γ g) (hk : ∀ i, (pub i, sk i) ∈ (fixed g Γ.keygen).support) {l : List (Event (votes code π))}
    (h : Tr g code π pub sk l) : VotedWell g code π pub l := by
  induction h with
  | nil => intro _ _ _ _ _ e; cases e
  | corrupt j _ ih =>
    intro i run r o n e
    rcases List.mem_cons.1 e with e | e
    · cases e
    · exact ih i run r o n e
  | @step j k x o n l _ _ sy ih =>
    intro i run r o' n' e hi hr
    rcases List.mem_cons.1 e with e | e
    · cases e
      simp only [Says, if_pos (And.intro hi hr)] at sy
      obtain ⟨s, rfl, -, hs'⟩ := sy
      rw [(desk_pub _ l).2] at hs'
      obtain ⟨s', rfl, hv⟩ := signs_some g hs _ (pub _, sk _) (hk _) s hs'
      exact ⟨s', rfl, hv⟩
    · exact ih i run r o' n' e hi hr
end Common.Threshold.Witness
