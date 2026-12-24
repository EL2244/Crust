import Nunatak.Engine.Keygen.Proof.Coupling.Points
/-! # What a step changes

A step that does not stop raises the party's stage by one, keeps the bodies that its round expects, and from round 3 on keeps
the run's name and the pair keys (`Next`). -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} {α β : Type}

section Leaves
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_bind {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {P' : β → Prop} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_mono {p : Prog Q R α} {P P' : α → Prop} (hp : Leaves P p) (h : ∀ a, P a → P' a) : Leaves P' p := by
  simpa using leaves_bind (f := pure) (P' := P') hp h
theorem leaves_via {p : Prog Q R α} {P : α → Prop} (hp : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) :
    Leaves P (p.via g) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact leaves_bind (leaves_true (g x)) fun r _ => ih r (hp r)
theorem leaves_evalOn {p : Prog Q R α} {P : α → Prop} (hp : Leaves P p) (g : (x : Q) → R x) : P (evalOn g p) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact ih _ (hp _)
  | ask x k ih => exact ih _ (hp _)

/-- Each value that the program gives, if it does not stop, meets `P`. -/
def Ends (P : α → Prop) (p : OptionT (Prog Q R) α) : Prop := Leaves (fun o => ∀ a, o = some a → P a) p.run
theorem run_bind' (p : OptionT (Prog Q R) α) (f : α → OptionT (Prog Q R) β) :
    (p >>= f).run = p.run >>= fun o => match o with | some a => (f a).run | none => pure none := by
  simp only [OptionT.run_bind, Option.elimM]; congr 1; funext o; cases o <;> rfl
namespace Ends
theorem pure {P : α → Prop} {a : α} (h : P a) : Ends (Q := Q) (R := R) P (pure a) := fun _ e => by cases e; exact h
theorem fail {P : α → Prop} : Ends (Q := Q) (R := R) P failure := fun _ e => by cases e
theorem any (p : OptionT (Prog Q R) α) : Ends (fun _ => True) p := leaves_mono (leaves_true _) fun _ _ _ _ => trivial
theorem bind {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} {P : α → Prop} {P' : β → Prop} (hp : Ends P p)
    (hf : ∀ a, P a → Ends P' (f a)) : Ends P' (p >>= f) := by
  unfold Ends; rw [run_bind']
  refine leaves_bind hp fun o ho => ?_
  cases o with
  | none => exact fun _ e => by cases e
  | some a => exact hf a (ho a rfl)
theorem skip {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} {P' : β → Prop} (hf : ∀ a, Ends P' (f a)) :
    Ends P' (p >>= f) := bind (any p) fun a _ => hf a
theorem mono {p : OptionT (Prog Q R) α} {P P' : α → Prop} (hp : Ends P p) (h : ∀ a, P a → P' a) : Ends P' p :=
  leaves_mono hp fun _ ho a e => h a (ho a e)
theorem ite {b : Prop} [Decidable b] {p p' : OptionT (Prog Q R) α} {P : α → Prop} (h : b → Ends P p) (h' : ¬ b → Ends P p') :
    Ends P (if b then p else p') := by split_ifs with e; exacts [h e, h' e]
end Ends
end Leaves
theorem ends_check (b : Prop) : Ends (fun _ => b) (check (G := G) b) := Ends.ite (fun h => Ends.pure h) fun _ => Ends.fail
theorem ends_need (b : Prop) : Ends (fun _ => b) (need (G := G) (κ := κ) b) :=
  Ends.ite (fun h => Ends.pure h) fun _ => Ends.fail
theorem ends_opt (o : Option α) : Ends (fun a => o = some a) (opt (G := G) o) := fun _ e => e

/-- The parties whose messages a party takes at the stage `n`. -/
def sendersAt (st : PState G κ) : ℕ → List Party
  | 3 => if st.role = 0 then [st.roles 1] else if st.role = 1 then [st.roles 0] else [st.roles 0, st.roles 1]
  | 4 => if st.role = 0 then [st.roles 2] else if st.role = 1 then [st.roles 2] else [st.roles 0, st.roles 1]
  | 5 => if st.role = 0 then [st.roles 1] else if st.role = 1 then [st.roles 0] else []
  | 6 => if st.role = 0 then [st.roles 1, st.roles 2] else [if st.role = 1 then st.roles 2 else st.roles 1]
  | 7 => if st.role = 0 then [] else [st.roles 0]
  | 8 => A.signers st
  | 9 => st.others
  | _ => []

/-- The state `st'` is `st` with the bodies of round `r` from the parties `js` kept. -/
structure Took (st : PState G κ) (r : ℕ) (js : List Party) (inbox : Outbox G κ) (st' : PState G κ) : Prop where
  rest : st' = { st with got := st'.got }
  old : ∀ ρ j, ρ ≠ r ∨ j ∉ js → st'.got ρ j = st.got ρ j
  new : ∀ j ∈ js, ∃ hd b, inbox j = some (.body hd b) ∧ st'.got r j = some b
theorem Took.nil (st : PState G κ) (r : ℕ) (inbox : Outbox G κ) : Took st r [] inbox st :=
  ⟨rfl, fun _ _ _ => rfl, by simp⟩
theorem Took.keep {st : PState G κ} {r : ℕ} {j : Party} {inbox : Outbox G κ} {hd b} (h : inbox j = some (.body hd b)) :
    Took st r [j] inbox (st.keep r j b) := by
  refine ⟨rfl, fun ρ j' e => ?_, fun j' hj => by
    obtain rfl : j' = j := by simpa using hj
    exact ⟨hd, b, h, by simp [PState.keep]⟩⟩
  by_cases hρ : ρ = r
  · subst hρ; have : j' ≠ j := by simpa using e
    simp [PState.keep, this]
  · simp [PState.keep, hρ]
theorem Took.append {st st' st'' : PState G κ} {r : ℕ} {js js' : List Party} {inbox : Outbox G κ}
    (a : Took st r js inbox st') (b : Took st' r js' inbox st'') : Took st r (js ++ js') inbox st'' := by
  refine ⟨by rw [b.rest, a.rest], fun ρ j e => ?_, fun j hj => ?_⟩
  · rw [b.old ρ j (e.imp id fun h h' => h (List.mem_append_right _ h')),
      a.old ρ j (e.imp id fun h h' => h (List.mem_append_left _ h'))]
  · by_cases h : j ∈ js'
    · exact b.new j h
    · obtain ⟨hd, b', e1, e2⟩ := a.new j ((List.mem_append.1 hj).resolve_right h)
      exact ⟨hd, b', e1, (b.old r j (Or.inr h)).trans e2⟩

theorem ends_take (st : PState G κ) (val : Party → Plain G) (r : ℕ) (j : Party) (inbox : Outbox G κ) :
    Ends (fun a => (∃ hd, inbox j = some (.body hd a.1)) ∧ a.2 = st.keep r j a.1) (A.take st val r j inbox) := by
  unfold A.take; split
  · rename_i hd b h
    exact Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ => Ends.pure ⟨⟨hd, h⟩, rfl⟩
  · exact Ends.fail
theorem ends_take' (st : PState G κ) (val : Party → Plain G) (r : ℕ) (j : Party) (inbox : Outbox G κ) :
    Ends (fun a => Took st r [j] inbox a.2 ∧ a.2.got r j = some a.1) (A.take st val r j inbox) :=
  (ends_take st val r j inbox).mono fun a ⟨⟨_, h⟩, e⟩ => by rw [e]; exact ⟨Took.keep h, by simp [PState.keep]⟩
theorem ends_takeAll (val : Party → Plain G) (r : ℕ) (inbox : Outbox G κ) (js : List Party) (st : PState G κ) :
    Ends (Took st r js inbox) (A.takeAll st val r inbox js) := by
  induction js generalizing st with
  | nil => exact Ends.pure (Took.nil _ _ _)
  | cons j js ih =>
    unfold A.takeAll; rw [List.foldlM_cons]
    refine Ends.bind (P := Took st r [j] inbox) (Ends.bind (ends_take' st val r j inbox) fun a h => Ends.pure h.1)
      fun st' h => (ih st').mono fun _ h' => h.append h'

/-- What a step that does not stop changes. -/
structure Next (st : PState G κ) (inbox : Outbox G κ) (st' : PState G κ) : Prop where
  me : st'.me = st.me
  roles : st'.roles = st.roles
  stopped : st'.stopped = st.stopped
  stage : st'.stage = st.stage + 1
  lt : st.stage < 10
  sid : 3 ≤ st.stage → st'.sid = st.sid ∧ st'.keys = st.keys ∧ A.Expects st inbox (sendersAt st st.stage)
  old : ∀ ρ j, ρ + 1 ≠ st.stage ∨ j ∉ sendersAt st st.stage → st'.got ρ j = st.got ρ j
  new : ∀ j ∈ sendersAt st st.stage, ∃ hd b, inbox j = some (.body hd b) ∧ st'.got (st.stage - 1) j = some b
  kept : st.stage < 9 → st'.kept = st.kept
  keeps : st.stage = 9 → st'.kept.isSome
  second : st.stage = 3 → st.role = 2 → (A.dealtTwoAtE₂ st').isSome ∧ (A.dOneAtE₂ st').isSome
  first : st.stage = 4 → st.role = 1 → (A.dTwoAtE₁ st').isSome

theorem Next.of_took {st st₁ : PState G κ} {inbox : Outbox G κ} {n : ℕ} {kept : Option Share} (hn : st.stage = n + 1)
    (h3 : 2 ≤ n) (h9 : n ≤ 8) (he : A.Expects st inbox (sendersAt st (n + 1)))
    (ht : Took st n (sendersAt st (n + 1)) inbox st₁) (hk : n < 8 → kept = st₁.kept) (hk' : n = 8 → kept.isSome)
    (h₂ : n = 2 → st.role = 2 → (A.dealtTwoAtE₂ st₁).isSome ∧ (A.dOneAtE₂ st₁).isSome)
    (h₁ : n = 3 → st.role = 1 → (A.dTwoAtE₁ st₁).isSome) :
    Next st inbox { st₁ with stage := n + 2, kept := kept } := by
  have hr := ht.rest
  refine ⟨by rw [hr], by rw [hr], by rw [hr], by simp [hn], by omega, fun _ => ⟨by rw [hr], by rw [hr], hn ▸ he⟩,
    fun ρ j e => ht.old ρ j (by rw [hn] at e; exact e.imp (by omega) id), fun j hj => ?_,
    fun h => by rw [hk (by omega), hr], fun h => hk' (by omega), fun h h' => h₂ (by omega) h', fun h h' => h₁ (by omega) h'⟩
  rw [hn] at hj ⊢; exact ht.new j hj

theorem isSome_of_secondFinal₀ (st : PState G κ) (val : Party → Plain G) :
    Ends (fun _ => (A.dealtTwoAtE₂ st).isSome) (A.secondFinal₀ st val) := by
  unfold A.secondFinal₀ A.dealtTwoAtE₂; split
  · exact (Ends.any _).mono fun _ _ => rfl
  · exact Ends.fail
theorem isSome_of_secondFinal₁ (st : PState G κ) (val : Party → Plain G) :
    Ends (fun _ => (A.dOneAtE₂ st).isSome) (A.secondFinal₁ st val) := by
  unfold A.secondFinal₁ A.dOneAtE₂; split
  · exact (Ends.any _).mono fun _ _ => rfl
  · exact Ends.fail
theorem isSome_of_firstFinal₂ (st : PState G κ) (val : Party → Plain G) :
    Ends (fun _ => (A.dTwoAtE₁ st).isSome) (A.firstFinal₂ st val) := by
  unfold A.firstFinal₂ A.dTwoAtE₁; split
  · exact (Ends.any _).mono fun _ _ => rfl
  · exact Ends.fail

theorem ends_step (st : PState G κ) (val : Party → Plain G) (ext : Over) (expandA : Rho → Mat) (inbox : Outbox G κ) :
    Ends (fun a => Next st inbox a.2) (A.step st val ext expandA inbox) := by
  unfold A.step; split
  · rename_i hs
    unfold A.round₃
    refine Ends.ite (fun r => ?_) fun r => Ends.ite (fun r' => ?_) fun r' => ?_
    · refine Ends.bind (ends_check _) fun _ he => Ends.bind (ends_take' ..) fun a ha => Ends.skip fun _ => Ends.skip fun _ =>
        Ends.pure (Next.of_took (n := 2) hs le_rfl (by omega) (by simpa [sendersAt, r] using he)
          (by simpa [sendersAt, r] using ha.1) (fun _ => rfl) (by omega) (by simp [r]) (by omega))
    · refine Ends.bind (ends_check _) fun _ he => Ends.bind (ends_take' ..) fun a ha => Ends.skip fun _ => Ends.skip fun _ =>
        Ends.pure (Next.of_took (n := 2) hs le_rfl (by omega) (by simpa [sendersAt, r, r'] using he)
          (by simpa [sendersAt, r, r'] using ha.1) (fun _ => rfl) (by omega) (by simp [r']) (by omega))
    · refine Ends.bind (ends_check _) fun _ he => Ends.bind (ends_take' ..) fun a ha => Ends.bind (ends_take' ..) fun b hb =>
        Ends.bind (isSome_of_secondFinal₀ ..) fun _ h0 => Ends.bind (isSome_of_secondFinal₁ ..) fun _ h1 =>
        Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ =>
        Ends.pure (Next.of_took (n := 2) hs le_rfl (by omega) (by simpa [sendersAt, r, r'] using he)
          (by simpa [sendersAt, r, r'] using ha.1.append hb.1) (fun _ => rfl) (by omega) (fun _ _ => ⟨h0, h1⟩) (by omega))
  · rename_i hs
    unfold A.round₄
    refine Ends.ite (fun r => ?_) fun r => Ends.ite (fun r' => ?_) fun r' => ?_
    · refine Ends.bind (ends_check _) fun _ he => Ends.bind (ends_take' ..) fun a ha => Ends.skip fun _ => Ends.skip fun _ =>
        Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ =>
        Ends.pure (Next.of_took (n := 3) hs (by omega) (by omega) (by simpa [sendersAt, r] using he)
          (by simpa [sendersAt, r] using ha.1) (fun _ => rfl) (by omega) (by omega) (by simp [r]))
    · refine Ends.bind (ends_check _) fun _ he => Ends.bind (ends_take' ..) fun a ha => Ends.skip fun _ => Ends.skip fun _ =>
        Ends.skip fun _ => Ends.bind (isSome_of_firstFinal₂ ..) fun _ h1 => Ends.skip fun _ =>
        Ends.pure (Next.of_took (n := 3) hs (by omega) (by omega) (by simpa [sendersAt, r, r'] using he)
          (by simpa [sendersAt, r, r'] using ha.1) (fun _ => rfl) (by omega) (by omega) (fun _ _ => h1))
    · refine Ends.bind (ends_check _) fun _ he => Ends.bind (ends_take' ..) fun a ha => Ends.bind (ends_take' ..) fun b hb =>
        Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ =>
        Ends.pure (Next.of_took (n := 3) hs (by omega) (by omega) (by simpa [sendersAt, r, r'] using he)
          (by simpa [sendersAt, r, r'] using ha.1.append hb.1) (fun _ => rfl) (by omega) (by omega) (by simp [r']))
  · rename_i hs
    unfold A.round₅ A.openRho
    refine Ends.ite (fun r => ?_) fun r => Ends.ite (fun r' => ?_) fun r' => ?_
    · refine Ends.bind (ends_check _) fun _ he => Ends.bind (ends_take' ..) fun a ha => Ends.skip fun _ => Ends.skip fun _ =>
        Ends.skip fun _ =>
        Ends.pure (Next.of_took (n := 4) hs (by omega) (by omega) (by simpa [sendersAt, r] using he)
          (by simpa [sendersAt, r] using ha.1) (fun _ => rfl) (by omega) (by omega) (by omega))
    · refine Ends.bind (ends_check _) fun _ he => Ends.bind (ends_take' ..) fun a ha => Ends.skip fun _ => Ends.skip fun _ =>
        Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ =>
        Ends.pure (Next.of_took (n := 4) hs (by omega) (by omega) (by simpa [sendersAt, r, r'] using he)
          (by simpa [sendersAt, r, r'] using ha.1) (fun _ => rfl) (by omega) (by omega) (by omega))
    · refine Ends.bind (ends_check _) fun _ he => Ends.skip fun _ => Ends.skip fun _ =>
        Ends.pure (Next.of_took (n := 4) hs (by omega) (by omega) (by simpa [sendersAt, r, r'] using he)
          (by simpa [sendersAt, r, r'] using Took.nil st 4 inbox) (fun _ => rfl) (by omega) (by omega) (by omega))
  · rename_i hs
    unfold A.round₆
    refine Ends.ite (fun r => ?_) fun r => ?_
    · refine Ends.bind (ends_check _) fun _ he => Ends.bind (ends_take' ..) fun a ha => Ends.bind (ends_take' ..) fun b hb =>
        Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ =>
        Ends.pure (Next.of_took (n := 5) hs (by omega) (by omega) (by simpa [sendersAt, r] using he)
          (by simpa [sendersAt, r] using ha.1.append hb.1) (fun _ => rfl) (by omega) (by omega) (by omega))
    · refine Ends.bind (ends_check _) fun _ he => Ends.bind (ends_take' ..) fun a ha =>
        Ends.pure (Next.of_took (n := 5) hs (by omega) (by omega) (by simpa [sendersAt, r] using he)
          (by simpa [sendersAt, r] using ha.1) (fun _ => rfl) (by omega) (by omega) (by omega))
  · rename_i hs
    unfold A.round₇
    refine Ends.ite (fun r => ?_) fun r => ?_
    · refine Ends.bind (ends_check _) fun _ he =>
        Ends.pure (Next.of_took (n := 6) hs (by omega) (by omega) (by simpa [sendersAt, r] using he)
          (by simpa [sendersAt, r] using Took.nil st 6 inbox) (fun _ => rfl) (by omega) (by omega) (by omega))
    · refine Ends.bind (ends_check _) fun _ he => Ends.bind (ends_take' ..) fun a ha =>
        Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ =>
        Ends.pure (Next.of_took (n := 6) hs (by omega) (by omega) (by simpa [sendersAt, r] using he)
          (by simpa [sendersAt, r] using ha.1) (fun _ => rfl) (by omega) (by omega) (by omega))
  · rename_i hs
    unfold A.round₈
    refine Ends.bind (ends_check _) fun _ he => Ends.bind (ends_takeAll ..) fun a ha =>
      Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ =>
      Ends.pure (Next.of_took (n := 7) hs (by omega) (by omega) he ha (fun _ => rfl) (by omega) (by omega) (by omega))
  · rename_i hs
    unfold A.last
    refine Ends.bind (ends_check _) fun _ he => Ends.bind (ends_takeAll ..) fun a ha =>
      Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ =>
      Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ =>
      Ends.pure (Next.of_took (n := 8) hs (by omega) (by omega) he ha (by omega) (fun _ => rfl) (by omega) (by omega))
  · exact Ends.fail

theorem Next.early {st st' : PState G κ} {inbox : Outbox G κ} (h2 : st.stage ≤ 2) (me : st'.me = st.me)
    (roles : st'.roles = st.roles) (stopped : st'.stopped = st.stopped) (stage : st'.stage = st.stage + 1)
    (got : st'.got = st.got) (kept : st'.kept = st.kept) : Next st inbox st' := by
  have : sendersAt st st.stage = [] := by unfold sendersAt; split <;> first | rfl | omega
  exact ⟨me, roles, stopped, stage, by omega, by omega, fun _ _ _ => by rw [got], by simp [this], fun _ => kept, by omega,
    by omega, by omega⟩

variable (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat)

theorem leaves_pStep (early : Bool) (k : ℕ) (r : Run G κ Yb) (i : Party) (ext : Over) (inbox : Outbox G κ) :
    Leaves (fun o => ∀ a, o = some a → Next (r.party i) inbox a.2) (pStep F c expandA early k r i ext inbox) := by
  unfold pStep
  dsimp only
  split_ifs with h0 h1 h2 h3
  · refine leaves_evalOn (P := fun o => ∀ a : Outbox G κ × PState G κ, o = some a → Next (r.party i) inbox a.2) ?_ _
    exact Ends.skip fun _ => Ends.pure (Next.early (by omega) rfl rfl rfl (by simp [h0]) rfl rfl)
  · refine leaves_evalOn (P := fun o => ∀ a : Outbox G κ × PState G κ, o = some a → Next (r.party i) inbox a.2) ?_ _
    exact Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ =>
      Ends.pure (Next.early (by omega) rfl rfl rfl (by simp [h1]) rfl rfl)
  · unfold step₂; dsimp only; split
    · exact fun _ e => by cases e
    have hn : ∀ sid k₁ k₂, Next (r.party i) inbox (keyed (r.party i) inbox sid k₁ k₂) := fun _ _ _ =>
      Next.early (by omega) rfl rfl rfl (by simp [keyed, h2]) rfl rfl
    refine leaves_bind (leaves_true _) fun sid _ => leaves_bind (leaves_true _) fun k₁ _ =>
      leaves_bind (leaves_true _) fun k₂ _ => ?_
    split_ifs
    · exact fun _ e => by cases e; exact hn ..
    · refine leaves_bind (leaves_true _) fun v _ => leaves_via ?_ _
      unfold deal; rw [← bind_pure_comp]
      exact Ends.skip fun _ => Ends.pure (hn ..)
  · exact fun _ e => by cases e
  · exact leaves_bind (leaves_true _) fun v _ => leaves_via (ends_step ..) _

end Nunatak.Engine.Keygen.Couple
