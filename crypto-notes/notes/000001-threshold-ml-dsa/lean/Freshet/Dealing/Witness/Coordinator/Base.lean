import Freshet.Dealing.Witness.Coordinator
import Freshet.Dealing.Witness.Run
/-! # Runs of the coordinator under fixed values of the oracles

`Leads g a p s x s'` says that code `p` of the adversary, served by the game's host from state `s`, gives the value `x` and the
state `s'` under the values `g`, with calls of oracles alone, so whatever answers requests for signatures below. -/
noncomputable section
namespace Freshet.Dealing.Witness.Coordinator
open Common ShortLived Classical Finset Function

variable {G : Setting} {α β τ : Type}
/-- What answers the host's calls, with a state of its own. -/
abbrev Lower (G : Setting) (τ : Type) := (x : Point G ⊕ Party G × Bytes) → τ → O G (Below G x × τ)
/-- It passes calls of oracles on. -/
def Thru (h : Lower G τ) : Prop := ∀ z t, h (.inl z) t = (·, t) <$> read z
/-- The run of adversary code under the host and `h`. -/
def run (g : Oracles G) (a : Rho × Mat) (h : Lower G τ) (p : Code G α) (s : State G) (t : τ) : PMF ((α × State G) × τ) :=
  fixed g ((p.serve (host a) s).serve h t)
section
variable {g : Oracles G} {a : Rho × Mat} {h : Lower G τ}
theorem run_bind (p : Code G α) (f : α → Code G β) (s : State G) (t : τ) :
    run g a h (p >>= f) s t = (run g a h p s t).bind fun r => run g a h (f r.1.1) r.1.2 r.2 := by
  simp only [run, serve_seq, fixed_bind']
theorem run_call (x : Move G) (s : State G) (t : τ) : run g a h (call x) s t = fixed g ((host a x s).serve h t) := by
  simp only [run, serve_call]
theorem fixed_thru (hh : Thru h) (q : O G α) (t : τ) :
    fixed g ((q.via fun y => call (Sum.inl y)).serve h t) = (fixed g q).map (·, t) := by
  induction q with
  | ret x => exact (PMF.pure_map (fun y => (y, t)) x).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    show fixed g ((h (.inl z) t).bind fun r => ((k r.1).via fun y => call (Sum.inl y)).serve h r.2) = _
    rw [hh]; exact ih _
end

/-- The code leads from `s` to `s'` with the value `x`. -/
def Leads (g : Oracles G) (a : Rho × Mat) (p : Code G α) (s : State G) (x : α) (s' : State G) : Prop :=
  ∀ (τ : Type) (h : Lower G τ), Thru h → ∀ t, run g a h p s t = .pure ((x, s'), t)
namespace Leads
variable {g : Oracles G} {a : Rho × Mat} {s s' s'' : State G}
theorem pure (x : α) : Leads g a (Pure.pure x) s x s := fun _ _ _ _ => rfl
theorem bind {p : Code G α} {f : α → Code G β} {x : α} {y : β} (h₁ : Leads g a p s x s') (h₂ : Leads g a (f x) s' y s'') :
    Leads g a (p >>= f) s y s'' := fun τ h hh t => by rw [run_bind, h₁ τ h hh, PMF.pure_bind]; exact h₂ τ h hh t
theorem map {p : Code G α} {x : α} (f : α → β) (h₁ : Leads g a p s x s') : Leads g a (f <$> p) s (f x) s' :=
  h₁.bind (f := fun x => Pure.pure (f x)) (pure _)
theorem congr {p : Code G α} {x y : α} (h₁ : Leads g a p s x s') (e : x = y) : Leads g a p s y s' := e ▸ h₁
theorem ask {κ : Fin G.U} {l : Party G} {x : Ask G} {r : Option x.Value} (hl : l ∉ G.C)
    (e : fixed g (act s κ l a x) = .pure (r, s')) : Leads g a (call (Move.ask κ l x)) s r s' := fun τ h hh t => by
  rw [run_call]; simp only [host, if_neg hl]; rw [fixed_thru hh, e, PMF.pure_map]
theorem ask_corrupt {κ : Fin G.U} {l : Party G} {x : Ask G} (hl : l ∈ G.C) :
    Leads g a (call (Move.ask κ l x)) s none s := fun τ h hh t => by
  rw [run_call]; simp only [host, if_pos hl]; rfl
theorem refused {l : Party G} {m : Bytes} (hl : ¬ s.MaySign l m) : Leads g a (call (Move.sign l m)) s none s :=
  fun τ h hh t => by rw [run_call]; simp only [host, if_neg hl]; rfl
theorem oracle {z : Point G} (d : z.Ans) (e : host a (.call z) s = (fun y => (some y, s)) <$> call (Sum.inl z)) :
    Leads g a (Coordinator.oracle z d) s (g z) s := by
  refine Leads.map (x := some (g z)) (fun o : Option z.Ans => o.getD d) fun τ h hh t => ?_
  rw [run_call, e, serve_map, serve_call, hh]; rfl
theorem hash (x : Bytes) : Leads g a (hashH x) s (g (.h x)) s := oracle _ rfl
theorem each {n : ℕ} {f : Fin n → Code G β} {v : Fin n → β} (I : ℕ → State G → Prop)
    (step : ∀ (i : Fin n) s, I i s → ∃ s', Leads g a (f i) s (v i) s' ∧ I (i + 1) s') (hs : I 0 s) :
    ∃ s', Leads g a (each n f) s v s' ∧ I n s' := by
  induction n generalizing I s with
  | zero => exact ⟨s, (pure _).congr (Subsingleton.elim _ _), hs⟩
  | succ n ih =>
    obtain ⟨s₁, h₁, i₁⟩ := step 0 s hs
    obtain ⟨s₂, h₂, i₂⟩ := ih (f := fun i => f i.succ) (v := fun i => v i.succ) (fun m => I (m + 1))
      (fun i s hi => step i.succ s hi) i₁
    have h₃ := h₂.bind (f := fun w => Pure.pure (Fin.cons (v 0) w : Fin (n + 1) → β)) (pure _)
    exact ⟨s₂, (h₁.bind (f := fun b => Common.each n (fun i => f i.succ) >>= fun w =>
      Pure.pure (Fin.cons b w : Fin (n + 1) → β)) h₃).congr (Fin.cons_self_tail v), i₂⟩
theorem each_same {n : ℕ} {f : Fin n → Code G β} {v : Fin n → β} (step : ∀ i, Leads g a (f i) s (v i) s) :
    Leads g a (Common.each n f) s v s := by
  obtain ⟨s', h, rfl⟩ := each (s := s) (fun _ s' => s = s') (fun i s' e => ⟨s', e ▸ step i, e⟩) rfl
  exact h
theorem digest (pk : PK) (m : Bytes) :
    Leads g a (Common.digest hashH pk m) s (ShortLived.Witness.muAt (fun x => g (.h x)) pk m) s :=
  (hash _).bind ((hash _).bind (pure _))
end Leads

/-- Code that keeps the state and answers with some randomness, run once for each index. -/
theorem supp_each {g : Oracles G} {a : Rho × Mat} {h : Lower G τ} {n : ℕ} {f : Fin n → Code G β} {s : State G}
    (Q : Fin n → β → Prop) (I : ℕ → τ → Prop)
    (step : ∀ (i : Fin n) t, I i t → ∀ r ∈ (run g a h (f i) s t).support, r.1.2 = s ∧ Q i r.1.1 ∧ I (i + 1) r.2)
    (t : τ) (ht : I 0 t) : ∀ r ∈ (run g a h (each n f) s t).support, r.1.2 = s ∧ (∀ i, Q i (r.1.1 i)) ∧ I n r.2 := by
  induction n generalizing I t with
  | zero =>
    intro r hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨rfl, fun i => i.elim0, ht⟩
  | succ n ih =>
    intro r hr
    rw [each_succ, run_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨r₁, h₁, hr⟩ := hr
    obtain ⟨e₁, q₁, i₁⟩ := step 0 t ht r₁ h₁
    rw [run_bind, PMF.mem_support_bind_iff, e₁] at hr
    obtain ⟨r₂, h₂, hr⟩ := hr
    obtain ⟨e₂, q₂, i₂⟩ := ih (f := fun i => f i.succ) (fun i => Q i.succ) (fun m => I (m + 1))
      (fun i t hi => step i.succ t hi) _ i₁ r₂ h₂
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨e₂, fun i => Fin.cases q₁ q₂ i, i₂⟩

/-! ## States along the run -/
/-- The honest parties of session `κ` have the processes `P`, the parties of `D` have dealt, and the other sessions are as in `b`. -/
structure Was (κ : Fin G.U) (D : Party G → Prop) (P : Party G → Process G) (s : State G) (b : State G := .empty) : Prop where
  dealt : s.dealt κ = D
  proc : ∀ l ∉ G.C, s.proc κ l = P l
  other : ∀ κ' ≠ κ, ∀ l, s.proc κ' l = b.proc κ' l
  away : ∀ κ' ≠ κ, s.dealt κ' = b.dealt κ'
/-- The same, before any vouch. -/
structure At (κ : Fin G.U) (D : Party G → Prop) (P : Party G → Process G) (s : State G) (b : State G := .empty) : Prop
    extends Was κ D P s b where
  quiet : s.vouched = []
variable {κ : Fin G.U} {D : Party G → Prop} {P P' : Party G → Process G} {s b : State G}
theorem at_empty : At κ (fun _ => False) (fun _ => .empty) (.empty : State G) :=
  ⟨⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩, rfl⟩
theorem At.put (h : At κ D P s b) (l : Party G) (p : Process G) : At κ D (update P l p) (s.put κ l p) b := by
  refine ⟨⟨h.dealt, fun j hj => ?_, fun κ' hκ j => ?_, h.away⟩, h.quiet⟩
  · simp only [State.put, update_self]
    by_cases e : j = l
    · subst e; simp
    · rw [update_of_ne e, update_of_ne e, h.proc j hj]
  · simp only [State.put, update_of_ne hκ]; exact h.other κ' hκ j
theorem At.congr (h : At κ D P s b) (e : ∀ l ∉ G.C, P l = P' l) : At κ D P' s b :=
  ⟨⟨h.dealt, fun l hl => (h.proc l hl).trans (e l hl), h.other, h.away⟩, h.quiet⟩
theorem put_same (s : State G) (κ : Fin G.U) (l : Party G) : s.put κ l (s.proc κ l) = s := by simp [State.put]
theorem quorum_of {p : Party G → Prop} (h : ∀ j ∉ G.C, p j) : Quorum p := by
  unfold Quorum
  have e : ({j | j ∉ G.C ∧ p j} : Finset (Party G)) = G.Cᶜ := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_compl]; exact ⟨And.left, fun hj => ⟨hj, h j hj⟩⟩
  rw [e, card_compl, Fintype.card_fin]
  have : #G.C ≤ G.N := by simpa using card_le_univ G.C
  omega
theorem At.holdsDeal (h : At κ D P s b) {d : Deal G} (hP : ∀ j ∉ G.C, (P j).deal = some d) {l : Party G} (hl : l ∉ G.C) :
    s.HoldsDeal κ l d := ⟨by rw [h.proc l hl]; exact hP l hl, quorum_of fun j hj => by rw [h.proc j hj]; exact hP j hj⟩
theorem At.holdsPlan (h : At κ D P s b) {π : Plan G} (hP : ∀ j ∉ G.C, (P j).plan = some π) {l : Party G} (hl : l ∉ G.C) :
    s.HoldsPlan κ l π := ⟨by rw [h.proc l hl]; exact hP l hl, quorum_of fun j hj => by rw [h.proc j hj]; exact hP j hj⟩

/-- **A sweep.** Each honest party in turn answers the request with `v l`, which changes its process alone from `P` to `P'`. -/
theorem sweep {g : Oracles G} {a : Rho × Mat} {x : Ask G} (v : Party G → Option x.Value)
    (step : ∀ l ∉ G.C, ∀ (Q : Party G → Process G) (s : State G), At κ D Q s b → (∀ j, Q j = P j ∨ Q j = P' j) →
      s.proc κ l = P l → fixed g (act s κ l a x) = .pure (v l, s.put κ l (P' l)))
    (hs : At κ D P s b) : ∃ s', Leads g a (askAll κ x) s (fun l => if l ∈ G.C then none else v l) s' ∧ At κ D P' s' b := by
  obtain ⟨s', h₁, h₂⟩ := Leads.each (g := g) (a := a) (n := G.N) (f := fun l => call (Move.ask κ l x))
    (v := fun l => if l ∈ G.C then none else v l) (fun m s => At κ D (fun j => if j.val < m then P' j else P j) s b)
    (fun l s hs => by
      by_cases hl : l ∈ G.C
      · refine ⟨s, (Leads.ask_corrupt hl).congr (if_pos hl).symm, hs.congr fun j hj => ?_⟩
        have : j.val ≠ l.val := fun e => hj (Fin.ext e ▸ hl)
        by_cases e : j.val < l.val
        · rw [if_pos e, if_pos (by omega)]
        · rw [if_neg e, if_neg (by omega)]
      · refine ⟨_, (Leads.ask hl (step l hl _ s hs (fun j => by split <;> simp) (by rw [hs.proc l hl]; simp))).congr
          (if_neg hl).symm, (hs.put l (P' l)).congr fun j _ => ?_⟩
        by_cases e : j = l
        · subst e; simp
        · have : j.val ≠ l.val := fun e' => e (Fin.ext e')
          rw [update_of_ne e]
          by_cases e' : j.val < l.val
          · rw [if_pos e', if_pos (by omega)]
          · rw [if_neg e', if_neg (by omega)])
    (hs.congr fun j _ => by simp)
  exact ⟨s', h₁, h₂.congr fun j _ => if_pos j.isLt⟩
/-- The same with the replies dropped. -/
theorem sweep' {g : Oracles G} {a : Rho × Mat} {x : Ask G} (v : Party G → Option x.Value)
    (step : ∀ l ∉ G.C, ∀ (Q : Party G → Process G) (s : State G), At κ D Q s b → (∀ j, Q j = P j ∨ Q j = P' j) →
      s.proc κ l = P l → fixed g (act s κ l a x) = .pure (v l, s.put κ l (P' l)))
    (hs : At κ D P s b) : ∃ s', Leads g a (tellAll κ x) s () s' ∧ At κ D P' s' b :=
  let ⟨s', h₁, h₂⟩ := sweep v step hs; ⟨s', h₁.map _, h₂⟩
end Freshet.Dealing.Witness.Coordinator
