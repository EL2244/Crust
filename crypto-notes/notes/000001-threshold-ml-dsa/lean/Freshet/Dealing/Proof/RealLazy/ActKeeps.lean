import Freshet.Dealing.Proof.RealLazy.Steps
/-! # What a step of the preparation keeps, and which points it reads

A step other than a deal, spares or the take of an honest dealer leaves the deals made, the invariants of the state and
the holdings from honest dealers alone (`act_keeps`). It reads no root of a link between honest parties (`act_links`),
and no coins but a voter's own rows (`act_closed`). -/
noncomputable section
namespace Freshet.Dealing.RealLazy.ByCode
open Common ShortLived Classical Finset Function

section Leaves
variable {Z α β : Type} {V : Z → Type}
theorem leaves_bind {P : β → Prop} (p : Prog Z V α) {f : α → Prog Z V β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  show Leaves P (p.bind f)
  induction p with
  | ret a => exact h a
  | draw l k ih => exact fun b => ih b
  | ask x k ih => exact fun b => ih b
theorem leaves_ite {P : α → Prop} {c : Prop} [Decidable c] {p p' : Prog Z V α} (h : c → Leaves P p)
    (h' : ¬ c → Leaves P p') : Leaves P (if c then p else p') := by
  split_ifs with hc
  exacts [h hc, h' hc]
theorem calls_bind {o : Z → Bool} {p : Prog Z V α} {f : α → Prog Z V β} (hp : p.Calls o 0) (hf : ∀ a, (f a).Calls o 0) :
    (p >>= f).Calls o 0 := hp.bind hf
theorem calls_each {o : Z → Bool} {n : ℕ} {f : Fin n → Prog Z V α} (hf : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := by
  simpa using Prog.Calls.each hf
end Leaves

variable {G : Setting}
/-- What a step keeps: the deals made, the invariants, and the holdings from honest dealers. -/
def Keeps (s s' : State G) : Prop := s'.dealt = s.dealt ∧ (SInv s → SInv s') ∧ ∀ W, Got W s → Got W s'
theorem Keeps.refl (s : State G) : Keeps s s := ⟨rfl, id, fun _ => id⟩
theorem Quorum.mono {p p' : Party G → Prop} (h : ∀ j, p j → p' j) (hp : Quorum p) : Quorum p' := by
  refine le_trans hp (Nat.add_le_add_right (card_le_card fun j hj => ?_) _)
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, h j hj.2⟩
theorem put_proc (s : State G) (κ l) (p : Process G) (κ' l') :
    (s.put κ l p).proc κ' l' = if κ' = κ ∧ l' = l then p else s.proc κ' l' := by
  unfold State.put
  by_cases e : κ' = κ
  · subst e
    by_cases e' : l' = l
    · subst e'; simp
    · simp [e']
  · simp [e]
/-- A change of one process that keeps its holdings from honest dealers, sets a deal or a plan only where there was
none, and sets a table only under a held plan. -/
theorem Keeps.put (s : State G) (κ l) (p : Process G)
    (got : ∀ i, p.got i = (s.proc κ l).got i ∨ (i ∈ G.C ∧ p.got i ≠ none))
    (deal : p.deal = (s.proc κ l).deal ∨ ∀ d, p.deal = some d → ∀ i ∈ d.counted, (s.proc κ l).got i ≠ none)
    (plan : p.plan = (s.proc κ l).plan ∨ (s.proc κ l).plan = none)
    (table : p.table = (s.proc κ l).table ∨
      ∀ tab entries, p.table = some (tab, entries) → ∃ π, s.HoldsPlan κ l π ∧ Plan.Entries π entries) :
    Keeps s (s.put κ l p) := by
  have hplan : ∀ κ' l' π, (s.proc κ' l').plan = some π → ((s.put κ l p).proc κ' l').plan = some π := by
    intro κ' l' π h
    rw [put_proc]; split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      rcases plan with e | e
      · rw [e, h]
      · rw [e] at h; cases h
    · exact h
  have holds : ∀ κ' l' π, s.HoldsPlan κ' l' π → (s.put κ l p).HoldsPlan κ' l' π := fun κ' l' π h =>
    ⟨hplan _ _ _ h.1, Quorum.mono (fun j hj => hplan _ _ _ hj) h.2⟩
  have hgot : ∀ i, (s.proc κ l).got i ≠ none → p.got i ≠ none := fun i h => by
    rcases got i with e | e
    · rwa [e]
    · exact e.2
  refine ⟨rfl, fun hs => ⟨fun κ' l' d hd i hi => ?_, fun κ' l' tab entries ht => ?_⟩, fun W hW κ' l' i x hi hx => ?_⟩
  · rw [put_proc] at hd ⊢
    split_ifs at hd ⊢ with e
    · obtain ⟨rfl, rfl⟩ := e
      rcases deal with e | e
      · exact hgot i (hs.took _ _ d (e ▸ hd) i hi)
      · exact hgot i (e d hd i hi)
    · exact hs.took _ _ d hd i hi
  · rw [put_proc] at ht
    split_ifs at ht with e
    · obtain ⟨rfl, rfl⟩ := e
      rcases table with e | e
      · exact (hs.table _ _ tab entries (e ▸ ht)).imp fun π h => ⟨holds _ _ _ h.1, h.2⟩
      · exact (e tab entries ht).imp fun π h => ⟨holds _ _ _ h.1, h.2⟩
    · exact (hs.table _ _ tab entries ht).imp fun π h => ⟨holds _ _ _ h.1, h.2⟩
  · rw [put_proc] at hx
    split_ifs at hx with e
    · obtain ⟨rfl, rfl⟩ := e
      rcases got i with e | e
      · exact hW _ _ i x hi (e ▸ hx)
      · exact (hi e.1).elim
    · exact hW _ _ i x hi hx
/-- A change of one process that keeps what it took, its deal, its plan and its table. -/
theorem Keeps.put' (s : State G) (κ l) (p : Process G) (got : p.got = (s.proc κ l).got) (deal : p.deal = (s.proc κ l).deal)
    (plan : p.plan = (s.proc κ l).plan) (table : p.table = (s.proc κ l).table) : Keeps s (s.put κ l p) :=
  Keeps.put s κ l p (fun i => Or.inl (congrFun got i)) (Or.inl deal) (Or.inl plan) (Or.inl table)

variable (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat)
/-- **A step keeps** the deals made, the invariants and the holdings from honest dealers. -/
theorem act_keeps (x : Ask G) (hx : ByAct x) : Leaves (fun r => Keeps s r.2) (act s κ l a x) := by
  cases x with
  | deal => exact hx.elim
  | spares => exact hx.elim
  | take i =>
    have hi : i ∈ G.C := hx
    simp only [act, hi, not_true, false_and, if_false]; exact Keeps.refl s
  | give i =>
    simp only [act]
    split
    · split
      · rename_i h
        refine leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => ?_
        refine Keeps.put s κ l _ (fun j => ?_) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        by_cases e : j = i
        · subst e; exact Or.inr ⟨h.1, by simp⟩
        · exact Or.inl (update_of_ne e _ _)
      · exact Keeps.refl s
    · exact Keeps.refl s
  | echoDeal d =>
    simp only [act]
    show Keeps s _
    split
    · rename_i h
      refine Keeps.put s κ l _ (fun j => Or.inl rfl) (Or.inr fun d' e i hi => ?_) (Or.inl rfl) (Or.inl rfl)
      obtain rfl : d = d' := Option.some.inj e
      obtain ⟨x, hx⟩ := h.2.2 i hi
      rw [hx]; simp
    · exact Keeps.refl s
  | echoPlan π =>
    simp only [act]
    show Keeps s _
    split
    · rename_i h
      exact Keeps.put s κ l _ (fun j => Or.inl rfl) (Or.inl rfl) (Or.inr h.1) (Or.inl rfl)
    · exact Keeps.refl s
  | openKeys => simp only [act]; split; split; all_goals exact Keeps.refl s
  | key k ops =>
    simp only [act]
    split
    · split
      · refine leaves_bind _ fun _ => ?_
        split
        · exact Keeps.put' s κ l _ rfl rfl rfl rfl
        · exact Keeps.refl s
      · exact Keeps.refl s
    · exact Keeps.refl s
  | openMasters => simp only [act]; split; split; all_goals exact Keeps.refl s
  | table entries =>
    simp only [act]
    split
    · split
      · rename_i π _ h
        refine leaves_bind _ fun _ => leaves_bind _ fun _ => ?_
        refine Keeps.put s κ l _ (fun j => Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr fun tab ent e => ?_)
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact ⟨π, h.1, h.2.2.2⟩
      · exact Keeps.refl s
    · exact Keeps.refl s
  | vouch k =>
    simp only [act]
    split
    · exact ⟨rfl, fun h => ⟨h.took, h.table⟩, fun _ h => h⟩
    · exact Keeps.refl s
  | columns j =>
    simp only [act]
    split
    · split
      · split
        · exact Keeps.refl s
        · exact Keeps.put' s κ j _ rfl rfl rfl rfl
      · exact Keeps.refl s
    · exact Keeps.refl s
  | decode senders vals =>
    simp only [act]
    split
    · exact leaves_ite (fun _ => Keeps.put' s κ l _ rfl rfl rfl rfl) fun _ => Keeps.refl s
    · exact Keeps.refl s
  | notarize v M =>
    simp only [act]
    split
    · split
      · refine leaves_bind _ fun _ => ?_
        split
        · exact leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ =>
            Keeps.put' s κ l _ rfl rfl rfl rfl
        · exact Keeps.refl s
      · exact Keeps.refl s
    · exact Keeps.refl s
  | finalize v M φ listed chks =>
    simp only [act]
    split
    · split
      · exact Keeps.refl s
      · split
        · refine leaves_bind _ fun _ => leaves_bind _ fun _ => ?_
          split
          · refine leaves_bind _ fun _ => ?_
            split
            · exact leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ =>
                leaves_bind _ fun _ => leaves_bind _ fun _ => Keeps.put' s κ l _ rfl rfl rfl rfl
            · exact Keeps.refl s
          · exact Keeps.refl s
        · exact Keeps.refl s
    · exact Keeps.refl s

/-! ## The reads of a step -/
/-- A class of programs that holds the results, is closed under binds, and holds the reads of points that are neither
coins nor roots of links between honest parties. -/
structure Closed (K : {α : Type} → O G α → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), K (pure a : O G α)
  bind : ∀ {α β : Type} {p : O G α} {f : α → O G β}, K p → (∀ a, K (f a)) → K (p >>= f)
  read : ∀ z : Point G, z.isCoins = false → z.isLink = false → K (read z)
variable {K : {α : Type} → O G α → Prop}
theorem Closed.each (h : Closed K) {α : Type} {n : ℕ} {f : Fin n → O G α} (hf : ∀ i, K (f i)) : K (each n f) := by
  induction n with
  | zero => exact h.pure _
  | succ n ih => exact h.bind (hf 0) fun _ => h.bind (ih fun i => hf i.succ) fun _ => h.pure _
theorem Closed.ite {α : Type} {c : Prop} [Decidable c] {p p' : O G α} (h : c → K p) (h' : ¬ c → K p') :
    K (if c then p else p') := by
  split_ifs with hc
  exacts [h hc, h' hc]
/-- **The reads of a step**: a step lies in every such class that holds a party's own rows under a held deal. -/
theorem act_closed (h : Closed K) (x : Ask G) (hx : ByAct x)
    (own : (∃ v M, x = .notarize v M) ∨ (∃ v M φ L c, x = .finalize v M φ L c) →
      ∀ d v k, s.HoldsDeal κ l d → K (ownRow s κ l d v k)) : K (act s κ l a x) := by
  cases x with
  | deal => exact hx.elim
  | spares => exact hx.elim
  | take i =>
    have hi : i ∈ G.C := hx
    simp only [act, hi, not_true, false_and, if_false]; exact h.pure _
  | give i =>
    simp only [act]
    split
    · refine Closed.ite (fun hc => ?_) fun _ => h.pure _
      refine h.bind (h.read _ rfl rfl) fun _ => h.bind (h.read _ rfl rfl) fun _ => h.bind ?_ fun _ => h.pure _
      exact h.bind (h.read _ rfl rfl) fun _ => h.read _ rfl (by simp [Point.isLink, hc.1])
    · exact h.pure _
  | echoDeal d => exact h.pure _
  | echoPlan π => exact h.pure _
  | openKeys =>
    simp only [act]
    split
    · exact Closed.ite (fun _ => h.pure _) fun _ => h.pure _
    · exact h.pure _
  | key k ops =>
    simp only [act]
    split
    · refine Closed.ite (fun _ => ?_) fun _ => h.pure _
      exact h.bind (h.each fun _ => h.read _ rfl rfl) fun _ => Closed.ite (fun _ => h.pure _) fun _ => h.pure _
    · exact h.pure _
  | openMasters =>
    simp only [act]
    split
    · exact Closed.ite (fun _ => h.pure _) fun _ => h.pure _
    · exact h.pure _
  | table entries =>
    simp only [act]
    split
    · refine Closed.ite (fun _ => ?_) fun _ => h.pure _
      exact h.bind (h.read _ rfl rfl) fun _ => h.bind (h.read _ rfl rfl) fun _ => h.pure _
    · exact h.pure _
  | vouch k =>
    simp only [act]
    split <;> exact h.pure _
  | columns j =>
    simp only [act]
    split
    · exact Closed.ite (fun _ => Closed.ite (fun _ => h.pure _) fun _ => h.pure _) fun _ => h.pure _
    · exact h.pure _
  | decode senders vals =>
    simp only [act]
    split
    · exact Closed.ite (fun _ => h.pure _) fun _ => h.pure _
    · exact h.pure _
  | notarize v M =>
    simp only [act]
    split
    · refine Closed.ite (fun hc => ?_) fun _ => h.pure _
      refine h.bind (h.each fun k => own (Or.inl ⟨_, _, rfl⟩) _ _ _ hc.1) fun _ => ?_
      split
      · exact h.bind (h.read _ rfl rfl) fun _ => h.bind (h.read _ rfl rfl) fun _ =>
          h.bind (h.each fun _ => h.read _ rfl rfl) fun _ => h.bind (h.read _ rfl rfl) fun _ => h.pure _
      · exact h.pure _
    · exact h.pure _
  | finalize v M φ listed chks =>
    simp only [act]
    split
    · split
      · exact h.pure _
      · refine Closed.ite (fun hc => ?_) fun _ => h.pure _
        refine h.bind (h.read _ rfl rfl) fun _ => h.bind (h.each fun _ => h.bind (h.read _ rfl rfl) fun _ => h.pure _)
          fun _ => Closed.ite (fun _ => ?_) fun _ => h.pure _
        refine h.bind (own (Or.inr ⟨_, _, _, _, _, rfl⟩) _ _ _ hc.1) fun _ => ?_
        split
        · refine h.bind (h.read _ rfl rfl) fun _ => h.bind ?_ fun _ => h.bind ?_ fun _ =>
            h.bind (h.each fun _ => h.read _ rfl rfl) fun _ => h.bind (h.read _ rfl rfl) fun _ =>
            h.bind (h.read _ rfl rfl) fun _ => h.pure _
          · exact h.bind (h.read _ rfl rfl) fun _ => h.bind (h.read _ rfl rfl) fun _ => h.pure _
          · exact h.bind (h.read _ rfl rfl) fun _ => h.bind (h.read _ rfl rfl) fun _ => h.pure _
        · exact h.pure _
    · exact h.pure _
/-- A step reads no root of a link between honest parties. -/
theorem act_links (x : Ask G) (hx : ByAct x) : (act s κ l a x).Calls Point.isLink 0 :=
  act_closed s κ l a (K := fun p => p.Calls Point.isLink 0)
    ⟨fun _ => trivial, calls_bind, fun _ _ hz => Prog.Calls.call_zero hz 0⟩ x hx fun _ d v k _ => by
      unfold ownRow
      split
      · exact Prog.Calls.map (Prog.Calls.call_zero rfl 0)
      · trivial
end Freshet.Dealing.RealLazy.ByCode
