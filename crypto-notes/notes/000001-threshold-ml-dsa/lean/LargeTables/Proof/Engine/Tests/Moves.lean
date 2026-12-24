import LargeTables.Proof.Engine.Tests.Kept
import LargeTables.Proof.Engine.Facts.Upto

/-! One step of Reach as it acts on the runs by name. -/
noncomputable section
namespace LargeTables.Engine.Tests
open Finset Function Classical Common LargeTables.Setting Peeks
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {s s' : Pub G} {τ τ' : Log G}

/-- No run has the number of an unused salt or a later one. -/
def Unused (s : Pub G) : Prop := ∀ i n, s.salts.count i < n ∨ (n = s.salts.count i ∧ (s.salts.newest i).isSome) → s.runs i n = none
theorem unused_set {s₁ : Pub G} {i n p a b} (h : Unused s) (r : s.runs i n = some (p, a)) (e₁ : s₁.salts = s.salts) (e₂ : s₁.runs = put s.runs i n b) :
    Unused s₁ := fun j m c => by
  rw [e₁] at c
  rw [e₂, put_ne _ _ fun x => by obtain ⟨rfl, rfl⟩ := x; simp [h _ _ c] at r, h j m c]
theorem unused (h : Reach C C' X s τ) : Unused s := by
  refine Reach.steps (I := fun s _ => Unused s) (fun _ _ _ => rfl) (fun s τ c r s' τ' _ ih st => ?_) h
  cases st with
  | draw i a =>
    intro j m c
    refine ih j m ?_
    by_cases e : j = i
    · subst e; simp only [Pub.drew, Salts.draw, update_self] at c; omega
    · simpa only [Pub.drew, Salts.draw, update_of_ne e] using c
  | start i x priv y rid m p s₁ _ _ _ _ _ e =>
    subst e
    intro j n c
    by_cases e : j = i
    · subst e
      simp only [Pub.say, Pub.begun, Pub.hashed, Salts.spend, update_self, Option.isSome_none, Bool.false_eq_true, and_false, or_false] at c
      exact (put_ne _ _ fun x => absurd x.2 c.ne').trans (ih j n (.inl c))
    · exact (put_ne _ _ fun x => e x.1).trans (ih j n (by simpa only [Pub.say, Pub.begun, Pub.hashed, Salts.spend, update_of_ne e] using c))
  | undue i n e p r | failed i n e p _ r => exact unused_set ih r rfl rfl
  | stopped i n e p b s₁ r _ _ k => rw [k.frame]; exact unused_set ih r rfl rfl
  | sent i n e p b L s₁ m s₂ r _ _ k _ e => subst e; rw [k.frame]; exact unused_set ih r rfl rfl
  | first i n e p b L s₁ s₂ m o r _ _ k _ e => subst e; rw [k.frame]; exact unused_set ih r rfl rfl
  | later i n e p b L s₁ s₂ o r _ _ k _ e => subst e; rw [k.frame]; exact unused_set ih r rfl rfl
  | _ => exact ih

theorem past_put (F : Facts C X s τ) {i n p a p' a'} (r : s.runs i n = some (p, a)) (e₁ : s'.run = s.run) (e₂ : s'.runs = put s.runs i n (some (p', a')))
    (rid l) : s'.past rid l = if l = i ∧ rid = p.L.rid then some p' else s.past rid l := by
  simp only [Pub.past, e₁, e₂]
  split_ifs with c
  · obtain ⟨rfl, rfl⟩ := c
    simp [(F.runs _ n p a r).named.1]
  · cases h : s.run rid l with
    | none => rfl
    | some m =>
      obtain ⟨q, b, h1, h2⟩ := F.run rid l m h
      simp only [Option.bind_some]
      rw [put_ne _ _ fun x => c (by obtain ⟨rfl, rfl⟩ := x; cases h1.symm.trans r; exact ⟨rfl, h2.symm⟩)]
theorem listed_say {i n m} (e₁ : s'.run = s.run) (e₂ : s'.said = put s.said i n (s.said i n ++ [m])) {rid l k a} (h : s.listed rid l k = some a) :
    s'.listed rid l k = some a := by
  simp only [Pub.listed, e₁, e₂, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨x, ⟨n', h1, h2⟩, h3⟩ := h
  refine ⟨x, ⟨n', h1, ?_⟩, h3⟩
  rcases put_cases s.said i n (s.said i n ++ [m]) l n' with ⟨rfl, rfl, e⟩ | ⟨-, e⟩ <;> rw [e]
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1, h2]
  · exact h2

/-- The three kinds of step. -/
inductive Move (C : Finset G.H) (s : Pub G) (τ : Log G) (s' : Pub G) : Log G → Prop
  | still t : s'.past = s.past → s'.listed = s.listed → (∀ e ∈ t, ∃ rid, (snapOf e.1).runs = s.past rid) → Move C s τ s' (τ ++ t)
  | born i (p : Past G) S m : s.past p.L.rid i = none → p.L.taken = 0 → (∀ rid l, s'.past rid l = if l = i ∧ rid = p.L.rid then some p else s.past rid l) →
      (∀ rid l k a, s.listed rid l k = some a → s'.listed rid l k = some a) → S.runs = s'.past p.L.rid → Move C s τ s' (τ ++ [⟨.send i p S, m⟩])
  | next i (p p' : Past G) e (b : Prop) t : s.past p.L.rid i = some p → Due p.L i e → b → ¬ s.Forges C i p e → p.Le p' → p'.L.taken = p.L.taken + 1 →
      (∀ rid l, s'.past rid l = if l = i ∧ rid = p.L.rid then some p' else s.past rid l) →
      (∀ rid l k a, s.listed rid l k = some a → s'.listed rid l k = some a) → (∀ e ∈ t, (snapOf e.1).runs = s'.past p.L.rid) →
      (p'.L.taken ≠ p'.L.levels + 4 → ∃ m, t = [⟨.send i p' (s'.snap p'), m⟩]) → Move C s τ s' (τ ++ [⟨.test i p (s.snap p) e, b⟩] ++ t)

theorem Move.quiet (a : s'.past = s.past) (b : s'.listed = s.listed) : Move C s τ s' τ := by
  simpa using Move.still (C := C) (τ := τ) [] a b (by simp)
theorem move {c r} (reach : Reach C C' X s τ) (F : Facts C X s τ) (F' : Facts C X s' τ') (good : s'.Good) (h : Step C C' X s τ c r s' τ') :
    Move C s τ s' τ' := by
  have same {i n p a} {s₁ : Pub G} (r : s.runs i n = some (p, .live)) (e₁ : s₁.run = s.run) (e₂ : s₁.runs = put s.runs i n (some (p, a))) :
      s₁.past = s.past := by
    funext rid l
    rw [past_put F r e₁ e₂]
    split_ifs with c
    · obtain ⟨rfl, rfl⟩ := c; exact (past_of_run F r).symm
    · rfl
  have le {i n p e b t p' a} (r : s.runs i n = some (p, .live)) (et : τ' = τ ++ [⟨.test i p (s.snap p) e, b⟩] ++ t) (e₁ : s'.run = s.run)
      (e₂ : s'.runs = put s.runs i n (some (p', a))) : p.Le p' := by
    obtain ⟨own, B, -⟩ := F'.peeks ⟨.test i p (s.snap p) e, b⟩ (by simp [et]) i p _ rfl
    obtain ⟨q, hq, l, eq, -⟩ := B i p own
    rw [past_put F r e₁ e₂, if_pos ⟨rfl, rfl⟩] at hq
    cases hq; exact ⟨l, eq⟩
  cases h with
  | start i x priv y rid m p s₁ _ salt _ _ ep e =>
    have fresh := unused reach i _ (.inr ⟨rfl, by simp [salt]⟩)
    have pr : p.L.rid = rid := by rw [ep]; rfl
    have none : s.run rid i = none := by
      cases h : s.run rid i with
      | none => rfl
      | some n =>
        obtain ⟨q, a, h1, h2⟩ := F.run rid i n h
        have ne : n ≠ s.salts.count i := fun x => by simp [x, fresh] at h1
        have := (F'.runs i n q a (by subst e; exact (put_ne _ _ fun x => ne x.2).trans h1)).named.1
        subst e
        simp only [Pub.say, Pub.begun, h2, pr, update_self, Pub.hashed, Option.some.injEq] at this
        exact absurd this.symm ne
    have other {rid' l n} (h : s.run rid' l = some n) : ¬ (l = i ∧ n = s.salts.count i) := fun x => by
      obtain ⟨rfl, rfl⟩ := x
      obtain ⟨q, a, h1, -⟩ := F.run rid' l _ h
      simp [fresh] at h1
    have run {rid' l} (c : ¬ (l = i ∧ rid' = rid)) : (s₁.say i (s.salts.count i) m).run rid' l = s.run rid' l := by
      subst e
      simp only [Pub.say, Pub.begun, Pub.hashed, Pub.set, pr]
      by_cases c₁ : rid' = rid
      · subst c₁; rw [update_self, update_of_ne fun x => c ⟨x, rfl⟩]
      · rw [update_of_ne c₁]
    refine .born i p _ m (by simp [Pub.past, pr, none]) (by rw [ep]; rfl) (fun rid' l => ?_) (fun rid' l k a h => ?_) rfl
    · rw [pr]
      split_ifs with c
      · obtain ⟨rfl, rfl⟩ := c; subst e; simp [Pub.past, Pub.say, Pub.begun, Pub.set, pr, Pub.hashed]
      · simp only [Pub.past, run c]
        cases h : s.run rid' l with
        | none => rfl
        | some n => subst e; exact congrArg (Option.map Prod.fst) (put_ne _ _ (other h))
    · have c : ¬ (l = i ∧ rid' = rid) := fun x => by obtain ⟨rfl, rfl⟩ := x; simp [Pub.listed, none] at h
      simp only [Pub.listed, run c] at h ⊢
      cases h' : s.run rid' l with
      | none => simp [h'] at h
      | some n =>
        rw [h'] at h
        have : (s₁.say i (s.salts.count i) m).said l n = s.said l n := by
          subst e; exact (put_ne _ _ (other h')).trans (put_ne _ _ (other h'))
        simpa only [Option.bind_some, this] using h
  | undue i n e p r => exact .quiet (same r rfl rfl) rfl
  | failed i n e p b r => exact .still _ (same r rfl rfl) rfl (by simpa using ⟨_, rfl⟩)
  | stopped i n e p b s₁ r _ _ k => rw [k.frame]; exact .still _ (same (a := .stopped) r (by rfl) (by rfl)) rfl (by simpa using ⟨_, rfl⟩)
  | sent i n e p b L s₁ m s₂ r due hb k ne e₂ =>
    have e₁ := k.frame
    have a : (s₂.say i n m).run = s.run := by rw [e₂, e₁]; rfl
    have a' : (s₂.say i n m).runs = put s.runs i n (some (p.next L, .live)) := by rw [e₂, e₁]; rfl
    refine .next i p (p.next L) e b _ (past_of_run F r) due hb (fun f => good.2.2 (by rw [e₂, e₁]; exact .inr f)) (le r rfl a a') k.next.2.2.2.2
      (past_put F r a a') (fun _ _ _ _ => listed_say (i := i) (n := n) (m := m) a (by rw [e₂, e₁]; rfl)) (fun x hx => ?_) fun _ => ⟨m, rfl⟩
    rw [List.mem_singleton.1 hx, ← k.next.2.1]; rfl
  | first i n e p b L s₁ s₂ m o r due hb k eq e₂ =>
    have e₁ := k.frame
    have a : ((s₂.opened (p.next L) m).kept i n (p.next L) o).run = s.run := by rw [e₂, e₁]; rfl
    have a' : ((s₂.opened (p.next L) m).kept i n (p.next L) o).runs = put s.runs i n (some (p.next L, .passed)) := by rw [e₂, e₁]; rfl
    rw [List.append_assoc]
    refine .next i p (p.next L) e b _ (past_of_run F r) due hb (fun f => good.2.2 (by rw [e₂, e₁]; exact .inr f)) (le r (List.append_assoc ..) a a')
      k.next.2.2.2.2 (past_put F r a a') (fun _ _ _ _ h => by rw [e₂, e₁]; exact h) (fun x hx => ?_) fun c => absurd eq c
    rw [← k.next.2.1]
    rcases List.mem_append.1 hx with hx | hx <;> rw [List.mem_singleton.1 hx] <;> rfl
  | later i n e p b L s₁ s₂ o r due hb k eq e₂ =>
    have e₁ := k.frame
    have a : (s₂.kept i n (p.next L) o).run = s.run := by rw [e₂, e₁]; rfl
    have a' : (s₂.kept i n (p.next L) o).runs = put s.runs i n (some (p.next L, .passed)) := by rw [e₂, e₁]; rfl
    refine .next i p (p.next L) e b _ (past_of_run F r) due hb (fun f => good.2.2 (by rw [e₂, e₁]; exact .inr f)) (le r rfl a a')
      k.next.2.2.2.2 (past_put F r a a') (fun _ _ _ _ h => by rw [e₂, e₁]; exact h) (fun x hx => ?_) fun c => absurd eq c
    rw [List.mem_singleton.1 hx, ← k.next.2.1]; rfl
  | _ => exact .quiet rfl rfl

end LargeTables.Engine.Tests
