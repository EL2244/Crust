import RobustTables.Proof.Sound.PreparePlan

/-! # Progress: the round of (A2) -/
noncomputable section
namespace RobustTables.Sound.Batch
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
namespace Summing
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed}

theorem joined_map {β : Type} (d : β) (l : List Name) (f : Name → β) :
    ∃ y, joined d (l.map fun a => (a, some (f a))) = some y ∧ ∀ a ∈ l, y a = f a := by
  refine ⟨_, if_pos (by simp), fun a ha => ?_⟩
  induction l with
  | nil => cases ha
  | cons b l ih =>
    by_cases e : b = a
    · subst e; simp
    · simp only [List.map_cons, List.find?_cons, e, decide_false]
      exact ih ((List.mem_cons.1 ha).resolve_left (Ne.symm e))

variable (C' g) in
/-- The true points of the sums. -/
def point (F : X.Front) (V : Vault p) (K : Finset Name) (s : Salt) (x : Name) (j : p.Party) : X.Sums :=
  sums C' (F.at' (some (.attempt x))) (F.points x) x (V.nonces x).x (V.nonces x).mask (g.keys x) (g.early (.blend x K s)) j
variable (C' g) in
/-- The state after the answers on the pairs in `A`. -/
def After (s₀ : X.State) (K : Finset Name) (s : Salt) (A : p.Party → Name → Prop) (t : X.State) : Prop :=
  ∃ T M, t = ({ s₀.1 with told := T, summed := M }, s₀.2) ∧ (∀ y ∈ M, y ∈ s₀.1.summed ∨ (A y.1 y.2 ∧ y.2 ∈ K)) ∧
    ∀ j, ∀ x ∈ K, A j x → .sums x K s (point C' g s₀.1 s₀.2.2 K s x j) ∈ T j
theorem After.congr {s₀ t : X.State} {K s} {A A' : p.Party → Name → Prop} (h : After C' g s₀ K s A t) (e : ∀ j, ∀ x ∈ K, A j x ↔ A' j x) :
    After C' g s₀ K s A' t := by
  obtain ⟨T, M, e₀, h₁, h₂⟩ := h
  exact ⟨T, M, e₀, fun y m => (h₁ y m).imp id fun ⟨a, k⟩ => ⟨(e _ _ k).1 a, k⟩, fun j x k a => h₂ j x k ((e _ _ k).2 a)⟩

variable {s₀ : X.State} {b : Name} {K : Finset Name} {s : Salt}
theorem one (hb : ∀ x ∈ K, X.batch (.attempt x) = b) (hc : s₀.1.chosen b = some K) (hs : ∀ x ∈ K, ∀ j, (j, x) ∉ s₀.1.summed)
    {j : p.Party} (hj : s₀.1.stage j b = .passed) {x : Name} (hx : x ∈ K) {A : p.Party → Name → Prop} (hA : ¬ A j x) {t t' : X.State} {r}
    (h : After C' g s₀ K s A t) (m : Plays C C' Q key g (play (.sums j x s)) t r t') :
    After C' g s₀ K s (fun l y => A l y ∨ (l = j ∧ y = x)) t' ∧ r = some (point C' g s₀.1 s₀.2.2 K s x j) := by
  obtain ⟨T, M, rfl, h₁, h₂⟩ := h
  obtain ⟨F, W, V⟩ := s₀
  have ok : Front.Audits { F with told := T, summed := M } j x ∧ (j, x) ∉ M :=
    ⟨⟨by rw [hb x hx]; exact hj, K, by rw [hb x hx]; exact hc, hx⟩, fun e => (h₁ _ e).elim (hs x hx j) fun a => hA a.1⟩
  have e : (F.chosen (X.batch (.attempt x))).getD ∅ = K := by rw [hb x hx]; exact congrArg (·.getD ∅) hc
  rw [plays_play, Firm.move, if_pos ok] at m
  simp only [mem_fixed_map, mem_trueSums, exists_eq_left, Prod.mk.injEq, e] at m
  obtain ⟨rfl, rfl⟩ := m
  refine ⟨⟨_, _, rfl, fun y hy => ?_, fun l y hy a => ?_⟩, rfl⟩
  · rcases hy with rfl | hy
    exacts [.inr ⟨.inr ⟨rfl, rfl⟩, hx⟩, (h₁ y hy).imp id fun a => ⟨.inl a.1, a.2⟩]
  · by_cases el : l = j
    · subst el
      rw [Front.tell]; dsimp only; rw [update_self]
      rcases a with a | ⟨-, rfl⟩
      exacts [.inr (h₂ _ _ hy a), .inl rfl]
    · rw [Front.tell]; dsimp only; rw [update_of_ne el]
      exact h₂ _ _ hy (a.resolve_right fun c => el c.1)
theorem party (hb : ∀ x ∈ K, X.batch (.attempt x) = b) (hc : s₀.1.chosen b = some K) (hs : ∀ x ∈ K, ∀ j, (j, x) ∉ s₀.1.summed)
    {j : p.Party} (hj : s₀.1.stage j b = .passed) {D : Finset p.Party} (hD : j ∉ D) {t t' : X.State} {r}
    (h : After C' g s₀ K s (fun l _ => l ∈ D) t) (m : Plays C C' Q key g ((Round.sums K s).honest j) t r t') :
    After C' g s₀ K s (fun l _ => l ∈ insert j D) t' ∧ ∃ y, r = some y ∧ ∀ x ∈ K, y x = point C' g s₀.1 s₀.2.2 K s x j := by
  obtain ⟨v, m₁, rfl⟩ := path_map.1 m
  obtain ⟨⟨-, -, i⟩, f⟩ := path_mapM (step := Moves C C' Q key g) (f := fun a => (a, ·) <$> play (.sums j a s)) (I := fun l t => l.Nodup ∧ (∀ x ∈ l, x ∈ K) ∧ After C' g s₀ K s (fun l' y => l' ∈ D ∨ (l' = j ∧ y ∉ l)) t)
    (P := fun x a => a = (x, some (point C' g s₀.1 s₀.2.2 K s x j))) (fun x l t a t' ⟨n, k, i⟩ m => by
      obtain ⟨r, m₂, rfl⟩ := path_map.1 m
      obtain ⟨i', rfl⟩ := one hb hc hs hj (k x List.mem_cons_self) (by simp [hD]) i m₂
      obtain ⟨n₁, n₂⟩ := List.nodup_cons.1 n
      refine ⟨⟨n₂, fun y hy => k y (List.mem_cons_of_mem _ hy), i'.congr fun l' y _ => ?_⟩, rfl⟩
      by_cases e : y = x
      · subst e; simp [n₁]
      · simp [e]) m₁ ⟨K.nodup_toList, fun x hx => mem_toList.1 hx, h.congr fun l' y hy => by simp [hy]⟩
  rw [forall₂_eq_map.1 f]
  obtain ⟨y, e, hy⟩ := joined_map (0 : X.Sums) K.toList fun x => point C' g s₀.1 s₀.2.2 K s x j
  exact ⟨i.congr fun l' y _ => by simp [or_comm], y, e, fun x hx => hy x (mem_toList.2 hx)⟩
end Summing
open Summing

theorem sums' : Sums := by
  intro p X C C' Q ε key g Z fine b K s u a u' ⟨hc, hp⟩ hK hs h
  have hK' (x) (hx : x ∈ K) : x ∈ X.attempts b := List.mem_toFinset.1 (hK hx)
  have hb (x) (hx : x ∈ K) : X.batch (.attempt x) = b := (batch_attempt fine.ok).1 (hK' x hx)
  obtain ⟨r, t, m, e, q⟩ := runs_round (fun _ => by simp) h
  obtain ⟨⟨T, M, rfl, h₁, h₂⟩, hr⟩ := plays_round (I := fun D t => After C' g u.2 K s (fun l _ => l ∈ D) t)
    (P := fun j r => ∃ y, r = some y ∧ ∀ x ∈ K, y x = point C' g u.2.1 u.2.2.2 K s x j)
    (fun D j t a t' _ hj hD i m => party hb hc (fun x hx => hs x (hK' x hx)) (hp j hj) hD i m) m
    ⟨u.2.1.told, u.2.1.summed, rfl, fun y hy => .inl hy, fun _ _ _ n => by cases n⟩
  have fr := q.front
  obtain ⟨T', va, -⟩ := q.vault
  have i₀ : Inside Z b u (u.1, { u.2.1 with told := T, summed := M }, u.2.2) :=
    ⟨.of_eq rfl (fun _ _ _ => rfl) (fun _ _ => id) (fun _ _ => rfl) fun b' n x hx j m => (h₁ _ m).resolve_right fun c =>
      n (((batch_attempt fine.ok).1 hx).symm.trans (hb x c.2)), fun _ _ => rfl⟩
  refine ⟨i₀.trans (quiet_inside q b), ⟨by rw [fr], q.roots⟩, q.held, by rw [fr]; exact ⟨hc, hp⟩, fun j hj => ?_⟩
  obtain ⟨y, e', hy⟩ := hr j hj
  refine ⟨y, (e j (mem_sdiff.1 hj).2).trans e', fun x hx => ⟨?_, ?_⟩⟩
  · show _ ∈ u'.2.1.told j
    rw [fr, hy x hx]; exact h₂ j x hx hj
  · show y x = sums C' (u'.2.1.at' _) (u'.2.1.points x) x (u'.2.2.2.nonces x).x (u'.2.2.2.nonces x).mask _ _ j
    rw [fr, va, hy x hx]; rfl

end RobustTables.Sound.Batch
