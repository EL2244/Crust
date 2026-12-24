import Common.Hops.Proof.Basic
import Ogive.Proof.Shared.MarksRuns
/-! # The shared steps as acts on a keeper, on any answers -/
noncomputable section
namespace Ogive
open Classical Function Common Common.Hop

/-- Conditions on the results of code in a monad. -/
structure Post (M : Type → Type 1) [Monad M] where
  T : {α : Type} → M α → (α → Prop) → Prop
  top : ∀ {α : Type} (x : M α), T x fun _ => True
  mono : ∀ {α : Type} {x : M α} {P P' : α → Prop}, T x P → (∀ a, P a → P' a) → T x P'
  pure : ∀ {α : Type} {a : α} {P : α → Prop}, P a → T (pure a) P
  bind : ∀ {α β : Type} {x : M α} {y : α → M β} {P : α → Prop} {P' : β → Prop}, T x P → (∀ a, P a → T (y a) P') → T (x >>= y) P'
  map : ∀ {α β : Type} {x : M α} {j : α → β} {P : β → Prop}, T x (fun a => P (j a)) → T (j <$> x) P
namespace Post
variable {Q σ α β : Type} {R : Q → Type} {M : Type → Type 1} [Monad M] (L : Post M)
theorem leaves_imp {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
def prog : Post (Prog Q R) := ⟨fun x P => Leaves P x, leaves_true, leaves_imp, id, leaves_bind, fun h => leaves_bind h fun _ => id⟩
/-- On each state. -/
def state (σ : Type) : Post (StateT σ M) where
  T x P := ∀ s, L.T (x.run s) fun r => P r.1
  top _ _ := L.top _
  mono h i s := L.mono (h s) fun _ => i _
  pure h _ := L.pure h
  bind h k s := L.bind (h s) fun r p => k r.1 p r.2
  map h s := L.bind (h s) fun _ p => L.pure p
/-- On each result of a step that does not refuse. -/
def option : Post (OptionT M) where
  T x P := L.T x.run fun o => ∀ a, o = some a → P a
  top _ := L.mono (L.top _) fun _ _ _ _ => trivial
  mono h i := L.mono h fun _ k a e => i a (k a e)
  pure h := L.pure fun _ e => Option.some.inj e ▸ h
  bind h k := L.bind h fun | some a, p => k a (p a rfl) | none, _ => L.pure fun _ e => nomatch e
  map h := L.bind h fun | some a, p => L.pure fun _ e => Option.some.inj e ▸ p a rfl | none, _ => L.pure fun _ e => nomatch e
variable {L} {P : β → Prop}
theorem skip {x : M α} {y : α → M β} (h : ∀ a, L.T (y a) P) : L.T (x >>= y) P := L.bind (L.top x) fun a _ => h a
theorem onto {x : M α} {j : α → β} (h : ∀ a, P (j a)) : L.T (j <$> x) P := L.map (L.mono (L.top x) fun a _ => h a)
theorem ite {p : Prop} [Decidable p] {x y : M β} (h : p → L.T x P) (h' : ¬ p → L.T y P) : L.T (if p then x else y) P := by
  split_ifs with c; exacts [h c, h' c]
theorem elim {o : Option α} {x : M β} {y : α → M β} (h : L.T x P) (h' : ∀ a, o = some a → L.T (y a) P) : L.T (o.elim x y) P := by
  cases o; exacts [h, h' _ rfl]
theorem need {o : Option α} {y : α → OptionT M β} (h : ∀ a, o = some a → L.option.T (y a) P) : L.option.T (need o >>= y) P :=
  L.option.bind (P := (o = some ·)) (L.pure fun _ e => e) h
theorem test {p : Prop} {y : Unit → OptionT M β} (h : p → L.option.T (y ()) P) : L.option.T (test p >>= y) P :=
  L.option.bind (P := fun _ => p) (L.pure fun _ e => by by_contra c; rw [if_neg c] at e; cases e) fun _ => h
theorem fail : L.option.T (failure : OptionT M β) P := L.pure fun _ e => nomatch e
theorem lift {x : M β} (h : L.T x P) : L.option.T (OptionT.lift x) P := L.bind h fun _ p => L.pure fun _ e => Option.some.inj e ▸ p
theorem orElse {P : Option α × σ → Prop} {s : σ} {x : OptionT M (α × σ)} (h₀ : P (none, s)) (h : L.option.T x fun r => P (some r.1, r.2)) :
    L.T (orElse s x) P := L.map (L.mono h fun | some r, p => p r rfl | none, _ => h₀)
end Post

variable {f : Form} {Γ : Setting} {X Y : Type} (A : Mat) (i : Γ.Party) (k : Keeper f Γ X Y) (pid : Hash) (a K : ℕ)
open Keeper
/-- What a Commit does: nothing, or it moves the counter, and then ends the pool or sets the block. sent says whether it answered. -/
def Commits (sent : Prop) (k' : Keeper f Γ X Y) : Prop := ¬ sent ∧ k' = k ∨ ∃ P, (Act.commit pid P a K).Ok k ∧ a + K ≤ P.J ∧
  (sent ∧ k' = k.act (.commit pid P a K) ∨ ¬ sent ∧ (k' = k.act (.advance pid P (a + K)) ∨ k' = (k.act (.advance pid P (a + K))).act (.drop pid)))
/-- What an Open does. -/
def OpenedTo (cm : Fin f.places → Hash) (sum : Fin 64 → Γ.ρ.Wrap) (sent : Prop) (k' : Keeper f Γ X Y) : Prop := ¬ sent ∧ k' = k.act (.clear (pid, a)) ∨
  sent ∧ (k.pools pid).isSome ∧ ∃ ct, (Act.open (pid, a) K cm sum ct).Ok k ∧ k' = k.act (.open (pid, a) K cm sum ct)
/-- What a Take does. -/
def Takes (sent : Prop) (k' : Keeper f Γ X Y) : Prop := ¬ sent ∧ k' = k.act (.clear (pid, a)) ∨
  sent ∧ ∃ l, (Act.take (pid, a) l).Ok k ∧ l.map (·.j) = List.range' a K ∧ k' = k.act (.take (pid, a) l)
variable {k pid a K} {k' : Keeper f Γ X Y} {sent : Prop}
theorem usual_of {m : Act f Γ X Y} (h : ∀ d l c, m ≠ .close d l c := by intro _ _ _ e; cases e) : Usual k m := fun d l c e => (h d l c e).elim
theorem Commits.acts (h : Commits k pid a K sent k') : Acts Usual k k' := by
  rcases h with ⟨-, rfl⟩ | ⟨P, o, -, ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩⟩
  · exact .refl
  · exact .one o usual_of
  · exact .one (m := .advance ..) ⟨o.1, o.2.2.2.trans (Nat.le_add_right ..)⟩ usual_of
  · exact .step (.drop pid) (.one (m := .advance ..) ⟨o.1, o.2.2.2.trans (Nat.le_add_right ..)⟩ usual_of) trivial usual_of
theorem OpenedTo.acts {cm sum} (h : OpenedTo k pid a K cm sum sent k') : Acts Usual k k' := by
  rcases h with ⟨-, rfl⟩ | ⟨-, -, ct, o, rfl⟩
  exacts [.one (m := .clear _) trivial usual_of, .one o usual_of]
theorem OpenedTo.pools {cm sum} (h : OpenedTo k pid a K cm sum sent k') : k'.pools = k.pools := by
  rcases h with ⟨-, rfl⟩ | ⟨-, -, ct, o, rfl⟩ <;> simp only [act, setBlock]
theorem Takes.acts (h : Takes k pid a K sent k') : Acts Usual k k' := by
  rcases h with ⟨-, rfl⟩ | ⟨-, l, o, -, rfl⟩
  exacts [.one (m := .clear _) trivial usual_of, .one o usual_of]
theorem ok_of_filter {P : Pool f Γ X} (e : (k.pools pid).filter (fun P => 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ a ∧ a + K ≤ P.J) = some P) :
    (Act.commit pid P a K).Ok k ∧ a + K ≤ P.J := by
  obtain ⟨p, c⟩ := Option.filter_eq_some_iff.1 e
  simp only [decide_eq_true_eq] at c
  exact ⟨⟨p, c.1, c.2.1, c.2.2.1⟩, c.2.2.2⟩
variable (k pid a K)
theorem commit_commits : Leaves (fun r => Commits k pid a K r.1.isSome r.2) (commit A i k pid a K) := by
  refine Post.elim (L := .prog) (.inl ⟨nofun, rfl⟩) fun P e => Post.skip fun _ => Post.skip fun x => ?_
  obtain ⟨o, j⟩ := ok_of_filter e
  refine Post.elim (.inr ⟨P, o, j, .inr ⟨nofun, .inl rfl⟩⟩) fun pad _ => Post.skip fun v => ?_
  cases v
  · exact .inr ⟨P, o, j, .inr ⟨nofun, .inr rfl⟩⟩
  · exact .inr ⟨P, o, j, .inl ⟨rfl, rfl⟩⟩
theorem open_opens (cm sum) : Leaves (fun r => OpenedTo k pid a K cm sum r.1.isSome r.2) («open» i k pid a K cm sum) :=
  Post.orElse (L := .prog) (.inl ⟨nofun, rfl⟩) <| Post.need fun P p => Post.skip fun _ => Post.skip fun _ => Post.test fun c =>
    Post.skip fun ct => Post.skip fun _ => Post.skip fun _ => (Post.prog.option).pure (.inr ⟨rfl, by rw [p]; rfl, ct, c.1, rfl⟩)
theorem map_finRange_filter (a : ℕ) {K : ℕ} (h : K ≤ 64) : ((List.finRange 64).filter (·.val < K)).map (fun t : Fin 64 => a + t.val) = List.range' a K := by
  have : ((List.finRange 64).filter (·.val < K)).map Fin.val = List.range K := by interval_cases K <;> rfl
  rw [List.range'_eq_map_range, ← this, List.map_map]; rfl
theorem take_takes (s : ∀ x b, k.blocks x = some b → b.size ≤ 64) (sd) : Leaves (fun r => Takes k pid a K r.1.isSome r.2) (takeBlock k pid a K sd) := by
  refine Post.orElse (L := .prog) (.inl ⟨nofun, rfl⟩) <| Post.need fun P p => ?_
  split
  · rename_i K' cm sum ct e
    refine Post.test fun c => Post.skip fun pad => (Post.prog.option).pure (.inr ⟨rfl, _, ⟨K', cm, sum, ct, P, e, p, fun y h => ?_⟩, ?_, rfl⟩)
    · obtain ⟨t, h₀, rfl⟩ := List.mem_map.1 h
      have := of_decide_eq_true (List.mem_filter.1 h₀).2
      exact ⟨rfl, Nat.le_add_right .., by dsimp only; omega, rfl, rfl⟩
    · rw [List.map_map]; exact map_finRange_filter a (c ▸ s _ _ e)
  · exact Post.fail
/-- The same with no premise on sizes. -/
theorem take_acts (sd) : Leaves (fun r => Acts Usual k r.2) (takeBlock k pid a K sd) := by
  refine Post.orElse (L := .prog) (.one (m := .clear _) trivial usual_of) <| Post.need fun P p => ?_
  split
  · rename_i K' cm sum ct e
    refine Post.test fun c => Post.skip fun pad => (Post.prog.option).pure (.one (m := .take (pid, a) _) ⟨K', cm, sum, ct, P, e, p, fun y h => ?_⟩ usual_of)
    obtain ⟨t, h₀, rfl⟩ := List.mem_map.1 h
    have := of_decide_eq_true (List.mem_filter.1 h₀).2
    exact ⟨rfl, Nat.le_add_right .., by dsimp only; omega, rfl, rfl⟩
  · exact Post.fail
/-- What a List that answers does. -/
def Lists (r : Ask f Γ) (start : Hash → Y) (d : Hash) (P : Pool f Γ X) (k' : Keeper f Γ X Y) : Prop := k.pools r.pid = some P ∧ r.S = P.S ∧
  (∀ x ∈ r.places, ∃ P' ∈ k.pools x.1, P'.S = P.S) ∧ ∃ mu l, (Act.list d r.places ⟨r.pid, mu, l, start d⟩).Ok k ∧ k' = k.act (.list d r.places ⟨r.pid, mu, l, start d⟩)
theorem list_lists (pk : PK) (r : Ask f Γ) (ready : X → Prop) (start : Hash → Y) :
    (Post.prog.option).T (list pk k r ready start) fun y => Lists k r start y.1 y.2.1 y.2.2 :=
  Post.need fun P p => Post.test fun c => Post.need fun l e => Post.test fun c' => Post.skip fun mu => Post.skip fun d => Post.test fun z =>
    (Post.prog.option).pure ⟨p, c.2.2.1, c'.2, mu, l, ⟨z, e, c'.1, c.1, c.2.1, by rw [p]; rfl⟩, rfl⟩
theorem Lists.acts {k r start d P} {k' : Keeper f Γ X Y} (h : Lists k r start d P k') : Acts Usual k k' := by
  obtain ⟨-, -, -, mu, l, o, rfl⟩ := h; exact .one o usual_of
theorem acts_shut (d : Hash) : Acts Usual k (k.setList d none) := .one (m := .shut d) trivial usual_of
theorem acts_clear (x : Hash × ℕ) : Acts Usual k (k.setBlock x none) := .one (m := .clear x) trivial usual_of
theorem acts_keep (P : Pool f Γ X) (h : P.next = 0) : Acts Usual k (k.keep pid P) := .one (m := .keep pid P) h usual_of
variable {k pid}
theorem acts_onList {d l} (e : k.lists d = some l) (y : Y) : Acts Usual k (k.setList d (some { l with more := y })) := .one (m := .onList d l y) e usual_of
theorem acts_onPool {P} (e : k.pools pid = some P) (x : X) : Acts Usual k (k.setPool pid { P with more := x }) := .one (m := .onPool pid P x) e usual_of
theorem acts_close {d l} (e : k.lists d = some l) (n : ℕ) : Acts Usual k ((k.setList d none).release (l.places.drop (n + 1))) :=
  .one (m := .close d l (n + 1)) e fun _ _ _ c => by cases c; omega
end Ogive
