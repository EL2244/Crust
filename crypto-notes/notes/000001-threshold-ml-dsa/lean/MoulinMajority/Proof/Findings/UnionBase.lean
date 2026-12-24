import Common.Hops.Proof.LawVal
import MoulinMajority.Proof.Findings.GamePlan
import MoulinMajority.Proof.Findings.UnionPairs
open Common.Hop Shared.Gauss Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

abbrev eps : ℝ≥0∞ := .ofReal (2 ^ (-22.88 : ℝ))

theorem serve_bind' {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    show (h x s >>= fun r => ((k r.1) >>= f).serve h r.2) = (h x s >>= fun r => (k r.1).serve h r.2) >>= _
    rw [LawfulMonad.bind_assoc]; exact congrArg _ (funext fun r => ih r.1 r.2)

theorem val_mono_reach (g : Oracles) {α : Type} {fin fin' : α → St (later G g) → ℝ≥0∞} {z₀ : St (later G g)}
    (hf : ∀ a z, Reaches g z₀ z → fin a z ≤ fin' a z) : ∀ (P : Prog (Move G) Move.Reply α) (z : St (later G g)),
    Reaches g z₀ z → Hop.val (step Task.plan (realMode G g)) fin P z ≤ Hop.val (step Task.plan (realMode G g)) fin' P z := by
  intro P
  induction P with
  | ret a => intro z hz; rw [Tool.Hyb.val_ret, Tool.Hyb.val_ret]; exact hf a z hz
  | draw q k ih =>
    intro z hz; rw [Tool.Hyb.val_draw, Tool.Hyb.val_draw]
    exact Tool.Hyb.avg_mono q fun b => ih b z hz
  | ask x k ih =>
    intro z hz; rw [Tool.Hyb.val_ask, Tool.Hyb.val_ask]
    exact avg_le_avg fun r hr => ih r.1 r.2 (hz.tail ⟨x, r.1, hr⟩)

theorem val_add' (g : Oracles) {α : Type} (f f' : α → St (later G g) → ℝ≥0∞) (P : Prog (Move G) Move.Reply α)
    (z : St (later G g)) : Hop.val (step Task.plan (realMode G g)) (fun a z => f a z + f' a z) P z =
      Hop.val (step Task.plan (realMode G g)) f P z + Hop.val (step Task.plan (realMode G g)) f' P z := by
  unfold Hop.val; exact Tool.Hyb.avg_add _ _ _

theorem val_const' (g : Oracles) {α : Type} (c : ℝ≥0∞) (P : Prog (Move G) Move.Reply α) (z : St (later G g)) :
    Hop.val (step Task.plan (realMode G g)) (fun _ _ => c) P z = c := by
  unfold Hop.val; exact Tool.Hyb.avg_const _ _

theorem elim_some {β : Type} (o : Option β) (F : β → Bool) (q : Selector G) (g : β → Selector G × Option (List (Party G)))
    (k : β → List (Party G)) (hg : ∀ y, (g y).2 = some (k y)) {l : List (Party G)} (h : ((o.filter F).elim (q, none) g).2 = some l) :
    ∃ y, o = some y ∧ l = k y := by
  cases o with
  | none => simp at h
  | some y =>
    refine ⟨y, rfl, ?_⟩
    by_cases hF : F y = true
    · simp only [Option.filter, hF, if_true, Option.elim] at h; rw [hg] at h; exact (Option.some.inj h).symm
    · simp only [Option.filter, hF, Option.elim] at h; simp at h

theorem card_foldr_union (l : List (Finset (Party G))) (h : ∀ e ∈ l, #e ≤ 2) : #(l.foldr (· ∪ ·) ∅) ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.length_cons]
    have ha := h a List.mem_cons_self
    have hl := ih fun e he => h e (List.mem_cons_of_mem _ he)
    exact (Finset.card_union_le _ _).trans (by omega)

theorem apart_sub (l : List (Finset (Party G))) : ∀ e ∈ apart l, e ∈ l := by
  have gen : ∀ (ys : List (Finset (Party G))) (acc : List (Finset (Party G))), (∀ e ∈ acc, e ∈ l) → (∀ e ∈ ys, e ∈ l) →
      ∀ e ∈ ys.foldl (fun o e => if ∀ x ∈ o, Disjoint e x then o ++ [e] else o) acc, e ∈ l := by
    intro ys
    induction ys with
    | nil => intro acc h _; exact h
    | cons a ys ih =>
      intro acc h h'
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun e he => h' e (List.mem_cons_of_mem _ he))
      split_ifs
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact h e he
        · simp at he; subst he; exact h' _ List.mem_cons_self
      · exact h
  exact gen l [] (by simp) (fun e he => he)

theorem honest_of_big (hG : G.Ok) (ρ : ℕ) {l : List (Party G)} (hsub : ∀ a ∈ l, a ∈ G.members ρ) (hnd : l.Nodup)
    (hlen : G.threshold ρ ≤ l.length) (hne : l ≠ []) : ∃ a ∈ l, a ∉ G.corrupt := by
  by_contra hc
  push Not at hc
  have h1 : l.toFinset ⊆ G.members ρ ∩ G.corrupt := fun a ha =>
    mem_inter.2 ⟨hsub a (List.mem_toFinset.1 ha), hc a (List.mem_toFinset.1 ha)⟩
  have h2 := card_le_card h1
  rw [List.toFinset_card_of_nodup hnd] at h2
  have hf := (hG.2 ρ).2.1
  have hon : (G.members ρ).Nonempty := ⟨l.head hne, hsub _ (List.head_mem hne)⟩
  rcases (hG.2 ρ).2.2 with h0 | ⟨h3, -, -⟩
  · exact absurd h0 (Finset.nonempty_iff_ne_empty.1 hon)
  · unfold Setup.f at hf; omega

theorem sort_take_facts (s : Finset (Party G)) (t : ℕ) (W : Bool) (hs : t ≤ #s) :
    (∀ a ∈ (if W then s.sort (· ≤ ·) else (s.sort (· ≤ ·)).take t), a ∈ s) ∧
      (if W then s.sort (· ≤ ·) else (s.sort (· ≤ ·)).take t).Nodup ∧
      t ≤ (if W then s.sort (· ≤ ·) else (s.sort (· ≤ ·)).take t).length := by
  cases W with
  | true => simp only [if_true]; exact ⟨fun a ha => (Finset.mem_sort _).1 ha, Finset.sort_nodup _ _, by simp [hs]⟩
  | false =>
    simp only [Bool.false_eq_true, if_false]
    exact ⟨fun a ha => (Finset.mem_sort _).1 (List.mem_of_mem_take ha), (Finset.sort_nodup _ _).sublist (List.take_sublist _ _),
      by simp [hs]⟩

theorem count_core (on out U ends : Finset (Party G)) (t j : ℕ) (hU : (#U : ℤ) ≤ (#on : ℤ) - t - #out - 2 * j)
    (hends : #ends ≤ 2 * j) : t ≤ #(on \ (out ∪ U ∪ ends)) := by
  have h1 := Finset.le_card_sdiff (out ∪ U ∪ ends) on
  have h2 := Finset.card_union_le (out ∪ U) ends
  have h3 := Finset.card_union_le out U
  have h4 := Finset.card_le_card (Finset.inter_subset_right (s₁ := on) (s₂ := out ∪ U ∪ ends))
  omega

theorem ends_card (pairs : List (Finset (Party G))) (hp : ∀ e ∈ pairs, #e ≤ 2) (out : Finset (Party G)) (j : ℕ) :
    #(((apart (among pairs out)).take j).foldr (· ∪ ·) ∅) ≤ 2 * j := by
  refine (card_foldr_union _ fun e he => ?_).trans (by simp)
  have := apart_sub _ e (List.mem_of_mem_take he)
  exact hp e (List.mem_filter.1 this).1

theorem pick_honest (hG : G.Ok) (ρ : ℕ) (p : Selector G) (hp : ∀ e ∈ p.disputes, #e ≤ 2) (z : Search G) {l : List (Party G)}
    (h : (p.pick ρ z).2 = some l) (hne : l ≠ []) : ∃ j ∈ l, j ∉ G.corrupt := by
  unfold Selector.pick at h
  dsimp only at h
  obtain ⟨y, hy, rfl⟩ := elim_some _ _ _ _ _ (fun _ => rfl) h
  obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some hy
  obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.1 hj
  have hUc := ((z.least _ _).1 U hU).2
  refine honest_of_big hG ρ (fun a ha => (Finset.mem_sdiff.1 ((sort_take_facts _ _ _ ?hs).1 a ha)).1)
    (sort_take_facts _ _ _ ?hs).2.1 (sort_take_facts _ _ _ ?hs).2.2 hne
  refine count_core _ _ U _ _ j hUc (ends_card _ ?_ _ j)
  · intro e he
    split_ifs at he <;> exact hp e he

theorem elim_pairs {β : Type} (o : Option β) (q : Selector G) (f : β → Selector G × Option (List (Party G)))
    (hf : ∀ y, (f y).1.disputes = q.disputes) : (o.elim (q, none) f).1.disputes = q.disputes := by
  cases o with
  | none => rfl
  | some y => exact hf y

theorem pick_pairs (ρ : ℕ) (p : Selector G) (z : Search G) : (p.pick ρ z).1.disputes = p.disputes := by
  unfold Selector.pick
  dsimp only
  split_ifs <;> exact elim_pairs _ _ _ fun _ => rfl

theorem note_pairs (ρ : ℕ) (p : Selector G) (S : List (Party G)) (y : Finding G) (hp : ∀ e ∈ p.disputes, #e ≤ 2)
    (hy : ∀ e ∈ y.disputes, #e ≤ 2) : ∀ e ∈ (Selector.note ρ p S y).disputes, #e ≤ 2 := by
  have key : ∀ e ∈ y.disputes.foldl (fun l e => if e ∈ l then l else l ++ [e]) p.disputes, #e ≤ 2 := by
    have gen : ∀ (ys : List (Finset (Party G))) (acc : List (Finset (Party G))), (∀ e ∈ acc, #e ≤ 2) → (∀ e ∈ ys, #e ≤ 2) →
        ∀ e ∈ ys.foldl (fun l e => if e ∈ l then l else l ++ [e]) acc, #e ≤ 2 := by
      intro ys
      induction ys with
      | nil => intro acc h _; exact h
      | cons a ys ih =>
        intro acc h h'
        simp only [List.foldl_cons]
        refine ih _ ?_ (fun e he => h' e (List.mem_cons_of_mem _ he))
        split_ifs
        · exact h
        · intro e he
          rcases List.mem_append.1 he with he | he
          · exact h e he
          · simp at he; subst he; exact h' _ List.mem_cons_self
    exact gen _ _ hp hy
  unfold Selector.note
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split_ifs) <;> exact key

theorem batch_pairs (g : Oracles) (B : Cheaters G) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ) (m : CoordRuns G)
    (b : B.σ) (z : St (later G g)) :
    hubChance g B (batch S i key K n) m b (fun y => ∃ f ∈ y.1, ∃ e ∈ f.disputes, 2 < #e) z = 0 := by
  have h1 : Always (fun r : (Option (Finding G) × Bool) × CoordRuns G => ¬ ∃ f ∈ r.1.1, ∃ e ∈ f.disputes, 2 < #e)
      (batch S i key K n m) := by
    refine always_mono ?_ _ (batch_good S i key K n m)
    rintro r hr ⟨f, hf, e, he, h2⟩
    exact absurd (hr f hf e he) (by omega)
  unfold hubChance runsBeside
  convert val_zero (step Task.plan (realMode G g)) (fun r : ((Option (Finding G) × Bool) × CoordRuns G) × B.σ =>
    ∃ f ∈ r.1.1.1, ∃ e ∈ f.disputes, 2 < #e) _ z (always_serve _ _ _ h1)
  rfl

theorem chance_le_of_fixed {α : Type} (last : α → State G → Box.X Bool) (A : Adversary G α) (D : ℝ≥0∞) (hD : D ≠ ⊤)
    (h : ∀ g, fixed g ((game last).play A) true ≤ D) : (game last).chance A ≤ D.toReal := by
  have e : (game last).chance A = (lazy Box.Ora.law ((game last).play A) (fun _ => none) true).toReal := by
    have := chance_on Box.Ora.law (pure ((), GameState.init)) (host (mode realHooks fun _ _ _ => pure 0))
      (fun a z => last a z.2) A
    rw [← play_on] at this
    exact this
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have hl := lazy_le Box.Ora.law ((game last).play A) (pure false) (pure false) 0 D fun g =>
    (h g).trans (by rw [zero_mul, zero_add]; exact le_add_self)
  rw [e]
  refine ENNReal.toReal_mono hD (hl.trans (le_of_eq ?_))
  rw [show lazy Box.Ora.law (pure false : Box.X Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply,
    if_neg nofun]
  simp

end MoulinMajority.Find
