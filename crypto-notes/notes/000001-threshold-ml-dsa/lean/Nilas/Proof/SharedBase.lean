import Nilas.Proof.SharedPlan
import Nilas.Proof.Runs
import Nilas.Proof.Calls
import Nilas.Proof.SplitTools
import Nilas.Proof.Collides
import Common.Tools.Prog
/-! # Tools for the simulation: lists of runs, related programs at a fixed oracle, and the public part of a run -/
noncomputable section
namespace Nilas.Shared
open Common ShortLived Classical Function Nilas.Plan Nilas.Split
open scoped ENNReal

/-! ## Lists -/
section Lists
variable {α β : Type}
theorem get_filterMap (F : α → Option β) (l : List α) (k : ℕ) :
    (l.filterMap F)[k]? = ((l.filter fun a => (F a).isSome)[k]?).bind F := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    cases e : F a with
    | none => simp [e, ih]
    | some b => cases k <;> simp [e, ih]
theorem filterMap_set {F F' : α → Option β} {l : List α} (nd : l.Nodup) {k : ℕ} {a : α} {x : β}
    (hk : (l.filter fun a => (F a).isSome)[k]? = some a) (off : ∀ b, b ≠ a → F' b = F b) (hx : F' a = some x) :
    l.filterMap F' = (l.filterMap F).set k x := by
  induction l generalizing k with
  | nil => simp at hk
  | cons c l ih =>
    obtain ⟨hc, nd⟩ := List.nodup_cons.1 nd
    have ne (k : ℕ) (h : (l.filter fun a => (F a).isSome)[k]? = some a) : c ≠ a := fun e =>
      hc (e ▸ (List.mem_filter.1 (List.mem_of_getElem? h)).1)
    cases e : F c with
    | none =>
      have hk' : (l.filter fun a => (F a).isSome)[k]? = some a := by simpa [e] using hk
      simp [off c (ne k hk'), e, ih nd hk']
    | some b =>
      cases k with
      | zero =>
        obtain rfl : c = a := by simpa [e] using hk
        have : l.filterMap F' = l.filterMap F := List.filterMap_congr fun b hb => off b fun e => hc (e ▸ hb)
        simp [e, hx, this]
      | succ k =>
        have hk' : (l.filter fun a => (F a).isSome)[k]? = some a := by simpa [e] using hk
        simp [off c (ne k hk'), e, ih nd hk']
/-- Entries that are paired with distinct members of a finite set are no more than the set has members. -/
theorem count_le_ncard [BEq α] [LawfulBEq α] {R : α → β → Prop} {l : List α} {u : List β} (h : List.Forall₂ R l u)
    (nd : u.Nodup) (a : α) {s : Set β} (fin : s.Finite) (hs : ∀ x, R a x → x ∈ u → x ∈ s) : l.count a ≤ s.ncard := by
  induction h generalizing s with
  | nil => simp
  | @cons e x l u hR _ ih =>
    obtain ⟨hx, nd⟩ := List.nodup_cons.1 nd
    by_cases he : e = a
    · subst he
      have xs := hs x hR (by simp)
      have := ih nd (s := s \ {x}) (fin.subset Set.sdiff_subset) fun y hy hu =>
        ⟨hs y hy (by simp [hu]), fun e => hx ((Set.mem_singleton_iff.1 e) ▸ hu)⟩
      rw [List.count_cons_self, ← Set.ncard_sdiff_singleton_add_one xs fin]; omega
    · rw [List.count_cons_of_ne he]
      exact ih nd fin fun y hy hu => hs y hy (by simp [hu])
end Lists

/-! ## Related programs -/
section Sim
variable {Z α α' β β' : Type} {V : Z → Type} (γ : (z : Z) → V z)
/-- At the fixed oracle, the results of `p` are matched by related results of `p'`. -/
def Sim (R : α → α' → Prop) (p : Prog Z V α) (p' : Prog Z V α') : Prop :=
  ∀ (F : α → ℝ≥0∞) (F' : α' → ℝ≥0∞), (∀ a a', R a a' → F a ≤ F' a') → mean (fixed γ p) F ≤ mean (fixed γ p') F'
variable {γ}
theorem Sim.pure {R : α → α' → Prop} {a a'} (h : R a a') : Sim γ R (pure a) (pure a') := fun F F' H => by
  simpa only [fixed_pure, mean_pure] using H a a' h
theorem Sim.bind {R : α → α' → Prop} {S : β → β' → Prop} {p p'} {k : α → Prog Z V β} {k' : α' → Prog Z V β'}
    (h : Sim γ R p p') (hk : ∀ a a', R a a' → Sim γ S (k a) (k' a')) : Sim γ S (p >>= k) (p' >>= k') := fun F F' H => by
  rw [fixed_seq, fixed_seq, mean_bind, mean_bind]
  exact h _ _ fun a a' r => hk a a' r F F' H
theorem Sim.same {X : α → Prop} {p : Prog Z V α} (h : Leaves X p) : Sim γ (fun a a' => a = a' ∧ X a) p p := fun _ _ H =>
  mean_mono _ fun a ha => H a a ⟨rfl, fixed_leaves γ h a ha⟩
theorem Sim.both {S : β → β' → Prop} {X : α → Prop} {p : Prog Z V α} (h : Leaves X p) {k : α → Prog Z V β}
    {k' : α → Prog Z V β'} (hk : ∀ a, X a → Sim γ S (k a) (k' a)) : Sim γ S (p >>= k) (p >>= k') :=
  (Sim.same h).bind fun a _ r => r.1 ▸ hk a r.2
theorem Sim.any {S : β → β' → Prop} (p : Prog Z V α) {k : α → Prog Z V β}
    {k' : α → Prog Z V β'} (hk : ∀ a, Sim γ S (k a) (k' a)) : Sim γ S (p >>= k) (p >>= k') :=
  Sim.both (X := fun _ => True) (Hop.leaves_true _) fun a _ => hk a
theorem Sim.right {S : β → β' → Prop} {p : Prog Z V β} {q : Prog Z V α} (nd : NoDraw q) {k : α → Prog Z V β'}
    (h : Sim γ S p (k (Hop.eval γ q))) : Sim γ S p (q >>= k) := fun F F' H => by
  rw [fixed_seq, Hop.fixed_eval γ nd, PMF.pure_bind]; exact h F F' H
theorem Sim.left {S : β → β' → Prop} {p : Prog Z V β'} {q : Prog Z V α} (nd : NoDraw q) {k : α → Prog Z V β}
    (h : Sim γ S (k (Hop.eval γ q)) p) : Sim γ S (q >>= k) p := fun F F' H => by
  rw [fixed_seq, Hop.fixed_eval γ nd, PMF.pure_bind]; exact h F F' H
end Sim

/-! ## The public part of a run -/
variable {IK : Type} {P : Params} {a : Rho × Mat}
def blank {b : ℕ} (r : Run IK b) : Run IK b :=
  ⟨r.p, r.L, r.h, r.i, 0, 0, r.cm, r.opened, r.key, fun _ => none, 0, 0, 0, fun _ => 0, []⟩
theorem blank_commit (y op) (r : Run IK P.b) : Leaves (fun x => blank x.2 = blank r) (commit P a y op r) := by
  unfold commit
  split
  · split_ifs
    · exact leaves_seq _ fun x => rfl
    · rfl
  · rfl
theorem blank_reveal (n salt ds sum ctx M) (r : Run IK P.b) :
    Leaves (fun x => blank x.2 = blank r ∧ ∀ o, x.1 = .ok o → ctx.length ≤ 255) (reveal P a n salt ds sum ctx M r) := by
  unfold reveal
  split
  · exact leaves_ite (fun _ => ⟨rfl, nofun⟩) fun _ => leaves_ite (fun _ => ⟨rfl, nofun⟩) fun _ =>
      leaves_ite (fun _ => ⟨rfl, nofun⟩) fun _ => leaves_ite (fun _ => ⟨rfl, nofun⟩) fun h =>
      leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨rfl, fun _ _ => not_lt.1 h⟩
  · exact ⟨rfl, nofun⟩
theorem blank_answer (n ops) (r : Run IK P.b) : Leaves (fun x => blank x.2 = blank r) (answer P a n ops r) := by
  unfold answer
  split
  · exact leaves_ite (fun _ => rfl) fun _ => leaves_ite (fun _ => rfl) fun _ =>
      leaves_seq _ fun got => leaves_ite (fun _ => rfl) fun _ => leaves_seq _ fun x => leaves_ite (fun _ => rfl) fun _ => rfl
  · rfl
theorem noDraw_open (S ds salt sum τ) (r : Run IK P.b) : NoDraw («open» P S ds salt sum τ r) := by
  unfold «open»
  split_ifs
  any_goals trivial
  exact fun _ _ => trivial
theorem noDraw_finish (ops) (r : Run IK P.b) : NoDraw (finish P a ops r) := by
  unfold finish
  split
  · split_ifs
    · trivial
    · refine Hop.noDraw_bind (noDraw_mapM fun _ _ => trivial) fun _ => ?_
      split_ifs <;> trivial
  · trivial
variable (γ : (x : Point IK P.b) → x.Ans)
theorem eval_open (S ds salt sum τ) (r : Run IK P.b) : (Hop.eval γ («open» P S ds salt sum τ (blank r))).2 =
    blank (Hop.eval γ («open» P S ds salt sum τ r)).2 := by
  unfold «open»
  by_cases h1 : r.opened.isSome = true
  · rw [if_pos h1, if_pos (c := (blank r).opened.isSome = true) h1]; rfl
  rw [if_neg h1, if_neg (c := (blank r).opened.isSome = true) h1]
  by_cases h2 : ¬ (SignerSet P.T r.L S r.i ∧ ds.length = P.T)
  · rw [if_pos h2, if_pos (c := ¬ (SignerSet P.T (blank r).L S (blank r).i ∧ ds.length = P.T)) h2]; rfl
  rw [if_neg h2, if_neg (c := ¬ (SignerSet P.T (blank r).L S (blank r).i ∧ ds.length = P.T)) h2]
  by_cases h3 : ds[r.place S]? ≠ some r.cm
  · rw [if_pos h3, if_pos (c := ds[(blank r).place S]? ≠ some (blank r).cm) h3]; rfl
  rw [if_neg h3, if_neg (c := ds[(blank r).place S]? ≠ some (blank r).cm) h3]
  by_cases h4 : ¬ (τ.notBefore ≤ τ.notAfter ∧ τ.notAfter ≤ r.L.last ∧ τ.free.length ≤ 255)
  · rw [if_pos h4, if_pos (c := ¬ (τ.notBefore ≤ τ.notAfter ∧ τ.notAfter ≤ (blank r).L.last ∧ τ.free.length ≤ 255)) h4]; rfl
  rw [if_neg h4, if_neg (c := ¬ (τ.notBefore ≤ τ.notAfter ∧ τ.notAfter ≤ (blank r).L.last ∧ τ.free.length ≤ 255)) h4]; rfl
theorem eval_finish (ops) (r : Run IK P.b) : (Hop.eval γ (finish P a ops (blank r))).2 =
    blank (Hop.eval γ (finish P a ops r)).2 := by
  obtain ⟨p, L, h, i, s, op, cm, o, t, _, _, _, _, _, _⟩ := r
  cases o with
  | none => rfl
  | some o =>
    cases t with
    | some t => rfl
    | none =>
      simp only [finish, blank]
      split_ifs
      · rfl
      · simp only [Hop.eval_bind]
        split_ifs <;> rfl
theorem later_open (S ds salt sum τ) (r : Run IK P.b) : r.Later (Hop.eval γ («open» P S ds salt sum τ r)).2 :=
  (fixed_leaves γ (keeps_open S ds salt sum τ r) _ (by rw [Hop.fixed_eval γ (noDraw_open ..)]; simp)).1
end Nilas.Shared
