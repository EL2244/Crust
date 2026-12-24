import Gyre.Records.Quantum.Proof.FollowBase
import Gyre.Records.Quantum.Proof.Facts
import Gyre.Records.Quantum.Proof.FollowTools
import Gyre.Reshare.Proof.Program
import Gyre.Engine.Proof.Natural
import Gyre.Engine.Proof.Run
/-! # Tools for the moves of Follows -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)}

theorem Says.mono {l l' : Log p π} (s : l ⊆ l') {sid d a} (h : Says l sid d a) : Says l' sid d a := h.more s
theorem Twins.mono {l l' : Log p π} (s : l ⊆ l') {t : Late.State (kinds p π)} {x y} (h : Twins l t x y) : Twins l' t x y :=
  { h with said := h.said.imp fun {_ _} h => let ⟨b, hb, e⟩ := h; ⟨b, hb, e.mono s⟩ }
theorem Rel.mono_log {m : Mem p π} {l l' : Log p π} (s : l ⊆ l') {v} (R : Rel T z ω (m, l) v) : Rel T z ω (m, l') v :=
  { R with procs := fun n x hx => let ⟨y, hy, tw⟩ := R.procs n x hx; ⟨y, hy, tw.mono s⟩ }
theorem job_com (d : Duty p π) : (job' d).com = d.who.com := by
  unfold job'; cases d.job <;> rfl
theorem job_kind (d : Duty p π) : (job' d).kind ((keyOf d).getD 0).1 ((keyOf d).getD 0).2 = d.kind := by
  unfold job' keyOf Duty.kind; cases d.job <;> rfl
theorem rows_job (d : Duty p π) (M : Hellos p π) : Late.rows (job' d) M = d.rows M := by
  unfold job' Duty.rows setting; cases d.job <;> rfl
theorem Twins.com {l : Log p π} {s x y} (tw : Twins l s x y) : y.job.com = x.duty.who.com := by rw [tw.job, job_com]
theorem Twins.num {l : Log p π} {s x y} (tw : Twins l s x y) (i) : Late.num y.job.com i = x.num i := by rw [tw.com]; rfl
theorem Twins.rows {l : Log p π} {s x y} (tw : Twins l s x y) (M : Hellos p π) : Late.rows y.job M = x.duty.rows M := by rw [tw.job, rows_job]
/-- Twins stand at one place. -/
theorem place_twin (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) {l : Log p π} {s : Late.State (kinds p π)} {x : Proc p π} {y} (tw : Twins l s x y)
    (h : x.seen.isSome → x.batch.isSome) : Late.place Γ H E s y = place Γ H E x := by
  have hs := tw.seen
  unfold Late.place place
  cases hx : x.seen with
  | none =>
    rw [hx, Option.map_none] at hs
    rw [Option.map_eq_none_iff.1 hs]; rfl
  | some V =>
    rw [hx] at hs
    obtain ⟨W, hW, e⟩ := Option.map_eq_some_iff.1 hs
    simp only [Prod.mk.injEq] at e
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h (by rw [hx]; rfl))
    rw [hW, hb]
    simp only [Option.elim, Late.node, Proc.plan, tw.batch, hb, Option.map_some, tw.share, tw.named, tw.job, tw.points, e.1, e.2.1, rows_job,
      job_kind, job_com]
theorem forall₂_set {A B : Type} {R : A → B → Prop} {l : List A} {l' : List B} (h : List.Forall₂ R l l') (n : ℕ) {a b} (hab : R a b) :
    List.Forall₂ R (l.set n a) (l'.set n b) := by
  induction h generalizing n with
  | nil => exact .nil
  | cons h₁ h₂ ih => cases n with
    | zero => exact .cons hab h₂
    | succ n => exact .cons h₁ (ih n)
theorem get_set_cases {A : Type} {l : List A} {n n' : ℕ} {a x : A} (h : (l.set n a)[n']? = some x) :
    (n' = n ∧ n < l.length ∧ x = a) ∨ (n' ≠ n ∧ l[n']? = some x) := by
  by_cases e : n' = n
  · subst e
    have hn : n' < l.length := by have := (List.getElem?_eq_some_iff.1 h).1; simpa using this
    rw [List.getElem?_set_self hn] at h
    exact .inl ⟨rfl, hn, (Option.some.inj h).symm⟩
  · rw [List.getElem?_set_ne (Ne.symm e)] at h
    exact .inr ⟨e, h⟩
variable {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
/-- One process moves on in all three states, and nothing else changes but the lists. -/
theorem Rel.advance (R : Rel T z ω u v) {n : ℕ} {x x₁ : Proc p π} {x' : Proc p π} {y y₁ : Late.Proc (kinds p π)} {l' : Log p π}
    {ll : List (Late.Entry (kinds p π))}
    (hx : u.1.state.procs[n]? = some x) (hx' : v.1.state.procs[n]? = some x') (hy : v.2.procs[n]? = some y) (sub : u.2 ⊆ l')
    (e₁ : x₁.party = x.party) (e₂ : x₁.duty = x.duty) (e₃ : x₁.batch = x.batch) (e₄ : x₁.own = x.own) (told : Told x → Told x₁)
    (tw : Twins l' { v.2 with procs := v.2.procs.set n y₁, log := ll } x₁ y₁)
    (hpads : ∀ b ∈ x₁.batch, ∀ V ∈ x₁.seen, ∀ i ∈ V.D, i ∈ p.C → y₁.pads i = padKey T z (nth ω.2) ((3 : Stage) = 3) u.1 x₁ b.sid i)
    (hback : ∀ V ∈ x₁.seen, ∀ msg, .message msg ∈ V.rest → Backed u.1.state.approved x₁ msg) :
    Rel T z ω ({ u.1 with state := { u.1.state with procs := u.1.state.procs.set n x₁ } }, l')
      ({ v.1 with state := { v.1.state with procs := v.1.state.procs.set n { x₁ with s1 := x'.s1, mine := x'.mine, points := x'.points } } },
        { v.2 with procs := v.2.procs.set n y₁, log := ll }) := by
  have G : Later u.1.state.procs (u.1.state.procs.set n x₁) := .set hx e₁ e₂ (fun b hb => e₃.trans hb) told
  have en : x₁.num = x.num := by funext i; unfold Proc.num; rw [e₂]
  refine ⟨?_, forall₂_set R.shadows n rfl, R.shares, R.book, R.dealt, R.opened, R.blank, R.shown, ?_, ?_, ?_, R.disk, R.first_later G,
    fun g hg => (R.gifts g hg).later G rfl, ?_, R.disclosed, ?_, ?_⟩
  · have := R.state
    simp only at this ⊢
    rw [this]
  · intro n' w hw b hb
    rcases get_set_cases hw with ⟨rfl, -, rfl⟩ | ⟨-, hw⟩
    · rw [e₃] at hb; rw [e₁, e₂, en]; exact R.streams n' x hx b hb
    · exact R.streams n' w hw b hb
  · simp [R.length]
  · intro n' w hw
    rcases get_set_cases hw with ⟨rfl, hn, rfl⟩ | ⟨ne, hw⟩
    · refine ⟨y₁, ?_, tw⟩
      rw [List.getElem?_set_self]; rw [R.length]; exact hn
    · obtain ⟨y', hy', t⟩ := R.procs n' w hw
      refine ⟨y', by rw [List.getElem?_set_ne (Ne.symm ne)]; exact hy', t.disk rfl rfl sub⟩
  · intro n' w y' hw hy' b hb V hs i hi hc
    rcases get_set_cases hw with ⟨rfl, -, rfl⟩ | ⟨ne, hw⟩
    · rw [List.getElem?_set_self (by rw [R.length]; exact (List.getElem?_eq_some_iff.1 hx).1)] at hy'
      cases hy'
      rw [hpads b hb V hs i hi hc]; exact padKey_congr _ _ _ _ _ _ _
    · rw [List.getElem?_set_ne (Ne.symm ne)] at hy'
      rw [R.pads n' w y' hw hy' b hb V hs i hi hc]; exact padKey_congr _ _ _ _ _ _ _
  · intro w hw V hV msg hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    rcases get_set_cases (List.getElem?_eq_some_iff.2 ⟨hk, rfl⟩ : (u.1.state.procs.set n x₁)[k]? = _) with ⟨-, -, e⟩ | ⟨-, hw'⟩
    · rw [e] at hV ⊢; exact hback V hV msg hm
    · exact R.backed _ (List.mem_of_getElem? hw') V hV msg hm
  · intro n' w w' hw hw' b hb h hh
    rcases get_set_cases hw with ⟨rfl, -, rfl⟩ | ⟨ne, hw⟩
    · rw [List.getElem?_set_self (by rw [← R.shadows.length_eq]; exact (List.getElem?_eq_some_iff.1 hx).1)] at hw'
      cases hw'
      rw [e₃] at hb; rw [e₄] at hh
      have := R.filled n' x x' hx hx' b hb h hh
      rw [e₁, e₂, en]; exact this
    · rw [List.getElem?_set_ne (Ne.symm ne)] at hw'
      exact R.filled n' w w' hw hw' b hb h hh
/-- The program of a shadow has the same skeleton. -/
theorem plan_shadow {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) (x : Proc p π) (a b c) (bt V) :
    (({ x with s1 := a, mine := b, points := c } : Proc p π).plan Γ H E bt V).map (fun _ => PUnit.unit) =
      (x.plan Γ H E bt V).map fun _ => PUnit.unit :=
  (Reshare.program_map H E (Engine.forget Fq) G _ a (tape x.duty.who.com V.D c) x.duty.kind).symm.trans
    (Reshare.program_map H E (Engine.forget Fq) G _ x.s1 (tape x.duty.who.com V.D x.points) x.duty.kind)
/-- A shadow stands at a node of the same shape, with the same lock. -/
theorem place_shadow {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) (x : Proc p π) (a b c) :
    (place Γ H E { x with s1 := a, mine := b, points := c }).2 = (place Γ H E x).2 ∧
      (place Γ H E { x with s1 := a, mine := b, points := c }).1.map (fun _ => PUnit.unit) = (place Γ H E x).1.map fun _ => PUnit.unit := by
  have h := plan_shadow G H E x a b c
  unfold place
  dsimp only
  cases x.seen with
  | none => exact ⟨rfl, rfl⟩
  | some V =>
    cases x.batch with
    | none => exact ⟨rfl, rfl⟩
    | some bt =>
      have := (Plan.run_map (p := p) (fun _ : Fq => PUnit.unit) _ V.rest).symm.trans
        ((congrArg (·.run V.rest) (h bt V)).trans (Plan.run_map (fun _ : Fq => PUnit.unit) _ V.rest))
      exact ⟨(Prod.mk.inj this).2, (Prod.mk.inj this).1⟩
/-- Two programs with one skeleton count openings alike. -/
theorem opens_congr {c c' : Plan Fq} (h : c.map (fun _ => PUnit.unit) = c'.map fun _ => PUnit.unit) (V : View p) :
    opens c V = opens c' V := by
  unfold Keyed.Typed.opens
  refine (List.foldl_rel (a := ((c, false), 0)) (b := ((c', false), 0)) (r := fun x x' : (Plan Fq × Bool) × ℕ => x.1.1.map (fun _ => PUnit.unit) = x'.1.1.map (fun _ => PUnit.unit) ∧
    x.1.2 = x'.1.2 ∧ x.2 = x'.2) ⟨h, rfl, rfl⟩ fun e _ x x' ⟨h₁, h₂, h₃⟩ => ?_).2.2
  obtain ⟨e₂, e₃⟩ := Prod.mk.inj ((Plan.after_map (fun _ => PUnit.unit) x.1.1 e).symm.trans
    ((congrArg (·.after e) h₁).trans (Plan.after_map _ x'.1.1 e)))
  refine ⟨e₂, by dsimp only; rw [h₂, e₃], ?_⟩
  dsimp only
  rw [h₂, h₃, e₃]
  generalize (x.1.1.after e).1 = a, (x'.1.1.after e).1 = a' at e₂
  cases a <;> cases a' <;> first | rfl | cases e₂ | skip
  cases (Plan.show.inj e₂).2.1; rfl
theorem echo_iff {c c' : Plan Fq} (h : c.map (fun _ => PUnit.unit) = c'.map fun _ => PUnit.unit) :
    (∃ k, c = .echo k) ↔ ∃ k, c' = .echo k := by
  have e (d : Plan Fq) : (∃ k, d = .echo k) ↔ ∃ k, d.map (fun _ => PUnit.unit) = .echo k := by
    cases d <;> simp only [Plan.map, reduceCtorEq, exists_false, Plan.echo.injEq, exists_eq', iff_self]
  rw [e, e c', h]
theorem find_zipIdx {A : Type} (l : List A) (P : A × ℕ → Bool) {n : ℕ} {y : A} (hy : l[n]? = some y) (hP : P (y, n))
    (one : ∀ a k, l[k]? = some a → P (a, k) → k = n) : l.zipIdx.find? P = some (y, n) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨(y, n), List.mem_zipIdx_iff_getElem?.2 (by simpa using hy), hP⟩)
  have h₁ := List.find?_some he
  have h₂ := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some he)
  obtain ⟨a, k⟩ := e
  have := one a k (by simpa using h₂) h₁
  subst this
  rw [he]; congr
  have : l[k]? = some a := by simpa using h₂
  rw [hy] at this; exact (Option.some.inj this).symm
/-- The late game's member of a batch is the twin of the one process of that party in the batch. -/
theorem Rel.member [Inhabited π.kem.EK] {enc} (R : Rel T z ω u v) (S : Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2) (hν : Function.Injective ω.2) (hc : ¬ Clash u.2)
    {n : ℕ} {x : Proc p π} {y} {b : Batch p π} (hx : u.1.state.procs[n]? = some x) (hy : v.2.procs[n]? = some y) (hb : x.batch = some b) :
    v.2.member b.sid x.party = some (y, n) := by
  obtain ⟨y', hy', tw⟩ := R.procs n x hx
  cases hy.symm.trans hy'
  refine find_zipIdx _ _ hy (by simp [tw.party, tw.batch, hb]) fun a k ha hP => ?_
  simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨x', hx'⟩ : ∃ x', u.1.state.procs[k]? = some x' := by
    have := (List.getElem?_eq_some_iff.1 ha).1; rw [R.length] at this; exact ⟨_, List.getElem?_eq_getElem this⟩
  obtain ⟨a', ha', tw'⟩ := R.procs k x' hx'
  cases ha.symm.trans ha'
  obtain ⟨b', hb', e⟩ : ∃ b' ∈ x'.batch, b'.sid = b.sid := by
    have := hP.2; rw [tw'.batch] at this
    obtain ⟨c, hc', e⟩ := Option.map_eq_some_iff.1 this
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hc'
    exact ⟨b', hb', by simpa using e⟩
  exact S.one (apart_of hν) hc hx' hx hb' hb e (by rw [← tw'.party, hP.1])
end Gyre.Records.Typed.Lifted
