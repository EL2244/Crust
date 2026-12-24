import Common.Hops.Proof.On
import Rime.Estimates.Proof.Guarded.Point
import Rime.Estimates.Proof.Guarded.PointBase
import Rime.Estimates.Repair.Proof.Guarded.Plan
import Rime.Estimates.Repair.Proof.Via
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Strict.Point
open Rime.Estimates.Strict Rime.Estimates.Strict.Point
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Recorded
open scoped ENNReal
variable {G : Setting} {T : Signer G} {D : Type}
abbrev Table (T : Signer G) := (z : Dealt.Ora T) → z.Ans
def place (i : Party G) : Spot T → Dealt.Ora T | .inl x => .s x | .inr u => .own i u
theorem place_inj (i : Party G) : Injective (place (T := T) i) := by rintro (a | a) (b | b) h <;> cases h <;> rfl
def watched : Dealt.Ora T → Bool | .s _ | .own .. => true | _ => false
theorem watched_place (i : Party G) (y : Spot T) : watched (place i y) := by cases y <;> rfl
def marks (mark : (y : Spot T) → y.Ans → Option D) : (z : Dealt.Ora T) → z.Ans → D ⊕ Dealt.Ora T
  | .s x, v => (mark (.inl x) v).elim (.inr (.s x)) .inl
  | .own i u, v => (mark (.inr u) v).elim (.inr (.own i u)) .inl
  | z, _ => .inr z
def rares (rare : (y : Spot T) → Set y.Ans) : (z : Dealt.Ora T) → Set z.Ans
  | .s x => rare (.inl x) | .own _ u => rare (.inr u) | _ => ∅
def asks (g : Table T) (i : Party G) (k : Party G → Key) : Asks T := fun x => Hop.eval g (Dealt.serves i k x)
theorem dry_serves (i : Party G) (k : Party G → Key) (x : Ask G T.P) : NoDraw (Dealt.serves (T := T) i k x) := by
  cases x with
  | pair j u => simp only [Dealt.serves]; split; exacts [noDraw_call _, trivial]
  | _ => exact noDraw_call _
theorem one_serves (c : Dealt.Ora T → Bool) (i : Party G) (k : Party G → Key) (x : Ask G T.P) : Law.Calls c (Dealt.serves (T := T) i k x) 1 := by
  cases x with
  | pair j u => exact calls_ite (calls_one _) trivial
  | _ => exact calls_one _
theorem marks_or (mark : (y : Spot T) → y.Ans → Option D) (z : Dealt.Ora T) (v : z.Ans) :
    marks mark z v = .inr z ∨ ∃ d, marks mark z v = .inl d := by
  cases z with
  | s x => simp only [marks]; cases mark (.inl x) v; exacts [.inl rfl, .inr ⟨_, rfl⟩]
  | own i u => simp only [marks]; cases mark (.inr u) v; exacts [.inl rfl, .inr ⟨_, rfl⟩]
  | _ => exact .inl rfl
theorem spread {mark : (y : Spot T) → y.Ans → Option D} {γ : ℝ}
    (h : ∀ (y : Spot T) d, y.law.toOuterMeasure {v | mark y v = some d} ≤ .ofReal γ) (z z' : Dealt.Ora T) (y' : z'.Ans)
    (w : watched z) (ne : z ≠ z') : z.law.toOuterMeasure {y | marks mark z y = marks mark z' y'} ≤ .ofReal γ := by
  have k {o : Option D} {d : D} (e : o.elim (Sum.inr z) Sum.inl = Sum.inl d) : o = some d := by cases o <;> cases e; rfl
  rcases marks_or mark z' y' with e | ⟨d, e⟩ <;> rw [e]
  · refine le_trans (le_of_eq ?_) zero_le
    rw [Set.eq_empty_of_forall_notMem (s := {y | marks mark z y = .inr z'}) fun y hy => ?_, MeasureTheory.measure_empty]
    rcases marks_or mark z y with e' | ⟨d, e'⟩
    · exact ne (Sum.inr_injective (e'.symm.trans hy))
    · exact Sum.inl_ne_inr (e'.symm.trans hy)
  · cases z with
    | s x => exact (MeasureTheory.measure_mono fun y hy => k hy).trans (h (.inl x) d)
    | own i u => exact (MeasureTheory.measure_mono fun y hy => k hy).trans (h (.inr u) d)
    | _ => cases w

variable (w : Watch T) (C' : PieceSet G) (mark : Mat → (y : Spot T) → y.Ans → Option D) (rare : (y : Spot T) → Set y.Ans) (u : ℕ)
def named (s : State w) : List (Dealt.Ora T) := match s.fire with
  | some (i, .points l) => (l.map (place i)).take u
  | _ => []
def Shown (A : Mat) (g : Table T) (i : Party G) (l : List (Spot T)) : Prop := l.length ≤ u ∧
  ((∃ y ∈ l, g (place i y) ∈ rares rare (place i y)) ∨ ∃ y ∈ l, ∃ y' ∈ l, y ≠ y' ∧
    marks (mark A) _ (g (place i y)) = marks (mark A) _ (g (place i y')))
def Inv (A : Mat) (g : Table T) (s : State w) : Prop :=
  s.s.A = A ∧ (∀ grp ∈ s.s.group, grp.A = A) ∧ ∀ i l, s.fire = some (i, .points l) → Shown mark rare u A g i l
variable {w mark rare u}
theorem keeps {γ ε A g} (h : w.Names mark rare γ ε u) (x) (s : State w) (inv : Inv w mark rare u A g s) :
    Ends g (w.answer C' x s) (Inv w mark rare u A g ·.2) := by
  obtain ⟨a, b, c⟩ := inv
  have still {x} (k : Ends g (Dealt.answer C' x s.s) fun r => r.2.A = A ∧ ∀ grp ∈ r.2.group, grp.A = A) :
      Ends g ((fun r => (r.1, { s with s := r.2 })) <$> Dealt.answer C' x s.s) (Inv w mark rare u A g ·.2) :=
    ends_map k fun _ i => ⟨i.1, i.2, c⟩
  cases x with
  | s x => exact still (ends_map (ends_any _) fun _ _ => ⟨a, b⟩)
  | f y => exact still (ends_map (ends_any _) fun _ _ => ⟨a, b⟩)
  | tries => exact still (ends_ite (ends_map (ends_any _) fun _ _ => ⟨a, b⟩) (ends_pure ⟨a, b⟩))
  | deal img => exact still (ends_pure (by split <;> exact ⟨a, b⟩))
  | load i E k => exact still (ends_pure (by split; split; dsimp only; split_ifs; all_goals exact ⟨a, b⟩))
  | name gid sid vs =>
    refine still ?_
    rw [Dealt.answer]
    split
    · exact ends_ite (ends_map (ends_any _) fun _ _ => ⟨a, fun _ e => by cases e; exact a⟩) (ends_pure ⟨a, b⟩)
    · exact ends_pure ⟨a, b⟩
  | request i l free x =>
    rw [Watch.answer]
    split
    · rename_i grp E k hg _
      refine ends_map (P := fun r => ∀ l, r.2.2 = some (.points l) → Shown mark rare u A g i l) (fun r hr l e => ?_)
        fun r hr => ⟨a, b, fun j l e => ?_⟩
      · rw [fixed_via (dry_serves i k)] at hr
        obtain ⟨n, z⟩ := h.names (asks g i k) _ _ _ _ _ _ r hr l e
        rw [b grp hg] at z
        refine ⟨n, z.imp (fun ⟨y, m, z⟩ => ⟨y, m, by cases y <;> exact z⟩) fun ⟨y, m, y', m', ne, d, z, z'⟩ => ⟨y, m, y', m', ne, ?_⟩⟩
        have e (y : Spot T) (z : mark A y (y.value (asks g i k)) = some d) : marks (mark A) _ (g (place i y)) = .inl d := by
          cases y <;> exact congrArg (Option.elim · _ Sum.inl) z
        rw [e y z, e y' z']
      · cases f : s.fire with
        | some y => exact c j l (by simpa [f] using e)
        | none =>
          obtain ⟨y, e₁, e₂⟩ := Option.map_eq_some_iff.1 (by simpa only [f, Option.none_or] using e)
          cases e₂; exact hr l e₁
    · exact ends_pure ⟨a, b, c⟩
export Rime.Estimates.Strict.Point (calls_list)
theorem counts {γ ε} (n : G.n * (G.n + 1) ≤ u) (h : w.Names mark rare γ ε u) (x) (s : State w) (hx : ¬ Dealt.Call.isOra x) : Law.Calls watched (w.answer C' x s) u := by
  cases x with
  | s x => exact absurd rfl hx
  | f y => exact absurd rfl hx
  | tries => exact Law.calls_map.2 (calls_ite (Law.calls_map.2 (calls_sample _)) trivial)
  | deal img => trivial
  | load i E k => trivial
  | name gid sid vs =>
    refine Law.calls_map.2 ?_
    rw [Dealt.answer]
    split
    · refine calls_ite (Law.calls_map.2 (Law.calls_mono (calls_list (n := G.n + 1) fun i => ?_) ?_)) trivial
      · cases s.s.shares i with
        | none => trivial
        | some y => exact Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (noise_calls ..) fun z => one_serves _ _ _ z) (Nat.one_mul _).le)
      · simpa [parties] using n
    · trivial
  | request i l free x =>
    rw [Watch.answer]
    split
    · exact Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (h.work ..) fun y => one_serves _ _ _ y) (Nat.one_mul _).le)
    · trivial
end Rime.Estimates.Repair.Strict.Point
namespace Rime.Estimates.Repair.Strict
open Rime.Estimates.Strict
open Classical Shared.Games Shared.GamesRime Common Rime.Estimates.Recorded Rime.Estimates.Repair.Strict.Point
open Rime.Estimates.Strict.Point (witnessed on_draw)
theorem points (T : Tools) : Points := by
  intro G S w C' B v N D mark rare γ ε u cnt hγ hε hu h hv hN
  have : ∀ z : Dealt.Ora S, Countable z.Ans := fun z => by
    cases z with
    | s x => exact cnt x
    | f y => infer_instance
    | own _ y => cases y <;> infer_instance
    | pair _ _ y => cases y <;> infer_instance
  have all (f : Prog (Dealt.Ora S) Dealt.Ora.Ans (Dealt.Input G × State w)) (A) (c : Law.Calls watched f u)
      (first : ∀ g, Ends g f (Point.Inv w mark rare u A g ·.2)) :=
    witnessed T Dealt.Ora.law f (w.answer C') Dealt.Call.isOra watched (named w u) (fun s => ∃ y ∈ s.fire, ∃ l, y.2 = .points l)
      (marks (mark A)) (rares rare) hγ hε (fun z z' y a _ => Point.spread (h.spread A) z z' y a)
      (fun z a => by cases z <;> first | exact h.seldom (.inl _) | exact h.seldom (.inr _) | cases a)
      (fun x s hx => by cases x <;> first | exact ⟨.s _, id, rfl⟩ | exact ⟨.f _, id, rfl⟩ | cases hx) c (counts C' hu h)
      (fun s => by unfold named; split; exacts [List.length_take_le .., Nat.zero_le _]) (Point.Inv w mark rare u A) first
      (fun _ => Point.keeps C' h) (fun g s i ⟨⟨j, _⟩, e, l, e'⟩ => by
        cases e'
        obtain ⟨n, z⟩ := i.2.2 j l e
        have m {y} (hy : y ∈ l) : place j y ∈ named w u s := by
          have e : s.fire = some (j, .points l) := e
          simp only [named, e]; rw [List.take_of_length_le (by simpa using n)]; exact List.mem_map_of_mem hy
        exact z.imp (fun ⟨y, a, z⟩ => ⟨_, m a, watched_place j y, z⟩) fun ⟨y, a, y', a', ne, z⟩ =>
          ⟨_, m a, _, m a', watched_place j y, watched_place j y', fun e => ne (place_inj j e), z⟩) B v hv hN
  have one (rho A ks) := all (pure ((rho, A, fun i => (G.W.identity.gen (ks i)).1),
    ⟨⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => S.empty, []⟩, fun _ => w.empty, none⟩)) A trivial
    fun _ => ends_pure ⟨rfl, nofun, nofun⟩
  have pos := (chance_nonneg _ _).trans (one 0 0 0)
  exact on_draw _ _ _ _ _ B pos fun rho => on_draw _ _ _ _ _ B pos fun A => on_draw _ _ _ _ _ B pos fun ks => by convert one rho A ks
end Rime.Estimates.Repair.Strict
