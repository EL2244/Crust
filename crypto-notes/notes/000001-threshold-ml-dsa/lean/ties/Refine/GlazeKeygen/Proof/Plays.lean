import Refine.GlazeKeygen.Proof.Early
import Refine.GlazeKeygen.Proof.Reply
/-! # A run of the code is a run of the text -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (run_bind run_take run_orElse run_need run_pure run_done run_ends run_map branch_ok branch_err residual_err)
open Refine.Pingo.Sto (cell cell_set vget vmut sget aget grid_spec)
open Refine.Pingo.Kg (cut_slice same_list hashed_length digest64_spec finish_spec)
open Refine.Pingo.Nm (full_index)
open ControlFlow
open Refine.Pingo (take done need orElse ends within run_within)

namespace Pl
variable {α β ι : Type}
/-- p reads nothing, and p reads all. -/
def Stays (p : P α) : Prop := ∀ s v, (p s).run = some (.ok v) → v.2 = s
def Empties (p : P α) : Prop := ∀ s v, (p s).run = some (.ok v) → v.2 = []
theorem bound {p : P α} {f : α → P β} {s v} (h : ((p >>= f) s).run = some (.ok v)) : ∃ u, (p s).run = some (.ok u) ∧ (f u.1 u.2).run = some (.ok v) := by
  rw [run_bind] at h
  rcases e : (p s).run with _ | _ | u <;> rw [e] at h
  · cases h
  · cases h
  · exact ⟨u, rfl, h⟩
theorem Stays.bind {p : P α} {f : α → P β} (h : Stays p) (g : ∀ a, Stays (f a)) : Stays (p >>= f) := fun s v e => by
  obtain ⟨u, a, b⟩ := bound e; exact (g _ _ _ b).trans (h _ _ a)
theorem Stays.pure (a : α) : Stays (pure a) := fun _ _ e => by cases e; rfl
theorem Stays.need (c e) : Stays (need c e) := fun s v h => by rw [run_need] at h; split at h <;> cases h; rfl
theorem Stays.orElse (e) (x : Option α) : Stays (orElse e x) := fun s v h => by rw [run_orElse] at h; cases x <;> cases h; rfl
theorem Stays.ends (x : Option α) : Stays (ends x) := fun s v h => by rw [run_ends] at h; cases x <;> cases h; rfl
theorem Stays.mapM (l : List ι) {f : ι → P α} (h : ∀ i, Stays (f i)) : Stays (l.mapM f) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .pure _
theorem Empties.after (p : P α) {f : α → P β} (g : ∀ a, Empties (f a)) : Empties (p >>= f) := fun s v e => by
  obtain ⟨u, -, b⟩ := bound e; exact g _ _ _ b
theorem Empties.bind {p : P α} {f : α → P β} (h : Empties p) (g : ∀ a, Stays (f a)) : Empties (p >>= f) := fun s v e => by
  obtain ⟨u, a, b⟩ := bound e; exact (g _ _ _ b).trans (h _ _ a)
theorem Empties.done : Empties done := fun s v h => by rw [run_done] at h; split at h <;> cases h; assumption
theorem Empties.map {p : P α} (h : Empties p) (f : α → β) : Empties (f <$> p) := by
  rw [← bind_pure_comp]; exact h.bind fun _ => .pure _
theorem begin_stays (C seed i desc count fresh) : Stays (begin C seed i desc count fresh) :=
  Stays.bind (fun _ _ e => (setup_ok e).1) fun _ => (Stays.need _ _).bind fun _ =>
    (Stays.mapM _ fun _ => (Stays.orElse _ _).bind fun _ => .pure _).bind fun _ => .pure _
theorem part_stays (r : Run) : Stays r.part := by
  unfold Run.part
  split
  · exact (Stays.orElse _ _).bind fun _ => (Stays.mapM _ fun _ => .ends _).bind fun _ => .pure _
  · exact .pure _
theorem reply_empties (C) (r : Run) : Empties (r.reply C) := by
  unfold Run.reply
  split
  · refine Empties.map ?_ _
    split
    · exact .after _ fun _ => .after _ fun _ => Empties.done.bind fun _ => .pure _
    · split
      · exact .after _ fun _ => .after _ fun _ => Empties.done.bind fun _ => (Stays.need _ _).bind fun _ => (Stays.need _ _).bind fun _ =>
          (part_stays _).bind fun _ => .pure _
      · exact .after _ fun _ => .after _ fun _ => Empties.done.bind fun _ => (Stays.need _ _).bind fun _ => .pure _
  · exact Empties.map (Empties.bind (.after _ fun _ => Empties.done.bind fun _ => (Stays.need _ _).bind fun _ => .pure _) fun _ =>
      (Stays.orElse _ _).bind fun _ => .pure _) _
theorem ran {a : α} {s : Option β} {R} (h : Runs (ok a) s R) : ∃ y, s = some y ∧ R a y := by
  cases s with
  | none => exact absurd (show ok a = .div from h) (by simp)
  | some y => exact ⟨y, rfl, (spec_ok (p := fun r => R r y) a).1 h⟩
theorem gave {x : Result (core.result.Result α Abort)} {p : P β} {b R a} (h : Does x p b R) (e : x = ok (.Ok a)) : ∃ y, (p b).run = some (.ok y) ∧ R a y.1 := by
  rw [Does, e] at h
  obtain ⟨_ | y, g, h⟩ := ran h
  exacts [h.elim, ⟨y, g, h⟩]
theorem mapM_all {l : List ι} {f : ι → P α} {Q : ι → α → Prop} (h : ∀ i s v, (f i s).run = some (.ok v) → Q i v.1) {s v}
    (e : (l.mapM f s).run = some (.ok v)) : List.Forall₂ Q l v.1 := by
  induction l generalizing s v with
  | nil => cases e; exact .nil
  | cons a l ih =>
    rw [List.mapM_cons] at e
    obtain ⟨u, e1, e⟩ := bound e
    obtain ⟨w, e2, e⟩ := bound e
    cases e
    exact .cons (h _ _ _ e1) (ih e2)
theorem relay_ok {s : Setup} {seen msgs m v} (h : (s.relay seen msgs m).run = some (.ok v)) :
    msgs.length = s.c.N ∧ v.1.1 = msgs.flatMap (·.take (s.common seen.length)) := by
  obtain ⟨u, e1, h⟩ := bound h
  obtain ⟨y, e2, h⟩ := bound h
  cases h
  rw [run_need] at e1
  split at e1
  swap
  · cases e1
  refine ⟨‹_ ∧ _›.1, ?_⟩
  have := mapM_all (Q := fun (i : Bytes × ℕ) (a : Bytes × List Bytes) => a.1 = i.1.take (s.common seen.length)) (fun i t v e => by
    obtain ⟨x, k⟩ := i
    rw [run_within] at e
    obtain ⟨z, ez, e⟩ := Option.map_eq_some_iff.1 e
    rcases z with _ | z
    · cases e
    obtain ⟨a, ea, ez⟩ := bound ez
    obtain ⟨b, -, ez⟩ := bound ez
    cases ez
    rw [run_take] at ea
    split at ea <;> cases ea
    dsimp only at e
    split at e <;> cases e
    rfl) e2
  rw [← List.zipIdx_map_fst 0 msgs, List.flatMap_map]
  dsimp only
  generalize msgs.zipIdx = l, y.1 = z at this
  induction this with
  | nil => rfl
  | cons a _ ih => rw [List.flatMap_cons, List.flatMap_cons, a, ih]
def U (i : ℕ) : Usize := UScalar.ofNatCore (i % 32) (by have := Nat.mod_lt i (show 0 < 32 by decide); have := System.Platform.le_numBits; simp only [UScalarTy.numBits]; exact lt_of_lt_of_le (by omega : _ < 2 ^ 32) (Nat.pow_le_pow_right (by norm_num) this))
theorem U_val {i} (h : i < 32) : (U i).val = i := by rw [U, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt h]
theorem U_self {i : Usize} (h : i.val < 32) : U i.val = i := UScalar.eq_of_val_eq (U_val h)
theorem text_at (v : List (Vec U8)) (i : ℕ) : (v.map text)[i]! = text v[i]! := by
  by_cases h : i < v.length
  · rw [list_at _ _ (by simpa using h), list_at _ _ h, List.getElem_map]
  · rw [getElem!_neg _ _ (by simpa using h), getElem!_neg v _ h]; rfl
end Pl
open Pl

theorem plays : Plays := by
  intro _ C desc seed fresh count W I w x sent relay replies record stored hC hw hI h0 hr hp
  obtain ⟨St, g1, g2⟩ := generates C hC hw
  obtain ⟨Rl, r1, r2⟩ := relays C hC hw
  obtain ⟨⟨s, m⟩, es, rs⟩ := gave (r1 desc) h0
  obtain ⟨rfl, ed, ⟨_, _, cl⟩, -⟩ := setup_ok es
  have N25 := (facts cl).sizes.2.2.1
  let msg (n i : ℕ) : Bytes := text (sent n).val[i]!
  let seen (n : ℕ) : List Bytes := (range n).map fun r => ((range s.c.N).map (msg r)).flatMap (·.take (s.common r))
  have turn (n) (hn : n < 4) (a : Rl (relay n) s (seen n)) : (sent n).length = s.c.N ∧ Rl (relay (n + 1)) s (seen (n + 1)) ∧
      ∃ y, (s.relay (seen n) ((range s.c.N).map (msg n)) []).run = some (.ok y) ∧ y.1.2 = (replies n).val.map text := by
    have := (r2 _ _ _ a).2 (sent n)
    rw [hr n hn] at this
    obtain ⟨_ | y, e, g, -⟩ := ran this
    · exact g.elim
    obtain ⟨b1, b2⟩ := g
    obtain ⟨c1, c2⟩ := relay_ok e
    have l : (sent n).val.length = s.c.N := by simpa using c1
    have al : (sent n).val.map text = (range s.c.N).map (msg n) :=
      List.ext_getElem (by simp [l]) fun i h1 _ => by
        simp only [msg, List.getElem_map, List.getElem_range, list_at (sent n).val i (by simpa using h1)]
    rw [al] at e c2
    refine ⟨l, ?_, y, e, b1.symm⟩
    simpa only [seen, List.range_succ, List.map_append, List.map_singleton, c2, List.length_map, List.length_range] using b2
  have all (n) (hn : n ≤ 4) : Rl (relay n) s (seen n) := by
    induction n with
    | zero => exact rs
    | succ n ih => exact (turn n (by omega) (ih (by omega))).2.1
  have l0 := (turn 0 (by omega) rs).1
  have each (i : ℕ) : ∃ r : ℕ → Run, i < s.c.N →
      (begin C (bytes (seed (U i)).val) i s.desc (count (U i)).val (bytes (fresh (U i)).val) []).run = some (.ok ((r 0, msg 0 i), [])) ∧
      ∀ n < 4, ((r n).reply C (text (replies n).val[i]!)).run = some (.ok
        (if n < 3 then .inl (r (n + 1), msg (n + 1) i) else .inr (text (record (U i)), text (stored (U i)).val, msg 4 i), [])) := by
    by_cases hi : i < s.c.N
    swap
    · exact ⟨fun _ => ⟨s, [], [], 0, ⟨s.c, [], [], 0, fun _ => []⟩, [], [], [], [], []⟩, fun c => (hi c).elim⟩
    have u := U_val (i := i) (by omega)
    obtain ⟨p0, p⟩ := hp (U i) (by omega)
    rw [u] at p0 p
    obtain ⟨⟨⟨a0, o0⟩, m0⟩, e0, s0, (rfl : _ = o0)⟩ := gave (g1 ..) p0
    rw [u, ← ed] at e0
    obtain rfl : m0 = [] := begin_stays _ _ _ _ _ _ _ _ e0
    have next (n) (hn : n < 3) (a) (sa : St (x n (U i)) a) : ∃ b, St (x (n + 1) (U i)) b ∧
        (a.reply C (text (replies n).val[i]!)).run = some (.ok (.inl (b, msg (n + 1) i), [])) := by
      obtain ⟨⟨y, m⟩, e, g⟩ := gave (g2 _ _ _ _ I w sa hI) (p n (by omega))
      rw [deref_val] at e
      obtain rfl : m = [] := reply_empties _ _ _ _ e
      rw [if_pos hn] at g
      rcases y with ⟨b, o⟩ | _
      · obtain ⟨g, (rfl : _ = o)⟩ := g; exact ⟨b, g, e⟩
      · exact g.elim
    obtain ⟨a1, s1, e1⟩ := next 0 (by omega) a0 s0
    obtain ⟨a2, s2, e2⟩ := next 1 (by omega) a1 s1
    obtain ⟨a3, s3, e3⟩ := next 2 (by omega) a2 s2
    obtain ⟨⟨y, m⟩, e4, g⟩ := gave (g2 _ _ _ _ I w s3 hI) (p 3 (by omega))
    rw [deref_val] at e4
    obtain rfl : m = [] := reply_empties _ _ _ _ e4
    rw [if_neg (by omega)] at g
    rcases y with _ | ⟨b, c, d⟩
    · exact g.elim
    obtain ⟨(rfl : _ = b), (rfl : _ = c), (rfl : _ = d)⟩ := g
    refine ⟨fun n => [a0, a1, a2, a3].getD n a0, fun _ => ⟨e0, fun n hn => ?_⟩⟩
    interval_cases n
    exacts [e1, e2, e3, e4]
  choose run hrun using each
  refine ⟨⟨s, fun i => bytes (seed (U i)).val, fun i => bytes (fresh (U i)).val, fun i => (count (U i)).val, fun n i => run i n, msg,
    fun i => text (record (U i)), fun i => text (stored (U i)).val⟩, ed, l0.symm, (congrArg (fun d => (setup C d []).run) ed).trans es, fun n hn => ?_, fun i hi => ?_⟩
  · rcases n with _ | n
    · exact fun i hi => (hrun i hi).1
    · intro i hi
      obtain ⟨y, e, g⟩ := (turn n (by omega) (all n (by omega))).2.2
      have := (hrun i hi).2 n (by omega)
      rw [← text_at, ← g] at this
      rw [← this]
      show ((run i n).reply C (((s.relay (seen n) ((range s.c.N).map (msg n)) []).run.bind (·.toOption)).elim [] (·.1.2[i]!))).run = _
      rw [e]; rfl
  · have : i.val < 32 := by have : i.val < s.c.N := hi; omega
    simp only [U_self this, msg, implies_true, and_self]

end Refine.GlazeKeygen
