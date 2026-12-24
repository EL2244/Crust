import Graupel.Adaptive.Keygen.Proof.RoundsBack.Primes.Sheets
/-! # Exact draws in the later rounds: uniform coins that are written first change nothing -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Prime
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names honest)
open Graupel.Keygen.Links (Tools Seat Order Coins)
open Graupel.Keygen.Links.Trim (Near Calm leaves_seq leaves_all leaves_serve)
open Graupel.Keygen.Links.Counts (step_moves step_some)
open Wire (Spare Notes note)
open Wire.Hide (calm_map calm_ite leaves_map leaves_mono ordered_eq simTail early)
open Plays (mem_honest)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {e : Spare}

theorem leaves_ite {Q α : Type} {R : Q → Type} {A : α → Prop} {a : Prop} {_ : Decidable a} {p q : Prog Q R α} (hp : Leaves A p)
    (hq : Leaves A q) : Leaves A (ite a p q) := by split_ifs <;> assumption
theorem leaves_and {Q α : Type} {R : Q → Type} {A B : α → Prop} {p : Prog Q R α} (a : Leaves A p) (b : Leaves B p) :
    Leaves (fun x => A x ∧ B x) p := by
  induction p with
  | ret => exact ⟨a, b⟩
  | draw _ _ ih => exact fun x => ih x (a x) (b x)
  | ask _ _ ih => exact fun x => ih x (a x) (b x)

/-! ## How the seats move -/
/-- After an order to i, whose step leaves a seat that meets S. -/
def Ordered (h : Party) (k : Wire.Desk Λ) (i : Party) (S : Option Keygen.Links.Message → Seat Λ → Prop)
    (r : Option Keygen.Links.Message × Wire.Desk Λ) : Prop :=
  r.2.fallen = k.fallen ∧ (∀ j, j ≠ i → r.2.seats j = k.seats j) ∧ (r.2.seats i).me = (k.seats i).me ∧
    (i ≠ h → S r.1 (r.2.seats i) ∨ r.1 = none ∧ r.2.seats i = { k.seats i with round := 0 })
theorem tail_leaves (k : Wire.Desk Λ) (i o u y) {S} (z : Wire.Hide.Result Λ × Wire.Vault Λ) (s : S z.1.1 z.1.2.2) (me : z.1.2.2.me = (k.seats i).me) :
    Leaves (Ordered h k i S) (simTail T N h F e k i o u y (Wire.Hide.settle N h k i o z)) := by
  obtain ⟨⟨m, p, b⟩, w⟩ := z
  have put (x : Seat Λ) (j) (n : j ≠ i) : update k.seats i x j = k.seats j := update_of_ne n ..
  by_cases bad : m.isSome ∧ ¬ k.Sound N h i o b w
  · rw [Wire.Hide.settle, if_pos bad]
    exact ⟨rfl, put _, (congrArg Seat.me (update_self i { k.seats i with round := 0 } k.seats) :), fun _ => .inr ⟨rfl, update_self ..⟩⟩
  rw [Wire.Hide.settle, if_neg bad]
  have fine (k' : Wire.Desk Λ) (a : k'.fallen = k.fallen) (a' : k'.seats = update k.seats i b) : Ordered h k i S (m, k') :=
    ⟨a, a' ▸ put _, by rw [a', update_self]; exact me, fun _ => .inl (by rw [a', update_self]; exact s)⟩
  rcases m with _ | m
  · exact fine _ rfl rfl
  rcases p with _ | p
  swap
  · exact leaves_ite (fine _ rfl rfl) (leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ => fine _ rfl rfl)
  refine iteInduction (motive := Leaves _) (fun _ => fine _ rfl rfl) fun q => ?_
  obtain rfl := not_not.1 q
  have own (x : Seat Λ) (a : x.me = (k.seats i).me) (m') (k' : Wire.Desk Λ) (f : k'.fallen = k.fallen)
      (a' : k'.seats = update (update k.seats i b) i x) : Ordered i k i S (m', k') :=
    ⟨f, fun j n => by rw [a', update_of_ne n, put _ j n], by rw [a', update_self]; exact a, fun n => absurd rfl n⟩
  unfold Wire.own
  extract_lets jp
  have jp' (x) : Leaves (Ordered i k i S) (jp x) := leaves_seq (leaves_all _) fun m' _ => by
    cases m'
    · exact own { k.seats i with round := 0 } rfl _ _ rfl rfl
    · have last := own { (update k.seats i b i) with draw := ⟨0, 0, 0, 0, 0, 0, 0⟩, points := if (update k.seats i b i).round = 24 then 0 else
        (update k.seats i b i).points } ((congrArg Seat.me (update_self i b k.seats)).trans me)
      exact leaves_ite (leaves_seq (leaves_all _) fun _ _ => last _ _ rfl rfl) (last _ _ rfl rfl)
  exact leaves_ite (leaves_seq (leaves_all _) fun _ _ => jp' _) (jp' _)
theorem ordered_leaves (k : Wire.Desk Λ) (i o) {S} (s : i ≠ h → Leaves (fun y => S y.1 y.2.2) ((k.seats i).step T N loads o)) :
    Leaves (Ordered h k i S) (Wire.ordered T N h loads F k e i o) := by
  rw [ordered_eq]
  by_cases q : i = h
  · subst q
    refine leaves_seq (leaves_all _) fun u _ => leaves_ite ⟨rfl, fun j n => update_of_ne n ..,
      (congrArg Seat.me (update_self i { k.seats i with round := 0 } k.seats) :),
      fun n => absurd rfl n⟩ (leaves_seq (leaves_all _) fun y _ => ?_)
    refine leaves_mono (A := Ordered i k i fun _ _ => True) ?_ fun r a => ⟨a.1, a.2.1, a.2.2.1, fun n => absurd rfl n⟩
    rw [Wire.Desk.step, bind_map_left]
    refine leaves_seq (P := fun z => z.1.2.2.me = (k.seats i).me) (leaves_serve (P := fun z : Wire.Hide.Result Λ => z.2.2.me = (k.seats i).me) ?_ _ _)
      fun z a => tail_leaves k i o u y z trivial a
    generalize hb : (if i = i ∧ (k.seats i).round = 28 then { k.seats i with points := y } else k.seats i : Seat Λ) = b
    have me : b.me = (k.seats i).me := by subst hb; split <;> rfl
    rcases step_moves (T := T) (N := N) (loads := loads) b o with v | ⟨-, v⟩
    exacts [v ▸ me, leaves_mono v fun _ a => a.1.trans me]
  rw [Wire.Hide.early_other k i o q, pure_bind, if_neg nofun]
  refine leaves_seq (leaves_all _) fun y _ => ?_
  rw [if_neg fun a => q a.1, Wire.Desk.step, bind_map_left]
  have me : Leaves (fun z => z.2.2.me = (k.seats i).me) ((k.seats i).step T N loads o) := by
    rcases step_moves (T := T) (N := N) (loads := loads) (k.seats i) o with v | ⟨-, v⟩
    exacts [v ▸ rfl, leaves_mono v fun _ a => a.1]
  exact leaves_seq (P := fun z => S z.1.1 z.1.2.2 ∧ z.1.2.2.me = (k.seats i).me)
    (leaves_serve (P := fun z : Wire.Hide.Result Λ => S z.1 z.2.2 ∧ z.2.2.me = (k.seats i).me) (leaves_and (s q) me) _ _) fun z a => tail_leaves k i o none y z a.1 a.2
/-- A seat stays at its round, or it stops (round 0), or from round 21 on it moves on by one round. -/
def Next (a b : Seat Λ) : Prop := b.round = a.round ∨ b.round = 0 ∨ 21 ≤ a.round ∧ b.round = a.round + 1
/-- The desk after any call. -/
def Moved (h : Party) (x : Asked Λ T N F) (k k' : Wire.Desk Λ) : Prop := k.fallen ⊆ k'.fallen ∧ (∀ j, (k'.seats j).me = (k.seats j).me) ∧
  ∀ j, j ≠ h → Next (k.seats j) (k'.seats j) ∧ ((∀ o, x ≠ .inl (.order j o)) → (k'.seats j).draw = (k.seats j).draw ∧
    ((k'.seats j).round = (k.seats j).round ∨ (k.seats j).round = 21 ∧ (k'.seats j).round = 22))
theorem Moved.same {x : Asked Λ T N F} {k k' : Wire.Desk Λ} (a : k'.fallen = k.fallen) (b : k'.seats = k.seats) : Moved h x k k' :=
  ⟨a.ge, fun _ => b ▸ rfl, fun _ _ => b ▸ ⟨.inl rfl, fun _ => ⟨rfl, .inl rfl⟩⟩⟩
theorem serving_moves (x) (k : Wire.Desk Λ) : Leaves (fun r => Moved h x k r.2) (Wire.serving Λ T N h loads F e false x k) := by
  have put {j} (b : Seat Λ) (k' : Wire.Desk Λ) (f : k.fallen ⊆ k'.fallen) (s : k'.seats = update k.seats j b) (me : b.me = (k.seats j).me)
      (r : j ≠ h → b.draw = (k.seats j).draw ∧ (b.round = (k.seats j).round ∨ (k.seats j).round = 21 ∧ b.round = 22)) : Moved h x k k' := by
    refine ⟨f, fun i => ?_, fun i n => ?_⟩ <;> rw [s] <;> by_cases q : i = j
    · subst q; rw [update_self]; exact me
    · rw [update_of_ne q]
    · subst q; rw [update_self]; exact ⟨(r n).2.elim .inl fun a => .inr (.inr ⟨a.1.ge, by omega⟩), fun _ => r n⟩
    · rw [update_of_ne q]; exact ⟨.inl rfl, fun _ => ⟨rfl, .inl rfl⟩⟩
  rcases x with (x | z | x | ⟨i, o⟩ | j | z | ⟨j, x⟩) | σ <;> rw [Wire.serving]
  iterate 3 exact leaves_map (leaves_all _) fun _ _ => .same rfl rfl
  · refine leaves_ite (.same rfl rfl) (leaves_mono (ordered_leaves (S := fun _ b => Next (k.seats i) b) k i o fun _ => ?_)
      fun r ⟨f, other, me, own⟩ => ⟨f.ge, fun j => ?_, fun j n => ?_⟩)
    · rcases step_moves (T := T) (N := N) (loads := loads) (k.seats i) o with v | ⟨r, v⟩
      exacts [v ▸ .inl rfl, leaves_mono v fun _ a => .inr (a.2.imp_right fun b => ⟨by omega, b⟩)]
    · by_cases q : j = i
      exacts [q ▸ me, by rw [other j q]]
    · by_cases q : j = i
      · subst q; exact ⟨(own n).elim id fun a => .inr (.inl (by rw [a.2])), fun a => absurd rfl (a o)⟩
      · rw [other j q]; exact ⟨.inl rfl, fun _ => ⟨rfl, .inl rfl⟩⟩
  · refine leaves_ite (.same rfl rfl) (leaves_seq (leaves_all _) fun u _ => ?_)
    cases u
    · exact .same rfl rfl
    · exact leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ =>
        put _ _ (subset_insert ..) rfl rfl fun _ => ⟨rfl, .inl rfl⟩
  · exact leaves_ite (leaves_map (leaves_all _) fun _ _ => .same rfl rfl) (.same rfl rfl)
  · show Moved h _ k _
    by_cases q : ¬ false = true ∧ j ∈ honest N k.fallen ∧ j ≠ h ∧ (k.seats j).round = 21
    exacts [put _ _ subset_rfl (if_pos q) rfl fun _ => ⟨rfl, .inr ⟨q.2.2.2, rfl⟩⟩, .same rfl (if_neg q)]
  · refine leaves_ite (.same rfl rfl) ?_
    rw [if_pos nofun]
    exact leaves_map (leaves_all _) fun _ _ => put _ _ subset_rfl rfl rfl fun n => absurd rfl n
/-- The order that makes party i read its coins moves it on. -/
def Reads (a : Seat Λ) (n : ℕ) : Order Λ → Prop
  | .begin .. => n = 22 ∧ a.round = 22 | .reply (.opened ..) .. => n = 23 ∧ a.round = 23 | _ => False
theorem reads_moves {a : Seat Λ} {n o} (r : Reads a n o) : Leaves (fun y => y.2.2.round = 0 ∨ y.2.2.round = n + 1) (a.step T N loads o) := by
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _, _, _⟩ <;> try exact r.elim
  · rw [Seat.step, if_neg (not_not.2 r.2), r.1]
    refine leaves_seq (leaves_all _) fun _ _ => leaves_ite (leaves_seq (leaves_all _) fun _ _ => ?_) ?_ <;>
      exact leaves_map (Wire.Hide.speak_leaves _ 23) fun _ b => .inr b.2.1
  · rw [step_some _ _ (by rw [r.2]; rfl), r.1]
    refine leaves_seq (leaves_all _) fun _ _ => leaves_ite (.inl rfl) (leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ =>
      leaves_ite (.inl rfl) ?_)
    rw [if_neg (by rw [r.2]; omega)]
    exact leaves_map (Wire.Hide.speak_leaves _ _) fun _ b => .inr (by rw [← r.2]; exact b.2.1)

/-! ## Cells that are still empty -/
/-- The cells of coins that an honest party other than h may still read first. -/
def Pending (h : Party) (k : Wire.Desk Λ) : Λ.Drawn Λ.Hist → Prop
  | .masks _ j => j ≠ h ∧ j ∉ k.fallen ∧ 21 ≤ (k.seats j).round ∧ (k.seats j).round ≤ 22
  | .errors _ j _ => j ≠ h ∧ j ∉ k.fallen ∧ 21 ≤ (k.seats j).round ∧ (k.seats j).round ≤ 23
  | _ => False
theorem Pending.back {x : Asked Λ T N F} {k k' : Wire.Desk Λ} (m : Moved h x k k') {d} (p : Pending h k' d) : Pending h k d := by
  rcases d with _ | _ | _ | _ <;> first
    | exact p.elim
    | exact ⟨p.1, fun a => p.2.1 (m.1 a), by have := (m.2.2 _ p.1).1; have := p.2.2; unfold Next at *; omega⟩
theorem near_mono {Q α : Type} {R : Q → Type} {G G' : Q → Prop} {p : Prog Q R α} (a : Calm G p) (l : ∀ x, G x → G' x) : Calm G' p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun x => ih x (a x)
  | ask x _ ih => exact ⟨l x a.1, fun r => ih r (a.2 r)⟩
def Owner (j : Party) : Λ.Drawn Λ.Hist → Prop | .masks _ i | .errors _ i _ => i = j | _ => False
theorem not_own {k : Wire.Desk Λ} {d} (p : Pending h k d) : ¬ Owner h d := by
  rcases d with _ | _ | _ | _ <;> first | exact p.1 | exact id
theorem skips_of {a : Seat Λ} {z j d} (due : Due a z) (me : a.me = j) (n : ¬ Owner j d) : Skips (· = d) z := by
  rcases z with _ | z
  · trivial
  cases z <;> try trivial
  all_goals rintro rfl; exact n (due.1.trans me)
/-- A cell that is pending after a call was not touched by it. -/
theorem pending_kept (x) {k : Wire.Desk Λ} (me : ∀ j, (k.seats j).me = j) (s) :
    ∀ r ∈ (lawWith (both T N h F c) (Wire.serving Λ T N h loads F e false x k) s).support, ∀ d, Pending h r.1.2 d → r.2.1 (coin d) = s.1 (coin d) := by
  intro r hr d p
  have moved := lawWith_leaves (serving_moves x k) s r hr
  have before := p.back moved
  have taped : Taped (· = d) := by constructor <;> (intros; rintro rfl; exact p)
  have go (a : Calm (Avoids (· = d)) (Wire.serving Λ T N h loads F e false x k)) := avoids_law a s r hr d rfl
  rcases x with (x | z | x | ⟨i, o⟩ | j | z | ⟨j, x⟩) | σ
  · exact go (calm_map _ (calm_ite (Near.call trivial) trivial))
  · exact go (calm_map _ (Near.call trivial))
  · exact go (calm_map _ (Near.call trivial))
  · by_cases hi : i ∉ honest N k.fallen
    · exact go (by rw [Wire.serving, if_pos hi]; trivial)
    rw [Wire.serving, if_neg hi] at hr
    rcases step_moves (T := T) (N := N) (loads := loads) (k.seats i) o with v | ⟨low, v⟩
    · refine avoids_law (avoids_ordered taped k i o fun y => ?_) s r hr d rfl
      split_ifs with q
      · exact near_mono (due_step _ o) fun z a => skips_of (j := h) a (q.1 ▸ me i) fun b => not_own before b
      · rw [v]; trivial
    by_cases q : i = h
    · refine avoids_law (avoids_ordered taped k i o fun y => near_mono (due_step _ o) fun z a => skips_of (j := h) a ?_ fun b => not_own before b) s r hr d rfl
      split_ifs <;> exact q ▸ me i
    have after := (lawWith_leaves (ordered_leaves (S := fun _ b => b.round = 0 ∨ b.round = (k.seats i).round + 1) k i o
      fun _ => leaves_mono v fun _ a => a.2) s r hr).2.2.2 q
    have round : (r.1.2.seats i).round = 0 ∨ (r.1.2.seats i).round = (k.seats i).round + 1 := after.elim id fun a => .inl (by rw [a.2])
    refine avoids_law (avoids_ordered taped k i o fun y => ?_) s r hr d rfl
    rw [if_neg fun a => q a.1]
    refine near_mono (due_step _ o) fun z a => ?_
    rcases z with _ | z
    · trivial
    cases z <;> try trivial
    all_goals
      rintro rfl
      obtain ⟨a, a'⟩ := a
      rw [me] at a; subst a
      have := p.2.2; omega
  · refine go (calm_ite trivial (Near.seq (Near.call trivial) fun u => ?_))
    cases u; exacts [trivial, Near.seq (Near.call trivial) fun _ => Near.seq (avoids_shows taped ..) fun _ => trivial]
  · refine go (Near.ite (fun a => calm_map _ (Near.call ?_)) fun _ => trivial)
    rcases z with z | z
    · trivial
    rintro rfl
    rcases z with _ | _ | _ | _ <;> first | exact before.2.1 a | exact before
  · exact go trivial
  · exact go (calm_ite trivial (calm_ite (calm_map _ (Near.call trivial)) fun _ => ⟨trivial, fun _ => trivial⟩))

/-! ## The run -/
abbrev Kept := Party → Coins × Coins
/-- The value y in the place of the coins of party i for round n + 1. -/
def put (i : Party) (n : ℕ) (y : Coins) (ω : Kept) : Kept := update ω i (if n = 22 then (y, (ω i).2) else ((ω i).1, y))
theorem mean_put (i n) (φ : Kept → ℝ≥0∞) : mean (unif _) φ = mean (unif Coins) fun y => mean (unif _) fun ω => φ (put i n y ω) := by
  let f : Coins × Kept → Coins × Kept := fun p => (if n = 22 then (p.2 i).1 else (p.2 i).2, put i n p.1 p.2)
  have hf : Involutive f := fun p => by by_cases q : n = 22 <;> simp [f, put, q]
  refine .symm ((mean_unif_prod fun p : Coins × Kept => φ (hf.toPerm f p).2).symm.trans ?_)
  rw [mean_unif_equiv (hf.toPerm f) fun p => φ p.2, mean_unif_prod]
  dsimp only
  exact mean_const _ _
/-- The cell that the order o makes the party at a read. -/
def cellOf (i : Party) (a : Seat Λ) : Order Λ → Λ.Drawn Λ.Hist
  | .begin s .. => .masks s i
  | .reply p .. => .errors a.hist.1 i (a.hist.1, .inr p :: a.hist.2)
/-- The layer writes nothing, or it writes one cell that is pending. -/
theorem writing_cases (x : Asked Λ T N F) (k : Wire.Desk Λ) : (∀ ω, writing T N h loads F e (fitted ω) x k = Wire.serving Λ T N h loads F e false x k) ∨
    ∃ i o n, x = .inl (.order i o) ∧ i ∈ honest N k.fallen ∧ i ≠ h ∧ Reads (k.seats i) n o ∧ Pending h k (cellOf i (k.seats i) o) ∧ ∀ ω,
      writing T N h loads F e (fitted ω) x k = note (.write (coin (cellOf i (k.seats i) o)) (if n = 22 then (ω i).1 else (ω i).2 : Coins)) >>=
        fun _ => Wire.serving Λ T N h loads F e false x k := by
  rcases x with (x | z | x | ⟨i, o⟩ | j | z | ⟨j, x⟩) | σ <;> try exact .inl fun _ => rfl
  by_cases q : i ∈ honest N k.fallen ∧ i ≠ h
  swap; · exact .inl fun ω => by simp only [writing, if_neg q]
  have out := (mem_honest.1 q.1).2
  rcases o with ⟨s, a, b, d⟩ | ⟨_ | _ | _ | _ | _ | _ | _ | _, a, b⟩ <;> try exact .inl fun ω => by simp only [writing, if_pos q, primed]; rfl
  · by_cases r : (k.seats i).round = 22
    · exact .inr ⟨i, _, 22, rfl, q.1, q.2, ⟨rfl, r⟩, ⟨q.2, out, by omega⟩, fun ω => by simp only [writing, if_pos q, primed, if_pos r]; rfl⟩
    · exact .inl fun ω => by simp only [writing, if_pos q, primed, if_neg r]; rfl
  · by_cases r : (k.seats i).round = 23
    · exact .inr ⟨i, _, 23, rfl, q.1, q.2, ⟨rfl, r⟩, ⟨q.2, out, by omega⟩, fun ω => by simp only [writing, if_pos q, primed, if_pos r]; rfl⟩
    · exact .inl fun ω => by simp only [writing, if_pos q, primed, if_neg r]; rfl
theorem Reads.round {a : Seat Λ} {n o} (r : Reads a n o) : a.round = n ∧ (n = 22 ∨ n = 23) := by
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _, _, _⟩ <;> first | exact r.elim | (have := r.1; have := r.2; omega)
/-- After such an order the party has passed the round. -/
theorem reads_serving {k : Wire.Desk Λ} {i o n} (hi : i ∈ honest N k.fallen) (q : i ≠ h) (r : Reads (k.seats i) n o) :
    Leaves (fun y => (y.2.seats i).round = 0 ∨ n < (y.2.seats i).round) (Wire.serving Λ T N h loads F e false (.inl (.order i o)) k) := by
  rw [Wire.serving, if_neg (not_not.2 hi)]
  exact leaves_mono (ordered_leaves (S := fun _ b => b.round = 0 ∨ b.round = n + 1) k i o fun _ => reads_moves r) fun y a =>
    (a.2.2.2 q).elim (fun b => by omega) fun b => .inl (by rw [b.2])
theorem writing_moves (ω x) (k : Wire.Desk Λ) : Leaves (fun r => Moved h x k r.2) (writing T N h loads F e (fitted ω) x k) := by
  rcases writing_cases (h := h) (loads := loads) (e := e) x k with a | ⟨i, o, n, -, -, -, -, -, a⟩ <;> rw [a]
  exacts [serving_moves x k, fun _ => serving_moves x k]
abbrev State (Λ : Tools) (T N : ℕ) (F : Primitives E) := Wire.Desk Λ × Notes Λ × Lone T N F
variable (h c) in
def onward (L : Layer T N F Λ) (p : Prog (Asked Λ T N F) Asked.Ans (Forgery types)) (s : State Λ T N F) : ℝ≥0∞ :=
  mean (lawWith (under (both T N h F c) L) p s) fun r => verdict T N h F c r.1 r.2.1.fallen r.2.2.2
theorem onward_ask (L : Layer T N F Λ) (x f) (s : State Λ T N F) : onward h c L (.ask x f) s =
    mean (lawWith (both T N h F c) (L x s.1) s.2) fun r => onward h c L (f r.1.1) (r.1.2, r.2) := by
  simp only [onward, lawWith, mean_bind, under, mean_map]
/-- Coins of a round that the party has passed are not read again. -/
theorem onward_put {i n} (q : i ≠ h) (l : n = 22 ∨ n = 23) (y ω p) {s : State Λ T N F} (past : (s.1.seats i).round = 0 ∨ n < (s.1.seats i).round) :
    onward h c (writing T N h loads F e (fitted (put i n y ω))) p s = onward h c (writing T N h loads F e (fitted ω)) p s := by
  refine congrArg (mean · _) (lawWith_congr (Inv := fun s : State Λ T N F => (s.1.seats i).round = 0 ∨ n < (s.1.seats i).round)
    (fun x s past => ?_) (fun x s past r hr => ?_) p past)
  · unfold under
    rcases writing_cases (h := h) (loads := loads) (e := e) x s.1 with a | ⟨j, o, m, -, -, -, r, -, a⟩ <;> rw [a, a]
    by_cases u : j = i
    · subst u
      have := r.round
      rw [put, update_self, if_neg (show ¬ m = 22 by omega), if_neg (show ¬ m = 22 by omega), if_pos (show n = 22 by omega)]
    · rw [put, update_of_ne u]
  · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have := ((lawWith_leaves (writing_moves _ x s.1) _ v hv).2.2 i q).1
    unfold Next at this; dsimp only; omega
def Blank (h : Party) (k : Wire.Desk Λ) (t : Notes Λ) : Prop := (∀ j, (k.seats j).me = j) ∧ ∀ d, Pending h k d → t (coin d) = none
theorem run_le (p : Prog (Asked Λ T N F) Asked.Ans (Forgery types)) (s : State Λ T N F) (b : Blank h s.1 s.2.1) :
    onward h c (Wire.serving Λ T N h loads F e false) p s ≤ mean (unif _) fun ω => onward h c (writing T N h loads F e (fitted ω)) p s := by
  induction p generalizing s with
  | ret a => simp only [onward, lawWith, mean_pure, mean_const, le_refl]
  | draw l f ih =>
    simp only [onward, lawWith, mean_bind]; rw [mean_comm]; exact mean_mono _ fun a _ => ih a s b
  | ask x f ih =>
    obtain ⟨k, t, u⟩ := s
    have keeps {t'} {r} (hr : r ∈ (lawWith (both T N h F c) (Wire.serving Λ T N h loads F e false x k) (t', u)).support)
        (same : ∀ d, Pending h r.1.2 d → t' (coin d) = t (coin d)) : Blank h r.1.2 r.2.1 := by
      have m := lawWith_leaves (serving_moves x k) _ r hr
      exact ⟨fun j => (m.2.1 j).trans (b.1 j), fun d a => (pending_kept x b.1 _ r hr d a).trans ((same d a).trans (b.2 d (a.back m)))⟩
    rcases writing_cases (h := h) (loads := loads) (e := e) x k with a | ⟨i, o, n, rfl, hi, q, r, due, a⟩
    · simp only [onward_ask, a]
      rw [mean_comm]
      exact mean_mono _ fun r hr => ih r.1.1 (r.1.2, r.2) (keeps hr fun _ _ => rfl)
    have early := touch (h := h) (c := c) (cellOf i (k.seats i) o) ((Prog.ask (.inl (.order i o)) f).serve (Wire.serving Λ T N h loads F e false) k)
      (fun r u => verdict T N h F c r.1 r.2.fallen u) t u (b.2 _ due)
    simp only [mean_lawWith_serve] at early
    refine (le_of_eq early).trans ?_
    rw [mean_put i n]
    refine mean_mono _ fun y _ => ?_
    refine (onward_ask ..).trans_le ?_
    simp only [onward_ask, a, mean_lawWith_seq, note, lawWith_call, both_write, mean_pure]
    have value (ω) : (if n = 22 then (put i n y ω i).1 else (put i n y ω i).2) = y := by rw [put, update_self]; split_ifs <;> rfl
    simp only [value]
    rw [mean_comm]
    refine mean_mono _ fun z hz => ?_
    have past := lawWith_leaves (reads_serving hi q r) _ z hz
    refine (ih z.1.1 (z.1.2, z.2) (keeps hz fun d pend => update_of_ne (fun g => ?_) ..)).trans_eq
      (mean_congr _ fun ω _ => (onward_put q r.round.2 y ω _ past).symm)
    obtain rfl : d = cellOf i (k.seats i) o := Sum.inr.inj (Sum.inr.inj g)
    rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _, _, _⟩ <;> first | exact r.elim | (have := pend.2.2; have := r.1; omega)
theorem writes : Writes := fun _ _ _ _ _ _ _ _ A _ _ _ => run_le (A ()) _ ⟨fun _ => rfl, fun _ _ => rfl⟩
end Graupel.Adaptive.Keygen.RoundsBack.Prime
