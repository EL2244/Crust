import Graupel.Adaptive.Keygen.Proof.RoundsBack.Primes.Writes
/-! # Exact draws in the later rounds: on coins with their own draws, the parties hold these draws already -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Prime
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream honest)
open Graupel.Keygen.Links (Tools Hosting Seat Order Coins Message masks errors used)
open Graupel.Keygen.Links.Trim (Near Calm leaves_seq leaves_all)
open Graupel.Keygen.Links.Counts (step_moves step_some step_none)
open Wire (Spare Notes Vault note guarded)
open Wire.Hide (calm_map calm_ite leaves_map leaves_mono ordered_eq zeros)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {e : Spare}

/-! ## Results under known answers -/
section
variable {Q σ α β : Type} {R : Q → Type} {A : (x : Q) → R x → Prop}
/-- Each result meets P, if each answer meets A. -/
def Sure (A : (x : Q) → R x → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Sure A P (k b)
  | .ask x k => ∀ r, A x r → Sure A P (k r)
theorem Sure.seq {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (a : Sure A P p) (b : ∀ x, P x → Sure A P' (f x)) :
    Sure A P' (p >>= f) := by
  induction p with
  | ret x => exact b x a
  | draw _ _ ih => exact fun x => ih x (a x)
  | ask _ _ ih => exact fun r m => ih r (a r m)
theorem Sure.of {P : α → Prop} {p : Prog Q R α} (a : Leaves P p) : Sure A P p := by
  induction p with
  | ret x => exact a
  | draw _ _ ih => exact fun x => ih x (a x)
  | ask _ _ ih => exact fun r _ => ih r (a r)
theorem Sure.law {P : α → Prop} {H : Hosting R σ} {I : σ → Prop} (step : ∀ x s, I s → ∀ r ∈ (H x s).support, A x r.1 ∧ I r.2)
    {p : Prog Q R α} (a : Sure A P p) {s} (i : I s) : ∀ r ∈ (lawWith H p s).support, P r.1 := by
  induction p generalizing s with
  | ret x => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw _ _ ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (a b) i r hb
  | ask x _ ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih y.1 (a _ (step x s i y hy).1) (step x s i y hy).2 r hb
end

/-! ## The step that reads the coins -/
/-- The cell d holds the coins y. -/
def Gives (h : Party) (d : Λ.Drawn Λ.Hist) (y : Coins) : (x : Called Λ) → Two (Two Oracle.Ans Stream.Ans) (Keygen.Links.Prim.Ans Λ) x → Prop
  | .inr (.masks i s), r => i ≠ h → d = .masks s i → r = y.1
  | .inr (.errors i s), r => i ≠ h → d = .errors s.1 i s → r = y.2.1
  | _, _ => True
/-- The message m and the seat b hold the draws f. -/
def Holds (T : ℕ) (f : Keygen.Whole.Draw) (m : Option Message) (b : Seat Λ) : Prop := b.me.val < T →
  (b.round = 23 → b.draw = { f with e := 0 }) ∧ ∀ m' ∈ m, b.round = 24 → b.draw = f ∧ m'.rows = f.rows b.view.table
theorem exacted_eq {f m} {b : Seat Λ} (a : Holds T f (some m) b) : exacted T f b m = (b, m) := by
  unfold exacted
  split_ifs with q r r'
  · rfl
  · have d := (a (not_le.1 q)).1 r
    have z : used 23 (b.view.share 0 (f.own - b.draw.own) 0 23) = 0 := by
      rw [d, show f.own - Keygen.Whole.Draw.own { f with e := 0 } = 0 from sub_self _]
      simp [used, Keygen.Whole.View.share]
      exact ⟨rfl, funext fun f => by cases f <;> rfl⟩
    rw [z, add_zero, ← d]
  · obtain ⟨d, d'⟩ := (a (not_le.1 q)).2 m rfl r'
    rw [← d', ← d]
  · rfl
theorem speak_draw (a : Seat Λ) {ι} (n : ι ≠ 24) : Leaves (fun r => r.2.draw = a.draw) (a.speak T N ι) := by
  unfold Seat.speak; dsimp only
  split
  · exact absurd rfl n
  all_goals repeat first | exact rfl | refine leaves_seq (leaves_all _) fun _ _ => ?_
theorem reads_holds {a : Seat Λ} {n o} (r : Reads a n o) (q : a.me ≠ h) (ω : Coins × Coins) (before : Holds T (drawn ω) none a) :
    Sure (Gives h (cellOf a.me a o) (if n = 22 then ω.1 else ω.2)) (fun y => Holds T (drawn ω) y.1 y.2.2) (a.step T N loads o) := by
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _, _, _⟩ <;> try exact r.elim
  · rw [Seat.step, if_neg (not_not.2 r.2), if_pos r.1]
    intro _ _
    have go (f) (u : a.me.val < T → f = masks ω.1.1) : Leaves (fun y => Holds T (drawn ω) y.1 y.2.2) ((fun y => (some y.1, none, y.2)) <$>
        Seat.speak T N { a with hist := (‹_›, List.map .inl ‹_›), draw := f } 23 : Keygen.Links.Steps Λ (Option Message × Option Secrets × Seat Λ)) :=
      leaves_map (leaves_and (Wire.Hide.speak_leaves _ 23) (speak_draw _ (by omega))) fun y b lt =>
        ⟨fun _ => b.2.trans (u (b.1.1 ▸ lt)), fun _ _ m => by have := b.1.2.1; dsimp only at m; omega⟩
    show Sure _ _ (ite _ _ _)
    split_ifs with lt
    · exact fun y g => .of (go _ fun _ => congrArg masks (g q rfl))
    · exact .of (go _ fun u => absurd u lt)
  have stop : Holds T (drawn ω) none { a with round := 0 } := fun _ => ⟨nofun, nofun⟩
  rw [step_some _ _ (by rw [r.2]; rfl), if_neg (by rw [r.1]; omega)]
  refine Sure.seq (.of (leaves_all _)) fun _ _ => iteInduction (motive := Sure _ _) (fun _ => stop) fun _ =>
    Sure.seq (.of (leaves_all _)) fun y _ => Sure.seq (.of (leaves_all _)) fun v _ => iteInduction (motive := Sure _ _) (fun _ => stop) fun _ => ?_
  rw [if_neg (by rw [r.2]; omega), r.2]
  unfold Seat.speak
  dsimp only
  split_ifs with lt
  · intro x g
    have d : ({ a.draw with e := errors x } : Keygen.Whole.Draw) = drawn ω := by rw [(before lt).1 r.2, g q rfl]; rfl
    refine .of (leaves_map (leaves_seq (P := (· = x)) rfl fun _ u => u ▸ leaves_seq (leaves_all _) fun _ _ =>
      leaves_seq (leaves_all _) fun _ _ => ?_) fun _ b => b)
    exact fun _ => ⟨nofun, fun _ m _ => by cases m; exact ⟨d, congrArg (Keygen.Whole.Draw.rows · _) d⟩⟩
  · exact fun u => absurd u lt
/-- Other orders send in neither of the two rounds. -/
theorem other_holds {a : Seat Λ} {o} (r : ∀ n, ¬ Reads a n o) {f} (before : Holds T f none a) :
    Leaves (fun y => Holds T f y.1 y.2.2) (a.step T N loads o) := by
  rcases o with _ | ⟨p, s, t⟩
  · rw [Seat.step, if_pos fun u => r 22 ⟨rfl, u⟩]; exact before
  rcases q : a.view.take a.round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rw [step_none _ _ q]; exact before
  have late : 24 ≤ a.round := by
    have low := (Keygen.Whole.Order.take_range q).1
    by_contra u
    obtain v | v : a.round = 22 ∨ a.round = 23 := by omega
    · rw [v] at q; cases p <;> cases q
    · rw [v] at q; cases p <;> first | exact r 23 ⟨rfl, v⟩ | cases q
  rcases step_moves (T := T) (N := N) (loads := loads) a (.reply p s t) with v | ⟨-, v⟩
  exacts [v ▸ before, leaves_mono v fun y b _ => ⟨fun _ => by omega, fun _ _ _ => by omega⟩]

/-! ## The store gives the written coins -/
theorem guarded_gives {d : Λ.Drawn Λ.Hist} {y : Coins} (taped : Taped (· = d)) (C P) (x : Called Λ) (s : Vault Λ × Notes Λ × Lone T N F)
    (i : s.2.1 (coin d) = some y) : ∀ r ∈ (under (both T N h F c) (guarded N h (toSolo T N F) C e P) x s).support,
      Gives h d y x r.1 ∧ r.2.2.1 (coin d) = some y := fun r hr => by
  obtain ⟨w, t, u⟩ := s
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  by_cases skip : Skips (· = d) x
  · refine ⟨?_, (avoids_law (avoids_guarded taped x skip w) _ v hv d rfl).trans i⟩
    rcases x with _ | x
    · trivial
    cases x <;> first | trivial | exact fun _ a => absurd a.symm skip
  rcases x with _ | x
  · exact absurd trivial skip
  cases x <;> try exact absurd trivial skip
  all_goals
    obtain rfl := not_not.1 skip
    simp only [guarded] at hv
    split_ifs at hv with q
    · rw [mem_lawWith_pure.1 hv]; exact ⟨fun n => absurd q n, i⟩
    simp only [Vault.real, Wire.running, serve_call, Keygen.Links.Ring.answer, via_map, lawWith_map] at hv
    simp only [PMF.mem_support_map_iff] at hv
    obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩ := hv
    erw [via_call, lawWith_call, both_read, show t _ = some y from i] at ha
    rw [(PMF.mem_support_pure_iff ..).1 ha]
    exact ⟨fun _ _ => rfl, i⟩
theorem cell_taped {a : Seat Λ} (i o) : Taped (· = cellOf i a o) := by cases o <;> exact ⟨fun _ _ _ _ => nofun, fun _ _ _ => nofun⟩

/-! ## The run -/
def Drawn (T : ℕ) (h : Party) (ω : Kept) (k : Wire.Desk Λ) : Prop :=
  (∀ j, (k.seats j).me = j) ∧ ∀ j, j ≠ h → Holds T (drawn (ω j)) none (k.seats j)
theorem Holds.weaken {f m} {b : Seat Λ} (a : Holds T f m b) : Holds T f none b := fun lt => ⟨(a lt).1, nofun⟩
theorem order_holds {ω : Kept} {k : Wire.Desk Λ} (a : Drawn T h ω k) {i} (q : i ≠ h) (o s) :
    ∀ r ∈ (lawWith (both T N h F c) (writing T N h loads F e (fitted ω) (.inl (.order i o)) k) s).support,
      Holds T (drawn (ω i)) r.1.1 (r.1.2.seats i) := fun r hr => by
  have done {z : Option Message × Wire.Desk Λ} (u : Ordered h k i (Holds T (drawn (ω i))) z) : Holds T (drawn (ω i)) z.1 (z.2.seats i) :=
    (u.2.2.2 q).elim id fun b => by rw [b.1, b.2]; exact fun _ => ⟨nofun, nofun⟩
  by_cases hi : i ∉ honest N k.fallen
  · simp only [writing, if_neg fun b : i ∈ honest N k.fallen ∧ i ≠ h => hi b.1, Wire.serving, if_pos hi] at hr
    rw [mem_lawWith_pure.1 hr]; exact a.2 i q
  by_cases reads : ∃ n, Reads (k.seats i) n o
  swap
  · rcases writing_cases (h := h) (loads := loads) (e := e) (.inl (.order i o)) k with b | ⟨_, _, n, ⟨⟩, -, -, b, -⟩
    · rw [b, Wire.serving, if_neg hi] at hr
      exact done (lawWith_leaves (ordered_leaves k i o fun _ => other_holds (not_exists.1 reads) (a.2 i q)) _ r hr)
    · exact absurd ⟨n, b⟩ reads
  obtain ⟨n, reads⟩ := reads
  have b : writing T N h loads F e (fitted ω) (.inl (.order i o)) k = note (.write (coin (cellOf i (k.seats i) o))
      (if n = 22 then (ω i).1 else (ω i).2 : Coins)) >>= fun _ => Wire.serving Λ T N h loads F e false (.inl (.order i o)) k := by
    have q' : i ∈ honest N k.fallen ∧ i ≠ h := ⟨not_not.1 hi, q⟩
    rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _, _, _⟩ <;> try exact reads.elim
    all_goals obtain ⟨rfl, v⟩ := reads; simp only [writing, if_pos q', primed, if_pos v]; rfl
  rw [b] at hr
  obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
  rw [note, lawWith_call, both_write, PMF.mem_support_pure_iff] at hz
  subst hz
  rw [Wire.serving, if_neg hi, ordered_eq, Wire.Hide.early_other k i o q, pure_bind, if_neg nofun, Wire.Hide.fetch,
    if_neg (by have := reads.round; omega), pure_bind, if_neg fun u => q u.1, Wire.Desk.step, bind_map_left] at hr
  obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
  have sure := reads_holds (T := T) (N := N) (loads := loads) reads (by rw [a.1]; exact q) (ω i) (a.2 i q)
  rw [a.1] at sure
  have m : (z.1.1, z.1.2, z.2) ∈ (lawWith (under (both T N h F c) (guarded N h (toSolo T N F) k.fallen e (zeros 0)))
      ((k.seats i).step T N loads o) (k.vault, update s.1 (coin (cellOf i (k.seats i) o)) (some (if n = 22 then (ω i).1 else (ω i).2 : Coins)),
        s.2)).support := by
    rw [lawWith_serve] at hz; obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz; exact hv
  have got := Sure.law (guarded_gives (cell_taped i o) _ _) sure (by exact update_self (coin (cellOf i (k.seats i) o)) _ s.1) _ m
  have me : z.1.1.2.2.me = (k.seats i).me := by
    rcases step_moves (T := T) (N := N) (loads := loads) (k.seats i) o with v | ⟨-, v⟩
    · rw [v] at m; rw [show z.1.1 = _ from (Prod.mk.inj (mem_lawWith_pure.1 m)).1]
    · exact (lawWith_leaves v _ _ m).1
  exact done (lawWith_leaves (tail_leaves k i o none 0 z.1 got me) _ r hr)
theorem drawn_kept {ω : Kept} {k : Wire.Desk Λ} (a : Drawn T h ω k) (x s) :
    ∀ r ∈ (lawWith (both T N h F c) (writing T N h loads F e (fitted ω) x k) s).support, Drawn T h ω r.1.2 := fun r hr => by
  have m := lawWith_leaves (writing_moves ω x k) s r hr
  refine ⟨fun j => (m.2.1 j).trans (a.1 j), fun j q => ?_⟩
  by_cases u : ∃ o, x = .inl (.order j o)
  · obtain ⟨o, rfl⟩ := u
    exact (order_holds a q o s r hr).weaken
  obtain ⟨d, v⟩ := (m.2.2 j q).2 (not_exists.1 u)
  exact fun lt => ⟨fun b => d.trans ((a.2 j q (m.2.1 j ▸ lt)).1 (by omega)), nofun⟩
theorem taking_eq {ω : Kept} {k : Wire.Desk Λ} (a : Drawn T h ω k) (x s) :
    lawWith (both T N h F c) (taking T N h loads F e (fitted ω) x k) s = lawWith (both T N h F c) (writing T N h loads F e (fitted ω) x k) s := by
  rw [taking, lawWith_seq]
  refine (bind_congr_support _ fun r hr => ?_).trans (PMF.bind_pure _)
  obtain ⟨⟨m, k'⟩, s'⟩ := r
  rcases x with (x | z | x | ⟨i, o⟩ | j | z | ⟨j, x⟩) | σ <;> try rfl
  rcases m with _ | m
  · rfl
  dsimp only
  split_ifs with q
  · rfl
  rw [show (fitted ω i).1 = drawn (ω i) from rfl, exacted_eq (order_holds a q o s _ hr), update_eq_self]; rfl
theorem takes : Takes := fun Λ T N h loads E F c A e ω b _ => by
  refine le_of_eq (congrArg (mean · _) (lawWith_congr (Inv := fun s : State Λ T N F => Drawn T h ω s.1) (fun x s a => ?_) (fun x s a r hr => ?_)
    (A ()) ⟨fun _ => rfl, fun _ _ _ => ⟨nofun, nofun⟩⟩))
  · unfold under; rw [taking_eq a]
  · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact drawn_kept a x s.2 v hv
end Graupel.Adaptive.Keygen.RoundsBack.Prime
