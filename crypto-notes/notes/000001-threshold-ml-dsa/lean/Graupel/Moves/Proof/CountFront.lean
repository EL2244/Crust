import Graupel.Moves.Proof.CountPlay
import Graupel.Moves.Proof.Plan
import Graupel.Adaptive.Keys.Proof.Counts
/-! # Across resharing under adaptive corruption: the calls below the layer front -/
noncomputable section
namespace Graupel.Reshare.Moves.Count
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Proof
open Graupel.Proof.Whole (sided costs_call costs_map costs_then costs_add costs_le costs_ite costs_elim costs_each costs_via costs_serve costs_drawn)
open Graupel.Falls (Spent costs_of_two costs_forM)
open Graupel.Adaptive.After (rate)
open Graupel.Reshare.Moves.Wide (Both Content)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT α β : Type} {d g n : ℕ}

/-! ## The parties' public work -/
/-- A request that answers an oracle call weighs d, and another request g. -/
def wage (d g : ℕ) (x : Both E L) : ℕ := if x.isOra then d else g
def chore (d g : ℕ) : Chore E L CT → ℕ
  | .own x => toll d d (3 * d) (fun _ => 3 * d) x | .below x => wage d g x | .touch .. => g | .known .. => d
abbrev Priced (d g : ℕ) (p : Chores E L CT α) (n : ℕ) : Prop := Whole.Costs (chore d g) p n
theorem priced_wide (x : Wide.Call E L) (h : wage d g (.inl x) = g := by rfl) : Priced (CT := CT) d g (wide x) g := costs_call _ h.le
theorem priced_hand (x : Deal.Call L) (h : wage (E := E) d g (.inr x) = g := by rfl) : Priced (E := E) (CT := CT) d g (hand x) g := costs_call _ h.le
theorem priced_touch (j x) : Priced (E := E) (L := L) (CT := CT) d g (touch j x) g := costs_call _ le_rfl
theorem priced_own {p : Reshare.Steps E L CT α} (h : Tolled d d (3 * d) (fun _ => 3 * d) p n) : Priced d g (own p) n :=
  costs_via (fun _ => costs_call _ le_rfl) h
theorem priced_parties (S : Finset Party) {f : Party → Chores E L CT Unit} (h : ∀ k, Priced d g (f k) n) : Priced d g (S.sort.forM f) (128 * n) :=
  (costs_forM h _).mono (Nat.mul_le_mul_right _ (by simpa using card_le_univ S))
theorem priced_pads (j S k x) : Priced (E := E) (L := L) (CT := CT) d g (pads j S k x) (128 * g) := priced_parties _ fun _ => priced_touch ..
theorem priced_both (a b : Party) {f : Party → Chores E L CT Unit} (h : ∀ k, Priced d g (f k) g) : Priced d g ([a, b].forM f) (2 * g) :=
  costs_forM h [a, b]
theorem priced_known (p : Party → Prop) (r me) (k : Party → Number) (rid) (pad : Party → Bool) : Priced (E := E) (L := L) (CT := CT) d g
    (each 128 fun i => if p i then call (Chore.known r me (k i) rid (pad i)) else pure none) (128 * d) :=
  costs_each fun _ => costs_ite (fun _ => costs_call _ le_rfl) trivial
theorem priced_along {γ : Type} {l : ByAttempt β} {f : Attempt → β → Chores E L CT (Option γ)} (h : ∀ a v, Priced d g (f a v) n) :
    Priced d g (along l f) (56 * n) := costs_each fun _ => costs_elim trivial (h _)
theorem priced_tidy (W : Content E L) : Priced (CT := CT) d g (tidy W) (7224 * g) := by
  have a : W.I.sort.length ≤ 56 := by simpa using card_le_univ W.I
  refine costs_le (costs_forM (fun _ => priced_wide _) _) (fun _ => costs_forM (fun _ => priced_parties _ fun _ => priced_wide _) _) ?_
  have := Nat.mul_le_mul_right g a; have := Nat.mul_le_mul_right (128 * g) a
  omega
theorem priced_thin (P c s u r x string) : Priced d g (thin (E := E) (L := L) (CT := CT) P c s u r x string) (16384 * g) := by
  unfold thin; dsimp only
  repeat' first
    | exact trivial
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | with_reducible refine costs_elim ?_ fun _ => ?_
    | (with_reducible first | apply costs_next | apply costs_then
       · first
         | exact priced_wide _ | exact costs_map (priced_wide _) | exact priced_tidy _ | exact priced_touch ..
         | exact priced_parties _ fun _ => priced_both _ _ fun _ => priced_touch ..
         | exact priced_along fun _ _ => costs_map (priced_wide _)
         | exact priced_along fun _ _ => costs_add (priced_pads ..) fun _ => costs_map (priced_wide _)
         | exact priced_along fun _ _ => costs_add (priced_pads ..) fun _ => priced_wide _
         | exact priced_along fun _ _ => costs_add (priced_pads ..) fun _ => costs_add (priced_pads ..) fun _ => priced_wide _
       · omega
       try intro _)
    | split
theorem priced_lean (c : Core E L) (r) (x : Msg CT) : Priced d g (lean c r x) (4096 * d + 2 * g) := by
  unfold lean; dsimp only
  repeat' first
    | exact trivial
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | exact (priced_own (tolled_advance ..)).mono (by omega)
    | (with_reducible first | apply costs_next | apply costs_then
       · first
         | exact priced_hand _ | exact priced_own (tolled_heard ..) | exact priced_own (tolled_tags ..) | exact priced_own (tolled_keys _)
         | exact priced_own (tolled_advance ..) | exact priced_known ..
       · omega
       try intro _)
    | split
variable (F : Prims E L kem.CT)
theorem priced_slim (c f u r x string) : Priced d g (slim F c f u r x string) (27000 * d + 16384 * g) := by
  have plain : Priced d g ((fun y => (y.1, y.2, u)) <$> own (fed string (c.step r x))) (27000 * d + 16384 * g) :=
    costs_then (priced_own (tolled_all ..)) (by omega)
  unfold slim; dsimp only; split
  exacts [costs_ite (fun _ => costs_then (priced_thin ..) (by omega)) plain, costs_ite (fun _ => costs_then (priced_lean ..) (by omega)) plain, plain]
/-- The requests that a corruption in committee c makes on attempts and views. -/
def load (u : Notes E L) (c : L.Place) : ℕ := 5 * (u.tries.filter (·.2.1.t.c = c)).length + 7224 * (u.views.filter (·.t.c = c)).length
theorem priced_falling (u : Notes E L) (s) (past : Past L kem) : Priced d g (falling u s past) (2 * g + g * (past.length + load u s.1)) := by
  refine costs_le (costs_map (priced_wide _)) (fun _ => costs_add (costs_forM (fun _ => priced_wide _) _) fun _ =>
    costs_add (costs_forM (fun _ => priced_wide _) _) fun _ => costs_add (costs_forM priced_tidy _) fun _ =>
    costs_add (costs_forM (fun _ => costs_forM (fun _ => priced_wide _) _) _) fun _ => costs_add (m := 0) (priced_wide _) fun _ => costs_pure)
    (le_of_eq (by simp only [load, List.length_cons, List.length_nil]; ring))
/-- A step adds attempts or a view in one committee. -/
def Grows (u u' : Notes E L) : Prop := ∃ c', ∀ c, load u' c ≤ load u c + if c = c' then 7224 else 0
theorem grows_thin (P c s u r x string) : Leaves (fun y => Grows u y.2.2) (thin (E := E) (L := L) (CT := CT) P c s u r x string) := by
  have same : Grows u u := ⟨0, fun _ => Nat.le_add_right ..⟩
  have tries (f j B) : Grows u { u with fixed := f, tries := (List.finRange 56).map (j, B, ·) ++ u.tries } := ⟨B.t.c, fun c => by
    by_cases e : c = B.t.c <;> simp [load, List.filter_map, e, Ne.symm, Function.comp_def]; omega⟩
  have views (W) : Grows u { u with views := W :: u.views } := ⟨W.t.c, fun c => by
    by_cases e : c = W.t.c <;> simp [load, e, Ne.symm]; omega⟩
  have ite {b : Prop} [Decidable b] {p p' : Chores E L CT (Output × State E × Notes E L)} {P} (h : Leaves P p) (h' : Leaves P p') :
      Leaves P (if b then p else p') := by split_ifs <;> assumption
  have elim {b : Option (Wide.Fixed E L)} {p : Chores E L CT (Output × State E × Notes E L)} {f P} (h : Leaves P p) (h' : ∀ B, Leaves P (f B)) :
      Leaves P (b.elim p f) := by cases b; exacts [h, h' _]
  unfold thin; dsimp only
  repeat' first
    | exact same
    | exact tries ..
    | exact views _
    | with_reducible refine ite ?_ ?_
    | with_reducible refine elim ?_ fun _ => ?_
    | with_reducible refine leaves_bind (leaves_true _) fun _ _ => ?_
    | exact leaves_map _ fun _ => same
    | exact leaves_map _ fun y => by cases y <;> exact same
    | split
theorem grows_slim (c f u r x string) : Leaves (fun y => Grows u y.2.2) (slim F c f u r x string) := by
  have same : Grows u u := ⟨0, fun _ => Nat.le_add_right ..⟩
  unfold slim; dsimp only; split <;> (try split_ifs) <;>
    first | exact leaves_map _ fun _ => same | exact leaves_bind (grows_thin ..) fun _ => id

/-! ## The stores and the chores -/
abbrev Paid (d g : ℕ) (p : Lower E L kem α) (n : ℕ) : Prop := Whole.Costs (sided (wage d g) 0) p n
theorem paid_secret (v : Vault L kem) (h k x) : Paid (E := E) d g (relayed.secret v h k x) d := by
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rcases x with _ | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ <;> first
    | exact costs_call _ (Nat.zero_le _) | exact costs_ite (fun _ => costs_call _ le_rfl) (costs_call _ (Nat.zero_le _))
theorem paid_ask (v : Vault L kem) (k x) : Paid (E := E) d g (v.ask relayed k x) d :=
  costs_map (costs_elim (costs_call _ (Nat.zero_le _)) fun _ => paid_secret ..)
theorem paid_read (v : Vault L kem) (s u k x) {f : Label L kem.CT → Lower E L kem α} (h : ∀ y, Paid d g (f y) d) (known) :
    Paid d g (v.read relayed s u k x f known) d := by
  unfold Vault.read; split
  exacts [costs_ite (fun _ => costs_map (h _)) (costs_map (paid_ask ..)), costs_map (paid_ask ..)]
theorem paid_relay (z : Oracles) : Paid (E := E) (L := L) (kem := kem) d g (relay z) d := by
  rcases z with z | z; exacts [costs_call _ le_rfl, costs_call _ (Nat.zero_le _)]
theorem paid_querying (z v) : Paid (E := E) (L := L) (kem := kem) d g (querying z v) d := by
  rcases z with z | z; exacts [costs_map (paid_relay z), paid_ask ..]
theorem paid_doing (s ek holds x v) : Paid d g (doing F s ek holds x v) (chore d g x) := by
  rcases x with (z | x | x) | x | ⟨j, x⟩ | _
  · exact costs_map (paid_relay z)
  · trivial
  · exact costs_map (costs_serve (w := Need.toll d) (fun
      | .prf .., _ => paid_read _ _ _ _ _ (fun _ => paid_secret ..) _ | .wrap .., _ | .unwrap _, _ => trivial) (costs_store F _ x _) _)
  · exact costs_map (costs_call _ le_rfl)
  · simp only [doing]; split
    exacts [trivial, trivial, costs_le (costs_call (n := 0) _ le_rfl) (fun _ => costs_map (costs_call (n := g) _ le_rfl)) (zero_add _).le]
  · exact paid_read _ _ _ _ _ (fun _ => costs_pure) _

/-! ## The layer -/
/-- What is set aside for corruptions, and the price of a move. -/
def aside (d g : ℕ) (h : Holding F) : ℕ :=
  due (fun s => 27000 * d * (h.past s).length + g * ((h.past s).length + load h.notes s.1)) h.log.Corrupt
def price (d g : ℕ) (x : Move (scheme F)) : ℕ := if x.isOracle then d else 54000 * d + 2 ^ 20 * g
theorem within_fronting (f x h) : Within (sided (wage d g) 0) (fronting F f x h) (aside F d g) (aside F d g h + price F d g x) := by
  have stay {β} (y : β) (n) : Within (sided (wage d g) 0) (pure (y, h) : Lower E L kem _) (aside F d g) (aside F d g h + n) :=
    within_of (c := 0) trivial (show 0 + aside F d g h ≤ _ by omega) (Nat.zero_le _)
  rcases x with z | ⟨i, run, x⟩ | i | _
  · exact within_of (costs_map (paid_querying ..)) (leaves_map _ fun _ => (add_comm ..).le) (Nat.le_add_left ..)
  all_goals show Within _ _ _ (_ + (54000 * d + 2 ^ 20 * g)); simp only [fronting]
  · split_ifs
    swap; · exact stay _ _
    refine within_of (costs_drawn fun s => costs_add (m := 0) (costs_serve (paid_doing F _ _ _) (priced_slim ..) _) fun _ => trivial)
      (leaves_bind (leaves_true _) fun s _ => leaves_bind (Key.leaves_served _ (grows_slim ..) _) fun y ⟨c, u⟩ => ?_) (by omega)
    refine (Nat.add_le_add_left (due_grow (fun s => 27000 * d * (h.past s).length + g * ((h.past s).length + load h.notes s.1))
      (fun j => (27000 * d + g) * (if j = i then 1 else 0) + g * if j.1 = c then 7224 else 0) (corrupt_step ..) fun j => ?_) _).trans ?_
    · have := Nat.mul_le_mul_left g (u j.1)
      simp only [length_update, Nat.mul_add, Nat.add_mul] at this ⊢; omega
    · have e : ∑ j : Seat L, (if j.1 = c then 7224 else 0) = 924672 := by rw [Fintype.sum_prod_type, sum_comm]; simp
      simp only [aside, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true, e]; omega
  · by_cases c : h.log.Corrupt i
    · rw [if_neg (not_not.2 c)]; exact stay _ _
    rw [if_pos c]
    have := due_fall (fun s => 27000 * d * (h.past s).length + g * ((h.past s).length + load h.notes s.1)) c
    refine within_of (c := 2 * g + g * ((h.past i).length + load h.notes i.1) + 27000 * d * (h.past i).length) ?_ ?_ (by simp only [aside]; omega)
    · have last (m v) {f : _ → Lower E L kem (Move.Reply (S := scheme F) (.corrupt i) × Holding F)} (u : ∀ y, Paid d g (f y) 0) :
          Paid d g ((history F m (h.past i)).serve querying v >>= f) (27000 * d * (h.past i).length) :=
        costs_add (m := 0) (costs_serve paid_querying (costs_history F _ _) _) u
      exact costs_ite (fun _ => costs_add (costs_serve (paid_doing F _ _ _) (priced_falling ..) _) fun _ => last _ _ fun _ => trivial)
        (Whole.Costs.mono (by exact last _ _ fun _ => costs_pure) (Nat.le_add_left ..))
    · split_ifs <;> refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_ <;>
        show (_ : ℕ) ≤ _ <;> simp only [aside, corrupt_fall] <;> omega
  · exact within_of (c := 0) trivial (show 0 + aside F d g h ≤ _ by omega) (Nat.zero_le _)
theorem within_widen {D C σ : Type} {p : Lower E L kem (α × σ)} {Φ} (h : Within (sided (wage d g) 0) p Φ n) :
    Within (sided (rate (D := D) (C := C) (wage d g) g) 0) (p.via Adaptive.After.widen) Φ n := fun k m u => by
  have := h k m u
  clear h u
  induction p generalizing m with
  | ret a => exact this
  | draw q f ih => exact fun b hb => ih b m (this b hb)
  | ask x f ih => rcases x with x | z <;> exact ⟨this.1, fun r => ih r _ (this.2 r)⟩
variable {F} {S : Source} {A : Adversary F S} {q M : ℕ} {n : L.Place → ℕ}
attribute [local irreducible] rings in
theorem costs_front (h : Bounded F A q M n) (i) :
    Whole.Costs (rate (wage d g) g) ((front F S).run A i) (3 * d + (d * q + (54000 * d + 2 ^ 20 * g) * M)) := by
  refine costs_staged (w := price F d g) (g := 54000 * d + 2 ^ 20 * g) (aside F d g) (aside F d g)
    (fun _ => within_widen (within_of (c := 0 + (d + (d + (d + 0)))) ?_ ?_ (by omega))) (fun _ _ => within_widen (within_fronting F _ _ _)) ?_
    (fun _ t => within_of (c := g) (costs_map (costs_call _ le_rfl)) (leaves_map _ fun _ => show g + aside F d g t ≤ _ by omega) (by omega))
    (fun _ t => within_of (c := g) ?_ ?_ (by omega)) (fun _ _ => costs_pure)
    (fun i => (costs_of_two (h i).1 (h i).2.1).weaken (by rintro ((_ | _) | _) <;> exact le_rfl) le_rfl) i
  · exact costs_add (costs_via (w := fun _ => 0) (fun e => e.elim) (costs_none _)) fun _ => costs_add (paid_relay _) fun _ =>
      costs_add (paid_relay _) fun _ => costs_add (paid_relay _) fun _ => costs_pure
  · refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
      leaves_bind (leaves_true _) fun _ _ => ?_
    show (_ : ℕ) ≤ _; simp [aside, due, load]; omega
  · rintro (z | _ | i | _) t <;> refine within_widen ?_
    exacts [within_fronting F bare _ _, within_of (c := 0) trivial (show 0 + aside F d g t ≤ _ by omega) (Nat.zero_le _),
      within_fronting F bare _ _, within_fronting F bare _ _]
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact fun _ => show g + aside F d g t ≤ _ by omega
theorem marks_front (x) : (Wide.isOra (E := E) (L := L) S x).toNat ≤ rate (wage 1 0) 0 x ∧ (!Wide.isOra S x).toNat ≤ rate (wage 0 1) 1 x := by
  rcases x with (x | _) | _
  exacts [by simp only [rate, wage, Sum.elim_inl]; cases x.isOra <;> simp, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩]
attribute [local irreducible] Layer.run
theorem calls_front (h : Bounded F A q M n) (i) : Law.Calls (Wide.isOra S) ((front F S).run A i) (q + 2 ^ 16 * M + 3) :=
  Law.calls_mono ((costs_front (d := 1) (g := 0) h i).calls fun x => (marks_front x).1) (by omega)
theorem sends_front (h : Bounded F A q M n) (i) : Law.Calls (!Wide.isOra S ·) ((front F S).run A i) (2 ^ 22 * M) :=
  Law.calls_mono ((costs_front (d := 0) (g := 1) h i).calls fun x => (marks_front x).2) (by omega)
end Count
attribute [local irreducible] Common.Layer.run in
theorem fronted : Fronted := fun _ _ _ _ _ _ _ _ _ _ b => ⟨Count.calls_front b, Count.sends_front b⟩
end Graupel.Reshare.Moves
