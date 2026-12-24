import Graupel.Turns.Whole.Proof.CountControl
/-! Graupel with tokens: the calls of the layer shares, counted. -/
open Common.Hop Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens
open Classical Finset Function Common
open Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Up (Counts calls_multipliers calls_narrow calls_then steps_of unmarked)
open Common (Layer onBelow Nothing)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (Ends)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Values Look Disks handing blind)
variable {Q α β : Type} {V : Q → Type} {E : Sign.Engine} {S : Up.Setup E} (R : Rosters S) (N : Links S) (C : Caps) {d a w : ℕ}

section
variable {c : Q → Bool} {draw : (x : Draws) → Prog Q V x.Ans} {pad : Input S → Graupel.Party → Prog Q V Pads}
  (hd : ∀ x, Law.Calls c (draw x) 0) (hp : ∀ x j, Law.Calls c (pad x j) 0) (T : Table E) (t : At S)
  (sh : Task → Graupel.Party → S.Share)
include hd hp
theorem count_digits (B) : Law.Calls c (t.digits N T sh draw pad B) 0 :=
  calls_add (n := 0) (m := 0) (Law.calls_map.2 (Law.calls_map.2 (hd _))) fun _ =>
    calls_add (n := 0) (m := 0) (Law.calls_map.2 (hp ..)) fun _ => trivial
theorem count_told (W r o) : Law.Calls c (t.told N T sh draw pad W r o) 0 :=
  calls_add (n := 0) (m := 0) (Law.calls_map.2 (hd _)) fun _ => Law.calls_map.2 (Law.calls_map.2 (hp ..))
theorem count_closed {up : (z : Sign.Top) → Prog Q V (z.Ans E)} (h : ∀ z, Law.Calls c (up z) d) (W r o ls l) :
    Law.Calls c (t.closed N T sh up draw pad W r o ls l) (6 * d) :=
  calls_le (m := 0) (calls_multipliers h ..) (fun _ => calls_add (n := 0) (m := 0) (hd _) fun _ =>
    calls_add (n := 0) (m := 0) (Law.calls_map.2 (hd _)) fun _ => Law.calls_map.2 (Law.calls_map.2 (hp ..))) (by omega)
theorem count_responded (s1 W r o ls) : Law.Calls c (t.responded R N T s1 sh draw pad W r o ls) 0 :=
  calls_add (n := 0) (m := 0) (Law.calls_map.2 (Law.calls_map.2 (hd _))) fun _ => calls_ite
    (Law.calls_map.2 (Law.calls_map.2 (hp ..)))
    (calls_add (n := 0) (m := 0) (Law.calls_map.2 (Law.calls_map.2 (hd _))) fun _ => Law.calls_map.2 (Law.calls_map.2 (hp ..)))
end
section
variable {c : Q → Bool} {up : (z : Sign.Top) → Prog Q V (z.Ans E)}
theorem count_pass {read : Offsets.Cell 128 → Prog Q V (S.Share × Values)} (hr : ∀ z, Law.Calls c (read z) 0) (s1 T draw)
    (x : Pass S) (s : Store S) : Law.Calls c (handing R C s1 T up read draw x.ask s) 0 := by
  have str (cell hidden known) : Law.Calls c (Offsets.streams read cell hidden known) 0 :=
    calls_each (n := 0) fun _ => calls_ite (hr _) trivial
  have ans (q : Held.Step S) (k : Disks S) : Law.Calls c (R.targets.answer .nothing read (fun _ _ => sample blind) q k) 0 := by
    cases q <;> simp only [Offsets.Setting.answer] <;> try trivial
    all_goals split <;> try trivial
    · exact calls_ite (calls_add (m := 0) (str ..) fun _ _ _ => trivial) trivial
    · exact calls_ite (calls_add (m := 0) (str ..) fun _ => trivial) trivial
  cases x
  exacts [trivial, calls_ite trivial (Law.calls_map.2 (ans ..)), calls_ite (Law.calls_map.2 (ans ..)) trivial]
theorem count_start (h : ∀ z, Law.Calls c (up z) d) : Law.Calls c ((start E).via up) (d * 3) := by
  refine calls_via (c := fun _ => true) (n := 3) (k := d) ?_ fun z => (mul_one d).symm ▸ h z
  exact fun _ _ _ _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
end
variable (H : ℕ) (look : Look S α β) {v : Ends E β}
theorem steps_shares (brief : Brief v) {c : Commit.Call (seals C E) → Bool}
    (up : ∀ z, Law.Calls (onBelow c) (sealing (C := C) (S := S) (.ora (.inl z))) d)
    (sent : ∀ x : Commit.Call (seals C E), ¬ x.isOra → Law.Calls (onBelow c) (sealing (S := S) x) a) (room : a + 6 * d ≤ w) :
    (shares R N C H look v).Steps Op.isOra (onBelow c) (fun _ => True) w := by
  have le : a ≤ w := by omega
  have hd (x : Draws) : Law.Calls (onBelow c) (call (Sum.inr (Sum.inl x)) : Early C S x.Ans) 0 := calls_call _ le_rfl
  have hp (x : Input S) (j) : Law.Calls (onBelow c)
      (among (fun y => (call (Sum.inr (Sum.inr (Sum.inl y))) : Early C S Pads)) (x.spot N) (x.hon R) j) 0 :=
    Law.calls_map.2 (calls_each (n := 0) fun _ => calls_ite (calls_call _ le_rfl) trivial)
  refine steps_of (fun _ => calls_le (m := 0) (count_start up) (fun _ _ _ => trivial) (by omega))
    (fun x s hx => Law.calls_map.2 ?_) fun _ _ => Law.calls_map.2 (calls_then (n := d * 6)
      (calls_via (c := fun _ => true) (n := 6) (k := d) (brief ..).2 fun z => (mul_one d).symm ▸ up z) (by omega))
  obtain ⟨κ, k, l⟩ := s
  cases x <;> simp only [sending]
  case ora => exact (hx rfl).elim
  case test => exact calls_then (sent _ Bool.false_ne_true) le
  case tell => exact calls_then (count_told N hd hp ..) (Nat.zero_le _)
  case close => exact calls_then (count_closed N hd hp _ _ _ up ..) (by omega)
  case respond =>
    exact calls_le (n := 0) (m := 0) (Law.calls_map.2 (hd _))
      (fun _ => calls_ite (Law.calls_map.2 (count_responded R N hd hp ..)) trivial) (Nat.zero_le _)
  case pass => exact calls_then (count_pass R C (fun _ => calls_call _ le_rfl) ..) (Nat.zero_le _)
  case fix t B =>
    cases t.handle (C := C)
    exacts [trivial, calls_le (count_digits N hd hp ..) (fun _ => calls_then (sent _ Bool.false_ne_true) le) (by omega)]
  case opens t _ _ => cases t.handle (C := C); exacts [trivial, calls_then (sent _ Bool.false_ne_true) le]
  case coin r _ _ =>
    cases Option.filter _ (handle (C := C) (E := E) none r)
    exacts [trivial, calls_then (sent _ Bool.false_ne_true) le]
  case reveal r _ _ _ => cases handle (C := C) (E := E) none r; exacts [trivial, calls_then (sent _ Bool.false_ne_true) le]
theorem counts_shares (brief : Brief v) : Counts (shares R N C H look v) Op.isOra Commit.Call.isOra id 6 1 where
  some := ⟨((lazy (Top.dist E) (start E) fun _ => none).support_nonempty.choose, (.start, (R.targets.shared 0 0).2), [])⟩
  profile x s hx := by
    cases x <;> try cases hx
    exact ⟨sealing (.ora _), rfl, fun _ => weigh_below rfl le_rfl⟩
  calls := steps_shares R N C H look brief (d := 1) (a := 0) (fun _ => calls_one _) (fun _ hx => calls_call _ (unmarked hx)) le_rfl
  sends := steps_shares R N C H look brief (d := 0) (a := 1) (fun _ => calls_call _ le_rfl) (fun _ _ => calls_one _) le_rfl
theorem upward : Upward := fun parted C H E S R N α β look v A _ _ brief u x e M l => by
  have k := counts_control R N C α; have k' := counts_shares R N C H look brief
  have s := k.sent l.sends
  have room : 6 * (128 * (M + 2) + 2) ≤ Up.own M - 32 * (M + 2) := by unfold Up.own; omega
  refine ⟨calls_narrow (fun y hy => ?_) (Law.calls_mono (k'.sent s ()) (one_mul _).le), k'.gains s room (k.gains l.sends le_rfl l.gains), ?_⟩
  · cases y <;> first | rfl | cases hy
  · exact (parted _ _ _ _ _).2.2 _ _ _ _ _ _ id _ _ _ _ k'.some k'.profile (k'.own s room)
      ((parted _ _ _ _ _).2.2 _ _ _ _ _ _ id _ _ _ _ k.some k.profile (k.own l.sends le_rfl) l.parts)
end Graupel.Proof.Two.Whole.Wide.Tokens
