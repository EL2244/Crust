import Block.Signer.Proof.Ties
import MoulinTracked.Signer.Proof.Exit
import Common.Tools.Law
/-! # The signer's state as a view of the state of the chain -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical Function
open IdealSigner (Oracle Run Stage Attempt wide Output ValidKey Fresh Table Code width Instance fixed_digest fixed_verify val_via
  modq_shift okAt muAt fixed_ok fixed_mu pure_le up aside_up Side simLaw real fixed_balls lazy_mul Written write_ne digest_length calls_read
  left random_law rom_pr aside_then lazy_aside pure_true rom_map length_pk Fixed plainH seenH read_at seen_free ok_iff mu_eq fixed_left ok_free
  pkOf Rare rare_of Log Met logs check fixed_check watched mark law_flat)
open MoulinTracked.Signer (newRun newStage newAttempt newPick lines18 Widths)
open Common.Hop (val val_draw val_ask val_ret)
open scoped ENNReal
set_option linter.unusedSectionVars false
attribute [local instance] lines18
@[reducible] def widthsOf [S : Setting] : Widths := widths S.D
attribute [local instance] widthsOf
variable [S : Setting]

/-- What the relay keeps: the files, the number of each block in the chain and back, and the coins of each set so far. -/
structure Seats where (files : Name → Bytes) (seat : Name → Option ℕ) (back : ℕ → Name) (count : Params → ℕ)
def Seats.empty : Seats := ⟨fun _ => [], fun _ => none, fun _ => (0, .first), fun _ => 0⟩
def Seats.next (z : Seats) (k : Params) : ℕ := S.D.num (z.count k, k)
def Seats.take (z : Seats) (no : Name) : Seats :=
  ⟨z.files, update z.seat no (z.next no.2), update z.back (z.next no.2) no, update z.count no.2 (z.count no.2 + 1)⟩
def Seats.file (z : Seats) (no : Name) (f : Bytes) : Seats := { z with files := update z.files no f }
def view (runs : List (ℕ × Moulin.Proof.Lines.Box.Run)) (shown : Bool) (key : Option (PK × Vec 6 Fq)) (t : Moulin.Proof.Lines.Box.Attempts)
    (log : List (Bytes × Bytes)) (z : Seats) : State :=
  ⟨runs.map fun b => (b.1, newRun b.2), shown, key, t.blocks.map fun b => (z.back b.1, fun j => newAttempt (b.2 j)), log,
    t.drawn.map fun b => (z.back b.1, b.2), z.files⟩
structure Seated (z : Seats) (t : Moulin.Proof.Lines.Box.Attempts) : Prop where
  seat : ∀ no n, z.seat no = some n → z.back n = no ∧ (S.D.name n).2 = no.2 ∧ n ∈ t.drawn.map Prod.fst
  drawn : ∀ e ∈ t.drawn, z.seat (z.back e.1) = some e.1 ∧ (S.D.name e.1).1 < z.count (S.D.name e.1).2
  blocks : ∀ e ∈ t.blocks, z.seat (z.back e.1) = some e.1
  count : ∀ k, t.drawn.countP (fun e => (z.back e.1).2 = k) = z.count k
theorem seated_empty : Seated .empty ⟨[], [], []⟩ := ⟨nofun, nofun, nofun, fun _ => rfl⟩
variable {runs : List (ℕ × Moulin.Proof.Lines.Box.Run)} {shown : Bool} {key : Option (PK × Vec 6 Fq)} {t : Moulin.Proof.Lines.Box.Attempts}
  {log : List (Bytes × Bytes)} {z : Seats} {no : Name} {n : ℕ}
omit S in
theorem lookup_seat {β γ : Type} {l : List (ℕ × β)} (hl : ∀ e ∈ l, z.seat (z.back e.1) = some e.1) (f : β → γ) (h : z.seat no = some n)
    (b : z.back n = no) : (l.map fun b => (z.back b.1, f b.2)).lookup no = (l.lookup n).map f := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨k, v⟩ := e
    have := ih fun e he => hl e (List.mem_cons_of_mem _ he)
    by_cases c : n = k
    · subst c; simp [b]
    · have c' : no ≠ z.back k := fun d => c (Option.some.inj (h.symm.trans (d ▸ hl _ List.mem_cons_self)))
      simp only [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.2 c, beq_eq_false_iff_ne.2 c', this]
omit S in
theorem lookup_off {β γ : Type} {l : List (ℕ × β)} (hl : ∀ e ∈ l, z.seat (z.back e.1) = some e.1) (f : β → γ) (h : z.seat no = none) :
    (l.map fun b => (z.back b.1, f b.2)).lookup no = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have c : no ≠ z.back e.1 := fun d => by have := hl e List.mem_cons_self; rw [← d, h] at this; cases this
    simp only [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.2 c, ih fun e he => hl e (List.mem_cons_of_mem _ he)]
theorem view_run (n : ℕ) : (view runs shown key t log z).runs.lookup n = (runs.lookup n).map newRun :=
  MoulinTracked.Signer.view_run (shown := shown) (key := key) (t := t) (log := log) n
theorem view_setRun (n : ℕ) (x : Moulin.Proof.Lines.Box.Run) : (view runs shown key t log z).setRun n (newRun x) =
    view (runs.map fun b => if b.1 = n then (n, x) else b) shown key t log z := by
  simp only [view, State.setRun, List.map_map]; congr 1
  exact List.map_congr_left fun b _ => by simp only [comp]; split_ifs <;> rfl
theorem view_starts (n : ℕ) : (view runs shown key t log z).Starts S.C n ↔
    runs.lookup n = none ∧ runs.length ≤ S.C.resharings ∧ (n = 0 ∨ key.isSome) := by
  rw [State.Starts, view_run, Option.map_eq_none_iff]; simp only [view, List.length_map]
theorem Seated.put (I : Seated z t) (n j τ) {mus} : Seated z ⟨(t.put n j τ).blocks, mus, t.drawn⟩ := by
  refine ⟨I.seat, I.drawn, fun e he => ?_, I.count⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
  split_ifs with c
  exacts [c ▸ I.blocks b hb, I.blocks b hb]
section
variable (I : Seated z t)
include I
theorem view_off (h : z.seat no = none) : (view runs shown key t log z).coins.lookup no = none ∧
    ∀ j, (view runs shown key t log z).attempt no j = none :=
  ⟨lookup_off (fun e he => (I.drawn e he).1) id h,
    fun j => congrArg (Option.map fun f : Slot → Attempt => f j) (lookup_off I.blocks (fun f j => newAttempt (f j)) h)⟩
theorem next_new {k : Params} (hk : k ∈ S.D.sets) : z.next k ∉ t.drawn.map Prod.fst := fun c => by
  obtain ⟨e, he, d⟩ := List.mem_map.1 c
  have := (I.drawn e he).2
  rw [d, Seats.next, KeySet.name_num (no := (z.count k, k)) hk] at this
  exact lt_irrefl _ this
theorem view_draws (h : z.seat no = none) (hk : no.2 ∈ S.D.sets) :
    (view runs shown key t log z).Draws S.D S.C no ↔ key.isSome ∧ Chain.Draws caps t (z.next no.2) := by
  have a : t.drawn.lookup (z.next no.2) = none := List.lookup_eq_none_iff.2 fun e he => by
    simpa using fun c : z.next no.2 = e.1 => next_new I hk (c ▸ List.mem_map_of_mem he)
  rw [State.Draws, (view_off I h).1, Chain.Draws, show Chain.Steer.place (z.next no.2) < caps.blocks ↔ _ from place_lt S.D S.C _, a,
    Seats.next, KeySet.name_num (no := (z.count no.2, no.2)) hk, ← I.count]
  simp only [hk, true_and, view, List.countP_map]; rfl
theorem took (h : z.seat no = none) (hk : no.2 ∈ S.D.sets) (p) :
    Seated (z.take no) { t with drawn := t.drawn ++ [(z.next no.2, p)] } ∧
    view runs shown key { t with drawn := t.drawn ++ [(z.next no.2, p)] } log (z.take no) =
      { view runs shown key t log z with coins := (view runs shown key t log z).coins ++ [(no, p)] } := by
  have new := next_new I hk
  have nm : S.D.name (z.next no.2) = (z.count no.2, no.2) := KeySet.name_num (no := (z.count no.2, no.2)) hk
  have old {m} (e : z.seat (z.back m) = some m) : (z.take no).back m = z.back m ∧ (z.take no).seat (z.back m) = some m :=
    ⟨update_of_ne (fun c : m = z.next no.2 => new (c ▸ (I.seat _ _ e).2.2)) ..,
      (update_of_ne (fun c : z.back m = no => by rw [c, h] at e; cases e) ..).trans e⟩
  have here : (z.take no).back (z.next no.2) = no := update_self ..
  refine ⟨⟨fun x m e => ?_, fun e he => ?_, fun e he => ?_, fun k => ?_⟩, ?_⟩
  · by_cases c : x = no
    · subst c
      obtain rfl : z.next x.2 = m := Option.some.inj ((update_self x _ z.seat).symm.trans e)
      exact ⟨here, by rw [nm], by simp⟩
    · obtain ⟨a, b, d⟩ := I.seat x m ((update_of_ne c ..).symm.trans e)
      exact ⟨(update_of_ne (fun c : m = z.next no.2 => new (c ▸ d)) ..).trans a, b, by rw [List.map_append]; exact List.mem_append_left _ d⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨a, b⟩ := I.drawn e he
      refine ⟨by rw [(old a).1, (old a).2], b.trans_le ?_⟩
      simp only [Seats.take, update_apply]; split_ifs with c
      exacts [c ▸ Nat.le_succ _, le_rfl]
    · rw [List.mem_singleton.1 he]; dsimp only
      exact ⟨by rw [here]; exact update_self .., by rw [nm]; exact (Nat.lt_succ_self _).trans_eq (update_self no.2 _ z.count).symm⟩
  · have a := I.blocks e he
    rw [(old a).1, (old a).2]
  · rw [List.countP_append, List.countP_congr (q := fun e => (z.back e.1).2 = k) fun e he => by rw [(old (I.drawn e he).1).1], I.count]
    simp only [List.countP_singleton, here, Seats.take, update_apply, decide_eq_true_eq, update_self]
    by_cases c : k = no.2
    · simp [c]
    · simp [c, Ne.symm c]
  · simp only [view, List.map_append, List.map_cons, List.map_nil, here]
    rw [List.map_congr_left (l := t.blocks) fun e he => by rw [(old (I.blocks e he)).1],
      List.map_congr_left (l := t.drawn) fun e he => by rw [(old (I.drawn e he).1).1]]
    rfl
variable (h : z.seat no = some n)
include h
theorem rowOf_seat : Chain.rowOf n = no.2.old := by rw [rowOf_eq, (I.seat _ _ h).2.1]
theorem view_block : (view runs shown key t log z).blocks.lookup no = (t.blocks.lookup n).map fun f j => newAttempt (f j) :=
  lookup_seat I.blocks (fun f j => newAttempt (f j)) h (I.seat _ _ h).1
theorem view_coin : (view runs shown key t log z).coins.lookup no = t.drawn.lookup n :=
  (lookup_seat (fun e he => (I.drawn e he).1) id h (I.seat _ _ h).1).trans (Option.map_id' ..)
theorem view_drawn : ¬ (view runs shown key t log z).Draws S.D S.C no := fun c => by
  obtain ⟨e, he, d⟩ := List.mem_map.1 (I.seat _ _ h).2.2
  simpa [d] using List.lookup_eq_none_iff.1 ((view_coin I h).symm.trans c.2.1) e he
theorem view_attempt (j) : (view runs shown key t log z).attempt no j = (t.get n j).map newAttempt := by
  simp only [State.attempt, view_block I h, Moulin.Proof.Lines.Box.Attempts.get, Option.map_map]; rfl
theorem view_setAttempt (j) (τ : Moulin.Proof.Lines.Box.Attempt) :
    (view runs shown key t log z).setAttempt no j (newAttempt τ) = view runs shown key (t.put n j τ) log z := by
  simp only [view, State.setAttempt, Moulin.Proof.Lines.Box.Attempts.put, List.map_map]; congr 1
  refine List.map_congr_left fun b hb => ?_
  have e : z.back b.1 = no ↔ b.1 = n := ⟨fun c => Option.some.inj ((c ▸ I.blocks b hb).symm.trans h), fun c => c ▸ (I.seat _ _ h).1⟩
  simp only [comp, e]
  split_ifs with e
  · refine Prod.ext (I.seat _ _ h).1.symm (funext fun i => ?_)
    by_cases c : i = j
    · subst c; simp only [update_self]
    · simp only [update_of_ne c]
  · rfl
theorem view_makes : (view runs shown key t log z).Makes S.D S.C no ↔
    key.isSome ∧ t.blocks.lookup n = none ∧ t.blocks.length < S.C.blocks S.D := by
  rw [State.Makes, view_block I h, Option.map_eq_none_iff]; simp only [view, List.length_map]
theorem made (f : Bytes) (τ : Slot → Moulin.Proof.Lines.Box.Attempt) : Seated (z.file no f) { t with blocks := t.blocks ++ [(n, τ)] } ∧
    view runs shown key { t with blocks := t.blocks ++ [(n, τ)] } log (z.file no f) =
      (view runs shown key t log z).addBlock no f fun j => newAttempt (τ j) := by
  refine ⟨⟨I.seat, I.drawn, fun e he => (List.mem_append.1 he).elim (I.blocks e) fun e' => ?_, I.count⟩, ?_⟩
  · rw [List.mem_singleton.1 e']; exact (congrArg z.seat (I.seat _ _ h).1).trans h
  · simp only [view, State.addBlock, List.map_append, List.map_cons, List.map_nil, Seats.file, (I.seat _ _ h).1]
end

/-! ## Programs that call the hash alone -/
theorem via_steer {Q : Type} {R : Q → Type} (H : Bytes → Prog Q R Out) (f A mu w) :
    (Chain.steer f call A mu w : Common.P _).via H = Chain.steer f H A mu w := by
  unfold Chain.steer; split_ifs
  · rfl
  · simp only [Hop.via_bind, Hop.via_map, Hop.via_pure, via_each, via_call]
theorem fixed_steer {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {h : Bytes → Prog Z V Out} {H : Bytes → Out}
    (e : ∀ x, fixed g (h x) = .pure (H x)) (f A mu w) : fixed g (Chain.steer f h A mu w) = fixed H (Chain.steer f call A mu w) := by
  rw [← Moulin.Proof.Lines.OneKey.fixed_via' g H e, via_steer]
omit S in
/-- A caller behind a relay with a state. -/
theorem val_serve {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q') → σ → PMF (R' x × σ)) (fin : β → σ → ℝ≥0∞)
    (r : (x : Q) → τ → Prog Q' R' (R x × τ)) (f : α → β) (p : Prog Q R α) (w : τ) (s : σ) :
    val h fin ((fun y => f y.1) <$> p.serve r w) s =
      val (fun x (z : τ × σ) => (lawWith h (r x z.1) z.2).map fun y => (y.1.1, y.1.2, y.2)) (fun a z => fin (f a) z.2) p (w, s) := by
  induction p generalizing w s with
  | ret a => exact (val_ret ..).trans (val_ret _ (fun a (z : τ × σ) => fin (f a) z.2) a (w, s)).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b w s)).trans (val_draw ..).symm)
  | ask x k ih =>
    rw [val_ask, Shared.Gauss.Core.avg_map]
    refine (congrArg (val h fin · s) (Law.bind_assoc (r x w) _ _)).trans ?_
    refine (congrArg (avg · _) (lawWith_seq ..)).trans ((Shared.Gauss.Core.avg_bind' ..).trans ?_)
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
end BlockSigner
