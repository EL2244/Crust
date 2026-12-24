import MoulinHelped.Counted.Proof.Coordinator.EndSeed
import MoulinHelped.Counted.Proof.Programs.EarlyStub
open Cost MoulinMajority.Check MoulinHelped.ByteBlame MoulinHelped.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Ending
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.ByteBlame (Parts)
open MoulinHelped.Counted.Programs.Safe (evAt evIte)
variable {G : Setup} {γ : Type} {E : Library} {v : Val} {c c' : Code} {m m' n β π : ℕ}

instance {r : Broadcast G} [h : Ev E v r (common β) c m] : Ev E v (Event.reply r r.list : Event G Empty) (event β never)
    (.pair (.num 0) (.pair c (.comp (placeCode 2) c))) (2 * m + 9) :=
  ((Ev.want (e := (r, r.list)) (r := Cost.both (common β) (sparse 0 vals))).tag 0 fun _ g => ⟨rfl, g⟩).le (by simp; omega)

def SameAt (t : Task G) (i : Party G) (b : Message G) (x : Field G × List Bytes) : Prop := let a := fieldParts x.1
  if a.1 = 11 then x.2 = Wire.packs t i a.2.2.2.2.2.2.1 b else x.2 = [] ∨ if a.1 = 2 then x.2 = ((x.1.targets t i).take 128).map fun j => pack (dealForm t a.2.2.2.2.2.2.2) (b.deal a.2.2.2.2.2.2.2 j)
  else (a.1 = 3 ∨ a.1 = 4 ∨ a.1 = 5 ∨ a.1 = 7) → x.2.getD 0 [] = pack (if a.1 = 3 ∨ a.1 = 7 then a.2.2.2.1 else x.1.entry t i)
    (if a.1 = 3 then b.sum else if a.1 = 7 then b.toCoordinator else b.entry i)
theorem same_iff [Programs.Fair G] {t : Task G} (h : t.Ok) (i : Party G) (b : Message G) (p : ByteBlame.Parts G) : Same t i b p ↔ ∀ x ∈ p, SameAt t i b x := by
  refine forall₂_congr fun ⟨f, y⟩ _ => ?_
  have e (d) : ((Field.deal d).targets t i).take 128 = (Field.deal d).targets t i :=
    List.take_of_length_le ((List.length_filter_le ..).trans (by
      have := card_old h; have := card_new t; have := length_dealers h
      unfold Task.dealtTo; split_ifs <;> simpa))
  cases f <;> cases y <;> simp [SameAt, fieldParts, Wire.packs, e]
theorem deal_heft [Programs.Fair G] {t : Task G} (h : t.Ok) (b : Bool) : Byte.heft (dealForm t b) ≤ 76 := by
  have := Byte.count_tight h b; have := Byte.heft_count (dealForm t b)
  by_cases c : t.cap.1 = 2
  · have p (x : ℕ) : ceilDiv x t.width ≤ x + 128 := by
      have := mul_per x t.width; have := Nat.le_mul_of_pos_left (ceilDiv x t.width) (width_pos h).1; have := length_dealers h
      unfold Task.width at *; omega
    have := p (t.plan.count t b).1; have := p (t.plan.count t b).2
    have : (t.plan.count t b).1 ≤ 5976 ∧ (t.plan.count t b).2 ≤ 2736 := by simp only [Byte.count_eq, Byte.counts, c, if_true]; split_ifs <;> omega
    simp only [dealForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at *; omega
  have e : t.width = 0 ∨ 2 ≤ t.width := .inr (by have := (width_pos h).2 c; have := task_f h; omega)
  have := Pk.per_half (x := (t.plan.count t b).1) e; have := Pk.per_half (x := (t.plan.count t b).2) e
  simp only [dealForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at *; omega
variable (k : Kit G)
theorem sameAt_makes : Makes k (2 ^ 18 + 2 ^ 17) (fun _ => Cost.both task (Cost.both seat (Cost.both Programs.body (Cost.both field (many piece 129)))))
    (fun x : Task G × Party G × Message G × Field G × List Bytes => SameAt x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => sized 2)
    ⟨172 * 2 ^ 36 - 2 ^ 10, 0, 0, 536, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    apply Ev.le
    · apply evWith (r := many (sized (720896 * 76 + 2)) 128) (x := ((x.2.2.2.1.targets x.1 x.2.1).take 128).map fun j =>
        pack (dealForm x.1 (fieldParts x.2.2.2.1).2.2.2.2.2.2.2) (x.2.2.1.deal (fieldParts x.2.2.2.1).2.2.2.2.2.2.2 j))
      · apply ((Ev.want (e := (dealForm x.1 (fieldParts x.2.2.2.1).2.2.2.2.2.2.2, x.2.2.1.deal (fieldParts x.2.2.2.1).2.2.2.2.2.2.2))
          (r := Cost.both form (table vals))).as (r' := Cost.both (hefty 76) (table vals)) fun _ g => ⟨⟨g.1, deal_heft p.1.2.1 _⟩, g.2⟩).keep
        intro u q
        generalize e : (dealForm x.1 (fieldParts x.2.2.2.1).2.2.2.2.2.2.2, x.2.2.1.deal (fieldParts x.2.2.2.1).2.2.2.2.2.2.2) = y at q
        have : Has _ y u := ⟨q⟩
        have := ((Ev.want (E := E) (v := pair w u) (e := x.2.2.2.1.targets x.1 x.2.1) (r := seatList)).firsts (i := 128) Ev.wantCode (by decide)
          (by decide)).fewer (List.length_take_le ..)
        exact (Ev.want (e := ((x.2.2.2.1.targets x.1 x.2.1).take 128).map fun j => pack y.1 (y.2 j))).as fun _ g => by subst e; exact g
      intro A
      have := A.coded
      have := (Ev.want (E := E) (v := w) (e := x.2.2.2.2) (r := many piece 129)).coded
      have := (Ev.want (E := E) (v := w) (e := Wire.packs x.1 x.2.1 (fieldParts x.2.2.2.1).2.2.2.2.2.2.1 x.2.2.1) (r := many piece 4)).coded
      unfold SameAt
      exact Ev.want
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem same_makes : Makes k (2 ^ 19) (fun _ => Cost.both task (Cost.both seat (Cost.both Programs.body parted)))
    (fun x : Task G × Party G × Message G × ByteBlame.Parts G => Same x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => sized 2) sameFee := by
  apply Exists.intro; refine ⟨fun E β π _ x w p => ?_, ?_⟩
  · have : Has (Cost.both task (Cost.both seat (Cost.both Programs.body (many (Cost.both field (many piece 129)) 4)))) x w := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩
    apply Ev.le
    · have (z : Cost.Held (Cost.both (field (G := G)) (many piece 129))) :=
        (sameAt_makes k).call (E := E) (β := β) (v := pair w z.w) (x := (x.1, x.2.1, x.2.2.1, z.a)) Ev.want
      exact Ev.test (p := ∀ y ∈ x.2.2.2, SameAt x.1 x.2.1 x.2.2.1 y) Ev.wantCode (same_iff p.1.2.1 ..).symm
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

def told' (h : ByteBlame.RoundLog G) : List (Event G Empty) := h.map fun y => .reply y.2.2.2 y.2.2.2.list
def Off (t : Task G) (i : Party G) (o : PartyState G) (p : ByteBlame.Parts G) : PreCommit G γ → Prop | .send s _ => ¬ Same t i (s.body o) p | _ => True
def offAt (t : Task G) (i : Party G) (o : PartyState G) (f : PreCommit G γ) (h : ByteBlame.RoundLog G) (n : ℕ) : Bool :=
  decide (Off t i o (h[n]?.elim [] (·.2.1 i)) (play (fun x _ => x.elim) ((told' h).take n) f).1)
def onward (y : Flight G) : PreCommit G γ → PreCommit G γ | .send _ f => f y.2.2.2 y.2.2.2.list | f => f
section
variable (t : Task G) (i : Party G) (o : PartyState G)
theorem offAt_succ (f : PreCommit G γ) (y : Flight G) (h : ByteBlame.RoundLog G) (n : ℕ) :
    offAt t i o f (y :: h) (n + 1) = offAt t i o (onward y f) h n := by
  cases f with
  | ask x => exact x.elim
  | send => rfl
  | done => simp [offAt, onward, play_done, Off]
  | fail => simp [offAt, onward, play_fail, Off]
theorem first_off : ∀ (h : ByteBlame.RoundLog G) (f : PreCommit G γ), (List.zipWith (fun s y => decide (¬ Same t i (s.body o) (y.2.1 i)))
    (replayed f (h.map (·.2.2.2))) h).findIdx id = ((List.range h.length).map (offAt t i o f h)).findIdx id
  | [], _ => by simp
  | y :: h, f => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons (f := offAt t i o f _), List.map_map, List.findIdx_cons,
      show offAt t i o f (y :: h) ∘ Nat.succ = _ from funext (offAt_succ t i o f y h), ← first_off h]
    cases f with
    | ask x => exact x.elim
    | send => simp [replayed, List.findIdx_cons, offAt, play_nil, Off, onward]
    | done => simp [replayed, offAt, play_nil, Off]
    | fail => simp [replayed, offAt, play_nil, Off]
theorem differs_off (h : ByteBlame.RoundLog G) :
    differs h t i o = (((List.range h.length).drop 1).map (offAt t i o (t.plan.party t i) h)).findIdx id := by
  unfold differs
  generalize t.plan.party t i = f
  rcases h with _ | ⟨y, h⟩
  · simp
  rw [List.length_cons, List.range_succ_eq_map, List.drop_one, List.tail_cons, List.map_map,
    show offAt t i o f (y :: h) ∘ Nat.succ = _ from funext (offAt_succ t i o f y h), ← first_off]
  cases f with
  | ask x => exact x.elim
  | send => rfl
  | done => cases h <;> rfl
  | fail => cases h <;> rfl
end
def scene (β : ℕ) : Cost.Rep (Task G × Party G × PartyState G × ByteBlame.RoundLog G) := fun x w =>
  Cost.both task (Cost.both (seatIn x.1) (Cost.both (own x.1) (past β x.1))) x w
def kind : PreCommit G γ → ℕ | .done _ => 0 | .fail => 1 | .send .. => 2 | .ask .. => 3
theorem offAt_makes : Makes k (2 ^ 24 + 2 ^ 20) (fun β => Cost.both (scene (G := G) β) (sized 7))
    (fun x => offAt x.1.1 x.1.2.1 x.1.2.2.1 (x.1.1.plan.party x.1.1 x.1.2.1) x.1.2.2.2 x.2) (fun _ _ => sized 2) offFee := by
  apply Exists.intro; refine ⟨fun E β π _ x w p => ?_, ?_⟩
  · have : Has (Cost.both (Cost.both task (Cost.both (seatIn x.1.1) (Cost.both (own x.1.1) (past β x.1.1)))) (sized 7)) x w := ⟨p⟩
    apply Ev.le
    · have A : Ev E w (told' x.1.2.2.2) (many (event β never) 32) _ _ :=
        Ev.want (e := x.1.2.2.2.map fun y => (.reply y.2.2.2 y.2.2.2.list : Event G Empty))
      have B : Ev E w ((told' x.1.2.2.2).take x.2) (events β never) _ _ :=
        (A.firsts Ev.wantCode (by decide) ((lt_of_size (d := 6) (p.2.1 ▸ p.2.2)).trans (by decide))).as fun _ g => g.le (g.1.trans (by decide))
      have C := (((Ev.want (E := E) (v := w) (e := x.1.1) (r := task)).two ((Ev.want (e := x.1.2.1) (r := seat)).two
        ((Ev.want (e := x.1.2.2.1) (r := own x.1.1)).two evEnd))).two B).comp (by
          rintro _ ⟨_, u, rfl, ⟨a, _, rfl, g₁, _, _, rfl, ⟨rfl, -⟩, b, _, rfl, g₂, rfl⟩, g₃⟩
          exact ((memberAt_made k).spec E β π _ _ _ a b g₁ p.1.2.1.2 g₂).out _ u g₃)
      apply C.keep
      intro u g
      dsimp only [offAt] at g ⊢
      apply ev_decide
      generalize play (fun x _ => x.elim) ((told' x.1.2.2.2).take x.2) (x.1.1.plan.party x.1.1 x.1.2.1) = y at g
      have : Ev E (pair w u) (kind y.1) (upto 3) (.comp .fst (.comp .fst .snd)) 5 := ⟨_, _, rfl, by
        obtain ⟨_ | _ | _ | _, _⟩ := y
        exacts [⟨g.2.1, by simp [kind]⟩, ⟨g.2, by simp [kind]⟩, ⟨g.2.1, by simp [kind]⟩, ⟨g.2.1, by simp [kind]⟩], le_rfl⟩
      apply (Ev.wantCode (e := kind y.1 = 2)).branch (fun _ => test_zero)
      · intro e
        obtain ⟨_ | _ | ⟨s, f⟩ | _, _⟩ := y <;> cases e
        have : Ev E (pair w u) s (sent x.1.1 x.1.2.2.1) (.comp .snd (.comp .fst .snd)) 5 := ⟨_, _, rfl, g.2.2, le_rfl⟩
        have : Ev E (pair w u) (x.1.2.2.2[x.2]?.elim [] (·.2.1 x.1.2.1)) parted _ _ :=
          Ev.caseOption (fun o : Option (Flight G) => o.elim [] (·.2.1 x.1.2.1)) inferInstance ⟨_, 1, (rfl : run E (.num 0) _ = _),
            ⟨many_nil.2 rfl, by simp⟩, le_rfl⟩ fun z => evAt ((Ev.want (e := z.a.2.1) (r := msgs x.1.1)).as fun _ g => g.1)
              (Ev.want (r := seat)) p.1.2.1.2
        have := (same_makes k).call (E := E) (β := β) (v := pair w u) (x := (x.1.1, x.1.2.1, s.body x.1.2.2.1, x.1.2.2.2[x.2]?.elim [] (·.2.1 x.1.2.1))) Ev.want
        exact Ev.want (e := ¬ Same x.1.1 x.1.2.1 (s.body x.1.2.2.1) (x.1.2.2.2[x.2]?.elim [] (·.2.1 x.1.2.1)))
      · exact fun e => ev_true (by obtain ⟨_ | _ | _ | _, _⟩ := y <;> trivial)
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem first_made : Made 400 fun c => ∀ E (z : Cost.Held (many (sized (α := Bool) 2) 32)),
    Ev E z.w (z.a.reverse.findIdx fun b => b) (upto 32) c (2 ^ 14) :=
  ⟨_, fun E z => Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev perFlight (π : ℕ) : ℕ := offFee.a + 2 ^ 8 + offFee.p * π
theorem differs_made : Made (2 ^ 24 + 2 ^ 21) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] x w, scene (G := G) β x w →
    Ev E w (differs x.2.2.2 x.1 x.2.1 x.2.2.1) (upto 32) c (2 ^ 16 + x.2.2.2.length * perFlight π) := by
  apply Exists.intro; refine ⟨fun E β π _ x w p => ?_, ?_⟩
  · have : Has (Cost.both task (Cost.both (seatIn x.1) (Cost.both (own x.1) (past β x.1)))) x w := ⟨p⟩
    have L : x.2.2.2.length ≤ 32 := p.2.2.2.1
    have S : x.2.2.2.length.size ≤ 6 := (Nat.size_le_size L).trans (by decide)
    have A : Ev E w ((List.range x.2.2.2.length).drop 1) (many (sized 7) x.2.2.2.length) _ _ :=
      (Ev.want (r := many (sized (wd 32)) 32)).as fun _ g => many_mono (fun _ _ => sized_le (by decide +kernel)) g (by simp)
    have B := A.revMap (f := offAt x.1 x.2.1 x.2.2.1 (x.1.plan.party x.1 x.2.1) x.2.2.2) (m' := perFlight π - 64) fun z =>
      ((offAt_makes k).call (x := (x, z.a)) (ev_id (w := pair w z.w) ⟨p, z.ok⟩)).le (by simp only [Poly.pure, perFlight]; omega)
    have := Nat.mul_le_mul_left x.2.2.2.length
      (show 5 + (perFlight π - 64) + 1 + 3 + 1 + x.2.2.2.length.size + 23 ≤ perFlight π by simp only [perFlight]; omega)
    rw [differs_off]
    exact ((B.fewer (b := 32) (by simp; omega)).comp fun u g => (first_made.spec E ⟨_, u, g⟩).as fun _ q => by simpa [Function.comp_def] using q).le
      (by norm_num [wd_eq, Safe.size_lit] at *; omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Ending
