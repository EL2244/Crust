import MoulinMajority.Counted.Proof.Coordinator.FormReply
import MoulinMajority.Counted.Proof.Coordinator.PackHand
open Cost Moulin MoulinMajority.ByteBlame MoulinMajority.Counted.Cheaters.Form MoulinMajority.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Pack
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ} {t : Task G} {i j : Party G}
open MoulinMajority.ByteBlame (Parts)
open MoulinMajority.Counted.Cheaters.Form MoulinMajority.Counted.Programs.Pk
open MoulinMajority.Counted.Programs.Wire (wl)
variable {l : Link G}

theorem got_mem {x : Bool × Bool × ℕ} {g : ℕ} (h : g ∈ gotAt t j n x) : g < x.2.2 ∧ 0 < ((holders t x.1).map G.point).length := by
  refine ⟨List.mem_range.1 (List.mem_of_mem_filter h), ?_⟩
  have q := of_decide_eq_true (List.mem_filter.1 h).2
  rw [List.length_map]
  split_ifs at q; exacts [List.length_pos_of_mem (opened_sub q), List.length_pos_of_mem (List.mem_rotate.1 (List.mem_of_mem_drop q))]
abbrev Giver := (ℕ → ℕ → Twin) × ℕ × ℕ × (ℕ → Fp)
abbrev giver : Cost.Rep Giver := Cost.both (lower 128 (lower 64 twin)) (Cost.both (upto 128) (Cost.both (upto 63) (table fp)))
def Giver.at (x : Giver) (g : ℕ) : Twin := (giveBy x.1 x.2.1 x.2.2.1 x.2.2.2 g, 0)
theorem evGive {x : Giver} {g : ℕ} (h : Ev E v (x, g) (Cost.both giver (upto long)) c m) (e : 0 < x.2.1) :
    Ev E v (x.at g) twin (.pair (.comp giveBy_made.code c) (.num 0)) (m + 219500 + 1 + 1 + 1) :=
  ev_pair (m' := 1) (h.comp fun u p => giveBy_made.spec E ⟨_, u, p⟩ e) Ev.blank
theorem evWeights {P : List ℕ} {o e : ℕ} (h : Ev E v (P, o, n, e) (Cost.both (many (upto 128) 128) (Cost.both (upto 63) (Cost.both (upto 63) (upto 128)))) c m) :
    Ev E v (weights P o n e) (lower 128 (lower 64 twin)) (.comp weights_made.code c) (m + (2 ^ 38 + 2 ^ 25) + 1) :=
  h.comp fun u p => weights_made.spec E ⟨_, u, p⟩
def givenBy (t : Task G) (j : Party G) (n : ℕ) (x y : Giver) : Bytes :=
  spelt false ((gotAt t j n (false, false, gives t false n)).map x.at) ++ spelt false ((gotAt t j n (true, false, gives t true n)).map y.at)
variable (G) in
theorem givenBy_forms : Forms G (2 ^ 17 + 2 ^ 15) (fun _ x w => Cost.both (Cost.both (Cost.both task seat) (upto long)) (Cost.both giver giver) x w ∧
      (∀ g ∈ gotAt x.1.1.1 x.1.1.2 x.1.2 (false, false, gives x.1.1.1 false x.1.2), 0 < x.2.1.2.1) ∧
      ∀ g ∈ gotAt x.1.1.1 x.1.1.2 x.1.2 (true, false, gives x.1.1.1 true x.1.2), 0 < x.2.2.2.1)
    (fun x : ((Task G × Party G) × ℕ) × Giver × Giver => givenBy x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2) (fun _ _ => piece)
    ⟨39 * 2 ^ 34, 0, 0, 20, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w ⟨h, M, M'⟩ => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have ok : x.1.1.1.Ok := h.1.1.1.2.1
    have A := evSpelt (E := E) (v := w) 123 false (evGot (q := false) (t := x.1.1.1) (j := x.1.1.2) (n := x.1.2) (d := false)
      (o := gives x.1.1.1 false x.1.2) 2006912 ev_into (gives_le ok false _)) fun z q => evGive (x := x.2.1) (g := z.a) Ev.want (M _ q)
    have B := evSpelt (E := E) (v := w) 15 false (evGot (q := false) (t := x.1.1.1) (j := x.1.1.2) (n := x.1.2) (d := true)
      (o := gives x.1.1.1 true x.1.2) 243734 ev_into (gives_le ok true _)) fun z q => evGive (x := x.2.2) (g := z.a) Ev.want (M' _ q)
    unfold givenBy
    exact (evTwo A B).le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
def giverOf (t : Task G) (j : Party G) (P : List ℕ) (o : ℕ) (V : ℕ → Fp) : Giver := (weights P t.f o (G.point j), P.length, o, V)
theorem given_eq [Fair G] (ok : l.task.Ok) (e : n ≠ 2) (h : ByteBlame.RoundLog G) (y : Party G → ByteBlame.Parts G) :
    handed l.task n ((typed l.task h).gives l.task n (bodies l y)) j = givenBy l.task j n
      (giverOf l.task j ((holders l.task false).map G.point) l.task.slots (plains l.task n (slotsOf l h y n)))
      (giverOf l.task j ((holders l.task true).map G.point) 1 (slotsOf l h y n)) := by
  rw [handed_eq, spelt_eq (L := gotAt l.task j n (false, false, gives l.task false n)) (F := (typed l.task h).gives l.task n (bodies l y) false j) _
      fun g q => gives_plain ok e (got_mem q).1, spelt_eq (L := gotAt l.task j n (true, false, gives l.task true n))
      (F := (typed l.task h).gives l.task n (bodies l y) true j) _ fun g q => gives_kept ok e (got_mem q).1, if_neg e,
    show gotAt l.task j n (true, true, 0) = [] from rfl]
  exact congrArg _ (List.append_nil _)
variable (G) in
theorem given_forms : Forms G (2 ^ 19) (fun β x w => onLink (G := G) (fun β t => Cost.both (past β t) (Cost.both (msgs t) (upto long))) β x w ∧ x.2.2.2 ≠ 2)
    (fun x => handed x.1.task x.2.2.2 ((typed x.1.task x.2.1).gives x.1.task x.2.2.2 (bodies x.1 x.2.2.1))) (fun _ x => atSeats x.1.task piece)
    ⟨2 ^ 48, 0, 0, 6272, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w ⟨g, e⟩ => ?_, ?_⟩
  · have := has_link g
    have F : Fit x.1 := fit_of g.1
    have inner (V Y : Cost.Held (table fp : Cost.Rep (ℕ → Fp))) (P P' : Cost.Held (many (upto 128) 128 : Cost.Rep (List ℕ)))
        (e₁ : P.a = (holders x.1.task false).map G.point) (e₂ : P'.a = (holders x.1.task true).map G.point) :=
      evOlds (E := E) (v := pair (pair (pair (pair w V.w) Y.w) P.w) P'.w) (r := piece)
        (g := fun j => givenBy x.1.task j x.2.2.2 (giverOf x.1.task j P.a x.1.task.slots Y.a) (giverOf x.1.task j P'.a 1 V.a)) F.batch (Ev.want (r := wl β)) fun j =>
        have N (v) : Ev E v 1 (upto 63) _ _ := (ev_num 1 2).upto (by decide)
        (givenBy_forms G).call (x := (((x.1.task, j.a), x.2.2.2), giverOf x.1.task j.a P.a x.1.task.slots Y.a, giverOf x.1.task j.a P'.a 1 V.a))
          ((ev_pair (ev_into (e := ((x.1.task, j.a), x.2.2.2)) (r := Cost.both (Cost.both task seat) (upto long))) (ev_pair
            (ev_pair (evWeights (P := P.a) (o := x.1.task.f) (n := x.1.task.slots) (e := G.point j.a) ev_into)
              (ev_into (e := (P.a.length, x.1.task.slots, Y.a)) (r := Cost.both (upto 128) (Cost.both (upto 63) (table fp)))))
            (ev_pair (evWeights (P := P'.a) (o := x.1.task.f) (n := 1) (e := G.point j.a) ev_into)
              (ev_into (e := (P'.a.length, 1, V.a)) (r := Cost.both (upto 128) (Cost.both (upto 63) (table fp))))))).as fun _ q =>
            ⟨q, fun _ u => e₁ ▸ (got_mem u).2, fun _ u => e₂ ▸ (got_mem u).2⟩)
    let R := fun j => handed x.1.task x.2.2.2 ((typed x.1.task x.2.1).gives x.1.task x.2.2.2 (bodies x.1 x.2.2.1)) j
    have A := ((slotsOf_forms G).call (E := E) (ev_id g)).keep (y := R) (r' := atSeats x.1.task piece) fun u₁ p₁ =>
      ((ev_pair (ev_into (e := (x.1.task, x.2.2.2)) (r := Cost.both dims (upto long))) (ev_snd p₁)).comp (r' := table fp)
        (e' := plains x.1.task x.2.2.2 (slotsOf x.1 x.2.1 x.2.2.1 x.2.2.2)) fun u p => plains_made.spec G E ⟨_, u, p⟩ e).keep
        (y := R) (r' := atSeats x.1.task piece) fun u₂ p₂ =>
      (ev_into (e := (holders x.1.task false).map G.point) (r := many (upto 128) 128)).keep (y := R) (r' := atSeats x.1.task piece) fun u₃ p₃ =>
      (ev_into (e := (holders x.1.task true).map G.point) (r := many (upto 128) 128)).keep (y := R) (r' := atSeats x.1.task piece) fun u₄ p₄ =>
      (inner ⟨_, u₁, p₁⟩ ⟨_, u₂, p₂⟩ ⟨_, u₃, p₃⟩ ⟨_, u₄, p₄⟩ rfl rfl).as fun _ q =>
        only_at F.batch (by simpa only [R, given_eq F.ok e] using q)
    exact A.le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
variable (G) in
theorem handing_forms : Forms G (2 ^ 20 + 2 ^ 10) (onLink (G := G) fun β t => Cost.both (past β t) (msgs t))
    (fun x => handing x.1 ((typed x.1.task x.2.1).gives x.1.task (x.1.n + 1) (bodies x.1 x.2.2))) (fun _ x => atSeats x.1.task piece)
    ⟨33 * 2 ^ 43, 0, 0, 8704, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · have := has_link h
    apply Ev.le
    · apply (Ev.wantCode (E := E) (v := w) (e := ¬ x.1.task.slots = 0 ∧ x.1.n < 11)).branch (fun _ => test_zero)
      · intro e
        apply evAs (y := handed x.1.task (x.1.n + 1) _) (funext fun j => if_pos e)
        apply (Ev.wantCode (E := E) (v := w) (e := x.1.n = 1)).branch (fun _ => test_zero)
        · intro q; rw [q]; exact (summed_forms G).call (ev_id h)
        · intro q
          exact (given_forms G).call (x := (x.1, x.2.1, x.2.2, x.1.n + 1)) ((Form.evOn (x := (x.2.1, x.2.2, x.1.n + 1)) h.1.2 inferInstance (ev_pair inferInstance
            (ev_pair inferInstance (Ev.upto Ev.wantCode (by have := e.2; unfold long; omega))))).as fun _ u => ⟨u, by dsimp only; omega⟩)
      · intro e
        exact (evOlds h.1.2.1 (Ev.want (r := wl β)) fun j => evAs (y := []) (if_neg e)
          (Ev.within (inferInstance : Ev E _ ([] : Bytes) (Cost.sized 2) _ _) (by decide))).as fun _ => only_at h.1.2.1
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable (G) in
theorem answer_forms : Forms G (2 ^ 22) (fun β x w => onLink (G := G) (fun β t => Cost.both (past β t) (Cost.both (msgs t) (Cost.sized (2 ^ 21)))) β x w ∧
      Shaped x.1 x.2.2.1) (fun x => answer x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => view) ⟨53 * 2 ^ 44, 0, 0, 33 * 2 ^ 14, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w ⟨h, S⟩ => ?_, ?_⟩
  · have := has_link h
    have A := (handing_forms G).call (E := E) (v := w) (Form.evOn (x := (x.2.1, x.2.2.1)) h.1.2 inferInstance (ev_pair inferInstance inferInstance))
    exact ((formed_forms G).call (x := (x.1, x.2.2.1, x.2.2.2, (typed x.1.task x.2.1).gives x.1.task (x.1.n + 1) (bodies x.1 x.2.2.1)))
      ((Form.evOn (l := x.1) (r := fun _ t => Cost.both (msgs t) (Cost.both (Cost.sized (2 ^ 21)) (atSeats t piece))) h.1.2 Ev.want
        (ev_pair (Ev.want (e := x.2.2.1)) (ev_pair (Ev.want (e := x.2.2.2)) A))).as fun _ u => ⟨u, S⟩)).le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
variable (G) in
theorem plainly_forms : Forms G (2 ^ 21) (fun β x w => onLink (G := G) (fun _ t => Cost.both (msgs t) (Cost.sized (2 ^ 21))) β x w ∧
      Shaped x.1 x.2.1 ∧ x.1.task.slots = 0) (fun x => ByteBlame.formReply x.1 x.2.1 x.2.2) (fun _ _ => view) ⟨9 * 2 ^ 46, 0, 0, 33 * 2 ^ 14, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w ⟨h, S, e⟩ => ?_, ?_⟩
  · have := has_link h
    have A := (evOlds (g := handing x.1 0) (r := piece) h.1.2.1 (Ev.want (E := E) (v := w) (r := wl β)) fun j => evAs (y := []) (if_neg (by simp [e]))
      (Ev.within (inferInstance : Ev E _ ([] : Bytes) (Cost.sized 2) _ _) (by decide))).as fun _ => only_at h.1.2.1
    exact ((formed_forms G).call (x := (x.1, x.2.1, x.2.2, 0)) ((Form.evOn (l := x.1) (r := fun _ t => Cost.both (msgs t) (Cost.both (Cost.sized (2 ^ 21)) (atSeats t piece)))
      h.1.2 Ev.want (ev_pair (Ev.want (e := x.2.1)) (ev_pair (Ev.want (e := x.2.2)) A))).as fun _ u => ⟨u, S⟩)).le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Pack
