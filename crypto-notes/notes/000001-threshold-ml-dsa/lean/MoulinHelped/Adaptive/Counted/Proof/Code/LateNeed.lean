-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.LateNeed`.
import MoulinHelped.Adaptive.Counted.Proof.Code.AlgQuick
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatParts
import MoulinHelped.Adaptive.Static.Proof.AlgSpread
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckSum
import MoulinHelped.Counted.Proof.Programs.AlgWide
open Cost MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}

def firsts (t : Task G) : Finset (Party G) := ((t.receivers.sort (· ≤ ·)).take (2 * t.degree true + 1)).toFinset
def see (t : Task G) (i : Party G) := (t.parties, t.f, t.row, t.committee, i ∈ t.parties, weightIn t.dealers.toFinset i, weightIn t.parties i,
  t.receivers, t.testers, i ∈ t.receivers, i ∈ t.testers, t.degree true, weightIn (firsts t) i, ())
abbrev seen : _root_.Cost.Rep (Finset (Party G) × ℕ × Row × ℕ × Prop × Twin × Twin × Finset (Party G) × Finset (Party G) × Prop × Prop × ℕ × Twin × Unit) :=
  _root_.Cost.both seatSet (_root_.Cost.both (upto 63) (_root_.Cost.both row (_root_.Cost.both (sized 257) (_root_.Cost.both (sized 2) (_root_.Cost.both twin (_root_.Cost.both twin (_root_.Cost.both seatSet (_root_.Cost.both seatSet
    (_root_.Cost.both (sized 2) (_root_.Cost.both (sized 2) (_root_.Cost.both (upto 63) (_root_.Cost.both twin any))))))))))))
theorem weight_made (k : Kit G) : Made (2 ^ 14) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (s : Finset (Party G)) (i : Party G) (w : Val),
    _root_.Cost.both seatSet seat (s, i) w → Ev E w (weightIn s i) twin c (2 ^ 26 + 257 * π) :=
  ⟨_, fun E β π _ s i w h => by
    have h1 : Ev E w s seatSet .fst 1 := ⟨_, _, rfl, h.1, le_rfl⟩
    have h2 : Ev E w i seat .snd 1 := ⟨_, _, rfl, h.2, le_rfl⟩
    have h3 : Ev E w (weight G.point s i 0) twin _ _ := ev_weight (.sort s) ev_into
    exact ((Ev.want (e := i ∈ s) (r := sized 2)).branch (fun _ => test_zero) (fun e => h3.as fun _ q => by rwa [weightIn, if_pos e])
      fun e => (Ev.want (e := (0 : Twin)) (r := twin)).as fun _ q => by rwa [weightIn, if_neg e]).le (Lin.le π (by decide +kernel)), Sized.out.trans (by decide +kernel)⟩
theorem testers_made : Grants G (2 ^ 11) task (Task.testers (G := G)) seatSet (2 ^ 13) 3 :=
  ⟨_, fun k E β π _ z => by unfold Task.testers; exact Ev.want.le (Lin.le π (by decide +kernel)), Sized.out.trans (by decide +kernel)⟩
theorem firsts_made : Grants G (2 ^ 12) task (firsts (G := G)) seatSet (2 ^ 16) 2 :=
  ⟨_, fun k E β π _ z => (Ev.rising ((inferInstance : Ev E z.w z.a.receiverList _ _ _).firsts (i := 2 * z.a.degree true + 1) Ev.wantCode (by decide)
    (by have := degree_le z.ok.2.1 true; omega)) (sort_eq_of (sortedLT_sort _).pairwise.take fun _ => List.mem_toFinset)
    ((List.toFinset_card_le _).trans ((List.length_take_le' ..).trans (by have := card_new z.a; rw [Task.receiverList, length_sort]; omega)))).le
      (Lin.le π (by decide +kernel)), Sized.out.trans (by decide +kernel)⟩
theorem see_made (k : Kit G) : Made (2 ^ 17) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (wt : Val),
    task t wt → Ev E (pair wt (code i)) (see t i) seen c (2 ^ 29 + 2 ^ 28 + 928 * π) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i wt h => ?_, ?_⟩
  · have : Has task t wt := ⟨h⟩
    have : Has seat i (code i) := ⟨rfl, seat_size i⟩
    have h0 := (testers_made (G := G)).ev (k := k) (Ev.want : Ev E (pair wt (code i)) t task _ _)
    have h4 := (firsts_made (G := G)).ev (k := k) (Ev.want : Ev E (pair wt (code i)) t task _ _)
    have h1 := (Ev.want : Ev E (pair wt (code i)) (t.dealers.toFinset, i) (_root_.Cost.both seatSet seat) _ _).comp ((weight_made k).spec E β π _ i)
    have h2 := (Ev.want : Ev E (pair wt (code i)) (t.parties, i) (_root_.Cost.both seatSet seat) _ _).comp ((weight_made k).spec E β π _ i)
    have h5 := (Ev.want : Ev E (pair wt (code i)) (firsts t, i) (_root_.Cost.both seatSet seat) _ _).comp ((weight_made k).spec E β π _ i)
    have h3 : Ev E (pair wt (code i)) () any _ _ := evEnd.as fun _ _ => trivial
    unfold see
    exact Ev.le Ev.want (Lin.le π (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
abbrev entries : _root_.Cost.Rep (Finset (Party G) × ℕ × (Party G → Vals)) := _root_.Cost.both seatSet (_root_.Cost.both (upto 63) (sparse 0 vals))
abbrev tabled : Code := .pair .fst (.pair (.comp .fst .snd) (.comp .snd (.comp .snd .snd)))
theorem ev_tabled {E : Library} (z : Held (entries (G := G))) : Ev E z.w z.a (_root_.Cost.both seatSet (_root_.Cost.both (upto 63) (table vals))) tabled 11 :=
  let ⟨_, _, h, _⟩ := z.ok.2.2.2; ⟨pair z.w.fst (pair z.w.snd.fst z.w.snd.snd.snd), 11, rfl, ⟨z.ok.1, z.ok.2.1, h⟩, le_rfl⟩
theorem fit_made (k : Kit G) : Made (2 ^ 14) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (ρ : ℕ) (z : Held entries),
    z.a.1 ⊆ G.members ρ → z.a.2.1 + 1 ≤ #z.a.1 →
    Ev E z.w (fit G.point z.a.1 z.a.2.1 z.a.2.2) (maybe (lower 1 vals)) c (201 * 2 ^ 38 + 2 ^ 21 + 256 * π) :=
  ⟨_, fun E β π l ρ z e e' => ((ev_tabled z).comp fun u p => fitZero_made.spec G k E β π ρ ⟨_, u, p⟩ e e').le (by omega),
    Sized.out.trans (by decide +kernel)⟩
abbrev most : ℕ := 49152
def fronts (f : ℕ) : _root_.Cost.Rep (ℕ → Vals) := fun C => _root_.Cost.both (lower 1 vals) (lower (f + 1) vals) (C, fun k => cut (most, most) (C k))
theorem fitFront_made (k : Kit G) : Made (2 ^ 15) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (ρ : ℕ) (z : Held entries),
    z.a.1 ⊆ G.members ρ → z.a.2.1 + 1 ≤ #z.a.1 →
    Ev E z.w (fit G.point z.a.1 z.a.2.1 z.a.2.2) (maybe (fronts z.a.2.1)) c (206 * 2 ^ 38 + 512 * π) :=
  ⟨_, fun E β π l ρ z e e' => by
    have inj := ((Fair.ok (G := G)).2 ρ).1.injOn.mono (coe_subset.2 e)
    have A := (ev_tabled (E := E) z).comp fun u p => show Ev E u (fit G.point z.a.1 z.a.2.1 fun j => cut (most, most) (z.a.2.2 j))
        (maybe (lower (z.a.2.1 + 1) (short most))) _ _ from by
      have : Has _ z.a u := ⟨p⟩
      exact ev_fitShort (k := 256) (.sort _) inj (fun a _ => point_le a) e' (by decide) ev_into
    refine ((((fit_made k).spec E β π ρ z e e').two A).comp (c' := .ite .fst (.pair (.num 1) (.pair (.comp .snd .fst) (.comp .snd .snd))) (.num 0))
      (m' := 16) ?_).le (Lin.le π (by decide +kernel))
    rintro _ ⟨a, b, rfl, p, q⟩
    cases g : fit G.point z.a.1 z.a.2.1 z.a.2.2 with
    | none =>
      rw [g] at p; obtain rfl : a = num 0 := p
      exact ((⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (pair (num 0) b) () (fun _ u => u = num 0) .fst 1).branch (p := False) (m' := 12) (fun _ q => by simp [q])
        False.elim fun _ => evNone).le (by decide)
    | some C =>
      have all (j) (m : j ∈ z.a.1) : cut (most, most) (z.a.2.2 j) = curve z.a.2.1 (fun k => cut (most, most) (C k)) (G.point j) := by
        rw [fit_spec g j m]; exact map_curve (cutL _) ..
      obtain ⟨C', g'⟩ := fit_of_curve all
      rw [g] at p; rw [g'] at q
      exact ((⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (pair a b) () (fun _ u => u = a) .fst 1).branch (p := True) (m'' := 1)
        (fun _ q => by rw [q]; simp; rintro rfl; simpa [Val.fst] using p.1) (fun _ => ⟨_, 10, rfl, ⟨rfl, p.2, fun i l =>
          Sub.out (r := short most) _ _ ((congrArg (short most · _) (fit_unique inj (fun a _ => point_le a) e' g' all i (by omega))).mp (q.2 i l))⟩, le_rfl⟩) fun e => (e trivial).elim).le (by decide),
    Sized.out.trans (by decide +kernel)⟩
theorem wide_made : Made (2 ^ 12) fun c => ∀ (E : Library) (z : Held vals), Ev E z.w (wide z.a) broad c (2 ^ 16) :=
  ⟨_, fun E z => Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code.Late
