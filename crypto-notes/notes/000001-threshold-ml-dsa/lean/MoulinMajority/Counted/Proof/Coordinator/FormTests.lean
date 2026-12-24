import MoulinMajority.Counted.Proof.Coordinator.PackSlot
import MoulinMajority.Counted.Proof.Programs.AlgFit
import MoulinMajority.Counted.Proof.Programs.AlgMaj
open Cost MoulinMajority.ByteBlame
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Form
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame (Parts sentForm)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ}
  {l : Link G} {t : Task G} {i j : Party G} {f : Field G}
open MoulinMajority.Counted.Programs.Wire (wl)
open MoulinMajority.Counted.Cheaters.Pack

theorem rounders_in [Lends E G k β π] (h : Ev E v t task c m) : Ev E v (t.rounders.sort (· ≤ ·)) (many (seatIn t) 128)
    (.comp (Made.code (rounders_made G)) c) (m + (2 ^ 16 + 2 * π) + 1) :=
  evIn (inferInstance : Ev E v (t.rounders.sort (· ≤ ·)) _ _ _) Wire.rounders_sub
    (by rw [length_sort]; exact (card_le_card (rounders_sub _)).trans (card_old h.ok))
theorem evFit [Lends E G k β π] {y : Party G → Vals} (ok : t.Ok)
    (h : Ev E v (t.partyList.map fun a => ((a, G.point a), y a), t.f) (Cost.both (many (Cost.both node vals) 256) (upto 63)) c m) :
    Ev E v (fit G.point t.parties t.f y) (maybe (lower (t.f + 1) vals)) (fitCode c) (m + 397 * 2 ^ 38) :=
  ev_fit ok.1 (by have := task_f ok; omega) h

def dyOf (t : Task G) (h : ByteBlame.RoundLog G) : Vals := h[2]?.elim 0 fun y => ((t.rounders.sort (· ≤ ·)).map fun i => toldOf t (y.2.1 i)).sum
theorem dy_eq (h : ByteBlame.RoundLog G) : (typed t h).roundingSum t = fun n => (dyOf t h n).2 := by
  funext n; simp only [RoundLog.roundingSum, typed, dyOf, List.getElem?_map, ← sum_sort]
  cases h[2]? <;> simp [Finset.sum_apply, Prod.snd_sum, (body_eq _).1]
variable (G) in
theorem dy_forms : Forms G (2 ^ 16) (onLink (G := G) past) (fun x => dyOf x.1.task x.2) (fun _ _ => vals) ⟨2 ^ 45 + 2 ^ 39, 0, 0, 2 ^ 9, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · beta_reduce
    have := has_link h
    have (z : Cost.Held (Cost.both (hlOn β x.1.task) (Cost.both (msgs x.1.task) (Cost.both (view (G := G)) (common (G := G) β))))) :=
      rounders_in (E := E) (v := pair w z.w) (t := x.1.task) inferInstance
    apply Ev.le
    · unfold dyOf; exact ev_into
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem points_eq (p : Prop) (y : Party G → ByteBlame.Parts G) : points l p y j = if p then (y j).toCoordinator else
    opened ((y j).head?.map fun x => (x.1.entry l.task j, x.2.headD [])) := by
  unfold points; rw [values_eq]; cases y j <;> rfl
theorem points_off {p : Prop} {y : Party G → ByteBlame.Parts G} (h : ∀ x ∈ y j, x.2 = []) : points l p y j = 0 := by
  unfold points; split_ifs; exacts [values_off h _, values_off h _]
def fitted (l : Link G) (p : Party G → Vals) (o : Option Vals) : Finding G ⊕ Vals × ℕ × (Party G → Vals) :=
  o.elim (.inl { misfit := p }) fun y => .inr (y, (List.range l.live).countP fun n => (y n).1 = 1, fun j => codeword l.task.f (p j) (G.point l.party))
def testedBy (l : Link G) (lists : Prop) (p : Party G → Vals) (due : Option Vals) : Finding G ⊕ Vals × ℕ × (Party G → Vals) :=
  if (l.task.partyList.filter fun j => ∃ d ∈ due, p j ≠ codeword l.task.f d (G.point j)) = [] then
    fitted l p ((if lists then fit G.point l.task.parties l.task.f p else some 0).map (· 0))
  else .inl { blamed := l.task.partyList.filter fun j => ∃ d ∈ due, p j ≠ codeword l.task.f d (G.point j) }
theorem tested_eq (a b : Bool) (q : Prop) (y : Party G → ByteBlame.Parts G) (due : Option Vals) :
    tested' l a b q y due = testedBy l (b ∨ q) (points l (a ∨ q) y) due := by
  unfold tested' testedBy; dsimp only; rw [ite_not]; congr 1
  split_ifs; exacts [by cases fit G.point l.task.parties l.task.f (points l (a ∨ q) y) <;> rfl, rfl]
variable (G) in
theorem testedBy_forms : Forms G (2 ^ 17) (onLink (G := G) fun _ t => Cost.both (sized (α := Prop) 2) (Cost.both (fun p w => table vals p w ∧ ∀ j ∉ t.parties, p j = 0) (maybe vals)))
    (fun x => testedBy x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ x => either (found x.1.task.committee) (Cost.both vals (Cost.both (upto 32) (sparse 0 vals))))
    ⟨132 * 2 ^ 41, 0, 0, 2 ^ 11, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · beta_reduce
    have : Has (Cost.both (wl β) (Cost.both (sized 2) (Cost.both (table vals) (maybe vals)))) x w := ⟨h.1.1, h.2.1, h.2.2.1.1, h.2.2.2⟩
    have F := fit_of h.1
    have f₁ := (task_f F.ok).1
    have S (z : Cost.Held (seat (G := G))) (d : Cost.Held vals) :=
      evSymbols (E := E) (v := pair (pair w z.w) d.w) (n := x.1.task.f) (x := d.a) (o := G.point z.a) (2 ^ 21) (Ev.want (r := Cost.both (upto 63) (Cost.both vals (upto 128)))) f₁
    have A : Ev E w (x.1.task.partyList.filter fun j => ∃ d ∈ x.2.2.2, x.2.2.1 j ≠ codeword x.1.task.f d (G.point j)) (many seat 128) _ _ := Ev.want
    have B := evFit (E := E) (v := w) (y := x.2.2.1) F.ok ev_into
    have (z : Cost.Held (lower (x.1.task.f + 1) vals)) : Ev E (pair w z.w) (z.a 0) _ _ _ := ev_at (ev_snd z.ok) (ev_num 0 1) (by omega)
    have Z : Ev E w (some (0 : ℕ → Vals)) (maybe (lower (x.1.task.f + 1) vals)) (.pair (.num 1) (.num 0)) 4 :=
      ⟨_, _, rfl, ⟨rfl, fun _ _ => (get_zero _).symm ▸ Blank.out (r := vals) (x := 0)⟩, le_rfl⟩
    apply Ev.le
    · apply A.keep; intro u p
      have A := ev_snd (E := E) (v := w) p
      unfold testedBy
      apply (inferInstance : Ev E (pair w u) ((x.1.task.partyList.filter fun j => ∃ d ∈ x.2.2.2, x.2.2.1 j ≠ codeword x.1.task.f d (G.point j)) = [])
        _ _ _).branch (fun _ => test_zero)
      · intro e; rw [if_pos e]
        apply Ev.inRound
        apply Ev.caseOption (fitted x.1 x.2.2.1) (r := vals) Ev.want
        · exact (evFound (ρ := x.1.task.committee) (y := { misfit := some x.2.2.1 }) noSeats noPairs noSeats .nil Ev.want).tag 0 fun _ q => ⟨rfl, q⟩
        · intro y
          exact (ev_pair (ev_snd y.ok) (ev_pair (Ev.want (e := (List.range x.1.live).countP fun n => (y.a n).1 = 1) (r := upto 32))
            (evSparse (S := x.1.task.parties) (f := fun j => codeword x.1.task.f (x.2.2.1 j) (G.point x.1.party)) inferInstance
              (fun z _ => (evSymbols (2 ^ 21) (Ev.want (r := Cost.both (upto 63) (Cost.both vals (upto 128)))) f₁).as (Sub.out _)) (fun j e => by rw [h.2.2.1.2 j e, Road.symbols_zero]) (by decide)))).tag 1 fun _ q => ⟨rfl, q⟩
      · intro e; rw [if_neg e]
        exact (evFound (y := { blamed := _ }) (evSeats A F.ok (List.filter_subset_self _)) noPairs noSeats .nil evNone).tag 0 fun _ q => ⟨rfl, q⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable (G) in
theorem tested_forms : Forms G (2 ^ 18)
    (onLink (G := G) fun _ t => Cost.both (sized (α := Bool) 2) (Cost.both (sized (α := Bool) 2) (Cost.both (sized (α := Prop) 2) (Cost.both (msgs t) (maybe vals)))))
    (fun x => tested' x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (fun _ x => either (found x.1.task.committee) (Cost.both vals (Cost.both (upto 32) (sparse 0 vals)))) testedFee := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · beta_reduce
    have := has_link h
    have F := fit_of h.1
    have off (j) (e : j ∉ x.1.task.partyList) : points x.1 (x.2.1 ∨ x.2.2.2.1) x.2.2.2.2.1 j = 0 := points_off (h.2.2.2.2.1.2 j (seats_eq F.batch ▸ e))
    have M (z : Cost.Held (seatIn x.1.task)) : Ev E (pair w z.w) (x.2.2.2.2.1 z.a) parted _ _ := Ev.want
    have (z : Cost.Held (seatIn x.1.task)) : Ev E (pair w z.w) (x.2.2.2.2.1 z.a).head? (maybe (Cost.both field (many piece 129))) _ _ := Ev.want
    have (z : Cost.Held (seatIn x.1.task)) := call1 (f := opened) (r := maybe (Cost.both form piece)) (opened_made.spec E)
      (ev_into (E := E) (v := pair w z.w) (e := (x.2.2.2.2.1 z.a).head?.map fun y => (y.1.entry x.1.task z.a, y.2.headD [])))
    have A := (evOlds (g := points x.1 (x.2.1 ∨ x.2.2.2.1) x.2.2.2.2.1) (r := vals) F.batch (Ev.want (E := E) (v := w) (r := wl β))
      fun z => evAs (points_eq _ _) Ev.want).as (r' := fun p w => table vals p w ∧ ∀ j ∉ x.1.task.parties, p j = 0)
        fun _ q => ⟨only_table q fun j e => (off j e).symm ▸ Blank.out (r := vals) (x := 0), fun j e => off j (mt mem_olds.1 e)⟩
    apply Ev.le
    · exact evAs (tested_eq ..) ((testedBy_forms G).call (evOn (x := (x.2.2.1 ∨ x.2.2.2.1, _, x.2.2.2.2.2)) h.1.2 inferInstance
        (ev_pair Ev.want (ev_pair A inferInstance))))
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Form
