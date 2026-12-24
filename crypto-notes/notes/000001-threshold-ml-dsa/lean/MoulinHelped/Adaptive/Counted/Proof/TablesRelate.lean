import MoulinHelped.Adaptive.Counted.Proof.Code.AlgKeep
import MoulinHelped.Adaptive.Counted.Proof.Code.SafeBase
import MoulinHelped.Adaptive.Counted.Proof.TablesGrid
/-! # The further pads and the role of the wide masks -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} (k : Kit G)

theorem gap_made : Made (2 ^ 10) fun g => ∀ E (z : Held (Cost.both vals vals)), Ev E z.w (((1, -1) : Twin) • (z.a.1 - z.a.2)) vals g (2 ^ 36) :=
  have : Sized (quote (code ((1, -1) : Twin))) 70 := ⟨(size_quote _).trans_le (size_twin _)⟩
  ⟨_, fun E z => by
    have : Ev E z.w ((1, -1) : Twin) twin (quote (code ((1, -1) : Twin))) 70 := ⟨_, _, run_quote .., twin_code _, size_twin _⟩
    exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem role_made : Part k (2 ^ 14 + 2 ^ 11) (2 ^ 29) 133 (fun _ => any (α := Unit)) (fun _ => sized 2) (fun _ _ _ _ => True)
    fun D j _ d _ => Stored.Role D j d.task :=
  ⟨_, fun E β π _ D j S d w _ u hs _ _ => by
    have := hs.readFallen; have := hs.readParty; have := hs.readSaid
    refine ((Ev.wantCode (e := d.task.attempts = 0)).andThen fun _ => use2 ((Ev.want (e := d.task) (r := task)).two (Ev.want (e := j) (r := seat)))
      (Ev.want (e := D) (r := flags)) fun _ _ ⟨_, _, e, p, p'⟩ p'' => e ▸ @Made.spec _ _ (leads_made G) k E β π _ (Bad.of D) d.task j _ _ _
        (Sub.out _ _ p) p' (mem_fallen (F := D) ▸ p'')).le ?_
    exact Lin.le π (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem relate (T : Tables (G := G)) : Relate k :=
  ⟨_, fun E β π _ D j S d w ⟨h, y, ω, T₅⟩ u hs ⟨h₀, h₁, h₂, h₃⟩ p => by
    have := hs.readFallen; have := hs.readParty; have := hs.readSaid; have : Has (same w) () w := ⟨rfl⟩
    have : Among d.task h := ⟨hs.mem_seats.2 (holders_sub _ (mem_sdiff.1 (mem_of_min p)).1)⟩
    have : Var u h seat .fst 1 := ⟨fun _ => ⟨_, _, rfl, h₀, le_rfl⟩⟩
    have : Var u y.own vals (.comp (placeCode 2) (placeCode 1)) 9 := ⟨fun _ => ⟨_, _, rfl, h₁.2.2.1, le_rfl⟩⟩
    have : Var u (fun i => wideOf (ω.wide i)) (atSeats d.task vals) (.comp (placeCode 1) (placeCode 2)) 9 := ⟨fun _ => ⟨_, _, rfl, h₂.2.1.1, le_rfl⟩⟩
    have : Var u (lateOf ω.π) (atSeats d.task (atSeats d.task arc)) (.comp (placeCode 2) (placeCode 2)) 11 := ⟨fun _ => ⟨_, _, rfl, h₂.2.2.1, le_rfl⟩⟩
    have : Var u T₅ (streams d.task) (.comp .snd (.comp .snd .snd)) 5 := ⟨fun _ => ⟨_, _, rfl, h₃, le_rfl⟩⟩
    obtain ⟨H, e⟩ : ∃ H, H = d.task.holders \ D := ⟨_, rfl⟩
    refine' (((Ev.want (e := seats d.task) (r := many seat 256)).fewer hs.few).keep fun o q => use3 (ev_snd q) (use3 (ev_snd q) (Ev.want (e := T₅))
      ((Ev.want (e := d.task.holders \ D) (r := seatSet)).keep fun s q' => have : Has seatSet H s := ⟨e ▸ q'⟩
        ev_streams (ev_snd q).inRound (by decide) fun a b => Safe.evIte ((Ev.wantCode (e := a.a ∈ H ∧ b.a ∈ H ∧ (a.a = j ∨ b.a = j))).test (by rw [e]))
          (fun _ => Ev.want (e := lateOf ω.π a.a b.a)) fun _ => Ev.blank)
      (T.1.spec E d.task _ _)) (Safe.evIte ((role_made k).ev (x := ()) hs (Ev.want (e := ())) (ev_id trivial) trivial) (fun _ => ?a)
        fun _ => Ev.blank (r := atSeats d.task (atSeats d.task arc))) (T.1.spec E d.task _ _)).le ?b
    case a =>
      have g := call2 (f := fun a b => ((1, -1) : Twin) • (a - b)) (gap_made.spec E) (atSeats.get (E := E) (v := pair (pair w u) o)
        (t := d.task) (f := fun i => wideOf (ω.wide i)) (j := h) (s := vals) Ev.want Ev.wantCode Among.out) (Ev.want (e := y.own) (r := vals))
      exact (ev_five (x := ()) (Ev.want (e := D) (r := flags)) (Ev.want (e := d.task.holders) (r := seatSet)) (show Ev E _ () (fun _ z => z = code Use.online) _ _ from evTag 4) (Ev.want (e := h) (r := seat))
        (table.put (f := 0) (f' := Pi.single j _) Ev.blank (Ev.want (e := j) (r := seat)) g (Pi.single_eq_same ..) fun _ e => Pi.single_eq_of_ne e _)
        (s := fun _ z => Ev E z _ (streams d.task) _ _) fun _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ => g₂ ▸ g₃.1 ▸ @Made.spec _ _ T.2.1 E _ (Bad.of D) d.task _ .online h _ _ _ _
          (mem_fallen (F := D) ▸ g₀) g₁ (fun _ e => hs.mem_seats.2 (holders_sub _ e)) fun i _ => g₄ i).comp fun _ => id
    case b => exact Lin.le π (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem handOver : HandOver k :=
  ⟨_, fun E β π _ D j S d w ⟨y, ω, i, o⟩ u hs ⟨h₀, h₁, h₂, h₃⟩ _ => by
    have := hs.readFallen; have := hs.readParty; have := hs.readSaid; have : Has (same w) () w := ⟨rfl⟩
    have : Var u y.own vals (.comp (placeCode 2) .fst) 7 := ⟨fun _ => ⟨_, _, rfl, h₀.2.2.1, le_rfl⟩⟩
    have : Var u (fun i => wideOf (ω.wide i)) (atSeats d.task vals) (.comp (placeCode 1) (placeCode 1)) 7 := ⟨fun _ => ⟨_, _, rfl, h₁.2.1.1, le_rfl⟩⟩
    have : Var u i seat (placeCode 2) 5 := ⟨fun _ => ⟨_, _, rfl, h₂, le_rfl⟩⟩
    have : Var u o keep (.comp .snd (.comp .snd .snd)) 5 := ⟨fun _ => ⟨_, _, rfl, h₃, le_rfl⟩⟩
    have := (evSort (E := E) (v := pair w u) (S := (d.task.holders \ D).erase j)).among (t := d.task) fun _ e =>
      hs.mem_seats.2 (holders_sub _ (mem_sdiff.1 (mem_of_mem_erase ((mem_sort _).1 e))).1)
    have M : Ev (α := Option (Party G)) E (pair w u) (d.task.holders \ insert j D).min (maybe (seatIn d.task)) _ _ :=
      sdiff_insert d.task.holders D j ▸ min_eq_head _ ▸ Ev.want (e := (((d.task.holders \ D).erase j).sort (· ≤ ·)).head?)
    show Ev E _ (Patch.handOver D j d.task y ω i o) keep _ _
    refine' (Ev.caseOption (fun x : Option (Party G) => x.elim o _) M (Ev.want (e := o)) fun h =>
      (atSeats.get (f := fun i => wideOf (ω.wide i)) (j := h.a) (s := vals) Ev.want Ev.wantCode h.ok.2).keep fun a p => ?a).le ?b
    case a =>
      have : Has vals (wideOf (ω.wide h.a)) a := ⟨p⟩
      have g := call2 (f := fun a b => ((1, -1) : Twin) • (a - b)) (gap_made.spec E) (ev_snd (v := pair (pair w u) h.w) p) (Ev.want (e := y.own) (r := vals))
      have := (role_made k).ev (x := ()) hs (Ev.want (E := E) (v := pair (pair (pair w u) h.w) a) (e := ())) (ev_id trivial) trivial
      have s := Ev.want (E := E) (v := pair (pair (pair w u) h.w) a) (r := keep)
        (e := Pi.single Output.pad (cut (2 ^ 21, 2 ^ 21) (((1, -1) : Twin) • (wideOf (ω.wide h.a) - y.own))))
      have := call2 (f := (· - ·)) (subK.spec E) (Ev.want (e := o) (r := keep)) s
      exact Safe.evIte (Ev.wantCode (e := ¬ Stored.Role D j d.task)) (fun _ => Ev.want) fun _ => Safe.evIte Ev.wantCode (fun _ => Ev.want) fun _ =>
        Safe.evIte Ev.wantCode (fun _ => Ev.want) fun _ => Ev.want
    case b => exact Lin.le π (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
