import MoulinMajority.Adaptive.Counted.Proof.TablesBase
import MoulinMajority.Adaptive.Counted.Proof.ShiftArc
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyMake
import MoulinMajority.Adaptive.Counted.Proof.Code.SimPure
/-! # The move of the deals at a fall, as a program -/
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Shifts
attribute [local instance] Bad.none
open Classical Finset Moulin.Proof MoulinMajority Cost.Val Function Early
open Cost.Data (code)
variable {G : Setup} (k : Kit G) {D : Finset (Party G)} {j : Party G}

theorem gaps_made : Made 9000 fun g => ∀ E β π [Lends E G k β π] D (j : Party G) (t : Task G) u₁ u₂ u₃ u₄, t.receivers = ∅ → Has view t u₁ → Has flags D u₂ →
    Has seat j u₃ → Has (sized 257) t.committee u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (gap D j t) (atSeats t (sized 70)) g (2 ^ 38 + 129 * 2 ^ 10 * π) :=
  ⟨_, fun E β π _ D j t u₁ u₂ u₃ u₄ none _ _ _ _ => by
    have H (y : Held (seatOf t)) : Ev E (pair (pair (pair (pair u₁ u₂) u₃) u₄) y.w) (gap D j t y.a) twin _ _ :=
      have Z := @Simulator.ev_zAt G E (pair (pair (pair (pair u₁ u₂) u₃) u₄) y.w) _ _ _ _ k β π _ (Bad.of D) t.committee (G.point y.a) _ _ Ev.want Ev.want
        ((Ev.want (e := D) (r := flags)).as fun _ p => mem_fallen.symm ▸ p)
      have P := evPoint (k := k) (E := E) (v := pair (pair (pair (pair u₁ u₂) u₃) u₄) y.w) (h := Ev.want (e := j) (r := seat))
      seekAs E _ (if y.a ∈ D then 0 else @zAt (Bad.of D) G t.committee (G.point y.a) * ((G.point y.a : Twin) * (G.point j : Twin)⁻¹)) twin
    exact ((evCells (ρ := seatOf t) (l := t.parties.sort (· ≤ ·)) (n := 128) Ev.want fun y _ => (H y).encoded).as
      fun _ q s hs => q.1 s (by simpa [mem_seats, none] using hs)).le (by simp only [sizes]; omega),
  Sized.out.trans (by decide +kernel)⟩
/-- The dealers that carry the move, in order. -/
def carrierList (D : Finset (Party G)) (j : Party G) (t : Task G) : List (Party G) :=
  (((if t.slots = 0 then t.dealers.toFinset else t.parties).sort (· ≤ ·)).filter fun i => decide (¬ (i = j ∨ i ∈ D))).take (widthOf t)
theorem carrier_lists (d : Transcript G) : Lists (carrierList D j d.task) (Patch.carriers D j d) := by
  refine ⟨((sort_nodup ..).filter _).sublist (List.take_sublist ..), fun a => ?_⟩
  rw [Patch.carriers, List.mem_toFinset, carrierList, ← sort_eq_of (S := (if d.task.slots = 0 then d.task.dealers.toFinset else d.task.parties) \ insert j D)
    ((sortedLT_sort _).pairwise.filter _) (by simp [and_comm])]; rfl
theorem carrier_mem {t : Task G} {a} (h : a ∈ carrierList D j t) : a ∈ t.parties \ D := by
  have := List.mem_of_mem_take h
  split_ifs at this <;> simp at this <;> simp [this, dealers_sub]
theorem carriers_made : Made 3000 fun g => ∀ (G : Setup) E D (j : Party G) (t : Task G) u₁ u₂ u₃, Has view t u₁ → Has flags D u₂ → Has seat j u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (carrierList D j t, widthOf t) (Cost.both (many (seatOf t) 128) (upto 128)) g (2 ^ 22) :=
  ⟨_, fun G E D j t u₁ u₂ u₃ h _ _ => by
    have W : Ev E (pair (pair u₁ u₂) u₃) (widthOf t) (upto 128) _ _ :=
      ((Ev.wantCode (e := if t.slots = 0 then t.width else (t.parties.sort (· ≤ ·)).length - t.f)).upto (by
        split_ifs; exacts [h.out.width.2, (Nat.sub_le ..).trans h.out.old.1])).as fun _ p => by rwa [length_sort] at p
    have S := seek E (pair (pair u₁ u₂) u₃) (if t.slots = 0 then t.dealers.toFinset else t.parties)
    exact (ev_pair (Ev.firsts Ev.want (W.as fun _ => upto_sized) (by decide) (W.most.trans_lt (by decide))) W).le (by decide +kernel),
  Sized.out.trans (by decide +kernel)⟩
theorem move_made : Made 60000 fun g => ∀ (G : Setup) [Fair G] E D (j : Party G) (d : Transcript G) (δ : Bool → Vals) u₁ u₂ u₃ u₄ u₅,
    G.committee j = d.task.committee → d.task.receivers = ∅ → j ∉ D → (d.task.slots ≠ 0 → δ false = 0) → Has view d.task u₁ → Has flags D u₂ → Has seat j u₃ →
    Has (atSeats d.task (sized 70)) (gap D j d.task) u₄ → Has (sides vals) δ u₅ →
    Ev E (pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅) (Patch.shift D j d δ) (streams d.task) g (13 * 2 ^ 47) :=
  ⟨_, fun G _ E D j d δ u₁ u₂ u₃ u₄ u₅ home none hj hδ h₁ h₂ h₃ h₄ h₅ => by
    have e := carrier_lists (D := D) (j := j) d
    have H (z : Held (Cost.both (many (seatOf d.task) 128) (upto 128))) :=
      seekAs E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅) z.w) (z.a.1.map fun b => (b, G.point b)) (many node 128)
    have K w₁ w₂ w₃ w₄ w₅ w₆ p₁ p₂ p₃ p₄ p₅ (p₆ : many (seatOf d.task) 128 (carrierList D j d.task) w₆) :
        Ev E (pair (pair (pair (pair (pair w₁ w₂) w₃) w₄) w₅) w₆) (Patch.shift D j d δ) (streams d.task) _ _ := (evCells (r := arcsOf d.task)
      (f := fun a s => moveOf d.task a s (gap D j d.task s) fun b => lead (Patch.carriers D j d) G.point (widthOf d.task) (δ b) a) (ev_snd p₆) fun y _ =>
      (row_made.spec G E d.task _ _ (widthOf d.task) δ (gap D j d.task) y.a w₁ w₂ w₃ w₄ w₅ _ e none ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ ⟨p₅⟩ ⟨y.ok⟩).atCell).as fun w q a _ s hs => by
        rw [shift_eq h₁.out.ok home none hj hδ (fun g => carrier_mem ((e.mem a).2 g)) (by simpa [mem_seats, none] using hs)]
        by_cases g : a ∈ carrierList D j d.task
        · rw [if_pos ((e.mem a).1 g)]; exact (q.1 a g).1 s hs
        · rw [if_neg fun g' => g ((e.mem a).2 g'), q.2.1 a g, get_zero]; exact Blank.out
    exact ((carriers_made.spec G E D j d.task _ _ _ h₁ h₂ h₃).inRound.inRound.keep fun u p =>
      use4 (((Ev.want (e := d.task) (r := view)).two (ev_snd h₄.out).inRound.inRound).two (H ⟨_, u, p⟩)) (ev_ss p.2) (ev_snd h₅.out).inRound (ev_sf p.1)
        fun _ _ _ _ ⟨_, _, q, ⟨_, _, q', p₁, p₂⟩, p₃⟩ p₄ p₅ p₆ => q ▸ q' ▸ K _ _ _ _ _ _ p₁ p₂ p₃ p₄ p₅ p₆).le (by decide +kernel),
  Sized.out.trans (by decide +kernel)⟩
theorem _root_.MoulinMajority.Adaptive.Code.shift (H : Tables (G := G)) : Shift k :=
  ⟨_, fun E β π _ D j S d w x u hs hx hδ => by
    have := hs.readFallen; have := hs.readParty; have := hs.readSaid
    have T : Ev E (pair w u) d.task task _ _ := (Ev.want (e := d) (r := digest β)).place 0 fun _ p => p.1
    have M := (T.comp ((view_made k).spec E β π d.task)).keep fun u₁ p₁ =>
      (use4 (ev_snd p₁) (Ev.want (e := D) (r := flags)) (Ev.want (e := j) (r := seat)) ((home_made G).ev T).inRound fun _ _ _ _ q₁ q₂ q₃ q₄ =>
        (gaps_made k).spec E β π D j d.task _ _ _ _ hs.home.2.1 ⟨q₁⟩ ⟨q₂⟩ ⟨q₃⟩ ⟨q₄⟩).keep fun u₂ p₂ =>
      use4 ((ev_snd p₁).inRound.two (Ev.want (e := D) (r := flags))) (Ev.want (e := j) (r := seat)) (ev_snd p₂) (ev_sf hx.1).inRound.inRound
        fun _ _ _ _ ⟨_, _, q, q₁, q₂⟩ q₃ q₄ q₅ => q ▸ move_made.spec G E D j d x.1 _ _ _ _ _ hs.home.1 hs.home.2.1 hs.home.2.2.1 hδ ⟨q₁⟩ ⟨q₂⟩ ⟨q₃⟩ ⟨q₄⟩ ⟨q₅⟩
    exact (Code.use3 (((seats_made G).ev T).fewer hs.few) (ev_ss hx.2) M fun _ _ _ => H.1.spec E d.task _ _ _ _ _).le (by omega),
  Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Shifts
