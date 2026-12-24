import MoulinMajority.Adaptive.Counted.Proof.Code.SeatParts
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.Port
import MoulinMajority.Adaptive.Static.Proof.AlgSeats
import MoulinMajority.Counted.Proof.Programs.ByteRep
/-! # The numbers and partners of a party on the wire -/
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v : Val} {c c' : Code} {a m m' β π : ℕ} {t : Task G} {j : Party G}

theorem nodup_seats (h : t.Ok) : (seats t).Nodup :=
  List.nodup_append.2 ⟨sort_nodup .., sort_nodup .., fun _ u _ u' e => disjoint_left.1 (disjoint_old_new h) (by simpa [Task.partyList] using u)
    (by simpa [Task.receiverList, e] using u')⟩
theorem partners_sub {i : Party G} (h : j ∈ t.partners i) : j ∈ seats t := by
  have := List.mem_of_mem_erase h
  split_ifs at this; exacts [this, seats_sub (x := false) this]
theorem number_le [Fair G] (t : Task G) (j : Party G) : t.number j ≤ 256 := by have := point_le j; unfold Task.number; split_ifs <;> omega
instance : Small OnBytes.StreamId 52 := ⟨fun x => by
  have h1 := Small.out x.1; have h2 := Small.out (α := Bool) x.2.1
  have h3 := size_le_of_lt x.2.2.1.isLt; have h4 := size_le_of_lt x.2.2.2.isLt
  change (code x.1).size + ((code x.2.1).size + ((code x.2.2.1.val).size + (code x.2.2.2.val).size + 1) + 1) + 1 ≤ 52; omega⟩
theorem eraseList_made : Made 512 fun c => ∀ (G : Setup) [Fair G] E (z : Held (Cost.both (many (seat (G := G)) 256) seat)), z.a.1.Nodup →
    Ev E z.w (z.a.1.erase z.a.2) (many seat 256) c (2 ^ 18) :=
  ⟨_, fun G _ E z h => by
    have e : z.a.1.erase z.a.2 = z.a.1.filter fun x => decide (¬ x = z.a.2) := by
      rw [h.erase_eq_filter]; congr 1; funext y; exact Bool.eq_iff_iff.2 (by simp)
    rw [e]; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [l : Lends E G k β π] [h : Ev E v t task c m] : Ev E v t.roundingRow thin (.comp (f_made G).code c) (m + (256 + 1 * π) + 1) :=
  ((f_made G).ev h).as fun _ u => ⟨t.f, (task_f h.ok).1, u.2, narrow_eq h.ok, u.1⟩
variable (G) in
theorem number_made : Grants G (2 ^ 11) (Cost.both rough seat) (fun x : Task G × Party G => x.1.number x.2) (upto 256) (2 ^ 19) 2 :=
  ⟨_, fun k E β π _ z => ((Ev.wantCode (e := if z.a.2 ∈ z.a.1.receivers then 128 + G.point z.a.2 else G.point z.a.2)).upto (number_le ..)).le
    (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
instance [l : Lends E G k β π] {ρ} [h : Ev E v t ρ c m] [Tasks ρ] [h' : Ev E v j (sized a) c' m'] : Ev E v (t.number j) (upto 256) (.comp (number_made G).code (.pair c c'))
    (m + m' + 1 + (2 ^ 19 + 2 * π) + 1) := (number_made G).ev₂ h h'.party
variable (G)
theorem part_made : Grants G (2 ^ 13) (Cost.both task seat) (fun x : Task G × Party G => x.1.part x.2) (sized 18) (2 ^ 20) 3 :=
  ⟨_, fun k E β π _ z => by
    have e : z.a.1.part z.a.2 = if z.a.1.receivers = ∅ then Groups.le 1 (z.a.1.number z.a.2) else Groups.le 2 (z.a.1.number z.a.2) := by
      unfold Task.part; split_ifs <;> rfl
    simp only [e]; exact Ev.want.le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
theorem partners_made : Grants G (2 ^ 14) (Cost.both task seat) (fun x : Task G × Party G => x.1.partners x.2) (many seat 256) (2 ^ 20) 6 :=
  ⟨_, fun k E β π _ z => by
    have h : Ev E z.w (if z.a.2 ∈ z.a.1.dealers ∨ ¬ z.a.1.slots = 0 then seats z.a.1 else z.a.1.dealers, z.a.2) (Cost.both (many seat 256) seat) _ _ :=
      Ev.want
    exact (h.comp fun u p => eraseList_made.spec G E ⟨_, u, p⟩ (by
      dsimp only; split_ifs; exacts [nodup_seats z.ok.1.2.1, (dealers_rising _).imp ne_of_lt])).le
      (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
variable {G} [l : Lends E G k β π] [h : Ev E v t task c m] [h' : Ev E v j (sized a) c' m']
instance : Ev E v (t.part j) (sized 18) (.comp (part_made G).code (.pair c c')) (m + m' + 1 + (2 ^ 20 + 3 * π) + 1) := (part_made G).ev₂ h h'.party
instance : Ev E v (t.partners j) (many seat 256) (.comp (partners_made G).code (.pair c c')) (m + m' + 1 + (2 ^ 20 + 6 * π) + 1) :=
  (partners_made G).ev₂ h h'.party
end MoulinMajority.Adaptive.Code
