import MoulinMajority.Counted.Proof.Programs.SeatOk
import MoulinMajority.Counted.Proof.Programs.SeatPackLe
open Cost MoulinMajority.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {α γ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ} {t : Task G}

variable (G)
theorem signers_made : Grants G (2 ^ 12) task (Task.signers (G := G)) seatSet 43000 1 :=
  ⟨_, fun k E β π _ z => by
    have u := z.ok.2.1
    refine ((Ev.want (e := z.a.slots = 0) (r := sized 2)).branch (fun _ => test_zero)
      (fun e => (inferInstance : Ev E z.w z.a.parties seatSet _ _).as fun _ q => by rwa [signers_eq, if_pos e]) fun e =>
      Ev.rising ((inferInstance : Ev E z.w z.a.partyList _ _ _).firsts (i := signerCount z.a) Ev.wantCode (by decide) (by have := slots_le u; omega))
        (sort_signers e) ((card_le_card (signers_sub _)).trans ((card_old u).trans (by decide)))).le (Lin.le π (by decide +kernel)),
    Sized.out.trans (by decide +kernel)⟩
theorem after_made' : Grants G (2 ^ 13) task (Task.afterCommit (G := G)) task 43200 1 :=
  ⟨.ite (slots_made G).code (.pair (.num 1) (.pair (signers_made G).code (.pair (placeCode 2) (.pair (placeCode 3) (.pair (.num 0) (.num 0)))))) .id,
    fun k E β π _ z => by
    have u := z.ok.2.1
    refine (((slots_made G).spec k E β π ⟨z.a, z.w, Sub.out _ _ z.ok⟩).branch (p := ¬ z.a.slots = 0) (m' := 2 + (43000 + 1 * π + 17 + 1) + 1) (m'' := 1)
      (fun _ q => by rw [q.1]; simp) (fun e => ?_) fun e => (ev_id z.ok).as fun _ q => by rwa [after_zero (not_not.1 e)]).le (by omega)
    have g := task_of_ok (after_ok u) (after_keyed z.ok.2.2)
    have A := (signers_made G).spec k E β π z
    obtain ⟨t, w, ⟨rfl, s⟩, s'⟩ := z
    obtain ⟨S, key, K, rfl, e'⟩ := after_batch e
    refine ((evTag 1).two (A.two (r' := fun _ u => u = code (key, (⟨K.attempts, 0, 0⟩ : Size))) (y := ()) ⟨_, _, rfl, rfl, le_rfl⟩)).as ?_
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, ⟨rfl, -⟩, rfl⟩
    rw [e'] at g ⊢; exact g, Sized.out.trans (by decide +kernel)⟩
variable {G}
section
variable [l : Lends E G k β π] [h : Ev E v t task c m]
instance : Ev E v t.signers seatSet (.comp (signers_made G).code c) (m + (43000 + 1 * π) + 1) := (signers_made G).ev h
instance : Ev E v t.afterCommit task (.comp (after_made' G).code c) (m + (43200 + 1 * π) + 1) := (after_made' G).ev h
end
variable (G) in
theorem packSeats_made : Grants G (2 ^ 13) (_root_.Cost.both task (sized 2)) (fun x : Task G × Bool => holders x.1 x.2) (many seat 128) 43100 1 :=
  ⟨_, fun k E β π _ z => ((Ev.want (e := if z.a.2 then z.a.1.signers else z.a.1.parties) (r := seatSet)).as fun _ q =>
    seatSet_sort q (by simpa [holders] using length_packSeats z.ok.1.2.1 z.a.2)).le (Lin.le π (by decide +kernel)),
    Sized.out.trans (by decide +kernel)⟩
instance [Lends E G k β π] {x : Bool} [h : Ev E v t task c m] [h' : Ev E v x (sized a) c' m'] : Ev E v (holders t x) (many seat 128)
    (.comp (packSeats_made G).code (.pair c c')) (m + m' + 1 + (43100 + 1 * π) + 1) :=
  (packSeats_made G).ev₂ h (h'.as (r' := sized 2) fun _ u => ⟨u.1, u.1 ▸ Small.out x⟩)

namespace Pk
theorem turn_made : Made 1024 fun c => ∀ (α : Type) (r : _root_.Cost.Rep α) E (z : Held (_root_.Cost.both (many r 128) (sized 23))),
    Ev E z.w (z.a.1.rotate z.a.2) (many r 128) c 72000 :=
  ⟨_, fun α r E z => by
    have A : Ev E z.w (z.a.2 % z.a.1.length) (sized _) _ _ := Ev.wantCode
    have e : z.a.1.rotate z.a.2 = if z.a.1 = [] then z.a.1 else z.a.1.rotate (z.a.2 % z.a.1.length) := by
      split_ifs with e; exacts [by rw [e]; simp, List.rotate_mod ..|>.symm]
    rw [e]
    refine' ((Ev.want (e := z.a.1 = []) (r := sized 2)).branch (fun _ => test_zero) (fun g => ?a) fun g => ?b).le ?c
    case b =>
      rw [if_neg g]
      exact call2 (f := List.rotate) (rotate_made.spec α r E) (inferInstance : Ev E z.w z.a.1 (many r 128) _ _)
        (A.upto (N := 129) ((Nat.mod_lt _ (List.length_pos_iff.2 g)).le.trans (z.ok.1.1.trans (by decide))))
    case a => rw [if_pos g]; exact Ev.want
    case c => decide +kernel, Sized.out.trans (by decide +kernel)⟩
end Pk

end MoulinMajority.Counted.Programs
