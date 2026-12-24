-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.SeatPack`.
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatOk
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatPackLe
open Cost MoulinHelped.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {α γ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ} {t : Task G}

variable (G)
theorem after_made' : Grants G (2 ^ 14) task (Task.afterCommit (G := G)) task (2 ^ 28 + 2 ^ 23 + 200) 132 :=
  ⟨.ite (slots_made G).code (.pair (.num 1) (.pair (holders_made G).code (.pair (placeCode 2) (.pair (placeCode 3) (.pair (.num 0) (.pair (.num 0)
    (.comp (.comp .snd (.comp .snd .snd)) (.comp .snd (.comp .snd .snd))))))))) .id,
    fun k E β π _ z => by
    have u := z.ok.2.1
    refine (((slots_made G).spec k E β π ⟨z.a, z.w, Sub.out _ _ z.ok⟩).branch (p := ¬ z.a.slots = 0) (m' := 2 + (2 ^ 28 + 2 ^ 23 + 132 * π + 29 + 1) + 1) (m'' := 1)
      (fun _ q => by rw [q.1]; simp) (fun e => ?_) fun e => (ev_id z.ok).as fun _ q => by rwa [after_zero (not_not.1 e)]).le (by omega)
    have g := task_of_ok (after_ok u) (after_keyed z.ok.2.2)
    have A := (holders_made G).spec k E β π ⟨z.a, z.w, Sub.out _ _ z.ok⟩
    obtain ⟨t, w, ⟨rfl, s⟩, s'⟩ := z
    obtain ⟨S, key, K, rfl, e'⟩ := after_batch e
    refine ((evTag 1).two (A.two (r' := fun _ u => u = code (key, (⟨K.attempts, 0, 0, K.signers⟩ : Size))) (y := ()) ⟨_, _, rfl, rfl, le_rfl⟩)).as ?_
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, ⟨rfl, -⟩, rfl⟩
    rw [e'] at g ⊢; exact g, Sized.out.trans (by decide +kernel)⟩
variable {G}
instance [l : Lends E G k β π] [h : Ev E v t task c m] :
    Ev E v t.afterCommit task (.comp (after_made' G).code c) (m + (2 ^ 28 + 2 ^ 23 + 200 + 132 * π) + 1) := (after_made' G).ev h
variable (G) in
theorem packSeats_made : Grants G (2 ^ 14) (_root_.Cost.both task (sized 2)) (fun x : Task G × Bool => dealtTo x.1 x.2) (many seat 128) (2 ^ 28 + 2 ^ 23 + 100) 132 :=
  ⟨_, fun k E β π _ z => ((Ev.want (e := if z.a.2 then z.a.1.holders else z.a.1.parties) (r := seatSet)).as fun _ q =>
    seatSet_sort q (by simpa [dealtTo] using length_packSeats z.ok.1.2.1 z.a.2)).le (Lin.le π (by decide +kernel)),
    Sized.out.trans (by decide +kernel)⟩
instance [Lends E G k β π] {x : Bool} [h : Ev E v t task c m] [h' : Ev E v x (sized a) c' m'] : Ev E v (dealtTo t x) (many seat 128)
    (.comp (packSeats_made G).code (.pair c c')) (m + m' + 1 + (2 ^ 28 + 2 ^ 23 + 100 + 132 * π) + 1) :=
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

end MoulinHelped.Adaptive.Code
