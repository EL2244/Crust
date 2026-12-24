import MoulinMajority.Adaptive.Counted.Proof.Code.SeatPack
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatPackSize
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.Seat
/-! # The holders and lengths of the packed fields on the wire -/
open Cost MoulinMajority.Check MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Seats (Grants)
variable {G : Setup} {k : Kit G} {E : Library} {v : Val} {c c' c'' : Code} {a m m' m'' β π : ℕ} {t : Task G}

theorem rotate_made : Made 512 fun c => ∀ (α : Type) (r : _root_.Cost.Rep α) E (z : Held (_root_.Cost.both (many r 128) (upto 129))),
    Ev E z.w (z.a.1.rotate z.a.2) (many r 128) c (2 ^ 16) :=
  ⟨_, fun α r E z => by
    have e : z.a.1.rotate z.a.2 = z.a.1.drop (z.a.2 % z.a.1.length) ++ z.a.1.take (z.a.2 % z.a.1.length) := List.rotate_eq_drop_append_take_mod
    exact ((e ▸ (inferInstance : Ev E z.w (z.a.1.drop (z.a.2 % z.a.1.length) ++ z.a.1.take (z.a.2 % z.a.1.length)) (many r _) _ _)).fewer
      (by simpa using z.ok.1.1)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem opened_sub {x : Bool} {g : ℕ} {j : Party G} (h : j ∈ openParties t x g) : j ∈ holders t x :=
  List.mem_rotate.1 (List.mem_of_mem_take h)
theorem opened_nodup (t : Task G) (x : Bool) (g : ℕ) : (openParties t x g).Nodup :=
  (List.nodup_rotate.2 (sort_nodup ..)).sublist (List.take_sublist ..)
section
variable [Fair G]
theorem length_packSeats (h : t.Ok) (x : Bool) : (holders t x).length ≤ 128 := by
  have := card_old h; have := card_le_card (signers_sub t); unfold holders; rw [length_sort]; split_ifs <;> omega
namespace Pk
theorem ahead_le (h : t.Ok) (n : ℕ) : ahead t n ≤ 45056 := by have := B_le h; unfold ahead; split_ifs <;> omega
theorem shown_le (h : t.Ok) (n : ℕ) : openedIn t n ≤ 1003456 := by
  have := roots_le h; have := B_le h; have := T_le h; rw [openedIn, ahead, zeroed_eq, rows]; split_ifs <;> omega
theorem clear_le (h : t.Ok) : t.slots * openedIn t 11 ≤ 22936 := by
  have := T_le h; have e : t.slots * openedIn t 11 = 244 * (t.slots * attemptGroups t) := by simp [openedIn, ahead, zeroed_eq, rows]; ring
  omega
theorem told_le (h : t.Ok) : (t.slots - 1) * coverDealings t ≤ 645574 := (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans (coverings_le h).2.2
theorem gives_le (h : t.Ok) (x : Bool) (n : ℕ) : gives t x n ≤ (if x then 243734 else 2006912) := by
  have := count_le h x; have := B_le h; have := zeroed_le h n; have := roots_le h
  unfold gives; cases x <;> simp at * <;> split_ifs <;> omega
theorem reply_le (h : t.Ok) (n : ℕ) : gives t false n + gives t true n + (count t true).2 ≤ long := by
  have := gives_le h false n; have := gives_le h true n; have := count_le h true; simp [long] at *; omega
end Pk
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
theorem ahead_made : Made 256 fun c => ∀ G E (z : Held (_root_.Cost.both (dims (G := G)) (cnt (α := ℕ)))), Ev E z.w (ahead z.a.1 z.a.2) (upto 45056) c 2048 :=
  ⟨_, fun G E z => by
    have := z.ok.1.1; have u := z.ok.1.2.1
    exact (Ev.upto (N := 45056) (Ev.wantCode (e := if z.a.2 = 5 ∨ z.a.2 = 6 then polysPerVector z.a.1 else 0)) (ahead_le u _)).as (fun _ q => by exact q) |>.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : ℕ} {r} [h : Dimmed E v t c m] [h' : Ev E v x r c' m'] [_root_.Cost.Sub r (cnt (α := ℕ))] :
    Ev E v (ahead t x) (upto 45056) (.comp ahead_made.code (.pair c c')) (m + m' + 1 + 2048 + 1) := call2 (f := fun t x => ahead t x) (ahead_made.spec G E) h.ev h'
theorem shown_made : Made 4096 fun c => ∀ G E (z : Held (_root_.Cost.both (dims (G := G)) (cnt (α := ℕ)))), Ev E z.w (openedIn z.a.1 z.a.2) (upto 1003456) c 8192 :=
  ⟨_, fun G E z => by
    have := z.ok.1.1; have u := z.ok.1.2.1
    exact (Ev.upto (N := 1003456) (Ev.wantCode (e := ahead z.a.1 z.a.2 + zeroed z.a.1 z.a.2 + if z.a.2 = 11 then 242 * attemptGroups z.a.1 else 0)) (shown_le u _)).as (fun _ q => by exact q) |>.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : ℕ} {r} [h : Dimmed E v t c m] [h' : Ev E v x r c' m'] [_root_.Cost.Sub r (cnt (α := ℕ))] :
    Ev E v (openedIn t x) (upto 1003456) (.comp shown_made.code (.pair c c')) (m + m' + 1 + 8192 + 1) := call2 (f := fun t x => openedIn t x) (shown_made.spec G E) h.ev h'
theorem gives_made : Made (2 ^ 15) fun c => ∀ G E (z : Held (_root_.Cost.both (dims (G := G)) (_root_.Cost.both (sized (α := Bool) 2) cnt))),
    Ev E z.w (gives z.a.1 z.a.2.1 z.a.2.2) (upto 2006912) c 41500 :=
  ⟨_, fun G E z => by
    have := z.ok.1.1; have u := gives_le z.ok.1.2.1 z.a.2.1 z.a.2.2
    simp only [gives, mem_Icc] at *
    exact (Ev.upto Ev.wantCode (u.trans (by split_ifs <;> decide))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : Bool} {y : ℕ} {r : _root_.Cost.Rep ℕ} [h : Dimmed E v t c m] [h' : Ev E v x (sized a) c' m'] [h'' : Ev E v y r c'' m''] [_root_.Cost.Sub r cnt] :
    Ev E v (gives t x y) (upto 2006912) (.comp gives_made.code (.pair c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + 41500 + 1) :=
  call2 (f := fun t (z : Bool × ℕ) => gives t z.1 z.2) (gives_made.spec G E) h.ev
    ((h'.as (r' := sized 2) fun _ u => ⟨u.1, u.1 ▸ Small.out x⟩).two h'' |>.as (r' := _root_.Cost.both (sized 2) r) (e' := (x, y)) fun _ ⟨_, _, e, p, q⟩ => e ▸ ⟨p, q⟩)
end Pk
end MoulinMajority.Adaptive.Code
