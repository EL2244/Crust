-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.SeatPackSize`.
import Cost.Proof.ShapeMore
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

def dims : _root_.Cost.Rep (Task G) := fun t w => Fair G ∧ t.Ok ∧ w = code (t.f, t.slots, t.attempts, #t.parties, #t.signers)
variable (G) in
theorem dims_made : Grants G (2 ^ 11) task (fun t : Task G => t) dims (2 ^ 14 + 2 ^ 13) 2 :=
  ⟨_, fun k E β π _ z => ((Ev.wantCode (e := (z.a.f, z.a.slots, z.a.attempts, z.a.partyList.length, #z.a.signers))).as fun _ q =>
    ⟨inferInstance, z.ok.2.1, by rw [q.1, Task.partyList, length_sort]⟩).le (Lin.le π (by decide +kernel)), Sized.out.trans (by decide +kernel)⟩
class Dimmed (E : Library) (v : Val) (t : Task G) (c : outParam Code) (n : outParam ℕ) : Prop where ev : Ev E v t dims c n
instance (priority := 900) [Lends E G k β π] [h : Ev E v t task c m] :
    Dimmed E v t (.comp (dims_made G).code c) (m + (2 ^ 14 + 2 ^ 13 + 2 * π) + 1) := ⟨(dims_made G).ev h⟩
instance [h : Ev E v t dims c m] : Dimmed E v t c m := ⟨h⟩
section
variable [h : Ev E v t dims c m]
instance (priority := 1100) : Ev E v t.f (upto 63) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ ⟨_, u, e⟩ => e ▸ ⟨_, _, rfl, ⟨rfl, (task_f u).2.1⟩, le_rfl⟩
instance (priority := 1100) : Ev E v t.slots (upto 63) (.comp (placeCode 1) c) (m + 3 + 1) :=
  h.comp fun _ ⟨_, u, e⟩ => e ▸ ⟨_, _, rfl, ⟨rfl, (slots_le u).1⟩, le_rfl⟩
instance (priority := 1100) : Ev E v t.attempts (upto 32) (.comp (placeCode 2) c) (m + 5 + 1) :=
  h.comp fun _ ⟨_, u, e⟩ => e ▸ ⟨_, _, rfl, ⟨rfl, tries_le u⟩, le_rfl⟩
instance (priority := 1100) : Ev E v #t.parties (upto 128) (.comp (placeCode 3) c) (m + 7 + 1) :=
  h.comp fun _ ⟨_, u, e⟩ => e ▸ ⟨_, _, rfl, ⟨rfl, card_old u⟩, le_rfl⟩
instance (priority := 1200) : Ev E v #t.signers (upto 128) (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) c) (m + 7 + 1) :=
  h.comp fun _ ⟨_, u, e⟩ => e ▸ ⟨_, _, rfl, ⟨rfl, (card_signers' u).2⟩, le_rfl⟩
end
instance {x : ℕ} {r} [h : Ev E v (if x = 0 then 0 else 128 + x) r c m] : Ev E v (slotAt x) r c m := h
namespace Pk
abbrev Counts (s : ℕ) (f : ∀ {G : Setup}, Task G → ℕ) (N n : ℕ) : Prop :=
  Made s fun c => ∀ G E (z : Held (dims (G := G))), Ev E z.w (f z.a) (upto N) c n
theorem audits_made : Counts 128 (fun t => t.audits) 32 256 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := z.ok.2.1
    exact (Ev.upto (N := 32) (Ev.wantCode (e := if z.a.slots = 0 then z.a.attempts else if 4 ≤ z.a.attempts / 4 then z.a.attempts / 4 else 4)) (by have := audits_le u; unfold Task.audits at this; split_ifs at * <;> omega)).as (fun _ q => by unfold Task.audits; convert q using 2) |>.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Dimmed E v t c m] : Ev E v (t.audits) (upto 32) (.comp audits_made.code c) (m + 256 + 1) :=
  call1 (f := fun t => t.audits) (audits_made.spec G E) h.ev
theorem cands_made : Counts 256 (fun t => t.candidates) 64 512 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := z.ok.2.1
    exact (Ev.upto (N := 64) (Ev.wantCode (e := z.a.attempts + z.a.audits)) (cands_le u)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Dimmed E v t c m] : Ev E v (t.candidates) (upto 64) (.comp cands_made.code c) (m + 512 + 1) :=
  call1 (f := fun t => t.candidates) (cands_made.spec G E) h.ev
theorem guardP_made : Counts 128 (fun t => t.macCount.1) 41092 256 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := z.ok.2.1
    exact (Ev.upto (N := 41092) (Ev.wantCode (e := 4 + 1284 * z.a.attempts)) (guards_le u).1).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem guardQ_made : Counts 256 (fun t => t.macCount.2) 34560 512 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := z.ok.2.1
    exact (Ev.upto (N := 34560) (Ev.wantCode (e := 1536 + (8 + 8 * #z.a.signers) * z.a.attempts)) (guards_le u).2).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) evGuard1 [h : Dimmed E v t c m] : Ev E v t.macCount.1 (upto 41092) (.comp guardP_made.code c) (m + 256 + 1) :=
  call1 (f := fun t => t.macCount.1) (guardP_made.spec G E) h.ev
instance (priority := 1100) evGuard2 [h : Dimmed E v t c m] : Ev E v t.macCount.2 (upto 34560) (.comp guardQ_made.code c) (m + 512 + 1) :=
  call1 (f := fun t => t.macCount.2) (guardQ_made.spec G E) h.ev
instance (priority := 1100) [h : Dimmed E v t c m] : Ev E v t.macCount.1 (sized 17) (.comp guardP_made.code c) (m + 256 + 1) :=
  evGuard1.as fun _ u => ⟨u.1, u.1 ▸ size_le_of_lt (d := 16) (u.2.trans_lt (by decide))⟩
instance (priority := 1100) [h : Dimmed E v t c m] : Ev E v t.macCount.2 (sized 17) (.comp guardQ_made.code c) (m + 512 + 1) :=
  evGuard2.as fun _ u => ⟨u.1, u.1 ▸ size_le_of_lt (d := 16) (u.2.trans_lt (by decide))⟩
instance [h : Dimmed E v t c m] : Ev E v t.macCount (_root_.Cost.both (upto 41092) (upto 34560)) (.pair (.comp guardP_made.code c) (.comp guardQ_made.code c))
    (m + 256 + 1 + (m + 512 + 1) + 1) := (evGuard1.two evGuard2).as fun _ ⟨_, _, e, p, q⟩ => e ▸ ⟨p, q⟩
theorem d_made : Counts 64 (fun t => deg t) 63 128 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := z.ok.2.1
    exact (Ev.upto (N := 63) (Ev.wantCode (e := z.a.f + z.a.slots - 1)) (d_le u)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Dimmed E v t c m] : Ev E v (deg t) (upto 63) (.comp d_made.code c) (m + 128 + 1) :=
  call1 (f := fun t => deg t) (d_made.spec G E) h.ev
theorem c_made : Counts 64 (fun t => polysPerUnit t) 128 256 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := z.ok.2.1
    exact (Ev.upto (N := 128) (Ev.wantCode (e := (256 + z.a.slots - 1) / z.a.slots)) ((c_le u).1)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Dimmed E v t c m] : Ev E v (polysPerUnit t) (upto 128) (.comp c_made.code c) (m + 256 + 1) :=
  call1 (f := fun t => polysPerUnit t) (c_made.spec G E) h.ev
theorem T_made : Counts 64 (fun t => attemptGroups t) 16 256 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := z.ok.2.1
    exact (Ev.upto (N := 16) (Ev.wantCode (e := (z.a.attempts + z.a.slots - 1) / z.a.slots)) ((T_le u).1)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Dimmed E v t c m] : Ev E v (attemptGroups t) (upto 16) (.comp T_made.code c) (m + 256 + 1) :=
  call1 (f := fun t => attemptGroups t) (T_made.spec G E) h.ev
theorem B_made : Counts 128 (fun t => polysPerVector t) 45056 512 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := z.ok.2.1
    exact (Ev.upto (N := 45056) (Ev.wantCode (e := 11 * polysPerUnit z.a * z.a.attempts)) ((B_le u).1)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Dimmed E v t c m] : Ev E v (polysPerVector t) (upto 45056) (.comp B_made.code c) (m + 512 + 1) :=
  call1 (f := fun t => polysPerVector t) (B_made.spec G E) h.ev
theorem width_made : Counts 64 (fun t => Packed.width t) 127 64 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := z.ok.2.1
    exact (Ev.upto (N := 127) (Ev.wantCode (e := #z.a.parties - z.a.f)) (width_most u)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Dimmed E v t c m] : Ev E v (Packed.width t) (upto 127) (.comp width_made.code c) (m + 64 + 1) :=
  call1 (f := fun t => Packed.width t) (width_made.spec G E) h.ev
theorem roots_made : Counts 256 (fun t => roots t) 1003456 1024 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := z.ok.2.1
    exact (Ev.upto (N := 1003456) (Ev.wantCode (e := 22 * polysPerVector z.a + 764 * attemptGroups z.a)) (roots_le u)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Dimmed E v t c m] : Ev E v (roots t) (upto 1003456) (.comp roots_made.code c) (m + 1024 + 1) :=
  call1 (f := fun t => roots t) (roots_made.spec G E) h.ev
theorem mixing_made : Counts 512 (fun t => mixing t) 30592 1024 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := z.ok.2.1
    exact (Ev.upto (N := 30592) (Ev.wantCode (e := polysPerUnit z.a * ((11 * z.a.attempts + Packed.width z.a - 1) / Packed.width z.a))) ((mixing_le u).2)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Dimmed E v t c m] : Ev E v (mixing t) (upto 30592) (.comp mixing_made.code c) (m + 1024 + 1) :=
  call1 (f := fun t => mixing t) (mixing_made.spec G E) h.ev
theorem tied_made : Counts 1024 (fun t => tied t) 30159 2048 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := z.ok.2.1
    exact (Ev.upto (N := 30159) (Ev.wantCode (e := (11 * polysPerUnit z.a * z.a.candidates + 242 * attemptGroups z.a + Packed.width z.a - 1) / Packed.width z.a)) ((tied_le u).2.1)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Dimmed E v t c m] : Ev E v (tied t) (upto 30159) (.comp tied_made.code c) (m + 2048 + 1) :=
  call1 (f := fun t => tied t) (tied_made.spec G E) h.ev
theorem products_made : Counts 2048 (fun t => (plan t).products) 3750033 8192 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := z.ok.2.1
    exact (Ev.upto (N := 3750033) (Ev.wantCode (e := 82 * polysPerVector z.a + 3457 * attemptGroups z.a + polysPerUnit z.a + 1 + (2816 * z.a.attempts - (82 * polysPerVector z.a + 3457 * attemptGroups z.a + polysPerUnit z.a + 1)))) (by have : max (82 * polysPerVector z.a + 3457 * attemptGroups z.a + polysPerUnit z.a + 1) (2816 * z.a.attempts) ≤ _ := products_le u; omega)).as (fun _ q => by change upto _ (max (82 * polysPerVector z.a + 3457 * attemptGroups z.a + polysPerUnit z.a + 1) (2816 * z.a.attempts)) _; convert q using 1; omega) |>.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Dimmed E v t c m] : Ev E v ((plan t).products) (upto 3750033) (.comp products_made.code c) (m + 8192 + 1) :=
  call1 (f := fun t => (plan t).products) (products_made.spec G E) h.ev
theorem evSmall (b : ℕ) (e : b < 2 ^ 11 := by decide) : Ev E v b (sized 12) (.num b) 12 := ⟨_, _, rfl, ⟨rfl, size_le_of_lt e⟩, size_le_of_lt e⟩
theorem evWhen {x y : ℕ} (a b : ℕ) (h : Ev E v x cnt c m) (h' : Ev E v y (sized 12) c' m') (e : a < 2 ^ 4 := by decide)
    (e' : b < 2 ^ 11 := by decide) : Ev E v (if x = a then b else y) (sized 12) (.ite (ap .eq c (.num a)) (.num b) c') (m + max 12 m' + 314) :=
  have : Ev E v a (sized 5) (.num a) 5 := ⟨_, _, rfl, ⟨rfl, size_le_of_lt e⟩, size_le_of_lt e⟩
  ((inferInstance : Ev E v (x = a) (sized 2) (ap .eq c (.num a)) _).branch (m' := 12) (fun _ => test_zero)
    (fun g => ⟨_, _, rfl, by rw [if_pos g]; exact ⟨rfl, size_le_of_lt e'⟩, size_le_of_lt e'⟩) fun g => by rwa [if_neg g]).le (by omega)
theorem rows_made : Made 512 fun c => ∀ E (z : Held (cnt (α := ℕ))), Ev E z.w (rows z.a) (sized 12) c 2300 :=
  ⟨_, fun E z => have h := ev_id z.ok
    (evWhen 5 320 h (evWhen 6 352 h (evWhen 7 373 h (evWhen 8 75 h (evWhen 9 30 h (evWhen 10 15 h (evWhen 11 2 h (evSmall 0)))))))).le
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem before_made : Made 512 fun c => ∀ E (z : Held (cnt (α := ℕ))), Ev E z.w (before z.a) (sized 12) c 2300 :=
  ⟨_, fun E z => by
    have h := ev_id (E := E) z.ok
    have g := evWhen 6 320 h (evWhen 7 672 h (evWhen 8 1045 h (evWhen 9 1120 h (evWhen 10 1150 h (evWhen 11 1165 h (evSmall 1167))))))
    exact ((Ev.want (e := z.a ≤ 5) (r := sized 2)).branch (fun _ => test_zero) (fun e => (evSmall 0).as fun _ q => by rwa [before, if_pos e])
      fun e => g.as fun _ q => by rwa [before, if_neg e]).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : ℕ} {r} [h : Ev E v x r c m] [_root_.Cost.Sub r cnt] : Ev E v (rows x) (sized 12) (.comp rows_made.code c) (m + 2300 + 1) := call1 (rows_made.spec E) h
instance {x : ℕ} {r} [h : Ev E v x r c m] [_root_.Cost.Sub r cnt] : Ev E v (before x) (sized 12) (.comp before_made.code c) (m + 2300 + 1) :=
  call1 (before_made.spec E) h
theorem degree_made : Made 128 fun c => ∀ G E (z : Held (_root_.Cost.both (dims (G := G)) (sized (α := Bool) 2))), Ev E z.w (degree z.a.1 z.a.2) (upto 63) c 256 :=
  ⟨_, fun G E z => by
    have := z.ok.1.1; have u := z.ok.1.2.1
    exact (Ev.upto (N := 63) (Ev.wantCode (e := if z.a.2 then z.a.1.f else deg z.a.1)) (degree_le u _)).as (fun _ q => by exact q) |>.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : Bool} {r} [h : Dimmed E v t c m] [h' : Ev E v x r c' m'] [_root_.Cost.Sub r (sized (α := Bool) 2)] :
    Ev E v (degree t x) (upto 63) (.comp degree_made.code (.pair c c')) (m + m' + 1 + 256 + 1) := call2 (f := fun t x => degree t x) (degree_made.spec G E) h.ev h'
theorem rest_made : Made 2048 fun c => ∀ G E (z : Held (_root_.Cost.both (dims (G := G)) (sized (α := Bool) 2))), Ev E z.w (rest z.a.1 z.a.2) (upto 170606) c 4096 :=
  ⟨_, fun G E z => by
    have := z.ok.1.1; have u := z.ok.1.2.1
    exact (Ev.upto (N := 170606) (Ev.wantCode (e := Packed.width z.a.1 * if z.a.2 then z.a.1.slots * tied z.a.1 else mixing z.a.1)) ((rest_le u z.a.2).trans (by split_ifs <;> decide))).as (fun _ q => by exact q) |>.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : Bool} {r} [h : Dimmed E v t c m] [h' : Ev E v x r c' m'] [_root_.Cost.Sub r (sized (α := Bool) 2)] :
    Ev E v (rest t x) (upto 170606) (.comp rest_made.code (.pair c c')) (m + m' + 1 + 4096 + 1) := call2 (f := fun t x => rest t x) (rest_made.spec G E) h.ev h'
theorem zeroed_made : Made 2048 fun c => ∀ G E (z : Held (_root_.Cost.both (dims (G := G)) (cnt (α := ℕ)))), Ev E z.w (zeroed z.a.1 z.a.2) (upto 1003456) c 4096 :=
  ⟨_, fun G E z => by
    have := z.ok.1.1; have u := z.ok.1.2.1
    exact (Ev.upto (N := 1003456) (Ev.wantCode (e := if z.a.2 ≤ 3 then roots z.a.1 else if z.a.2 = 4 then 3 * polysPerVector z.a.1 + 764 * attemptGroups z.a.1 else rows z.a.2 * attemptGroups z.a.1)) (by have := zeroed_le u z.a.2; rwa [zeroed_eq] at this)).as (fun _ q => by rwa [zeroed_eq]) |>.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : ℕ} {r} [h : Dimmed E v t c m] [h' : Ev E v x r c' m'] [_root_.Cost.Sub r (cnt (α := ℕ))] :
    Ev E v (zeroed t x) (upto 1003456) (.comp zeroed_made.code (.pair c c')) (m + m' + 1 + 4096 + 1) := call2 (f := fun t x => zeroed t x) (zeroed_made.spec G E) h.ev h'
theorem start_made : Made 4096 fun c => ∀ G E (z : Held (_root_.Cost.both (dims (G := G)) (cnt (α := ℕ)))), Ev E z.w (start z.a.1 z.a.2) (upto 1169520) c 8192 :=
  ⟨_, fun G E z => by
    have := z.ok.1.1; have u := z.ok.1.2.1
    exact (Ev.upto (N := 1169520) (Ev.wantCode (e := if z.a.2 ≤ 3 then 0 else if z.a.2 = 4 then roots z.a.1 else roots z.a.1 + (3 * polysPerVector z.a.1 + (764 + before z.a.2) * attemptGroups z.a.1))) (by have := start_le u z.a.2; rwa [start_eq] at this)).as (fun _ q => by rwa [start_eq]) |>.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : ℕ} {r} [h : Dimmed E v t c m] [h' : Ev E v x r c' m'] [_root_.Cost.Sub r (cnt (α := ℕ))] :
    Ev E v (start t x) (upto 1169520) (.comp start_made.code (.pair c c')) (m + m' + 1 + 8192 + 1) := call2 (f := fun t x => start t x) (start_made.spec G E) h.ev h'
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
theorem coverings_made : Counts 8192 (fun t => coverDealings t) 645574 16384 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := z.ok.2.1
    exact (Ev.upto (N := 645574) (Ev.wantCode (e := mixing z.a + tied z.a + (start z.a 12 + Packed.width z.a - 1) / Packed.width z.a)) ((coverings_le u).2.1)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Dimmed E v t c m] : Ev E v (coverDealings t) (upto 645574) (.comp coverings_made.code c) (m + 16384 + 1) :=
  call1 (f := fun t => coverDealings t) (coverings_made.spec G E) h.ev

theorem argmin_map (f : γ → ℕ) (g : α → γ) (l : List α) : (l.map g).argmin f = (l.argmin fun x => f (g x)).map g := by
  have key : ∀ (l : List α) (o : Option α), (l.map g).foldl (List.argAux fun b c => f b < f c) (o.map g) =
      (l.foldl (List.argAux fun b c => f (g b) < f (g c)) o).map g := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons x l ih =>
      intro o; rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← ih]
      cases o <;> simp only [List.argAux, Option.map]
      split_ifs <;> rfl
  exact key l none
def powers : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536]
theorem k1_eq (P : Plan) : P.k1 = (powers.argmin fun x => x + (P.products + x - 1) / x).getD 1 := by
  rw [show powers = (List.range 17).map (2 ^ ·) by decide, argmin_map, Plan.k1]
  exact (Option.getD_map (2 ^ ·) 0 _).symm
theorem powers_made : Made 256 fun g => ∀ E v, Ev E v powers (many (sized 18) 17) g 256 :=
  ⟨quote (code powers), fun E v => ⟨_, _, run_quote E v _, (many_code (r := sized 18) fun x hx => ⟨rfl, by revert x; decide +kernel⟩).le (by decide),
    by decide +kernel⟩, (size_quote _).trans_le (by decide +kernel)⟩
instance : Ev E v powers (many (sized 18) 17) powers_made.code 256 := powers_made.spec E v
theorem first_made : Made 1024 fun c => ∀ E (z : Held (upto 3750033)),
    Ev E z.w ((powers.argmin fun x => x + (z.a + x - 1) / x).getD 1) (sized 18) c 16384 :=
  ⟨_, fun E z => Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem k1_made : Counts 4096 (fun t => (plan t).k1) 2048 24580 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := z.ok.2.1
    exact (Ev.upto (N := 2048) (((products_made.spec G E z).comp (c' := first_made.code) (m' := 16384) (r' := sized 18)
      (e' := (plan z.a).k1) fun w q => by rw [k1_eq]; exact first_made.spec E ⟨_, w, q⟩))
      (lengths_le u).2.1).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance [h : Dimmed E v t c m] : Ev E v (plan t).k1 (upto 2048) (.comp k1_made.code c) (m + 24580 + 1) := call1 (f := fun t => (plan t).k1) (k1_made.spec G E) h.ev
theorem lengths_made : Made 8192 fun c => ∀ G E (z : Held (dims (G := G))),
    Ev E z.w ((plan z.a).k1, (plan z.a).k2) (_root_.Cost.both (upto 2048) (upto 2049)) c 34000 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := lengths_le z.ok.2.1
    have A : Ev E z.w ((plan z.a).k1, (plan z.a).products) (_root_.Cost.both (upto _) (upto _)) _ _ := inferInstance
    exact ((A.once (f := fun y => (y.1, (y.2 + y.1 - 1) / y.1)) (r' := _root_.Cost.both (upto 2048) (sized _)) fun y => inferInstance).as
      fun _ q => ⟨q.1, q.2.1, u.2.2⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Dimmed E v t c m] : Ev E v (plan t).k2 (upto 2049) (.comp .snd (.comp lengths_made.code c)) (m + 34000 + 1 + 1 + 1) :=
  (call1 (f := fun t => ((plan t).k1, (plan t).k2)) (lengths_made.spec G E) h.ev).comp (c' := .snd) (m' := 1)
    (e' := (plan t).k2) fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩
theorem both_made : Counts 8300 (fun t => 16 * (plan t).k1 + 16 * (plan t).k2) 62080 34300 :=
  ⟨_, fun G E z => by
    have := z.ok.1; have u := lengths_le z.ok.2.1
    have A := (lengths_made.spec G E z).once (f := fun y => 16 * y.1 + 16 * y.2) (r' := sized _) fun y => inferInstance
    exact (Ev.upto (N := 62080) A (by omega)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) [h : Dimmed E v t c m] :
    Ev E v (16 * (plan t).k1 + 16 * (plan t).k2) (sized (wd 62080)) (.comp both_made.code c) (m + 34300 + 1) :=
  (call1 (f := fun t => 16 * (plan t).k1 + 16 * (plan t).k2) (both_made.spec G E) h.ev).as fun _ => upto_sized
theorem countP_made : Made 17400 fun c => ∀ G E (z : Held (_root_.Cost.both (dims (G := G)) (sized (α := Bool) 2))), Ev E z.w ((count z.a.1 z.a.2).1) (upto 1230728) c 41984 :=
  ⟨_, fun G E z => by
    have := z.ok.1.1; have u := z.ok.1.2.1
    exact (Ev.upto (N := 1230728) (Ev.wantCode (e := if z.a.2 then rest z.a.1 z.a.2 + 2856 + 256 * z.a.1.attempts + (16 * (plan z.a.1).k1 + 16 * (plan z.a.1).k2) + z.a.1.macCount.1 else rest z.a.1 z.a.2 + start z.a.1 11 + 24)) (by have := (count_le u z.a.2).1; unfold count at this; split_ifs at * <;> omega)).as (fun _ q => by unfold count; split_ifs at * <;> simpa only [Nat.add_assoc] using q) |>.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) evCount1 {x : Bool} {r} [h : Dimmed E v t c m] [h' : Ev E v x r c' m'] [_root_.Cost.Sub r (sized (α := Bool) 2)] :
    Ev E v ((count t x).1) (upto 1230728) (.comp countP_made.code (.pair c c')) (m + m' + 1 + 41984 + 1) := call2 (f := fun t x => (count t x).1) (countP_made.spec G E) h.ev h'
instance (priority := 1100) {x : Bool} {r} [h : Dimmed E v t c m] [h' : Ev E v x r c' m'] [_root_.Cost.Sub r (sized (α := Bool) 2)] :
    Ev E v ((count t x).1) (sized (wd 1230728)) (.comp countP_made.code (.pair c c')) (m + m' + 1 + 41984 + 1) := evCount1.as fun _ => upto_sized
theorem countQ_made : Made 1024 fun c => ∀ G E (z : Held (_root_.Cost.both (dims (G := G)) (sized (α := Bool) 2))), Ev E z.w ((count z.a.1 z.a.2).2) (upto 214816) c 2048 :=
  ⟨_, fun G E z => by
    have := z.ok.1.1; have u := z.ok.1.2.1
    exact (Ev.upto (N := 214816) (Ev.wantCode (e := if z.a.2 then 2816 * z.a.1.candidates + z.a.1.macCount.2 + 32 else 0)) (by have := (count_le u z.a.2).2; unfold count at this; split_ifs at * <;> omega)).as (fun _ q => by unfold count; split_ifs at * <;> exact q) |>.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) evCount2 {x : Bool} {r} [h : Dimmed E v t c m] [h' : Ev E v x r c' m'] [_root_.Cost.Sub r (sized (α := Bool) 2)] :
    Ev E v ((count t x).2) (upto 214816) (.comp countQ_made.code (.pair c c')) (m + m' + 1 + 2048 + 1) := call2 (f := fun t x => (count t x).2) (countQ_made.spec G E) h.ev h'
instance {x : Bool} {r} [h : Dimmed E v t c m] [h' : Ev E v x r c' m'] [_root_.Cost.Sub r (sized (α := Bool) 2)] :
    Ev E v (count t x) (_root_.Cost.both (upto 1230728) (upto 214816)) (.pair (.comp countP_made.code (.pair c c')) (.comp countQ_made.code (.pair c c')))
      (m + m' + 1 + 41984 + 1 + (m + m' + 1 + 2048 + 1) + 1) :=
  (evCount1.two evCount2).as fun _ ⟨_, _, e, p, q⟩ => e ▸ ⟨p, q⟩
theorem gives_made : Made (2 ^ 15) fun c => ∀ G E (z : Held (_root_.Cost.both (dims (G := G)) (_root_.Cost.both (sized (α := Bool) 2) cnt))),
    Ev E z.w (gives z.a.1 z.a.2.1 z.a.2.2) (upto 2006912) c 42500 :=
  ⟨_, fun G E z => by
    have := z.ok.1.1; have u := gives_le z.ok.1.2.1 z.a.2.1 z.a.2.2
    simp only [gives, mem_Icc] at *
    exact (Ev.upto Ev.wantCode (u.trans (by split_ifs <;> decide))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem place_made : Made (2 ^ 15) fun c => ∀ G E (z : Held (_root_.Cost.both (dims (G := G)) (_root_.Cost.both (sized (α := Bool) 2) cnt))),
    Ev E z.w (Packed.place z.a.1 z.a.2.1 z.a.2.2) (upto 3448760) c 55000 :=
  ⟨_, fun G E z => by
    have := z.ok.1.1; have u := place_long z.ok.1.2.1 z.a.2.1 z.a.2.2
    have e := place_eq z.a.1 z.a.2.1 z.a.2.2
    rw [show min z.a.2.2 11 = z.a.2.2 - (z.a.2.2 - 11) by omega] at e
    have A := Ev.wantCode (E := E) (v := z.w) (e := if z.a.2.2 ≤ 2 then 0 else (count z.a.1 z.a.2.1).1 +
      if z.a.2.1 then (if z.a.2.2 ≤ 6 then 0 else z.a.1.slots * polysPerVector z.a.1) else if z.a.2.2 = 3 then 0 else
        roots z.a.1 + start z.a.1 (z.a.2.2 - (z.a.2.2 - 11)) + if z.a.2.2 ≤ 5 then 0 else polysPerVector z.a.1)
    exact (Ev.upto (A.as fun _ q => e ▸ q) u).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
section
variable {x : Bool} {y : ℕ} {r : _root_.Cost.Rep ℕ} [h : Dimmed E v t c m] [h' : Ev E v x (sized a) c' m'] [h'' : Ev E v y r c'' m''] [_root_.Cost.Sub r cnt]
instance : Ev E v (gives t x y) (upto 2006912) (.comp gives_made.code (.pair c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + 42500 + 1) :=
  call2 (f := fun t (z : Bool × ℕ) => gives t z.1 z.2) (gives_made.spec G E) h.ev
    ((h'.as (r' := sized 2) fun _ u => ⟨u.1, u.1 ▸ Small.out x⟩).two h'' |>.as (r' := _root_.Cost.both (sized 2) r) (e' := (x, y)) fun _ ⟨_, _, e, p, q⟩ => e ▸ ⟨p, q⟩)
instance : Ev E v (Packed.place t x y) (upto 3448760) (.comp place_made.code (.pair c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + 55000 + 1) :=
  call2 (f := fun t (z : Bool × ℕ) => Packed.place t z.1 z.2) (place_made.spec G E) h.ev
    ((h'.as (r' := sized 2) fun _ u => ⟨u.1, u.1 ▸ Small.out x⟩).two h'' |>.as (r' := _root_.Cost.both (sized 2) r) (e' := (x, y)) fun _ ⟨_, _, e, p, q⟩ => e ▸ ⟨p, q⟩)
end
end Pk
end MoulinHelped.Adaptive.Code
