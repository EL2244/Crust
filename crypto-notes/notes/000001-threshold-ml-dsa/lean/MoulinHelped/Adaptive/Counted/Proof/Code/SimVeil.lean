-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.SimVeil`.
import MoulinHelped.Adaptive.Counted.Proof.Code.AlgKeep
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatParts
import MoulinHelped.Adaptive.Counted.Proof.Code.SimPure
import MoulinHelped.Adaptive.Counted.Proof.Stored
import MoulinHelped.Counted.Proof.Programs.SimAdmit
open Cost Moulin MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Adaptive.Code.Simulator
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
variable {G : Setup} {α : Type} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

abbrev tried : Cost.Rep (List ℕ) := many (upto 31) 32
abbrev bits : Cost.Rep (ℕ → Prop) := lower 32 (sized 2)
theorem getD_le : ∀ {l : List ℕ} {n w}, many (upto 31) n l w → ∀ i, l.getD i 0 ≤ 31
  | [], _, _, _, _ => by simp
  | x :: l, _, _, h, i => by
    obtain ⟨_, _, -, g, g'⟩ := h.split
    cases i; exacts [g.2, getD_le g' _]
def alive (l : List ℕ) (y : ℕ → Option α) : List ℕ := l.filter fun τ => (y τ).isSome
theorem alive_eq (l : List ℕ) (y : ℕ → Option α) {d : ∀ τ, Decidable (y τ ≠ none)} : (l.filter fun τ => @decide (y τ ≠ none) (d τ)) = alive l y := by
  unfold alive; congr 1; funext τ; exact Bool.eq_iff_iff.2 (by simp [Option.isSome_iff_ne_none])
theorem live_made (α : Type) (r : Cost.Rep α) : Made (2 ^ 9) fun g => ∀ E (z : Held (Cost.both tried (table (maybe r) : Cost.Rep (ℕ → Option α)))),
    Ev E z.w (alive z.a.1 z.a.2) tried g (2 ^ 13) :=
  ⟨_, fun E z => by unfold alive; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def clear (x : Vals) (ts l : List ℕ) (b : ℕ) : Prop := ∀ g < 1536, (x (1536 * ts.idxOf (l.getD b 0) + g)).2 = 0
theorem clear_made : Made (2 ^ 10) fun g => ∀ E (z : Held (Cost.both cellsT (Cost.both tried tried))),
    Ev E z.w (clear z.a.1 z.a.2.1 z.a.2.2) bits g (2 ^ 26) :=
  ⟨_, fun E z => (ev_lower (ev_upto (N := 32) (by decide)) fun i _ =>
    (ev_pair (inferInstance : Ev E (pair z.w i.w) z.a.1 _ _ _) (Ev.wantCode (e := z.a.2.1.idxOf (z.a.2.2.getD i.a 0)))).once
      (f := fun y => ∀ g < 1536, (y.1 (1536 * y.2 + g)).2 = 0) fun _ => Ev.want).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_flag {F : ℕ → Prop} {i : ℕ} (h : Ev E v F bits c m) (h' : Ev E v i (sized b) c' m') :
    Ev E v (i < 32 ∧ F i) (sized 2) (.ite (ap .sub (.num 32) c') (ap .get c c') (.num 0)) (2 * m' + m + 3 * b + 40) :=
  ((inferInstance : Ev E v (32 - i) (sized (wd 32)) (ap .sub (.num 32) c') _).branch (p := i < 32)
    (fun _ u => by rw [(sized_num.1 u).1]; simp; omega) (fun e => (ev_at h h' e).test (by simp [e])) fun e => ev_false (by simp [e])).le
    (by simp only [wd_eq, nsz]; omega)

def accFlags (z : (ℕ → Prop) × Vals) (b : ℕ) : Prop := z.1 b ∧ ∀ g < 8, (z.2 (8 * b + g)).2 = 0
theorem accFlags_made : Made (2 ^ 10) fun g => ∀ E (z : Held (Cost.both bits cellsT)), Ev E z.w (accFlags z.a) bits g (2 ^ 18) :=
  ⟨_, fun E z => (ev_lower (ev_upto (N := 32) (by decide)) fun i e =>
    have := ev_at (f := z.a.1) (inferInstance : Ev E (pair z.w i.w) _ _ _ _) ((ev_snd i.ok).as fun _ => upto_sized) e
    Ev.want (e := z.a.1 i.a ∧ ∀ g < 8, (z.a.2 (8 * i.a + g)).2 = 0)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def accCut (z : (ℕ × ℕ) × (ℕ → Prop) × Vals) : Vals :=
  cut (4 * z.1.2, z.1.1 * z.1.2) fun k => ((z.2.2 k).1, if z.2.1 (k / z.1.1) then 0 else (z.2.2 k).2)
theorem accCut_made : Made (2 ^ 10) fun g => ∀ E (z : Held (Cost.both (Cost.both (upto 1024) (upto 32)) (Cost.both bits cellsT))),
    Ev E z.w (accCut z.a) vals g (2 ^ 26) :=
  ⟨_, fun E z => by
    have l := z.ok.1.1.2; have l' := z.ok.1.2.2
    have q : z.a.1.1 * z.a.1.2 ≤ 32768 := Nat.mul_le_mul l l'
    have e : accCut z.a = cut (4 * z.a.1.2, z.a.1.1 * z.a.1.2) fun k =>
        ((z.a.2.2 k).1, if k / z.a.1.1 < 32 ∧ z.a.2.1 (k / z.a.1.1) then 0 else (z.a.2.2 k).2) := by
      funext k; simp only [accCut, cut]; congr 1
      by_cases p : k < z.a.1.1 * z.a.1.2
      · simp only [p, if_true, show k / z.a.1.1 < 32 from (Nat.div_lt_of_lt_mul p).trans_le l', true_and]
      · simp only [p, if_false]
    rw [e]
    exact Ev.le (Ev.as (ev_cutBy (a := 128) (b := 32768) (ev_pair (Ev.wantCode.upto (by omega)) (Ev.wantCode.upto q)) (by decide) fun i =>
      have := ev_flag (E := E) (v := pair z.w i.w) (F := z.a.2.1) (i := i.a / z.a.1.1) inferInstance Ev.wantCode
      Code.ev_twin inferInstance) fun _ p => p.le (by decide)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

def hotSum (z : (Row × Fp) × Vals) : Prop := ∑ j ∈ range 120 with Admitted z.1.1 z.1.2 j, (z.2 (1 + j)).1 = 1
theorem hotSum_made : Made (2 ^ 13) fun g => ∀ E (z : Held (Cost.both (Cost.both row fp) cellsT)), Ev E z.w (hotSum z.a) (sized 2) g (2 ^ 24) :=
  ⟨_, fun E z => by unfold hotSum; rw [sum_filter]; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def accs (z : (Row × (ℕ → Option Fp)) × OutputShares × ℕ) : Prop := hotSum ((z.1.1, (z.1.2 z.2.2).getD 0), z.2.1 (.noise z.2.2))
theorem accs_made : Made (2 ^ 13 + 2 ^ 8) fun g => ∀ E (z : Held (Cost.both (Cost.both row (table (maybe fp) : Cost.Rep (ℕ → Option Fp))) (Cost.both keep (upto 31)))),
    Ev E z.w (accs z.a) (sized 2) g (2 ^ 25) :=
  ⟨_, fun E z => by
    have : IsTry z.a.2.2 := ⟨Nat.lt_succ_of_le z.ok.2.2.2⟩
    exact (call1 (f := hotSum) (hotSum_made.spec E) (ev_pair (ev_pair (x := z.a.1.1) inferInstance (Ev.want (e := (z.a.1.2 z.a.2.2).getD 0) (r := fp)))
      (Ev.want (e := z.a.2.1 (.noise z.a.2.2)) (r := cellsT)))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def shutFlags (z : ((ℕ → Prop) × Vals × Vals) × List ℕ × (Row × (ℕ → Option Fp)) × OutputShares) (b : ℕ) : Prop :=
  z.1.1 b ∧ (z.1.2.2 b).1 = 0 ∧ (∀ g < 4, (z.1.2.1 (4 * b + g)).1 = 0) ∧ accs (z.2.2.1, z.2.2.2, z.2.1.getD b 0)
theorem shutFlags_made : Made (2 ^ 14) fun g => ∀ E (z : Held (Cost.both (Cost.both bits (Cost.both cellsT cellsT))
      (Cost.both tried (Cost.both (Cost.both row (table (maybe fp) : Cost.Rep (ℕ → Option Fp))) keep)))), Ev E z.w (shutFlags z.a) bits g (2 ^ 31) :=
  ⟨_, fun E z => (ev_lower (ev_upto (N := 32) (by decide)) fun i e =>
    have := ev_at (f := z.a.1.1) (inferInstance : Ev E (pair z.w i.w) _ _ _ _) ((ev_snd i.ok).as fun _ => upto_sized) e
    have := call1 (f := accs) (accs_made.spec E) (ev_pair (x := z.a.2.2.1) (inferInstance : Ev E (pair z.w i.w) _ _ _ _)
      (ev_pair (x := z.a.2.2.2) inferInstance ((Ev.wantCode (e := z.a.2.1.getD i.a 0)).upto (getD_le z.ok.2.1 _))))
    Ev.want (e := z.a.1.1 i.a ∧ (z.a.1.2.2 i.a).1 = 0 ∧ (∀ g < 4, (z.a.1.2.1 (4 * i.a + g)).1 = 0) ∧
      accs (z.a.2.2.1, z.a.2.2.2, z.a.2.1.getD i.a 0))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def shutCut (z : ℕ × (ℕ → Prop) × Vals) : Vals := cut (1280 * z.1, 0) fun k => if z.2.1 (k / 1280) then 0 else z.2.2 k
theorem shutCut_made : Made (2 ^ 10) fun g => ∀ E (z : Held (Cost.both (upto 32) (Cost.both bits cellsT))), Ev E z.w (shutCut z.a) vals g (2 ^ 26) :=
  ⟨_, fun E z => by
    have l := z.ok.1.2
    have e : shutCut z.a = cut (1280 * z.a.1, 0) fun k => (if k / 1280 < 32 ∧ z.a.2.1 (k / 1280) then 0 else (z.a.2.2 k).1, 0) := by
      funext k; simp only [shutCut, cut, Nat.not_lt_zero, if_false]; congr 1
      by_cases p : k < 1280 * z.a.1
      · simp only [p, if_true, show k / 1280 < 32 by omega, true_and]; split_ifs <;> rfl
      · simp only [p, if_false]
    rw [e]
    exact Ev.le (Ev.as (ev_cutBy (a := 40960) (b := 0) (ev_pair (Ev.wantCode.upto (by omega)) (ev_upto (by decide))) (by decide) fun i =>
      have := ev_flag (E := E) (v := pair z.w i.w) (F := z.a.2.1) (i := i.a / 1280) inferInstance Ev.wantCode
      Code.ev_twin inferInstance) fun _ p => p.le (by decide)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

abbrev Shade := (ℕ × Vals) × (Vals × Vals × Vals) × (List ℕ × List ℕ × List ℕ) × OutputShares × Row
abbrev shade : Cost.Rep Shade :=
  Cost.both (Cost.both (upto 1024) cellsT) (Cost.both (Cost.both cellsT (Cost.both cellsT cellsT)) (Cost.both (Cost.both tried (Cost.both tried tried)) (Cost.both keep row)))
def gvCut (z : List ℕ × Vals) : Vals := cut (0, 8 * z.1.length) z.2
def veilAt (z : Shade) : Step → Vals
  | .testValue c => gvCut (alive z.2.2.1.1 c, z.1.2)
  | .accept gv => let l := alive z.2.2.1.2.1 gv
    accCut ((z.1.1, l.length), accFlags (clear z.2.1.2.1 z.2.2.1.2.1 l, z.2.1.1), z.1.2)
  | .release gv => let l := alive z.2.2.1.2.2 gv
    shutCut (l.length, shutFlags ((clear z.2.1.2.2 z.2.2.1.2.2 l, z.2.1.1, z.2.1.2.1), l, (z.2.2.2.2, gv), z.2.2.2.1), z.1.2)
  | _ => 0
def gap (y : Stored.Side G) (d : Transcript G) (k : ℕ) : Vals := (d.past.getD k {}).sum - y.sums ⟨d.task, d.past.drop (k + 1)⟩
def shadeOf (y : Stored.Side G) (d : Transcript G) (tot : OutputShares) : Shade := let ts (k : ℕ) := (d.past.getD k {}).request.1
  ((8 * #d.task.signers, y.masks d), (gap y d 0, gap y d 1, gap y d 2), (ts 1, ts 2, ts 3), tot, d.task.row)
theorem ite_same {p : Prop} (d d' : Decidable p) (x y : α) : @ite α p d x y = @ite α p d' x y := by congr
theorem veil_eq (y : Stored.Side G) (d tot x) : y.notes.mask d tot x = veilAt (shadeOf y d tot) x := by
  cases x with
  | testValue c => simp only [Notes.mask, alive_eq]; rfl
  | accept c =>
    simp only [Notes.mask, alive_eq, veilAt, accCut, shadeOf, accFlags, clear, gap]
    exact congrArg (cut _) (funext fun k => congrArg (Prod.mk _) (ite_same ..))
  | release c =>
    simp only [Notes.mask, alive_eq, veilAt, shutCut, shadeOf, shutFlags, clear, gap, accs, hotSum]
    exact congrArg (cut _) (funext fun k => ite_same ..)
  | _ => rfl
theorem gvCut_made : Made (2 ^ 10) fun g => ∀ E (z : Held (Cost.both tried cellsT)), Ev E z.w (gvCut z.a) vals g (2 ^ 18) :=
  ⟨_, fun E z => by
    have : Up E z.w (8 * z.a.1.length) 256 _ _ := ⟨Ev.wantCode.upto (by have := z.ok.1.1; omega)⟩
    unfold gvCut; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem veilGv_made : Made (2 ^ 11) fun g => ∀ E (z : Held shade) (y : Held (table (maybe chal) : Cost.Rep (ℕ → Option Shared.Gauss.Chal))),
    Ev E (pair z.w y.w) (veilAt z.a (.testValue y.a)) vals g (2 ^ 19) :=
  ⟨_, fun E z y => (call1 (f := gvCut) (gvCut_made.spec E) (ev_pair (call2 (f := alive)
    ((live_made _ chal).spec E) (inferInstance : Ev E (pair z.w y.w) z.a.2.2.1.1 _ _ _) (ev_snd y.ok))
      (inferInstance : Ev E _ z.a.1.2 _ _ _))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_clear {x : Vals} {ts l} (h : Ev E v (x, ts, l) (Cost.both cellsT (Cost.both tried tried)) c m) :
    Ev E v (clear x ts l) bits (.comp clear_made.code c) (m + 2 ^ 26 + 1) := h.comp fun u p => clear_made.spec E ⟨_, u, p⟩
theorem veilAcc_made : Made (2 ^ 13) fun g => ∀ E (z : Held shade) (y : Held (table (maybe fp) : Cost.Rep (ℕ → Option Fp))),
    Ev E (pair z.w y.w) (veilAt z.a (.accept y.a)) vals g (2 ^ 28) :=
  ⟨_, fun E z y => by
    have L := call2 (f := alive) ((live_made _ fp).spec E)
      (inferInstance : Ev E (pair z.w y.w) z.a.2.2.1.2.1 _ _ _) (ev_snd y.ok)
    have K (l : Held tried) := call1 (f := accCut) (accCut_made.spec E) (v := pair (pair z.w y.w) l.w)
      (ev_pair (ev_pair (x := z.a.1.1) inferInstance (Ev.want (e := l.a.length) (r := upto 32))) (ev_pair (call1 (f := accFlags) (accFlags_made.spec E)
        (ev_pair (ev_clear (ev_pair (x := z.a.2.1.2.1) inferInstance (ev_pair (x := z.a.2.2.1.2.1) inferInstance (ev_snd l.ok))))
          (inferInstance : Ev E _ z.a.2.1.1 _ _ _))) (inferInstance : Ev E _ z.a.1.2 _ _ _)))
    exact (L.keep fun u p => K ⟨_, u, p⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem veilShut_made : Made (2 ^ 15) fun g => ∀ E (z : Held shade) (y : Held (table (maybe fp) : Cost.Rep (ℕ → Option Fp))),
    Ev E (pair z.w y.w) (veilAt z.a (.release y.a)) vals g (2 ^ 31 + 2 ^ 28) :=
  ⟨_, fun E z y => by
    have L := call2 (f := alive) ((live_made _ fp).spec E)
      (inferInstance : Ev E (pair z.w y.w) z.a.2.2.1.2.2 _ _ _) (ev_snd y.ok)
    have K (l : Held tried) := call1 (f := shutCut) (shutCut_made.spec E) (v := pair (pair z.w y.w) l.w)
      (ev_pair (Ev.want (e := l.a.length) (r := upto 32)) (ev_pair (call1 (f := shutFlags) (shutFlags_made.spec E)
        (ev_pair (ev_pair (ev_clear (ev_pair (x := z.a.2.1.2.2) inferInstance (ev_pair (x := z.a.2.2.1.2.2) inferInstance (ev_snd l.ok))))
          (ev_pair (x := z.a.2.1.1) (y := z.a.2.1.2.1) inferInstance inferInstance)) (ev_pair (ev_snd l.ok)
          (ev_pair (ev_pair (x := z.a.2.2.2.2) (y := y.a) inferInstance inferInstance) (inferInstance : Ev E _ z.a.2.2.2.1 _ _ _)))))
        (inferInstance : Ev E _ z.a.1.2 _ _ _)))
    exact (L.keep fun u p => K ⟨_, u, p⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev inner (c : Code) : Code := .comp c (.pair .fst (.comp .snd .snd))
theorem veilAt_made : Made (2 ^ 16) fun g => ∀ E (z : Held shade) (x : Held step), Ev E (pair z.w x.w) (veilAt z.a x.a) vals g (2 ^ 32) := by
  refine ⟨Cost.pick (.comp .fst .snd) [.num 0, .num 0, .num 0, inner veilGv_made.code, inner veilAcc_made.code, inner veilShut_made.code,
    .num 0] 0, fun E z ⟨x, w, _, h⟩ => ?_, Sized.out.trans (by decide +kernel)⟩
  have T {k : ℕ} (e : w.fst = num k) : run E (.comp .fst .snd) (pair z.w w) = pure (num k, 3) := e ▸ rfl
  have Z : Ev E (pair z.w w) (0 : Vals) vals (.num 0) 1 := Ev.blank
  cases x with
  | other => exact (Ev.pick (T h) rfl Z).le (by decide +kernel)
  | commit => exact (Ev.pick (T h) rfl Z).le (by decide +kernel)
  | w A img => exact (Ev.pick (T h.1) rfl Z).le (by decide +kernel)
  | testValue y => exact (Ev.pick (T h.1) rfl (evAfter (veilGv_made.spec E z ⟨y, _, h.2⟩) rfl)).le (by decide +kernel)
  | accept y => exact (Ev.pick (T h.1) rfl (evAfter (veilAcc_made.spec E z ⟨y, _, h.2⟩) rfl)).le (by decide +kernel)
  | release y => exact (Ev.pick (T h.1) rfl (evAfter (veilShut_made.spec E z ⟨y, _, h.2⟩) rfl)).le (by decide +kernel)
  | tag k of x s => obtain ⟨_, _, _, _, _, e, -⟩ := h; exact (Ev.pick (T (k := 6) (e ▸ rfl)) rfl Z).le (by decide +kernel)
end MoulinHelped.Adaptive.Code.Simulator
