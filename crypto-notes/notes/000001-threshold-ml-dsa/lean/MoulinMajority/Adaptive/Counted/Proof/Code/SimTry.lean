-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.SimTry`.
import Moulin.Counted.BoxAnnex
import MoulinMajority.Adaptive.Counted.Proof.Code.AlgKeep
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatTask
import MoulinMajority.Adaptive.Counted.Proof.Code.SimCall
import MoulinMajority.Adaptive.Counted.Proof.Code.SimPure
import MoulinMajority.Counted.Proof.Programs.SimAdmit
open Cost Moulin
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.Code.Simulator
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option maxRecDepth 8000
variable {α : Type} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

abbrev Scene := ℕ × ℕ × List ℕ × Bytes × OutputShares × Row × Mat
abbrev scene (β : ℕ) : Cost.Rep Scene := Cost.both (sized (2 ^ 16)) (Cost.both cnt (Cost.both (many (sized 9) 32) (Cost.both (sized β) (Cost.both keep (Cost.both row matrix)))))
def kept (A : Mat) (y : Vec 5 Fq) : Vals := ofQ (flat (y, -A.app y))
def hot (r : Row) (x : Fp) : Vals := ((List.range 120).find? (Admitted r x ·)).elim 0 fun n => ofP (Pi.single (1 + n) 1)
def tryAt (z : Scene) (x : Step) (τ : Fin 32) : OverIdeal OutputShares :=
  let b := 8 * z.2.1 + τ / 4; let i := Fin.ofNat 4 τ
  match x with
  | .w A img => if τ.val ∈ z.2.2.1 then (·.elim 0 fun w => Pi.single (.nonce τ) (ofQ (flat (0, w)))) <$>
      under z.1 (.use (.commit b i z.2.2.2.1 (imageOf A (fun k => (z.2.2.2.2.1 (.nonce τ) k).2) + img τ))) else pure 0
  | .testValue c => (c τ).elim (pure 0) fun c => (·.elim 0 fun gv => Pi.single (.noise τ) (ofP (Pi.single 0 gv))) <$>
      under z.1 (.use (.test b i c))
  | .accept gv => (gv τ).elim (pure 0) fun gv => (·.join.elim 0 fun y => Pi.single (.nonce τ) (kept z.2.2.2.2.2.2 y) +
      Pi.single (.noise τ) (hot z.2.2.2.2.2.1 gv)) <$>
      under z.1 (.use (.release b i))
  | _ => pure (0 : OutputShares)
abbrev Try := Held (sized (wd 32) : Cost.Rep (Fin 32))
instance (priority := 1100) {τ : Fin 32} [h : Ev E v τ (sized b) c m] : Ev E v (Output.nonce τ) titled (.pair (.num 0) c) (3 + m + 1) :=
  ev_nx (n := τ) (a := b) (h.as fun _ => id) τ.isLt
instance (priority := 1100) {τ : Fin 32} [h : Ev E v τ (sized b) c m] : Ev E v (Output.noise τ) titled (.pair (.num 2) c) (3 + m + 1) :=
  ev_coin (n := τ) (a := b) (h.as fun _ => id) τ.isLt
instance {o : Option (Option α)} {r : Cost.Rep α} [h : Ev E v o (maybe (maybe r)) c m] :
    Ev E v o.join (maybe r) (onSome c (.num 0) .snd) (m + max 1 1 + 11) := Ev.caseOption Option.join h evNone fun z => ev_snd z.ok
theorem block_made : Made 200 fun g => ∀ E (z : Held (Cost.both cnt (sized (wd 32) : Cost.Rep (Fin 32)))),
    Ev E z.w (8 * z.a.1 + z.a.2.val / 4 : ℕ) (sized 320) g 4000 :=
  ⟨_, fun E z => (Ev.wantCode.as fun _ => sized_le (by decide +kernel)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_number {no : ℕ} {τ : Fin 32} (h : Ev E v (no, τ) (Cost.both cnt (sized (wd 32))) c m) :
    Ev E v (8 * no + τ.val / 4 : ℕ) (sized 320) (.comp block_made.code c) (m + 4000 + 1) := h.comp fun u p => block_made.spec E ⟨_, u, p⟩
theorem ev_place {τ : Fin 32} (h : Ev E v τ (sized (wd 32)) c m) :
    Ev E v (Fin.ofNat 4 τ) (sized 3) (ap .mod c (.num 4)) (m + 100) :=
  ((Ev.fin (x := τ.val % 4) (i := Fin.ofNat 4 τ) (h.op .mod (ev_num 4 4) (r'' := sized 3) (k := 40) fun _ _ p p' => by
    have : ∀ τ : Fin 32, (τ.val % 4).size + 1 ≤ 3 ∧ (τ.val.size + 1) * (Nat.size 4 + 1) ≤ 40 := by decide +kernel
    rw [p.1, p'.1]; exact ⟨⟨rfl, (this τ).1⟩, (this τ).2⟩) rfl)).le (by omega)
theorem upper_made : Made (2 ^ 10) fun g => ∀ E (z : Held (vecQ (n := 6))), Ev E z.w (ofQ (flat (0, z.a))) vals g (2 ^ 22) :=
  ⟨_, fun E z => by
    have e : ofQ (flat (0, z.a)) = cat (0, 1280) 0 (ofQ (nth z.a)) := by
      funext i; simp [ofQ, flat, cat, nth]
    rw [e]; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) {w : Vec 6 Fq} {r} [h : Ev E v w r c m] [Cost.Sub r vecQ] :
    Ev E v (ofQ (flat (0, w))) vals (.comp upper_made.code c) (m + 2 ^ 22 + 1) := call1 (f := fun w => ofQ (flat (0, w))) (upper_made.spec E) h
theorem kept_made : Made (2 ^ 13) fun g => ∀ E (z : Held (Cost.both matrix (vecQ (n := 5)))), Ev E z.w (kept z.a.1 z.a.2) vals g (2 ^ 34 + 2 ^ 33) :=
  ⟨_, fun E z => by
    have e : kept z.a.1 z.a.2 = cat (0, 1280) (ofQ (nth z.a.2)) (ofQ (nth (-z.a.1.app z.a.2))) := by funext i; simp [kept, ofQ, flat, cat]
    rw [e]
    exact (Ev.once (x := (z.a.2, -z.a.1.app z.a.2)) (f := fun y => cat (0, 1280) (ofQ (nth y.1)) (ofQ (nth y.2))) (r' := vals) inferInstance
      fun _ => Ev.want).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) {A : Mat} {y : Vec 5 Fq} {ρ} [h : Ev E v (A, y) ρ c m] [Cost.Sub ρ (Cost.both matrix vecQ)] :
    Ev E v (kept A y) vals (.comp kept_made.code c) (m + (2 ^ 34 + 2 ^ 33) + 1) := h.comp fun u p => kept_made.spec E ⟨_, u, Sub.out _ _ p⟩
theorem hot_eq (r : Row) (x : Fp) : hot r x = fun i => if i < 121 then ofP (Pi.single (1 + (List.range 120).findIdx (Admitted r x ·)) 1) i else 0 := by
  have := List.findIdx_le_length (p := (Admitted r x ·)) (xs := List.range 120)
  rw [hot, List.find?_eq_getElem?_findIdx]
  generalize List.findIdx _ _ = j at *
  rw [List.length_range] at this
  funext i; by_cases e : j < 120 <;> simp [e, ofP, Pi.single_apply, Prod.ext_iff] <;> omega
theorem hot_made : Made (2 ^ 15) fun g => ∀ E (z : Held (Cost.both row fp)), Ev E z.w (hot z.a.1 z.a.2) vals g (2 ^ 26) :=
  ⟨_, fun E z => by
    rw [hot_eq]
    exact ((cellOf_made.spec E z).once (f := fun j i => if i < 121 then ofP (Pi.single (1 + j) 1) i else 0) fun j =>
    ev_vals (ev_upto (N := 121) (by decide)) (by decide) (fun i l => by rw [if_pos l]; exact Code.ev_twin inferInstance) fun i e => if_neg (by omega)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) {r : Row} {x : Fp} {ρ} [h : Ev E v (r, x) ρ c m] [Cost.Sub ρ (Cost.both row fp)] :
    Ev E v (hot r x) vals (.comp hot_made.code c) (m + 2 ^ 26 + 1) := call1 (f := fun z : Row × Fp => hot z.1 z.2) (hot_made.spec E) h

theorem ev_wOf {A : Mat} {x : Vals} {y : Vec 6 Fq} (h : Ev E v (A, x, y) (Cost.both matrix (Cost.both vals vecQ)) c m) :
    Ev E v (imageOf A (fun k => (x k).2) + y) vecQ (.comp wOf_made.code c) (m + 2 ^ 34 + 1) := h.comp fun u p => wOf_made.spec E ⟨_, u, p⟩
theorem tryW_made : Made (2 ^ 14) fun g => ∀ E β φ δ (z : Held (scene β)) (y : Held (Cost.both matrix (table (vecQ (n := 6))))) (τ : Try),
    Cost.Ex E δ (boxPort β φ) (pair (pair z.w y.w) τ.w) (tryAt z.a (.w y.a.1 y.a.2) τ.a) keep g (2 ^ 35 + β + φ.move) :=
  ⟨_, fun E β φ δ z y τ => by
    have W := ev_wOf (E := E) (v := pair (pair z.w y.w) τ.w) (A := y.a.1) (x := z.a.2.2.2.2.1 (.nonce τ.a)) (y := y.a.2 τ.a)
      (ev_pair inferInstance (ev_pair inferInstance Ev.want))
    have U : Cost.Ex E δ (boxPort β φ) _ _ (maybe vecQ) _ _ :=
      ex_under (of := z.a.1) inferInstance (ev_next1 (y := z.a.2.2.2.1) (ev_number (no := z.a.2.1) (τ := τ.a) inferInstance) (ev_place (τ := τ.a) inferInstance) inferInstance W)
    simp only [tryAt]
    refine Ex.mono (Ex.ite (r₁ := keep) (r₂ := keep) (r' := keep) (h := inferInstance) (h' := U.mapThrough' fun _ => Ev.want)
      (h'' := Ex.pure (h := Ev.want))) (fun _ _ => id) ?_
    simp only [wd_eq, nsz, widths, Nat.reduceMul, Nat.reduceAdd]; omega, Sized.out.trans (by decide +kernel)⟩
theorem tryGv_made : Made (2 ^ 14) fun g => ∀ E β φ δ (z : Held (scene β)) (y : Held (table (maybe chal) : Cost.Rep (ℕ → Option Shared.Gauss.Chal))) (τ : Try),
    Cost.Ex E δ (boxPort β φ) (pair (pair z.w y.w) τ.w) (tryAt z.a (.testValue y.a) τ.a) keep g (2 ^ 35 + β + φ.move) :=
  ⟨_, fun E β φ δ z y τ => by
    have U (x : Held chal) : Cost.Ex E δ (boxPort β φ) (pair (pair (pair z.w y.w) τ.w) x.w) _ (maybe fp) _ _ :=
      ex_under (of := z.a.1) inferInstance (ev_next2 (x := x.a) (ev_number (no := z.a.2.1) (τ := τ.a) inferInstance) (ev_place (τ := τ.a) inferInstance) inferInstance)
    simp only [tryAt]
    refine Ex.mono (Ex.elim (f := fun _ => keep) (r₁ := keep) (r' := keep) (h := inferInstance) (h' := Ex.pure (h := Ev.want))
      (h'' := fun x => (U x).mapThrough' fun _ => Ev.want)) (fun _ _ => id) ?_
    simp only [wd_eq, nsz, widths, Nat.reduceMul, Nat.reduceAdd]; omega, Sized.out.trans (by decide +kernel)⟩
theorem tryAcc_made : Made (2 ^ 16) fun g => ∀ E β φ δ (z : Held (scene β)) (y : Held (table (maybe fp) : Cost.Rep (ℕ → Option Fp))) (τ : Try),
    Cost.Ex E δ (boxPort β φ) (pair (pair z.w y.w) τ.w) (tryAt z.a (.accept y.a) τ.a) keep g (2 ^ 39 + β + φ.move) :=
  ⟨_, fun E β φ δ z y τ => by
    have U (x : Held fp) : Cost.Ex E δ (boxPort β φ) (pair (pair (pair z.w y.w) τ.w) x.w) _ (maybe (maybe (vecQ (n := 5)))) _ _ :=
      ex_under (of := z.a.1) inferInstance (ev_next3 (ev_number (no := z.a.2.1) (τ := τ.a) inferInstance) (ev_place (τ := τ.a) inferInstance))
    simp only [tryAt]
    refine Ex.mono (Ex.elim (f := fun _ => keep) (r₁ := keep) (r' := keep) (h := inferInstance) (h' := Ex.pure (h := Ev.want))
      (h'' := fun x => (U x).mapThrough' fun _ => Ev.want)) (fun _ _ => id) ?_
    simp only [wd_eq, nsz, widths, Nat.reduceMul, Nat.reduceAdd]; omega, Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Simulator
