-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkEngineStep`.
import Moulin.Counted.PhiState
import MoulinMajority.Adaptive.Counted.Proof.Code.AlgRoot
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyCheck
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyRound
import MoulinMajority.Adaptive.Counted.Proof.Code.PkDealTie
import MoulinMajority.Adaptive.Counted.Proof.Code.PkEngineRows
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeAll
open Common Cost Moulin MoulinMajority.Check MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Engine
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open MoulinMajority.Adaptive.Code.Early MoulinMajority.Adaptive.Code.PkDeal MoulinMajority.Run MoulinMajority.Adaptive.Run
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g c₁ c₂ c₃ c₄ : Code} {a b j k m m' m'' n s N m₁ m₂ m₃ m₄ β : ℕ}
variable {x : Ctx G} {r σ : Kp} {y : Bool}

def elt (t : Task G) (i : Party G) (o : PartyState G) (y : Bool) (n : ℕ) : Kp := quad (Packed.points t i o y)
  ((if y then Packed.rest t true + 2816 + 256 * t.attempts else (count t false).1 - 24) + n)
scoped instance {z : Vals} {p} [h : Ev E v (wide (skip (n, 0) z)).1 p c m] : Ev E v (quad z n) p c m := h
theorem elt_made : Made 2000 fun g => ∀ (G : Setup) E (x : Ctx G) (y : Bool) (n : ℕ) u₁ u₂ u₃, Has pk x u₁ → Has (_root_.Cost.sized 2) y u₂ → Has (upto (2 ^ 17)) n u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (elt x.t x.i x.o y n) four g 17000 :=
  ⟨_, fun _ E x y n _ _ _ _ _ _ => by unfold elt; exact (seekAs E _ _ four).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance [h₁ : Ev E v x pk c₁ m₁] [h₂ : Ev E v y (_root_.Cost.sized b) c₂ m₂] [h₃ : Up E v n N c₃ m₃] [l : Le N (2 ^ 17)] :
    Ev E v (elt x.t x.i x.o y n) four (.comp elt_made.code (.pair (.pair c₁ c₂) c₃)) (m₁ + m₂ + m₃ + 17000 + 3) :=
  use3 h₁ h₂ h₃.ev fun _ _ _ p₁ p₂ p₃ => elt_made.spec G E x y n _ _ _ ⟨p₁⟩ ⟨p₂.1, p₂.1 ▸ by cases y <;> decide⟩ ⟨p₃.1, p₃.2.trans l.out⟩
theorem masks_made : Made 2200 fun g => ∀ (G : Setup) E (x : Ctx G) (n : ℕ) u₁ u₂, Has pk x u₁ → Has (upto (2 ^ 16)) n u₂ →
    Ev E (pair u₁ u₂) (fun m => elt x.t x.i x.o true (n + 8 * m)) masks g (68 * 2 ^ 20) :=
  ⟨_, fun _ E x n _ _ _ _ => (ev_lower (N := 4100) Ev.want fun i _ => seek E _ (elt x.t x.i x.o true (n + 8 * i.a))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_kept (h₁ : Ev E v x pk c₁ m₁) (h₂ : Ev E v n (upto (2 ^ 16)) c₂ m₂) :
    Ev E v (fun m => elt x.t x.i x.o true (n + 8 * m)) masks (.comp masks_made.code (.pair c₁ c₂)) (m₁ + m₂ + 68 * 2 ^ 20 + 2) :=
  use2 h₁ h₂ fun _ _ p₁ p₂ => masks_made.spec G E x n _ _ ⟨p₁⟩ ⟨p₂⟩
theorem ev_none : Ev E v (0 : ℕ → Kp) masks (.num 0) 1 := ⟨_, _, rfl, fun _ _ => (get_zero _).symm ▸ (Blank.out : four 0 _), le_rfl⟩
def lengthOf (p : ℕ) : ℕ := ceilDiv p (2 ^ (((List.range 17).argmin fun j => 2 ^ j + ceilDiv p (2 ^ j)).getD 0))
theorem k2_le {t : Task G} (F : Facts t) : (plan t).k2 ≤ 2048 :=
  (by decide +kernel : ∀ K ≤ 32, ∀ k ≤ 63, 2 ≤ k → 4 ∣ K → lengthOf (max (82 * (11 * ceilDiv 256 k * K) + 3457 * ceilDiv K k + ceilDiv 256 k + 1) (2816 * K)) ≤ 2048)
    _ F.K32 _ F.k63 F.k2 F.Kdvd
scoped instance (priority := 1100) [h : Ev E v x pk c m] : Ev E v (plan x.t).k2 (upto 2048)
    (.comp (placeCode 10) (.comp (placeCode 3) c)) (m + (2 * 3 + 1) + 1 + (2 * 10 + 1) + 1) :=
  (h.place 3 (r' := fun _ u => pview x.t u) (y := ()) fun _ u => u.1.2).place 10 fun _ u => ⟨u.k2.1, k2_le u.ok.facts⟩
theorem second_round : Made 3000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has pk x u → Ev E u (plan x.t).second rounding g (2 ^ 32) := by
  apply Exists.intro; refine ⟨fun G E x u _ => ?_, ?_⟩
  · have h1 := seekAs E u ((lit 7 : Fp) ^ (lit (Moulin.P - 1) / (2 * (plan x.t).k1))) fp
    have h2 := fun (z : Held fp) (i : Held (upto 4100)) => seekAs E (pair (pair u z.w) i.w)
      (if i.a < (plan x.t).k1 then z.a ^ (2 * i.a) else z.a ^ (2 * (i.a - (plan x.t).k1) + 1)) fp
    exact (ev_round (R := (plan x.t).second) (seekUp E u (plan x.t).k1 2049) (seekUp E u (plan x.t).k2 2048) (seekUp E u 0 1)
      (h1.keep fun w p => ev_lower (N := 4100) (ev_upto (by decide) |>.le (le_refl 24)) fun i _ => h2 ⟨_, w, p⟩ i)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem fourth_round : Made 1000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has pk x u → Ev E u (plan x.t).fourth rounding g (2 ^ 23) :=
  ⟨_, fun G E x u _ => (ev_round (R := (plan x.t).fourth) (seekUp E u ((plan x.t).k2 + 1) 2049) (seekUp E u 1 2048) (seekUp E u 1 1)
    (ev_lower (N := 4100) (ev_upto (by decide)) fun i _ => seekAs E (pair u i.w) (i.a : Fp) fp)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
scoped instance [h : Ev E v x pk c m] : Ev E v (plan x.t).second rounding (.comp second_round.code c) (m + 2 ^ 32 + 1) :=
  h.comp fun u p => second_round.spec G E x u ⟨p⟩
scoped instance [h : Ev E v x pk c m] : Ev E v (plan x.t).fourth rounding (.comp fourth_round.code c) (m + 2 ^ 23 + 1) :=
  h.comp fun u p => fourth_round.spec G E x u ⟨p⟩

theorem mu_made : Made 8500 fun g => ∀ (G : Setup) E (x : Ctx G) (σ : Kp) u₁ u₂, Has pk x u₁ → Has four σ u₂ →
    Ev E (pair u₁ u₂) (mu x.t x.i σ) four g (2 ^ 32) :=
  ⟨_, fun G E x σ u₁ u₂ _ _ => by unfold mu; exact (seekAs E _ _ four).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def summed (t : Task G) (i : Party G) (o : PartyState G) (n len : ℕ) (σ : Kp) (f f' : ℕ → Kp) : Vals := cut (len, 0) (ofP (flatten fun e =>
  mu t i σ * f e + (weightIn t.dealers.toFinset i).1 • f' e) + padOver i t.parties o.streams (.opening (.ofNat 32 n)))
theorem summed_made : Made 20000 fun g => ∀ (G : Setup) E (x : Ctx G) (n len L : ℕ) (σ : Kp) f f' u₀ u₁ u₂ u₃ u₄ u₅, Has pk x u₀ → Has (upto 63) n u₁ →
    Has (upto (2 ^ 15)) len u₂ → Has four σ u₃ → Has (lower L four) f u₄ → Has (lower L four) f' u₅ → len ≤ 8 * L →
    Ev E (pair (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) u₅) (summed x.t x.i x.o n len σ f f') vals g (2 ^ 34) := by
  apply Exists.intro; refine ⟨fun G E x n len L σ f f' u₀ u₁ u₂ u₃ u₄ u₅ _ _ p _ _ _ hL => ?_, ?_⟩
  · let V := pair (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) u₅
    have h0 := ev_pair (use2 (seek E V x) (seek E V σ) fun _ _ p p' => mu_made.spec G E x σ _ _ ⟨p⟩ ⟨p'⟩)
      (seekAs E V (weightIn x.t.dealers.toFinset x.i) twin)
    have h1 := hold (fun z : Kp × Twin => fun e => z.1 * f e + z.2.1 • f' e) h0 fun z =>
      ev_lower (N := 4096) (r := four) ((seek E _ ((len + 7) / 8)).upto (by have := p.out.2; omega)) fun i l =>
        have := ev_at (seek E (pair (pair V z.w) i.w) f) (ev_snd (upto_sized i.ok)) (by omega)
        have := ev_at (seek E (pair (pair V z.w) i.w) f') (ev_snd (upto_sized i.ok)) (by omega)
        Ev.want
    have h2 := ev_padTo (seek E V x.t.parties).into' (seekAs E _ x.i (_root_.Cost.sized 257)) (seek E _ x.o.streams) (seek E _ (Use.opening (.ofNat 32 n)))
      (seek E _ len) (by decide : 128 ≤ 256)
    have h3 := fun (z : Held (_root_.Cost.both (lower ((len + 7) / 8) four) (lower len twin) : _root_.Cost.Rep ((ℕ → Kp) × Vals))) (i : Held (upto (2 ^ 15))) (l : i.a < len) =>
      have := ev_at (E := E) (v := pair (pair V z.w) i.w) (f := z.a.1) (r := four) (n := (len + 7) / 8) (x := i.a / 8) Ev.want Ev.wantCode (by omega)
      have : Ev E (pair (pair V z.w) i.w) (Fin.ofNat 8 i.a) _ _ _ := (Ev.wantCode (e := i.a % lit 8)).fin rfl
      have := ev_at (E := E) (v := pair (pair V z.w) i.w) (f := z.a.2) (r := twin) (x := i.a) Ev.want Ev.wantCode l
      seekAs E (pair (pair V z.w) i.w) (Check.coords (z.a.1 (i.a / 8)) (.ofNat 8 i.a) + (z.a.2 i.a).1, (0 : Fq)) twin
    exact ((ev_pair h1 h2).keep fun u q => ev_vals (N := 2 ^ 15) (seek E _ len) (by decide)
      (fun i l => (h3 ⟨_, u, q⟩ i l).as fun _ g => by simpa [summed, cut, l, ofP, flatten] using g)
      fun i l => cut_zero l (Nat.zero_le _)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem field_made : Made 56000 fun g => ∀ (G : Setup) E N N' S (x : Ctx G) (R : Fold) (C C' : Pairing) (ρ : ℕ → Kp) (σ : Kp) (n : ℕ) u₀ u₁ u₂ u₃ u₄ u₅,
    Has pk x u₀ → Has rounding R u₁ → _root_.Cost.both pairing pairing (C, C') u₂ → Has masks ρ u₃ → Has four σ u₄ →
    _root_.Cost.both (upto 63) (_root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 22))) (n, N, N') u₅ → R.size ≤ S → Stops R C N → Stops R C' N' →
    Ev E (pair (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) u₅) (summed x.t x.i x.o n (16 * R.len - 16) σ (R.masked C 0) (R.masked C' ρ)) vals g
      ((N + N') * (43200 * 2 ^ 11) + S * (1746200 * 2 ^ 12) + 32 * 2 ^ 34) := by
  apply Exists.intro; refine ⟨fun G E N N' S x R C C' ρ σ n u₀ u₁ u₂ u₃ u₄ u₅ _ p q _ _ q' e st st' => ?_, ?_⟩
  · have hR : R.len ≤ 2049 := p.out.1.2
    let V := pair (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) u₅
    have h1 := use4 (seek E V R) (ev_at' (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 q.1) ev_none
      (ev_at' (.comp .fst (.comp .snd .snd)) 5 q'.2.1) fun _ _ _ _ p₁ p₂ p₃ p₄ =>
        halved_made.spec E N S R C 0 N _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ le_rfl e st
    have h2 := use4 (seek E V R) (ev_at' (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 q.2) (seek E V ρ)
      (ev_at' (.comp .snd (.comp .snd .snd)) 5 q'.2.2) fun _ _ _ _ p₁ p₂ p₃ p₄ =>
        halved_made.spec E N' S R C' ρ N' _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ le_rfl e st'
    have h3 := Ev.le (n := 1000) ((seek E V (16 * R.len - 16)).upto (N := 2 ^ 15) (by omega)) (by decide +kernel)
    exact (use6 (seek E V x) (ev_at' (.comp .fst .snd) 3 q'.1) h3 (seek E V σ) h1 h2 fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ =>
      summed_made.spec G E x n _ _ σ _ _ _ _ _ _ _ _ ⟨p₀⟩ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ ⟨p₅⟩ (by omega)).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem plays_sum {R : Fold} {C C' : PartyState G → Pairing} {ρ : PartyState G → ℕ → Kp} {f : Sums → PreCommit G γ} {p : _root_.Cost.Rep γ}
    (h : Ev E v (summed x.t x.i x.o n (16 * R.len - 16) σ (R.masked (C x.o) 0) (R.masked (C' x.o) (ρ x.o))) vals c m)
    (h' : ∀ w (z : Held sums), PlaysEarly β E x.t x.o (pair (pair v w) z.w) (f z.a) p c' m') :
    PlaysEarly β E x.t x.o v ((Packed.foldRound x.t x.i n R σ C C' ρ).bind f) p (.ite (Plays.head 1 0)
      (Plays.next (.comp c' (.pair (.comp (.pair .id (.comp sums_made.code .snd)) .fst) .snd)))
      (Plays.stay 2 (five (bodyCode c (.num 0) (.pair (.num 0) (.num 0)) (.pair (.num 0) (.num 0)) (.num 0) (.num 0)) (.num 0) (.num 0) (.num 0) (.num 0))))
      (max (m + 1 + 15 + 12) (1 + 102 * 2 ^ 20 + 1 + m' + 7) + 23) :=
  Plays.fly (s := { body := fun o => { sum := summed x.t x.i o n (16 * R.len - 16) σ (R.masked (C o) 0) (R.masked (C' o) (ρ o)) } })
    (f := fun r _ => f fun m => (wide (skip (8 * m, 0) r.sum)).1) (ev_plain (ev_summed h ev_vals0)) fun z =>
    Plays.once ((ev_snd (x := ()) (r := fun _ u => u = z.w) rfl).comp fun _ e => e ▸ sums_made.spec G E β z) fun u p => h' z.w ⟨_, u, p⟩

theorem fitSum_cut (p : ℕ × ℕ) (r : Kp × Kq) (z : Vals) (e : p.1 + 8 ≤ N) (e' : p.2 + 16 ≤ N) : fitSum p r (cut (N, N) z) = fitSum p r z := by
  have a (i) (h : i < N) : cut (N, N) z i = z i := by simp [cut, h]
  simp only [fitSum, wide, skip]
  congr 3
  · congr 1; funext c; rw [a _ (by omega)]
  · congr 1; funext c; rw [a _ (by omega)]
  · exact sum_congr rfl fun k g => by rw [a _ (by rw [mem_range] at g; omega)]
  · exact sum_congr rfl fun k g => by rw [a _ (by rw [mem_range] at g; omega)]
theorem fitOf_made : Made 12000 fun g => ∀ (G : Setup) E (x : Ctx G) (r : Kp × Kq) (y : Bool) u₁ u₂ u₃, Has pk x u₁ → Has broad r u₂ → Has (_root_.Cost.sized 2) y u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (fitOf x.t x.i r y x.o) (short 16) g (2 ^ 42 + 2 ^ 38) := by
  apply Exists.intro; refine ⟨fun G E x r y u₁ u₂ u₃ h _ _ => ?_, ?_⟩
  · have S := Packed.sizes _ _ h.out.ok
    have e₁ := S.counts.2.2.2.2.2.2 y
    have e₂ : (count x.t y).1 ≤ Packed.place x.t y 11 := by rw [← place_3]; exact place_mono _ _ (by omega)
    have e₃ : 8 ≤ (count x.t y).1 := by cases y <;> simp [count] <;> omega
    have e₄ : (count x.t y).2 ≤ 2 ^ 17 := (seek E (pair (pair u₁ u₂) u₃) (count x.t y).2).most
    have h0 := ev_pair (seek E (pair (pair u₁ u₂) u₃) (Packed.points x.t x.i x.o y)) (ev_pair (ev_pair (seekTo E _ ((count x.t y).1 - 8) (2 ^ 21))
      (seekTo E _ ((count x.t y).2 - 32) (2 ^ 17))) (seekTo E _ (Packed.place x.t y 11 - (count x.t y).1) (2 ^ 22)))
    have h1 := fun z : Held (_root_.Cost.both vals (_root_.Cost.both (_root_.Cost.both (upto (2 ^ 21)) (upto (2 ^ 17))) (upto (2 ^ 22))) : _root_.Cost.Rep (Vals × (ℕ × ℕ) × ℕ)) =>
      ev_cutBy (E := E) (v := pair (pair (pair u₁ u₂) u₃) z.w) (p := (2 ^ 22, 2 ^ 22)) (x := cat z.a.2.1 z.a.1 (cat (z.a.2.2, 0)
        (skip (z.a.2.1.1 + 8, 0) z.a.1) (skip z.a.2.1 z.a.1))) (ev_pair (ev_upto (by decide)) (ev_upto (by decide))) (by decide) fun _ => Ev.want
    have h2 := fun (z : Held (_root_.Cost.both vals (_root_.Cost.both (_root_.Cost.both (upto (2 ^ 21)) (upto (2 ^ 17))) (upto (2 ^ 22))) : _root_.Cost.Rep (Vals × (ℕ × ℕ) × ℕ)))
      (l : z.a.2.1.1 + z.a.2.2 ≤ 2 ^ 22) => (ev_pair (seekAs E _ (z.a.2.1.1 + z.a.2.2, z.a.2.1.2) counts) (ev_pair (seek E _ r) (ev_cells (h1 z)))).comp
        (e' := fitSum (z.a.2.1.1 + z.a.2.2, z.a.2.1.2) r (cut (2 ^ 22, 2 ^ 22) (cat z.a.2.1 z.a.1 (cat (z.a.2.2, 0)
          (skip (z.a.2.1.1 + 8, 0) z.a.1) (skip z.a.2.1 z.a.1)))))
        fun u p => fitSum_made.spec E (2 ^ 22) (2 ^ 17) ⟨_, u, p⟩ l z.ok.2.1.2.2 (by decide)
    exact (h0.keep fun u p => (h2 ⟨_, u, p⟩ (by dsimp only; omega)).as fun _ q => by
      rw [fitSum_cut _ _ _ (by dsimp only; omega) (by dsimp only; omega)] at q; exact q).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def gate (t : Task G) (i : Party G) (o : PartyState G) (r : Kp × Kq) (C C' : Pairing) : Vals :=
  cat (24, 0) (ofP (flatten (nth ![C.x 0, C.y 0, quad (fitOf t i r false o) 0])))
    (if i ∈ t.signers then cat (24, 0) (ofP (flatten (nth ![C'.x 0, C'.y 0, C'.z]))) (fitOf t i r true o) else 0)
theorem cat_three (a b c : Kp) (z : Vals) : cat (24, 0) (ofP (flatten (nth ![a, b, c]))) z =
    cat (24, 0) (cut (32, 0) (ofP (flatten (nth ![a, b, c, 0])))) z := by
  funext k; simp only [cat, cut, Nat.not_lt_zero, if_false]
  split_ifs with e e'; exacts [by interval_cases k <;> rfl, by omega, rfl]
theorem gate_made : Made 30000 fun g => ∀ (G : Setup) E (x : Ctx G) (r : Kp × Kq) (C C' : Pairing) u₁ u₂ u₃ u₄, Has pk x u₁ → Has broad r u₂ →
    Has pairing C u₃ → Has pairing C' u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (gate x.t x.i x.o r C C') vals g (2 ^ 43 + 2 ^ 40) := by
  apply Exists.intro; refine ⟨fun G E x r C C' u₁ u₂ u₃ u₄ _ _ _ _ => ?_, ?_⟩
  · let V := pair (pair (pair u₁ u₂) u₃) u₄
    have f (y : Bool) := use3 (seek E V x) (seek E V r) (ev_bool y) fun _ _ _ p₁ p₂ p₃ => fitOf_made.spec G E x r y _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩
    have := f false
    have := f true
    have : Ev E V (cut (32, 0) (ofP (flatten (nth ![C.x 0, C.y 0, quad (fitOf x.t x.i r false x.o) 0, 0])))) (short 32) _ _ :=
      (seekAs E V (C.x 0, C.y 0, quad (fitOf x.t x.i r false x.o) 0, (0 : Kp)) (_root_.Cost.both four (_root_.Cost.both four (_root_.Cost.both four four)))).comp
        fun u p => Early.four_made.spec E ⟨_, u, p⟩
    have : Ev E V (cut (32, 0) (ofP (flatten (nth ![C'.x 0, C'.y 0, C'.z, 0])))) (short 32) _ _ :=
      (seekAs E V (C'.x 0, C'.y 0, C'.z, (0 : Kp)) (_root_.Cost.both four (_root_.Cost.both four (_root_.Cost.both four four)))).comp fun u p => Early.four_made.spec E ⟨_, u, p⟩
    rw [gate, cat_three, cat_three]
    exact (seekAs E V _ vals).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Engine
