import Rime.Counted.Proof.Sums.IdRep
import Rime.Counted.Proof.Sums.Rep
open Cost Rime.Counted.Library.Programs Rime.Counted.Signing Rime.Counted.Steering
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Sums
open Classical Finset Cost.Val Common
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Share (Above Tok Entry Stem box fips reads)
open Rime.Counted.Library.Programs (asking)
open Rime.Counted.Signing (spot Point size_on b_size digOf)
open Rime.Counted.Steering (hashAt)
variable {α β : Type} {E : Library} {δ : ℝ≥0∞} {v w a : Val} {c c' c'' d d' : Code} {b j j' k m m' m'' n s N : ℕ} {ρ : Row} {x : Caps} {θ : Ghost x} {φ : Fees}

abbrev beneath (θ : Ghost x) (φ : Fees) := asking (sumsPort x φ) (sidePort θ φ)
theorem size_zero (u : Val) : (pair (num 0) u).size = u.size + 2 := by simp only [Val.size, Nat.size_zero]; omega
theorem ask_box {z : Sums.Call x.ρ x.W} (h : Ev E v z (sized b) c m) (ok : (sumsPort x φ).call z (.inl (code z))) :
    _root_.Cost.Ex E δ (beneath θ φ) v (Share.box z) ((sumsPort x φ).reply z) (.comp .ask (.pair (.num 0) c)) (m + b + 6 + (sumsPort x φ).fee z) :=
  (Ex.call (J := beneath θ φ) (x := Sum.inl z) (r := fun _ w => w = pair (num 0) (code z) ∧ w.size ≤ b + 3) (h := h.tag 0 fun _ p => ⟨by rw [p.1], size_tag zero_le_one p.2⟩)
    (a := ⟨fun w g => ⟨⟨_, congrArg _ g.1, ok⟩, g.2, le_rfl⟩⟩)).mono (fun _ _ => id) (by simp only [beneath, asking, Nat.size_zero]; omega)
theorem ask_side {z : Share.Low x.ρ x.W} (h : Ev E v z (sized b) c m) (ok : (sidePort θ φ).call z (.inl (code z))) :
    _root_.Cost.Ex E δ (beneath θ φ) v (Share.side z) exact (.comp .ask (.pair (.num 1) c)) (m + b + 7 + (sidePort θ φ).fee z) :=
  (Ex.call (J := beneath θ φ) (x := Sum.inr z) (r := fun _ w => w = pair (num 1) (code z) ∧ w.size ≤ b + 3) (h := h.tag 1 fun _ p => ⟨by rw [p.1], size_tag le_rfl p.2⟩)
    (a := ⟨fun w g => ⟨⟨_, congrArg _ g.1, ok⟩, g.2, le_rfl⟩⟩)).mono (fun _ _ => id) (by simp only [beneath, asking, Nat.size_one]; omega)

theorem side_s {z : Signing.Point x} (h : Ev E v z (spot s) c m) (hs : s + 4 ≤ φ.β + 2 ^ 23) : _root_.Cost.Ex E δ (beneath θ φ) v (Share.side (.s z)) exact
    (.comp .ask (.pair (.num 1) (.pair (.num 0) c))) (m + (s + 12) + ((if Heavy (x := x) (.s z) then φ.big else φ.call) + (s + 4) * φ.bit)) := by
  obtain ⟨_, _, -, p, -⟩ := h.out
  have a := p.1.2; rw [p.1.1] at a
  have a' := (size_on (y := z) (z := Ora.s (T := x.T) z) 2 rfl).trans (Nat.add_le_add_right a 4)
  have a'' : (code (Share.Low.s z)).size ≤ s + 2 := (size_zero _).trans_le (Nat.add_le_add_right a 2)
  refine (ask_side (z := .s z) (b := s + 2) (h.tag 0 fun _ q => by rw [q.1.1]; exact ⟨rfl, a''⟩) ⟨rfl, by omega, p.2, by omega⟩).mono (fun _ _ => id) ?_
  have := Nat.mul_le_mul_left φ.bit a'
  simp only [sidePort, oraFee, back, Nat.size_zero, mul_comm φ.bit] at *; omega
section
variable [H : Fact (x.ρ ∈ Rime.rows)]
instance exHandle {r : Seed} [h : Ev E v (.handle r : Signing.Point x) (spot 391) c m] : _root_.Cost.Ex E δ (beneath θ φ) v (Share.side (.s (.handle r))) (sized (α := Dig) 514)
    (.comp .ask (.pair (.num 1) (.pair (.num 0) c))) (m + 403 + (φ.call + 395 * φ.bit)) := (side_s h (by omega)).mono (fun _ _ => digOf) le_rfl
instance exMask {g k} [h : Ev E v (.mask g k : Signing.Point x) (spot 529) c m] : _root_.Cost.Ex E δ (beneath θ φ) v (Share.side (.s (.mask g k))) (sized (α := Dig) 514)
    (.comp .ask (.pair (.num 1) (.pair (.num 0) c))) (m + 541 + (φ.call + 533 * φ.bit)) := (side_s h (by omega)).mono (fun _ _ => digOf) le_rfl
instance exCm {g i k} [h : Ev E v (.commit g i k : Signing.Point x) (spot 911) c m] : _root_.Cost.Ex E δ (beneath θ φ) v (Share.side (.s (.commit g i k)))
    (both (α := Dig) (β := Masked.Wraps x.ρ) (sized 514) wraps) (.comp .ask (.pair (.num 1) (.pair (.num 0) c))) (m + 923 + (φ.big + 915 * φ.bit)) :=
  (side_s h (by omega)).mono (fun y _ p => p ▸ ⟨digOf rfl, rfl, Small.out y.2⟩) le_rfl
instance exCt {g mu S d y} [h : Ev E v (.session g mu S d y : Signing.Point x) (spot (3606 + 23042 * x.ρ.K)) c m] :
    _root_.Cost.Ex E δ (beneath θ φ) v (Share.side (.s (.session g mu S d y))) (sized (α := Dig) 514) (.comp .ask (.pair (.num 1) (.pair (.num 0) c)))
                  (m + 5625962 + (φ.big + (3610 + 23042 * x.ρ.K) * φ.bit)) :=
  have := (row_facts _ H.out).2.2.2.1
  (side_s h (by omega)).mono (fun _ _ => digOf) (by simp only [Heavy, if_true]; ring_nf; omega)
instance exX {g f} [h : Ev E v (.challenges g f : Signing.Point x) (spot (521 + 387 * x.ρ.K)) c m] :
    _root_.Cost.Ex E δ (beneath θ φ) v (Share.side (.s (.challenges g f))) (sized (α := Dig) 514) (.comp .ask (.pair (.num 1) (.pair (.num 0) c)))
                  (m + 95000 + (φ.big + (525 + 387 * x.ρ.K) * φ.bit)) :=
  have := (row_facts _ H.out).2.2.2.1
  (side_s h (by omega)).mono (fun _ _ => digOf) (by simp only [Heavy, if_true]; ring_nf; omega)
omit H in
instance exTok [h : Ev E v n cnt c m] : _root_.Cost.Ex E δ (beneath θ φ) v (Share.side (.tok n)) (sized (α := Dig) 514)
    (.comp .ask (.pair (.num 1) (.pair (.num 2) c))) (m + 320 + φ.cell) := by
  have l := h.bound
  have t := (size_on (y := n) (z := Share.Low.tok (ρ := x.ρ) (W := x.W) n) 2 rfl).trans (Nat.add_le_add_right l 4)
  exact (ask_side (b := 305) (h.tag 2 fun _ q => by rw [q.1]; exact ⟨rfl, t⟩) ⟨rfl, by omega, Nat.size_le.1 (Nat.le_of_succ_le_succ l)⟩).mono
    (fun _ _ => digOf) (by simp only [sidePort, sz]; omega)
instance exPad {g i y} [h : WantCode E v (g, i, y) b c m] : _root_.Cost.Ex E δ (beneath θ φ) v (Share.side (.pad g i y)) wraps
    (.comp .ask (.pair (.num 1) (.pair (.num 3) c))) (m + 1050 + φ.big) := by
  have t : (code (Share.Low.pad (ρ := x.ρ) (W := x.W) g i y)).size ≤ 1038 := (size_on (y := (g, i, y)) 3 rfl).trans (by
    have := b_size g; have := b_size y; have := party_size (n := x.ρ.n) i; simp only [size_two]; omega)
  exact (ask_side (b := 1038) (h.out.tag 3 fun _ q => by rw [q.1]; exact ⟨rfl, t⟩) ⟨rfl, by omega, trivial⟩).mono
    (fun y _ p => ⟨p, p ▸ Small.out (α := Masked.Wraps x.ρ) y⟩) (by simp only [sidePort, show Nat.size 3 = 2 by decide]; omega)
end
theorem read_made (x : Caps) : Made 200 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E δ θ φ (y : Cells x × Dig × Fin x.ρ.n × Seed) w,
    both cellTable (both (sized 514) (both (sized 4) (sized 386))) y w → _root_.Cost.Ex E δ (beneath θ φ) w
      (reads Share.side true y.1 (.commit y.2.1 y.2.2.1 y.2.2.2)) (both (sized 514) wraps) c (4000 + 2 * φ.big + 915 * φ.bit) := by
  apply Exists.intro; refine ⟨fun E δ θ φ y w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    have h1 : _root_.Cost.Ex E δ (beneath θ φ) w (Share.side (.s (.commit y.2.1 y.2.2.1 y.2.2.2)) >>= fun v => (v.1, ·) <$> Share.side (.pad y.2.1 y.2.2.1 v.1)) _ _ _ :=
      inferInstance
    exact (Ex.caseOption (fun o => o.elim (Share.side (.s (.commit y.2.1 y.2.2.1 y.2.2.2)) >>= fun v => (v.1, ·) <$> Share.side (.pad y.2.1 y.2.2.1 v.1)) pure)
      (inferInstance : Ev E w (y.1 ((y.2.1, y.2.2.1), y.2.2.2)) _ _ _) h1 fun z => Ex.pure (h := ev_snd z.ok)).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
instance exRead [Fact (x.ρ ∈ Rime.rows)] {f : Cells x} {g i y r} [h : Ev E v (f, g, i, y) r c m]
    [t : _root_.Cost.Sub r (both cellTable (both (sized 514) (both (sized 4) (sized 386))))] : _root_.Cost.Ex E δ (beneath θ φ) v (reads Share.side true f (.commit g i y))
      (both (α := Dig) (β := Masked.Wraps x.ρ) (sized 514) wraps) (.comp (read_made x).code c) (m + (4000 + 2 * φ.big + 915 * φ.bit) + 1) :=
  Ex.from h fun w p => (read_made x).spec E δ θ φ (f, g, i, y) w (t.out _ _ p)

theorem box_ok {z : Sums.Call x.ρ x.W} (t : ℕ) (e : (code z).fst = num (t + 1)) (o : z.isOra = false) (l : (code z).size ≤ 2 ^ 23)
    (g : match z with | .load _ E => ∀ C, Slim 9 (E C) | .bind m .. | .sign m .. => m < 2 ^ 300 | _ => True) :
    (sumsPort x φ).call z (.inl (code z)) := ⟨_, rfl, ⟨⟨rfl, by omega⟩, g⟩, by rw [e, o]; simp⟩
theorem fips_ex {y : Bytes} (h : Ev E v y (sized b) c m) (l : b ≤ φ.β + 2 ^ 23) : _root_.Cost.Ex E δ (beneath θ φ) v (fips y) exact
    (.comp .ask (.pair (.num 0) (.pair (.num 0) c))) (m + b + 10 + (φ.call + φ.bit * (code y).size)) := by
  have t : (code (Sums.Call.f (ρ := x.ρ) (W := x.W) y)).size ≤ b + 2 := (size_zero _).trans_le (Nat.add_le_add_right h.bound 2)
  exact (ask_box (z := .f y) (b := b + 2) (h.tag 0 fun _ q => by rw [q.1]; exact ⟨rfl, t⟩) ⟨_, rfl, ⟨⟨rfl, by omega⟩, trivial⟩, by simp [code, Val.fst, Sums.Call.isOra]⟩).mono
    (fun _ _ => id) (by simp only [sumsPort, port, Nat.size_zero]; omega)
instance viaFips : Via E δ (beneath θ φ) v fips (hashAt (φ.β + 2 ^ 23) (φ.call + 18) (φ.bit + 1)) (.num 0)
    (.comp .ask (.pair (.num 0) (.pair (.num 0) .snd))) 1 :=
  via_hash (ev_num 0 1) fun t _ y e => ⟨_, fips_ex (ev_snd (r := sized (code y).size) ⟨rfl, le_rfl⟩) e, by ring_nf; omega⟩
instance exFips {y : Bytes} [h : Ev E v y (len 48) c m] : _root_.Cost.Ex E δ (beneath θ φ) v (fips y) (sized 2050)
    (.comp .ask (.pair (.num 0) (.pair (.num 0) c))) (m + 396 + (φ.call + 386 * φ.bit)) :=
  have g := h.as (r' := sized 386) fun _ => len_sized
  (fips_ex g (by omega)).mono (fun y _ p => ⟨p, p ▸ b_size y⟩) (by have := Nat.mul_le_mul_left φ.bit g.bound; omega)
section
variable [H : Fact (x.ρ ∈ Rime.rows)]
instance exStart {S y} [h : WantCode E v (S, y) b c m] : _root_.Cost.Ex E δ (beneath θ φ) v (Share.box (.start S y)) any
    (.comp .ask (.pair (.num 0) (.pair (.num 4) c))) (m + 540 + φ.op) := by
  have t : (code (Sums.Call.start (W := x.W) S y)).size ≤ 526 := by
    have := b_size y; have := Small.out (α := Sets _ _) S
    change Nat.size 4 + 1 + ((code S).size + (code y).size + 1) + 1 ≤ _; rw [show Nat.size 4 = 3 by decide]; omega
  exact (ask_box (b := 526) (h.out.tag 4 fun _ q => by rw [q.1]; exact ⟨rfl, t⟩) (box_ok 3 rfl rfl (by omega) trivial)).mono
    (fun _ _ _ => trivial) (by simp only [sumsPort, port, show Nat.size 4 = 3 by decide]; omega)
instance exBind {i y} [h : Ev E v n cnt c m] [h' : WantCode E v (i, y) b c' m'] : _root_.Cost.Ex E δ (beneath θ φ) v (Share.box (.bind n i y)) (maybe exact)
    (.comp .ask (.pair (.num 0) (.pair (.num 5) (.pair c c')))) (m + m' + 5622662 + φ.req) := by
  have l := h.bound
  have t : (code (Sums.Call.bind (W := x.W) n i y)).size ≤ 5622562 := by
    have := party_size (n := x.ρ.n) i; have := Small.out (α := Masked.Wraps x.ρ) y
    change Nat.size 5 + 1 + ((code n).size + ((code i).size + (code y).size + 1) + 1) + 1 ≤ _; rw [show Nat.size 5 = 3 by decide]; omega
  exact (ask_box (b := 5622562) ((h.two h'.out).tag 5 fun _ ⟨_, _, e, q, q'⟩ => by rw [e, q.1, q'.1]; exact ⟨rfl, t⟩)
    (box_ok 4 rfl rfl (by omega) (Nat.size_le.1 (Nat.le_of_succ_le_succ l)))).mono (fun _ _ => asMaybeExact.out _ _)
    (by simp only [sumsPort, port, show Nat.size 5 = 3 by decide]; omega)
instance exSign {i y} [h : Ev E v n cnt c m] [h' : Ev E v i (sized b) c' m'] [h'' : Ev E v y (sized 501177) c'' m''] :
    _root_.Cost.Ex E δ (beneath θ φ) v (Share.box (.sign n i y)) (maybe (listed (both any (both (sized 2) (maybe five')))))
                  (.comp .ask (.pair (.num 0) (.pair (.num 6) (.pair c (.pair c' c''))))) (m + m' + m'' + 501600 + φ.req) := by
  have l := h.bound
  have t : (code (Sums.Call.sign (W := x.W) n i y)).size ≤ 501500 := by
    have := party_size (n := x.ρ.n) i; have := h''.bound
    change Nat.size 6 + 1 + ((code n).size + ((code i).size + (code y).size + 1) + 1) + 1 ≤ _; rw [show Nat.size 6 = 3 by decide]; omega
  refine (ask_box (b := 501500) ((h.two (h'.two h'')).tag 6 fun _ ⟨_, _, e, q, _, _, e', q', q''⟩ => by rw [e, e', q.1, q'.1, q''.1]; exact ⟨rfl, t⟩)
    (box_ok 5 rfl rfl (by omega) (Nat.size_le.1 (Nat.le_of_succ_le_succ l)))).mono (fun r _ p => ?_)
    (by simp only [sumsPort, port, show Nat.size 6 = 3 by decide]; omega)
  exact p.1 ▸ code_maybe fun f _ => ⟨_, code_listed f, fun k => ⟨trivial, ⟨rfl, Small.out (f k).2.1⟩, code_maybe fun z _ => ⟨rfl, five_size z⟩⟩⟩
end

theorem wrap_made (ρ : Row) : Made 400 fun c => ∀ [Fact (ρ ∈ Rime.rows)] (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) v,
    _root_.Cost.Ex E δ J v (sample (unif (Wrap 1))) wrapped c 388000 := by
  apply Exists.intro; refine ⟨fun E _ δ Q R J v => ?_, ?_⟩
  · have l : 2 ^ bits 1 ≤ 2 ^ 13 := Nat.pow_le_pow_right two_pos (row_facts _ ‹Fact (ρ ∈ Rime.rows)›.out).2.2.2.2.2.2.2.1
    have (v : Val) : Up E v (2 ^ bits 1) (2 ^ 13) (cst 14 (2 ^ bits 1)) 15 := ⟨ev_cst l (by decide)⟩
    exact (Ex.recode (r := table (sized (wd (2 ^ 13)))) inferInstance fun z => Ev.out' (b := 14) (ev_id z.ok) fun i =>
      Nat.succ_le_succ (Nat.size_le.2 ((ZMod.val_lt (z.a i)).trans_le l))).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem five_made : Made 300 fun c => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) v,
    _root_.Cost.Ex E δ J v (sample (unif (Vec 5 Fq))) five' c 358000 := by
  apply Exists.intro; refine ⟨fun E _ δ Q R J v => ?_, ?_⟩
  · exact (Ex.recode (r := vec 5) inferInstance fun z => Ev.out' (ev_id z.ok) fun _ => fq_size _).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Sums
