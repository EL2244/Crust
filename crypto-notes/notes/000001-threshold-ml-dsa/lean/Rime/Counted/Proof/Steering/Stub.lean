import Common.Tools.Challenge
import Rime.Counted.Proof.Library.Programs.BoxPoly
import Rime.Counted.Proof.Samplers.Sets
import Rime.Counted.Proof.Steering.Base
import Rime.Counted.Proof.Steering.Sig
open Common Cost Rime.Counted.Library Shared.Games
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option maxRecDepth 8000
namespace Rime.Counted.Steering
open Classical Finset Cost.Val
open Rime
open Common (q Bytes Mat Vec Fq Out Pair Prog PK Sig scale modq high sampleInBall w1Encode)
open Cost.Data (code)
export Rime.Counted.Steering.In (cellsAt hatted)
open Rime.Counted.Steering.In
variable {E : Library} {v : Val} {c c' c'' d d' d'' : Code} {a b j j' j'' m m' m'' : ℕ}

theorem intt_made : Made 7320 fun c => ∀ E (w : Wide.Poly), Ev E (code w) (Wide.intt w) poly c 3365000 :=
  intt_fast
instance (priority := 1200) {w r} [h : Ev E v w r c m] [Coding r d j] :
    Ev E v (Wide.intt w) poly (.comp intt_made.code (.comp d c)) (m + j + 1 + 3365000 + 1) := (useCode (toCode h) (intt_made.spec E w) :)
theorem rej_made : Made 2000 fun c => ∀ E (u : Wide.Stream), Ev E (code u) (Wide.rej u) poly c 1404900 :=
  rej_fast
instance (priority := 1200) {u r} [h : Ev E v u r c m] [Coding r d j] :
    Ev E v (Wide.rej u) poly (.comp rej_made.code (.comp d c)) (m + j + 1 + 1404900 + 1) := (useCode (toCode h) (rej_made.spec E u) :)
theorem fill_made : Made 1055 fun c => ∀ E (w : Wide.Poly) (u : Wide.Stream),
    Ev E (code (w, u)) (Wide.fill w u) (sized 10754) c 88567000 :=
  fill_fast
instance (priority := 1200) {w u r r'} [h : Ev E v w r c m] [Coding r d j] [h' : Ev E v u r' c' m'] [Coding r' d' j'] :
    Ev E v (Wide.fill w u) (sized 10754) (.comp fill_made.code (.pair (.comp d c) (.comp d' c')))
      (m + j + 1 + (m' + j' + 1) + 1 + 88567000 + 1) := (useCode (pairUp (toCode h) (toCode h')) (fill_made.spec E w u) :)

theorem image_made : Made 22685 fun c => ∀ E (A : Mat) (s : Pair), Slim 40 s →
    Ev E (code (A, s)) (Common.image A s) vec6 c 132160000 :=
  ⟨_, fun E A s h => image_fast.spec E A s (fun i => ⟨size_abs (h.1 i), h.1 i⟩) fun i => ⟨size_abs (h.2 i), h.2 i⟩, Sized.out⟩
instance (priority := 1200) {A s r r'} [h : Ev E v A r c m] [Coding r d j] [h' : Ev E v s r' c' m'] [u : _root_.Cost.Sub r' (pairs 40)] :
    Ev E v (Common.image A s) vec6 (.comp image_made.code (.pair (.comp d c) c')) (m + j + 1 + m' + 1 + 132160000 + 1) :=
  (useCode (pairUp (toCode h) (withFact h' (s := u)).1) (image_made.spec E A s (withFact h' (s := u)).2) :)
theorem toHat {A : Mat} {r} (h : Ev E v A r c m) [Coding r d j] :
    Ev E v A hatted (.comp hat_made.code (.comp d c)) (m + j + 1 + 85170000 + 1) := (useCode (toCode h) (hat_made.spec E A) :)
instance (priority := 1300) {A s r'} [h : Ev E v A hatted c m] [h' : Ev E v s r' c' m'] [u : _root_.Cost.Sub r' (pairs 40)] :
    Ev E v (Common.image A s) vec6 (.comp imageHat_made.code (.pair c c')) (m + m' + 1 + 46980000 + 1) :=
  h.via h' fun t _ g g' => have p := u.out _ _ g'
    p.1 ▸ imageHat_made.spec E A s t g (fun i => ⟨size_abs (p.2.1 i), p.2.1 i⟩) fun i => ⟨size_abs (p.2.2 i), p.2.2 i⟩
theorem scale5_made : Made 1500 fun c => ∀ E W (x : Challenge) (y : Vec 5 Fq), sparse W x (code x) →
    Ev E (code (x, y)) (scale x y) vec5 c (3420000 + 103000 * W) :=
  ⟨_, fun E W x y h => (scale5_fast.spec E (min W 256) x y h.2.1 (le_min h.2.2 ((card_filter_le ..).trans (by simp)))
    (min_le_right ..)).le (by omega), Sized.out⟩
instance (priority := 1200) {x W} {y : Vec 5 Fq} {r r'} [h : Ev E v x r c m] [s : Weight r W] [h' : Ev E v y r' c' m'] [Coding r' d' j'] :
    Ev E v (scale x y) vec5 (.comp scale5_made.code (.pair c (.comp d' c'))) (m + (m' + j' + 1) + 1 + (3420000 + 103000 * W) + 1) :=
  have g := withFact (P := fun c : Challenge => (∀ k, |c k| ≤ 1) ∧ #{k | c k ≠ 0} ≤ W) h (s := ⟨s.out⟩)
  (useCode (pairUp g.1 (toCode h')) (scale5_made.spec E W x y ⟨rfl, g.2⟩) :)
theorem scale6_made : Made 1500 fun c => ∀ E W (x : Challenge) (y : Vec 6 Fq), sparse W x (code x) →
    Ev E (code (x, y)) (scale x y) vec6 c (4290000 + 119000 * W) :=
  ⟨_, fun E W x y h => (scale6_fast.spec E (min W 256) x y h.2.1 (le_min h.2.2 ((card_filter_le ..).trans (by simp)))
    (min_le_right ..)).le (by omega), Sized.out⟩
theorem modq5_made : Made 180 fun c => ∀ E (x : Vec 5 ℤ), slim 40 x (code x) → Ev E (code x) (modq x) vec5 c 1666600 :=
  ⟨_, fun E x h => ((modq_fast 5).spec E x fun i => ⟨size_abs (h.2 i), h.2 i⟩).le (by decide +kernel), Sized.out⟩
theorem high_made : Made 130 fun c => ∀ E (t : Vec 6 Fq), Ev E (code t) (high t) highs c 322600 :=
  high_fast

theorem ball_made : Made 765 fun c => ∀ E (o : Out), Ev E (code o) (sampleInBall o) light c 2528200 :=
  ⟨_, fun E o => (ball_fast.spec E o).as fun _ g => ⟨g, fun k => by
    rcases sampleInBall_trit o k with e | e | e <;> simp [e], sampleInBall_count o⟩, Sized.out⟩
instance (priority := 1200) {o r} [h : Ev E v o r c m] [Coding r d j] :
    Ev E v (sampleInBall o) light (.comp ball_made.code (.comp d c)) (m + j + 1 + 2528200 + 1) :=
  (useCode (toCode h) (ball_made.spec E o) :)
theorem admissible_made : Made 1050 fun c => ∀ E (x : Challenge), chal x (code x) → Ev E (code x) (admissible x) (sized 2) c 1089000 :=
  ⟨_, fun E x h => admissible_fast.spec E x h.2, Sized.out⟩
instance (priority := 1200) {x r} [h : Ev E v x r c m] [s : _root_.Cost.Sub r chal] :
    Ev E v (admissible x) (sized 2) (.comp admissible_made.code c) (m + 1089000 + 1) :=
  (useCode (withFact h (s := s)).1 (admissible_made.spec E x ⟨rfl, (withFact h (s := s)).2⟩) :)
theorem w1_made : Made 325 fun c => ∀ E (x : Vec 6 (ZMod 16)), Ev E (code x) (w1Encode x) (len 768) c 1237900 :=
  ⟨_, fun E x => (w1_fast.spec E x).as fun _ g => ⟨g.1, (congrArg List.length (w1Encode_form x)).trans (Enc.length_pack ..)⟩, Sized.out⟩
instance (priority := 1200) {x r} [h : Ev E v x r c m] [Coding r d j] :
    Ev E v (w1Encode x) (len 768) (.comp w1_made.code (.comp d c)) (m + j + 1 + 1237900 + 1) := (useCode (toCode h) (w1_made.spec E x) :)
theorem encode_made : Made 375 fun c => ∀ E (k : PK), Ev E (code (Core.pkParts k)) k.encode (len 1952) c 2405600 :=
  ⟨_, fun E k => (encode_fast.spec E k).as fun _ g => ⟨g.1, by simp [PK.encode_form, Enc.length_pack]⟩, Sized.out⟩
instance (priority := 1200) {k : PK} {r} [h : Ev E v k (via Core.pkParts r) c m] [Coding r d j] :
    Ev E v k.encode (len 1952) (.comp encode_made.code (.comp d c)) (m + j + 1 + 2405600 + 1) :=
  (useCode (toCode (h.as (e' := Core.pkParts k) fun _ => id)) (encode_made.spec E k) :)
instance (priority := 1200) {ctx M : Bytes} [h : Ev E v (0 :: .ofNat 256 ctx.length :: ctx ++ M : Bytes) (sized a) c m] :
    Ev E v (format ctx M) (sized a) c m := h
theorem parts_made : Made 275 fun c => ∀ x E φ [Lends E x φ] (f : PieceSet x.G → Vec 6 Fq), Ev E (code f) (∑ C, f C) vec6 c 4323100 :=
  ⟨_, fun x E φ L f => sum_sets f ▸ sum_fast.spec E ((sets _ _).map f) (by
    rw [List.length_map]; exact length_sets (row_facts _ L.row).1), Sized.out⟩
theorem key_made : Made 285 fun c => ∀ x E φ [Lends E x φ] (g : Group x.G), Ev E (code g) g.key vec6 c 4323200 :=
  ⟨_, fun x E φ _ g => (useCode (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (code g) g.img exact (.comp .fst (.comp .snd (.comp .snd .snd))) 7)
    (parts_made.spec x E φ g.img)).le (by decide), Sized.out.trans (by decide)⟩
instance (priority := 1200) {x φ} [Lends E x φ] {g : Group x.G} {r} [h : Ev E v g r c m] [Coding r d j] :
    Ev E v g.key vec6 (.comp key_made.code (.comp d c)) (m + j + 1 + 4323200 + 1) := (useCode (toCode h) (key_made.spec x E φ g) :)
theorem pk_made : Made 430 fun c => ∀ x E φ [Lends E x φ] (g : Group x.G), Ev E (code g) g.pk pubKey c 4646000 :=
  ⟨_, fun x E φ _ g => ((pairUp (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (code g) g.rho exact (.comp .fst .snd) 3)
    (pairUp (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (code g) g.A exact (.comp .fst (.comp .snd .snd)) 5)
      ((useCode ((key_made.spec x E φ g).as fun _ h => h.1) (high_made.spec E _)).as fun _ h => h.1))).as
      (e' := g.pk) (r' := pubKey) fun _ h => h).le (by decide),
    Sized.out.trans (by decide)⟩
instance (priority := 1200) {x φ} [Lends E x φ] {g : Group x.G} {r} [h : Ev E v g r c m] [Coding r d j] :
    Ev E v g.pk pubKey (.comp pk_made.code (.comp d c)) (m + j + 1 + 4646000 + 1) := (useCode (toCode h) (pk_made.spec x E φ g) :)
theorem decode_made : Made 1900 fun c => ∀ E a (y : Bytes) w, sized a y w →
    Ev E w (Strong.sigDecode y) (maybe signature) c (31 * a + 51 * wd a + 653500000) :=
  decode_fast
instance (priority := 1200) {y : Bytes} [h : Ev E v y (sized a) c m] : Ev E v (Strong.sigDecode y) (maybe signature)
    (.comp decode_made.code c) (m + (31 * a + 51 * wd a + 653500000) + 1) := h.comp (decode_made.spec E a y)

theorem cells_made (hid : ℕ) : Made 5500 fun c => hid < 2 ^ 15 → ∀ E (A : Mat) (W : Vec 6 Fq),
    Ev E (code (A, W)) (cells A hid W) cellsAt c 460610000 :=
  cells_fast hid
instance (priority := 1200) {hid} [f : Fact (hid < 2 ^ 15)] {A W r r'} [h : Ev E v A r c m] [Coding r d j] [h' : Ev E v W r' c' m'] [Coding r' d' j'] :
    Ev E v (cells A hid W) cellsAt (.comp (cells_made hid).code (.pair (.comp d c) (.comp d' c')))
      (m + j + 1 + (m' + j' + 1) + 1 + 460610000 + 1) :=
  (useCode (pairUp (toCode h) (toCode h')) ((cells_made hid).spec f.out E A W) :)
theorem choose_made (hid : ℕ) : Made 2760 fun c => hid < 2 ^ 15 → ∀ E (x : Vec 6 Fq × Cells × (Fin 8 → Challenge)) w,
    both exact (both cellsAt (table chal)) x w → Ev E w (choose hid x.1 x.2.1 x.2.2) (maybe (sized 5)) c 53918000 :=
  ⟨_, fun e E x w p => (choose_fast hid).spec e E _ _ _ w (fun m => (p.2.2 m).2) ⟨p.1, p.2.1, fun m => (p.2.2 m).1⟩, Sized.out⟩
instance (priority := 1200) {hid} [f : Fact (hid < 2 ^ 15)] {t C x r r'} [h : Ev E v t r c m] [Coding r d j] [h' : Ev E v C cellsAt c' m']
    [h'' : Ev E v x r' c'' m''] [s : _root_.Cost.Sub r' (table chal)] : Ev E v (choose hid t C x) (maybe (sized 5))
      (.comp (choose_made hid).code (.pair (.comp d c) (.pair c' c''))) (m + j + 1 + (m' + m'' + 1) + 1 + 53918000 + 1) :=
  ((toCode h).two (h'.two h'')).comp fun _ ⟨_, _, e, g, _, _, e', g', g''⟩ =>
    (choose_made hid).spec f.out E (t, C, x) _ (e ▸ e' ▸ ⟨g, g', s.out _ _ g''⟩)
theorem point_made : Made 55 fun c => ∀ E (x : Dig × Cells × Fin 8) w, both exact (both cellsAt exact) x w →
    Ev E w (Core.points x.1 x.2.1 x.2.2) (len 832) c 15479 :=
  ⟨_, fun E x w p => (point_fast.spec E x.1.bytes x.2.1 x.2.2 w ⟨⟨p.1, p.1 ▸ Small.out x.1⟩, p.2.1, p.2.2,
    p.2.2 ▸ Nat.succ_le_succ (Nat.size_le.2 (x.2.2.isLt.trans (by norm_num)))⟩).as fun _ g => ⟨g.1, by
      simp [Core.points, B.bytes, w1Encode_form, Enc.length_pack]⟩, Sized.out⟩
theorem points_made : Made 110 fun c => ∀ E (x : Dig × Cells) w, both exact cellsAt x w →
    Ev E w (Core.points x.1 x.2) (table (len 832)) c 124400 :=
  ⟨_, fun E x w p => (Ev.tabulate fun i => (evVal (c := .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)) (n := 9) rfl).comp
    fun _ e => point_made.spec E (x.1, x.2, i.a) _ ((show _ = _ from e) ▸ ⟨p.1, p.2, i.ok.1⟩)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance (priority := 1200) {mu C r} [h : Ev E v mu r c m] [Coding r d j] [h' : Ev E v C cellsAt c' m'] :
    Ev E v (Core.points mu C) (table (len 832)) (.comp points_made.code (.pair (.comp d c) c')) (m + j + 1 + m' + 1 + 124400 + 1) :=
  ((toCode h).two h').comp fun _ ⟨_, _, e, g, g'⟩ => points_made.spec E (mu, C) _ (e ▸ ⟨g, g'⟩)
theorem readAt {α β : Type} [Data α] {f : α → β} {x : α} {r : _root_.Cost.Rep β} (h : Ev E v f (table r) c m) (h' : Ev E v x (sized b) c' m') :
    Ev E v (f x) r (ap .get c c') (m + m' + 1 + 2 * b + 1) := h.op .get h' fun _ _ g g' => ⟨g'.1 ▸ g x, Nat.mul_le_mul_left 2 g'.2⟩
theorem pickAt_made : Made 260 fun c => ∀ E (x : Dig × Cells × (Fin 8 → Out) × (Fin 8 → Challenge) × Fin 8) w,
    both exact (both cellsAt (both (table exact) (both (table light) exact))) x w →
    Ev E w (Core.pickAt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (coded Fine) c 32300 :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    have i : Ev E w x.2.2.2.2 (sized 5) _ _ := (inferInstance : Want E w _ exact _ _).out.as fun _ g =>
      ⟨g, g ▸ Nat.succ_le_succ (Nat.size_le.2 (x.2.2.2.2.isLt.trans (by norm_num)))⟩
    have h1 := (inferInstance : Want E w (x.1, x.2.1, x.2.2.2.2) (both exact (both cellsAt exact)) _ _).out.comp (point_made.spec E _)
    have h2 := readAt (inferInstance : Want E w x.2.2.1 (table exact) _ _).out i
    have h3 := (Ev.small h2).once (f := take 48) (r' := sized _) fun _ => inferInstance
    have h4 := readAt (inferInstance : Want E w x.2.2.2.1 (table light) _ _).out i
    exact ((h1.two (h3.two h4)).as fun _ ⟨_, _, e, g, _, _, e', g', g''⟩ => ⟨by rw [e, e', g.1, g'.1, g''.1]; rfl, g.2,
      by simp [Core.pickAt, take], g''.2⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1200) {mu C o x i r} [h : Ev E v (mu, C, o, x, i) r c m]
    [s : _root_.Cost.Sub r (both exact (both cellsAt (both (table exact) (both (table light) exact))))] :
    Ev E v (Core.pickAt mu C o x i) (coded Fine) (.comp pickAt_made.code c) (m + 32300 + 1) :=
  h.comp fun w g => pickAt_made.spec E (mu, C, o, x, i) w (s.out _ _ g)
end Rime.Counted.Steering
