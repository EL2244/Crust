import Cost.Proof.EachServe
import Cost.Proof.StepCase
import Rime.Counted.Proof.Flat
import Rime.Counted.Proof.Steering.Stub
open Common Cost Rime.Counted.Library
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Steering
open Classical Finset Cost.Val
open Rime
open Common (q Bytes Mat Vec Fq Out Pair Prog PK Sig P call sample digest recompute verify)
open Common (via_call via_pure via_map via_each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Steering.In (bothOf point_fast)
variable {Q α β : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v : Val} {c c' c'' d d' ct ch : Code}
  {a b j j' m m' m'' n B f g : ℕ} {φ : Fees}

def hashAt (B f g : ℕ) : Port Bytes fun _ => Out :=
  ⟨fun y u => u = .inl (code y) ∧ (code y).size ≤ B, fun _ => exact, fun y => f + g * (code y).size⟩
theorem via_digest (hash : Bytes → Prog Q R Out) (k y) : (digest call k y).via hash = digest hash k y := by
  simp only [digest, via_bind, via_call, via_pure]
theorem via_recompute (hash : Bytes → Prog Q R Out) (k y σ) : (recompute call k y σ).via hash = recompute hash k y σ := by
  simp only [recompute, via_bind, via_call, via_pure, via_digest]
theorem via_pointOf (hash : Bytes → Prog Q R Out) (k y z) : (pointOf call k y z).via hash = pointOf hash k y z := by
  unfold pointOf; cases Shared.Games.Strong.sigDecode z
  · rfl
  · simp only [Option.elim, verify, via_bind, via_call, via_pure, via_recompute]
theorem via_steer (hash : Bytes → Prog Q R Out) (A t hid mu W) : (steer call A t hid mu W).via hash = steer hash A t hid mu W := by
  simp only [steer, via_bind, via_map, via_call, via_pure, via_each]
theorem via_expandA (read : Wide.Spot → Prog Q R Wide.Stream) (rho) : (Wide.expandA call rho).via read = Wide.expandA read rho := by
  simp only [Wide.expandA, via_map, via_call, via_each]

instance asksAt {y : Bytes} [l : Le b B] : Asks (hashAt B f g) y (sized b) b (f + b * g) :=
  ⟨fun _ p => ⟨⟨by rw [p.1], p.1 ▸ p.2.trans l.out⟩, p.2, Nat.add_le_add_left (mul_comm b g ▸ Nat.mul_le_mul_left g (p.1 ▸ p.2)) f⟩⟩
instance (priority := 1100) exAt {y : Bytes} [h : Ev E v y (sized b) c m] [l : Le b B] :
    _root_.Cost.Ex E δ (hashAt B f g) v (call y) exact (.comp .ask c) (m + b + (f + b * g) + 1) := Ex.call (a := asksAt)
instance (priority := 1100) exSpot {p : Wide.Spot} [h : Ev E v p (sized b) c m] :
    _root_.Cost.Ex E δ (spotPort f) v (call p) exact (.comp .ask c) (m + b + f + 1) :=
  Ex.call (a := ⟨fun _ p => ⟨by rw [p.1]; rfl, p.2, le_rfl⟩⟩)
namespace Lengths
scoped instance (priority := 1100) {o : Out} [l : Le n 256] [h : Ev E v ((List.ofFn o).take n) (sized a) c m] :
    Ev E v (take n o) (len n) c m := h.as fun _ p => ⟨p.1, by have := l.out; simp [take]; omega⟩
scoped instance (priority := 1100) {x y : Bytes} [h : Ev E v x (len a) c m] [h' : Ev E v y (len b) c' m'] :
    Ev E v (x ++ y) (len (a + b)) (.comp (ap .add (ap .low .fst (span .fst)) (ap .shl .snd (span .fst))) (.pair c c'))
      (m + m' + 1 + (6 * (8 * a + 2) + 2 * (8 * b + 2) + 4 * wd (8 * a + 2) + 28) + 1) :=
  have g := h.as (e' := x) fun _ => len_sized; have g' := h'.as (e' := y) fun _ => len_sized
  (inferInstance : Ev E v (x ++ y) (sized _) _ _).as fun _ p => ⟨p.1, by
    beta_reduce; rw [List.length_append, (withFact (P := fun y : Bytes => y.length = a) h).2,
      (withFact (P := fun y : Bytes => y.length = b) h').2]⟩
scoped instance (priority := 1200) {mu : Bytes} {C : Cells} {i : Fin 8} [h : Ev E v (mu, C, i) (both (len 64) (both cellsAt (sized (wd 8)))) c m] :
    Ev E v (mu ++ w1Encode (C.w1 i)) (len 832) (.comp point_fast.code c) (m + 15479 + 1) := h.comp fun w p =>
  (point_fast.spec E mu C i w ⟨len_sized p.1, p.2.1, In.wd8 ▸ p.2.2⟩).as fun _ u => ⟨u.1, by
    beta_reduce; rw [List.length_append, p.1.2, w1Encode_form, Enc.length_pack]⟩
scoped instance {x y : Bytes} {z : Challenge} [h : Ev E v x (len 832) c m] [h' : Ev E v y (len 48) c' m'] [h'' : Ev E v z light c'' m''] :
    Ev E v (⟨x, y, z⟩ : Pick) (coded Fine) (.pair c (.pair c' c'')) (m + (m' + m'' + 1) + 1) :=
  (h.two (h'.two h'')).as fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ => ⟨by rw [e, e', p.1, p'.1, p''.1]; rfl, p.2, p'.2, p''.2⟩
abbrev order : Code := .pair (.comp .snd .fst) (.pair (.pair (.comp .fst (.comp .snd (.comp .fst .snd)))
  (.comp .snd (.comp .snd (.comp .fst .snd)))) (.comp .snd .snd))
theorem ordered {k σ x w} (p : both pubKey (both signature light) (k, σ, x) w) :
    Ev E w (In.rebuilt k σ x) (sized 10753) (.comp In.rebuilt_made.code order) (23 + 151860000 + 1) :=
  have h : Ev E w ((k.A, k.t1), (σ.z, σ.h), x) exact order 23 := ⟨_, _, rfl, by
    change pair w.fst.snd (pair (pair w.snd.fst.snd.fst w.snd.fst.snd.snd) w.snd.snd) = _
    rw [show w.fst = _ from p.1, p.2.1.2.1.1, p.2.1.2.2.1, p.2.2.1]; rfl, le_rfl⟩
  useCode h (In.rebuilt_made.spec E k σ x p.2.2.2.1 p.2.2.2.2)
scoped instance {k σ x} [h : Ev E v k pubKey c m] [h' : Ev E v σ signature c' m'] [h'' : Ev E v x light c'' m''] :
    Ev E v (In.rebuilt k σ x) (sized 10753) (.comp (.comp In.rebuilt_made.code order) (.pair c (.pair c' c'')))
      (m + (m' + m'' + 1) + 1 + (23 + 151860000 + 1) + 1) := (bothOf h (bothOf h' h'')).comp fun w p => ordered p
scoped instance (priority := 1100) {z : Vec 5 Fq} [h : Ev E v z vec5 c m] :
    Ev E v (Common.size (centred z) < 524288 - 196) (sized 2) (.comp In.short_made.code c) (m + 700970 + 1) :=
  h.comp fun _ p => p.1 ▸ In.short_made.spec E z
end Lengths
open scoped Rime.Counted.Steering.Lengths

abbrev steerSteps : ℕ := 535084100
abbrev pointSteps : ℕ := 970890000
theorem digest_made : Made 610 fun c => ∀ E δ B f g b (x : PK × Bytes) w, 15618 ≤ B → b + 514 ≤ B → both pubKey (sized b) x w →
    _root_.Cost.Ex E δ (hashAt B f g) w (digest call x.1 x.2) (len 64) c (2458300 + 3 * b + 2 * f + (16132 + b) * g) :=
  ⟨_, fun E δ B f g b x w e e' p => by
    have : Has _ x w := ⟨p⟩; have : Le (8 * 1952 + 2) B := ⟨e⟩; have : Le (8 * 64 + 2 + b) B := ⟨by omega⟩
    refine Ex.mono (by unfold digest; infer_instance) (fun _ _ => id) ?_
    norm_num [wd_eq, size_log]; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
local instance exDigest' {k y} [h : Ev E v (k, y) (both pubKey (sized b)) c m] [l : Le 15618 B] [l' : Le (b + 514) B] :
    _root_.Cost.Ex E δ (hashAt B f g) v (digest call k y) (len 64) (.comp digest_made.code c) (m + (2458300 + 3 * b + 2 * f + (16132 + b) * g) + 1) :=
  Ex.from h fun w => digest_made.spec E δ B f g b (k, y) w l.out l'.out
theorem recompute_eq (k y σ) : recompute call k y σ = (do
    let mu ← digest call k y; let x ← sampleInBall <$> call σ.ct; pure (mu, In.rebuilt k σ x, x) : P _) := by
  simp only [recompute, bind_map_left]; rfl
theorem recompute_made : Made 27220 fun c => ∀ E δ B f g b (x : PK × Bytes × Sig) w, 15618 ≤ B → b + 514 ≤ B →
    both pubKey (both (sized b) signature) x w → _root_.Cost.Ex E δ (hashAt B f g) w (recompute call x.1 x.2.1 x.2.2)
      (both (len 64) (both (sized 10753) light)) c (156850000 + 3 * b + 3 * f + (16518 + b) * g) :=
  ⟨_, fun E δ B f g b x w e e' p => by
    have : Has _ x w := ⟨p⟩; have : Le 15618 B := ⟨e⟩; have : Le (b + 514) B := ⟨e'⟩; have : Le 386 B := ⟨by omega⟩
    refine Ex.mono (by rw [recompute_eq]; infer_instance) (fun _ _ => id) ?_
    norm_num [wd_eq, size_log]; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
local instance exRecompute' {k y σ} [h : Ev E v (k, y, σ) (both pubKey (both (sized b) signature)) c m] [l : Le 15618 B] [l' : Le (b + 514) B] :
    _root_.Cost.Ex E δ (hashAt B f g) v (recompute call k y σ) (both (len 64) (both (sized 10753) light)) (.comp recompute_made.code c)
                  (m + (156850000 + 3 * b + 3 * f + (16518 + b) * g) + 1) :=
  Ex.from h fun w => recompute_made.spec E δ B f g b (k, y, σ) w l.out l'.out
theorem pointOf_made : Made 57895 fun c => ∀ E δ B f g a b (x : PK × Bytes × Bytes) w, 15618 ≤ B → b + 514 ≤ B →
    both pubKey (both (sized b) (sized a)) x w → _root_.Cost.Ex E δ (hashAt B f g) w (pointOf call x.1 x.2.1 x.2.2) (maybe (len 832)) c
      (pointSteps + 31 * a + 51 * wd a + 6 * b + 7 * f + (39694 + 2 * b) * g) :=
  ⟨_, fun E δ B f g a b x w e e' p => by
    have : Has _ x w := ⟨p⟩; have : Le 15618 B := ⟨e⟩; have : Le (b + 514) B := ⟨e'⟩; have : Le (8 * (64 + 768) + 2) B := ⟨by omega⟩
    refine Ex.mono (r := maybe (len (64 + 768))) (by unfold pointOf verify; infer_instance) (fun _ _ => id) ?_
    generalize wd a = s; unfold pointSteps
    norm_num only [wd_eq, size_log, if_false, Nat.add_mul, Nat.mul_assoc]; omega, Sized.out.trans (by decide +kernel)⟩
def steered (hid : ℕ) (z : Vec 6 Fq × Bytes × Cells) : P (Option Pick) := do
  let ct ← each 8 fun j => take 48 <$> call (z.2.1 ++ w1Encode (z.2.2.w1 j))
  let c ← each 8 fun j => sampleInBall <$> call (ct j)
  pure ((Rime.choose hid z.1 z.2.2 c).map fun j => ⟨z.2.1 ++ w1Encode (z.2.2.w1 j), ct j, c j⟩)
theorem steered_made (hid : ℕ) : Made 3935 fun c => hid < 2 ^ 15 → ∀ E δ B f g z w, 6658 ≤ B → both exact (both (len 64) cellsAt) z w →
    _root_.Cost.Ex E δ (hashAt B f g) w (steered hid z) (maybe (coded Fine)) c (74474000 + 16 * f + 56352 * g) :=
  ⟨_, fun l E δ B f g z w e p => by
    have : Has _ z w := ⟨p⟩; have : Fact (hid < 2 ^ 15) := ⟨l⟩; have : Le (8 * 832 + 2) B := ⟨e⟩; have : Le (8 * 48 + 2) B := ⟨by omega⟩
    have h1 := (inferInstance : _root_.Cost.Ex E δ (hashAt B f g) w
      (each 8 fun j => take 48 <$> call (z.2.1 ++ w1Encode (z.2.2.w1 j))) (table (len 48)) _ _)
    have h2 (y : _root_.Cost.Held (table (len 48) : _root_.Cost.Rep (Fin 8 → Bytes))) := (inferInstance : _root_.Cost.Ex E δ (hashAt B f g) (pair w y.w)
      (each 8 fun j => sampleInBall <$> call (y.a j)) (table light) _ _)
    have h3 (y : _root_.Cost.Held (table (len 48) : _root_.Cost.Rep (Fin 8 → Bytes))) (x : _root_.Cost.Held (table light : _root_.Cost.Rep (Fin 8 → Challenge))) :=
      Ev.caseOption (E := E) (v := pair (pair w y.w) x.w) (o := Rime.choose hid z.1 z.2.2 x.a) (r := sized (wd 8)) (r' := maybe (coded Fine))
        (Option.map fun j => (⟨z.2.1 ++ w1Encode (z.2.2.w1 j), y.a j, x.a j⟩ : Pick)) (by rw [In.wd8]; infer_instance) evNone fun j =>
          (inferInstance : Ev E _ (⟨z.2.1 ++ w1Encode (z.2.2.w1 j.a), y.a j.a, x.a j.a⟩ : Pick) (coded Fine) _ _).tag 1
            fun _ u => ⟨rfl, u⟩
    refine Ex.mono (by unfold steered; infer_instance) (fun _ _ => id) ?_
    clear h1 h2 h3
    norm_num [wd_eq, size_log]; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
theorem steer_made (hid : ℕ) : Made 9470 fun c => hid < 2 ^ 15 → ∀ E δ B f g (x : Mat × Vec 6 Fq × Bytes × Vec 6 Fq) w, 6658 ≤ B →
    both exact (both exact (both (len 64) exact)) x w → _root_.Cost.Ex E δ (hashAt B f g) w (steer call x.1 x.2.1 hid x.2.2.1 x.2.2.2)
      (maybe (coded Fine)) c (steerSteps + 16 * f + 56352 * g) :=
  ⟨_, fun l E δ B f g x w e p => by
    have : Has _ x w := ⟨p⟩; have : Fact (hid < 2 ^ 15) := ⟨l⟩
    have h := (inferInstance : Want E w (x.2.1, x.2.2.1, cells x.1 hid x.2.2.2) (both exact (both (len 64) cellsAt)) _ _).out
    exact (Ex.from h fun u => (steered_made hid).spec l E δ B f g _ u e).mono (fun _ _ => id) (by unfold steerSteps; omega),
    Sized.out.trans (by decide +kernel)⟩
theorem expandA_made : Made 9745 fun c => ∀ E δ f (rho : Key),
    _root_.Cost.Ex E δ (spotPort f) (code rho) (Wide.expandA call rho) matrix c (143120000 + 30 * f) :=
  ⟨_, fun E δ f rho => by
    generalize e : code rho = w
    have : Has (sized 258) rho w := ⟨⟨e.symm, e ▸ Small.out rho⟩⟩
    refine (Ex.recode (r := table (table poly)) (r₁ := matrix) (by unfold Wide.expandA; infer_instance)
      fun z => (Ev.encoded (ev_id z.ok)).tight ((Small.out _).trans (by decide +kernel))).mono (fun _ _ => id) ?_
    norm_num [wd_eq, size_log]; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
theorem patch_made : Made 9140 fun c => ∀ x E φ [Lends E x φ] δ (Q : Type) (R : Q → Type) (J : Port Q R) (A : Mat),
    _root_.Cost.Ex E δ J (code A) (sample (patch A)) (sized 322663) c 2744000000 :=
  ⟨_, fun x E φ L δ Q R J A => by
    have one (v) : _root_.Cost.Ex E δ J v (sample (unif Wide.Stream)) (sized 10754) (.draw 2) 10753 :=
      (Ex.coded (L.xof v).1 fun u _ => ⟨rfl, Small.out u⟩).mono (fun _ _ => id) (Nat.succ_le_succ (L.xof v).2)
    have fills (X : Fin 6 → Fin 5 → Wide.Poly) (w) (h : table (table In.residues) X w) :=
      have : Has _ X w := ⟨h⟩
      have d := (inferInstance : _root_.Cost.Ex E δ J w (sample (unif Wide.Patch)) (table (table (sized 10754))) _ _)
      ((Ex.map (f := fun u r s => Wide.fill (X r s) (u r s)) (h := d) (s := fun _ => table (table (sized 10754)))
        (h' := fun u => In.Ev.tabulate fun r => In.Ev.tabulate fun s => inferInstance)).alike (alike_map _ _)).recode (r₁ := sized 322663)
        fun z => (Ev.encoded (ev_id z.ok)).tight ((Small.out _).trans (by decide +kernel))
    exact (Ex.from (In.hat_made.spec E A) fun w p => fills (fun r s => Wide.ntt (A r s)) w p).mono (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

section
variable {k : PK} {y z : Bytes} {ρ r r' r''}
theorem keyCode (h : Ev E v k (via Core.pkParts ρ) c m) [Coding ρ d j] : Ev E v k pubKey (.comp d c) (m + j + 1) :=
  (toCode (h.as (e' := Core.pkParts k) fun _ => id)).as fun _ => id
class Keyed (E : Library) (v : Val) (k : PK) (y : Bytes) (b : outParam ℕ) (c c' : outParam Code) (m m' : outParam ℕ) : Prop where
  (key : Ev E v k pubKey c m) (msg : Ev E v y (sized b) c' m')
instance [h : Ev E v k (via Core.pkParts ρ) c m] [Coding ρ d j] [h' : Ev E v y (sized b) c' m'] :
    Keyed E v k y b (.comp d c) c' (m + j + 1) m' := ⟨keyCode h, h'⟩
class Steers (E : Library) (v : Val) (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (W : Vec 6 Fq) (c : outParam Code) (m : outParam ℕ) : Prop where
  out : Ev E v (A, t, mu, W) (both exact (both exact (both (len 64) exact))) c m
instance {A t mu W c₁ c₂ c₃ c₄ d₁ d₂ d₄ m₁ m₂ m₃ m₄ j₁ j₂ j₄ r₁ r₂ r₃ r₄} [h₁ : Ev E v A r₁ c₁ m₁] [Coding r₁ d₁ j₁]
    [h₂ : Ev E v t r₂ c₂ m₂] [Coding r₂ d₂ j₂] [h₃ : Ev E v mu r₃ c₃ m₃] [s : _root_.Cost.Sub r₃ (len 64)] [h₄ : Ev E v W r₄ c₄ m₄] [Coding r₄ d₄ j₄] :
    Steers E v A t mu W (.pair (.comp d₁ c₁) (.pair (.comp d₂ c₂) (.pair c₃ (.comp d₄ c₄))))
      (m₁ + j₁ + 1 + (m₂ + j₂ + 1 + (m₃ + (m₄ + j₄ + 1) + 1) + 1) + 1) :=
  ⟨bothOf (toCode h₁) (bothOf (toCode h₂) (bothOf (h₃.as fun _ => s.out _ _) (toCode h₄)))⟩

variable [l : Le 15618 B] [l' : Le (b + 514) B] [K : Keyed E v k y b c c' m m']
instance exDigest : _root_.Cost.Ex E δ (hashAt B f g) v (digest call k y) (len 64) (.comp digest_made.code (.pair c c'))
    (m + m' + 1 + (2458300 + 3 * b + 2 * f + (16132 + b) * g) + 1) :=
  Ex.from (bothOf K.key K.msg) fun w => digest_made.spec E δ B f g b (k, y) w l.out l'.out
instance exPointOf [h : Ev E v z (sized a) c'' m''] : _root_.Cost.Ex E δ (hashAt B f g) v (pointOf call k y z) (maybe (len 832))
    (.comp pointOf_made.code (.pair c (.pair c' c'')))
    (m + (m' + m'' + 1) + 1 + (pointSteps + 31 * a + 51 * wd a + 6 * b + 7 * f + (39694 + 2 * b) * g) + 1) :=
  Ex.from (bothOf K.key (bothOf K.msg h)) fun w => pointOf_made.spec E δ B f g a b (k, y, z) w l.out l'.out
end
instance exSteer {hid A t mu W} [F : Fact (hid < 2 ^ 15)] [l : Le 6658 B] [S : Steers E v A t mu W c m] :
    _root_.Cost.Ex E δ (hashAt B f g) v (steer call A t hid mu W) (maybe (coded Fine)) (.comp (steer_made hid).code c)
                  (m + (steerSteps + 16 * f + 56352 * g) + 1) :=
  Ex.from S.out fun w => (steer_made hid).spec F.out E δ B f g (A, t, mu, W) w l.out

section
variable {hash : Bytes → Prog Q R Out} [H : Via E δ J v hash (hashAt B f g) ct ch n] {k : PK} {y z : Bytes} {r r'}
instance (priority := 900) [h : _root_.Cost.Ex E δ (hashAt B f g) v (digest call k y) r c m] :
    _root_.Cost.Ex E δ J v (digest hash k y) r (viaCode c ct ch) (m + n + 6) := via_digest hash k y ▸ Ex.via
end
theorem via_hash {hash : Bytes → Prog Q R Out} {x : α} {r : _root_.Cost.Rep α} (h : Ev E v x r c m)
    (H : ∀ t, r x t → ∀ y : Bytes, (code y).size ≤ B → ∃ n, _root_.Cost.Ex E δ J (pair t (code y)) (hash y) exact c' n ∧
      n + 7 ≤ f + g * (code y).size) : Via E δ J v hash (hashAt B f g) c c' m :=
  Via.of h fun t ht => Vias.of (fun _ _ e => by cases e.1) fun y _ e => by cases e.1; exact H t ht y e.2
theorem via_spot {read : Wide.Spot → Prog Q R Wide.Stream} {x : α} {r : _root_.Cost.Rep α} (h : Ev E v x r c m) (e : n + 7 ≤ f)
    (H : ∀ t, r x t → ∀ p, _root_.Cost.Ex E δ J (pair t (code p)) (read p) exact c' n) : Via E δ J v read (spotPort f) c c' m :=
  Via.of h fun t ht => Vias.of (fun _ _ e => by cases e) fun p _ e' => by cases e'; exact ⟨n, H t ht p, e⟩
end Rime.Counted.Steering
