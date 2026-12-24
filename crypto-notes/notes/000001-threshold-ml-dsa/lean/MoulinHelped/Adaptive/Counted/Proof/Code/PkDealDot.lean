-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.PkDealDot`.
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyDeal
import MoulinHelped.Adaptive.Static.Proof.Packed.StopAlgShift
import MoulinHelped.Counted.Proof.Programs.AlgQuad
import MoulinHelped.Counted.Proof.Programs.AlgThrough
open Cost Moulin Moulin.Proof.Nonce MoulinMajority MoulinHelped.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code.PkDeal
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Adaptive.Code.Early
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}

abbrev deals : _root_.Cost.Rep Vals := lower (2 ^ 19) twin
abbrev dealing : _root_.Cost.Rep ℕ := upto 524287
theorem ev_total {l : List α} {p : _root_.Cost.Rep α} {f : α → Twin} (h : Ev E v l (many p n) c m) (hn : n ≤ 128)
    (h' : ∀ z : Held p, Ev E (pair v z.w) (f z.a) twin c' m') :
    Ev E v (l.map f).sum twin (Code.Early.fold c (.num 0) (onto addT_made.code c')) (m + n * (m' + 4148) + 17) := by
  rw [List.sum_eq_foldl, List.foldl_map]
  refine (ev_fold (op := (· + ·)) (j := 1) h ⟨_, _, rfl, Blank.out, le_rfl⟩ h' (addT_made.spec E)).le ?_
  have : n.size ≤ 8 := Nat.size_le.2 (by omega)
  have := Nat.mul_le_mul_left n (show m' + 600 + n.size + 44 ≤ m' + 4148 by omega)
  omega
def dot (l : List (Twin × Vals)) (g : ℕ) : Twin := (l.map fun y => y.1 * y.2 g).sum
theorem dot_made : Made 600 fun g => ∀ E n l (e : ℕ) u w, n ≤ 128 → Has (many (_root_.Cost.both twin deals) n) l u → Has dealing e w →
    Ev E (pair u w) (dot l e) twin g (n * 12400 + 20) :=
  ⟨_, fun E n l e u w hn _ _ => (ev_total (seek E _ l) hn fun z => (seek E _ (z.a.1 * z.a.2 e)).le (n := 8252) (by decide +kernel)).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
def dotAt (l : List (Vals × Vals)) (e g : ℕ) : Twin := (l.map fun y => y.1 e * y.2 g).sum
theorem dotAt_made : Made 600 fun g => ∀ E l (e n : ℕ) u w w', Has (many (_root_.Cost.both (lower 128 twin) deals) 128) l u → Has (upto 127) e w →
    Has dealing n w' → Ev E (pair (pair u w) w') (dotAt l e n) twin g 1592000 :=
  ⟨_, fun E l e n u w w' _ _ _ => (ev_total (seek E _ l) le_rfl fun z => seek E _ (z.a.1 e * z.a.2 n)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_deals {f : Fin (2 ^ 21) → Twin} (h : Ev E v f (table twin) c m) : Ev E v (nth f) deals c m :=
  h.as fun _ u i l => by rw [nth, dif_pos (l.trans (by decide))]; exact u ⟨i, _⟩
scoped instance (priority := 1200) {f : Fin (2 ^ 21) → Twin} [h : Ev E v f (table twin) c m] : Ev E v (nth f) deals c m := ev_deals h

abbrev spot : _root_.Cost.Rep (Party G × ℕ) := _root_.Cost.both (sized 257) (upto 128)
theorem weight64_made : Made 4000 fun g => ∀ (G : Setup) E (z : Held (_root_.Cost.both (many spot 64) (_root_.Cost.both spot (upto 191)) :
    _root_.Cost.Rep (List (Party G × ℕ) × (Party G × ℕ) × ℕ))), Ev E z.w (weightOn z.a.1 z.a.2.1 z.a.2.2) twin g 4500000 :=
  ⟨_, fun _ _ z => Ev.le (by unfold weightOn apart; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem weight128_made : Made 4000 fun g => ∀ (G : Setup) E (z : Held (_root_.Cost.both (many spot 128) (_root_.Cost.both spot (upto 191)) :
    _root_.Cost.Rep (List (Party G × ℕ) × (Party G × ℕ) × ℕ))), Ev E z.w (weightOn z.a.1 z.a.2.1 z.a.2.2) twin g 6900000 :=
  ⟨_, fun _ _ z => Ev.le (by unfold weightOn apart; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance (priority := 1200) {l : List (Party G × ℕ)} {p : Party G × ℕ} {r} [h : Ev E v (l, p, n) r c m]
    [q : _root_.Cost.Sub r (_root_.Cost.both (many spot 64) (_root_.Cost.both spot (upto 191)))] : Ev E v (weightOn l p n) twin (.comp weight64_made.code c) (m + 4500000 + 1) :=
  (h.as (q.out _)).once (f := fun z => weightOn z.1 z.2.1 z.2.2) (weight64_made.spec G E)
scoped instance (priority := 1100) {l : List (Party G × ℕ)} {p : Party G × ℕ} {r} [h : Ev E v (l, p, n) r c m]
    [q : _root_.Cost.Sub r (_root_.Cost.both (many spot 128) (_root_.Cost.both spot (upto 191)))] : Ev E v (weightOn l p n) twin (.comp weight128_made.code c) (m + 6900000 + 1) :=
  (h.as (q.out _)).once (f := fun z => weightOn z.1 z.2.1 z.2.2) (weight128_made.spec G E)
theorem weighted64_made : Made 4500 fun g => ∀ (G : Setup) E (z : Held (_root_.Cost.both (many (_root_.Cost.both spot deals) 64) (upto 191) :
    _root_.Cost.Rep (List ((Party G × ℕ) × Vals) × ℕ))), Ev E z.w (weighted z.a.1 z.a.2) (many (_root_.Cost.both twin deals) 64) g 290000000 :=
  ⟨_, fun _ _ z => Ev.le (by unfold weighted; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem weighted128_made : Made 4500 fun g => ∀ (G : Setup) E (z : Held (_root_.Cost.both (many (_root_.Cost.both spot deals) 128) (upto 191) :
    _root_.Cost.Rep (List ((Party G × ℕ) × Vals) × ℕ))), Ev E z.w (weighted z.a.1 z.a.2) (many (_root_.Cost.both twin deals) 128) g 890000000 :=
  ⟨_, fun _ _ z => Ev.le (by unfold weighted; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem through_dot {L : List (Party G)} {S : Finset (Party G)} (e : Lists L S) (y : Party G → Vals) (n g : ℕ) :
    through G.point S (fun j => y j g) n = dot (weighted (L.map fun a => ((a, G.point a), y a)) n) g := by
  rw [through, ← e.sum]; simp only [dot, weighted, List.map_map, Function.comp_def, ← weight_eq e, smul_eq_mul]

theorem pop_and : ∀ (k x y : ℕ), pop (x &&& y) k = ∑ t ∈ range k, x / 2 ^ t % 2 * (y / 2 ^ t % 2)
  | 0, _, _ => rfl
  | k + 1, x, y => by
    rw [pop, Nat.and_div_two, pop_and, sum_range_succ', add_comm]
    congr 1
    · exact sum_congr rfl fun t _ => by simp only [pow_succ', Nat.div_div_eq_div_mul]
    · simp only [pow_zero, Nat.div_one]
      rw [show (x &&& y) % 2 = (x &&& y) % 2 ^ 1 from rfl, Nat.and_mod_two_pow]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rcases Nat.mod_two_eq_zero_or_one y with h' | h' <;> simp [h, h']
def Minus (p q : ℕ) : Prop := (∑ t ∈ range 8, p / 2 ^ t % 2 * (q / 2 ^ t % 2)) % 2 = 1
theorem minus_made : Made 500 fun g => ∀ E (z : Held (_root_.Cost.both (upto 319) (upto 256))), Ev E z.w (Minus z.a.1 z.a.2) (sized 2) g 3500 :=
  ⟨_, fun _ z => Ev.le (by unfold Minus; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance {p q : ℕ} [h : Ev E v p (upto 319) c m] [h' : Ev E v q (upto 256) c' m'] :
    Ev E v (Minus p q) (sized 2) (.comp minus_made.code (.pair c c')) (m + m' + 1 + 3500 + 1) := call2 (f := Minus) (minus_made.spec E) h h'
theorem mix_eq [AddCommGroup α] [Module Fp α] (x : ℕ → α) (p : ℕ) : mix x p =
    if p < 256 then ∑ q ∈ range 256, (if Minus p q then -x q else x q) else x p := by
  unfold mix
  split_ifs with e
  · refine sum_congr rfl fun q _ => ?_
    rw [pop_and, Minus, neg_one_pow_eq_ite]
    simp only [Nat.even_iff]
    split_ifs <;> first | omega | simp
  · rfl
theorem unmix_eq [AddCommGroup α] [Module Fp α] (x : ℕ → α) (p : ℕ) : unmix x p =
    if p < 256 then lit (16412208652801 : Fp) • ∑ q ∈ range 256, (if Minus p q then -x q else x q) else x p := by
  rw [unmix, mix_eq, show (256 : Fp)⁻¹ = lit 16412208652801 from inv_eq_of_mul_eq_one_right (by decide +kernel)]
  by_cases e : p < 256 <;> simp only [e, if_true, if_false]
theorem mixP_made : Made 2000 fun g => ∀ E (z : Held (_root_.Cost.both (lower 320 fp) (upto 319))), Ev E z.w (mix z.a.1 z.a.2) fp g 2600000 :=
  ⟨_, fun _ z => Ev.le (by rw [mix_eq]; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem unmixP_made : Made 2000 fun g => ∀ E (z : Held (_root_.Cost.both (lower 320 fp) (upto 319))), Ev E z.w (unmix z.a.1 z.a.2) fp g 2600000 :=
  ⟨_, fun _ z => Ev.le (by rw [unmix_eq]; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem unmix4_made : Made 3000 fun g => ∀ E (z : Held (_root_.Cost.both (lower 320 four) (upto 319))), Ev E z.w (unmix z.a.1 z.a.2) four g 14000000 :=
  ⟨_, fun _ z => Ev.le (by rw [unmix_eq]; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code.PkDeal
