import Rime.Counted.Proof.Samplers.Bytes
import Rime.Counted.Proof.Samplers.Check
import Rime.Counted.Proof.Samplers.Draw
import Rime.Counted.Proof.Samplers.Use
open Common Cost Rime.Model
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Finset Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Pair q scale modq image)
open Cost.Data (code)
open Rime.Counted.Library.Programs (Le)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n W : ℕ} {ρ : Row}

abbrev pieceSteps : ℕ := 102000000
abbrev nonceSteps : ℕ := 164812800
abbrev maskSteps : ℕ := 6300000
abbrev blockSteps : ℕ := 6900
abbrev shareSteps : ℕ := 27100000
abbrev checkSteps : ℕ := 1102500000
abbrev imageSteps : ℕ := 312000000
abbrev acceptSteps (W : ℕ) : ℕ := 18350000 + 470800 * W
abbrev replySteps (W : ℕ) : ℕ := 6750000 + 214000 * W

section
variable [H : Fact (ρ ∈ Rime.rows)]
instance evPiece {X r} [h : Ev E v X r c m] [_root_.Cost.Sub r exact] : Ev E v (ρ.dist.draw X) (maybe (pairs 9))
    (.comp (piece_made ρ).code c) (m + pieceSteps + 1) := Ev.on h ((piece_made ρ).spec H.out E X)
instance evNonce {X r} [h : Ev E v X r c m] [_root_.Cost.Sub r exact] : Ev E v (gaussianSample (32 * ρ.V, 1) (ρ.V, 1) X) (maybe (pairs 22))
    (.comp (nonce_made ρ).code c) (m + nonceSteps + 1) := Ev.on h ((nonce_made ρ).spec H.out E X)
instance evShare {W : World ρ.n} {f : PieceSet (setting ρ W) → Pair} {i S r} [h : Ev E v f r c m] [s : _root_.Cost.Sub r pieces]
    [h' : Ev E v i (sized a) c' m'] [h'' : Ev E v S (sized b) c'' m''] : Ev E v (shareOf f i S) (pairs 17)
    (.comp (share_made ρ).code (.pair c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + shareSteps + 1) :=
  Ev.on (Ev.codes (h.into (r' := pieces)) (Ev.codes h' h'')) ((share_made ρ).spec H.out W E f i S
    (let ⟨_, _, _, g, _⟩ := h.out; (s.out _ _ g).2))
instance evCheck {N r} [h : Ev E v N r c m] [s : _root_.Cost.Sub r (pairs 17)] : Ev E v (keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N) (sized 2)
    (.comp (check_made ρ).code c) (m + checkSteps + 1) := h.useAs s ((check_made ρ).spec H.out E N)
theorem keeps_made (ρ : Row) : Made 10000 fun c => ρ ∈ Rime.rows → ∀ E (N : Pair) w, pairs 17 N w →
    Ev E w (ρ.keeps N) (sized 2) c checkSteps := by
  by_cases d : ρ.dist = .uniform
  · exact ⟨.num 1, fun _ E N w _ => ⟨_, _, rfl, by simp only [Row.keeps, d, decide_true, Bool.true_or]; exact ⟨rfl, by decide⟩, by decide⟩, by decide⟩
  · exact ⟨_, fun h E N w p => by simpa only [Row.keeps, d, decide_false, Bool.false_or] using (check_made ρ).spec h E N w p, Sized.out⟩
instance evKeeps {N r} [h : Ev E v N r c m] [s : _root_.Cost.Sub r (pairs 17)] : Ev E v (ρ.keeps N) (sized 2)
    (.comp (keeps_made ρ).code c) (m + checkSteps + 1) := h.useAs s ((keeps_made ρ).spec H.out E N)
instance evAccept {x N y t r₁ r₂ r₃ r₄} [h₁ : Ev E v x r₁ c m] [s₁ : Weight r₁ W] [h₂ : Ev E v N r₂ c' m'] [s₂ : _root_.Cost.Sub r₂ (pairs 17)]
    [h₃ : Ev E v y r₃ c'' m''] [s₃ : _root_.Cost.Sub r₃ (pairs 22)] [h₄ : Ev E v t (table r₄) d j] [s₄ : _root_.Cost.Sub r₄ (sized 66)] :
    Ev E v (accept ρ.Z ρ.L ρ.lnMZ x N y t) (sized 2) (.comp (accept_made ρ).code (.pair (.pair c c') (.pair c'' d)))
      (m + m' + 1 + (m'' + j + 1) + 1 + acceptSteps W + 1) :=
  (h₁.two h₂).via (h₃.two h₄) fun _ _ ⟨u, w, e, p₁, p₂⟩ ⟨u', w', e', p₃, p₄⟩ => e ▸ e' ▸
    (accept_made ρ).spec H.out W E x N y t u w u' w' (s₁.out _ _ p₁) (s₂.out _ _ p₂) (s₃.out _ _ p₃) fun i => s₄.out _ _ (p₄ i)
instance (priority := 1100) evReply {x y r} [h : Ev E v x r c m] [s : Weight r W] [h' : Ev E v y (table (sized a)) c' m'] [l : _root_.Cost.Le a 26] :
    Ev E v (scale x ((ρ.L : Fq)⁻¹ • modq y)) five' (.comp (reply_made ρ).code (.pair c c')) (m + m' + 1 + replySteps W + 1) :=
  h.via h' fun u w p p' => (reply_made ρ).spec H.out W E x y u w (s.out _ _ p) fun i => sized_le l.out (p' i)
instance evWrap {x : High} {r} [h : Ev E v x r c m] [s : _root_.Cost.Sub r exact] : Ev E v (x.wrap : Wrap 1) wrapped c m :=
  h.as fun _ p => ⟨(s.out _ _ p).trans (code_wrap H.out x).symm, s.out _ _ p ▸ code_wrap H.out x ▸ size_wrap H.out _⟩
instance (priority := 1100) smallWrap : _root_.Cost.Small (Wrap 1) 23041 := ⟨size_wrap H.out⟩
instance (priority := 1100) smallWraps : _root_.Cost.Small (Masked.Wraps ρ) 5622249 := ⟨size_wraps H.out⟩
instance : Tight (ZMod (2 ^ bits 1)) 14 := ⟨mod_size (wrap_le H.out).2⟩
instance evDec {x : Wrap 1} {r} [h : Ev E v x r c m] [_root_.Cost.Sub r exact] : Ev E v (openSum ρ.t x) six (.comp (dec_made ρ).code c)
    (m + 810000 + 1) := Ev.on h ((dec_made ρ).spec H.out E x)
section
variable {x y : Wrap 1} {r r'} [h : Ev E v x r c m] [_root_.Cost.Sub r exact] [h' : Ev E v y r' c' m'] [_root_.Cost.Sub r' exact]
instance (priority := 1100) evAddWrap : Ev E v (x + y) wrapped (.comp (addWrap_made ρ).code (.pair c c')) (m + m' + 1 + 506000 + 1) :=
  Ev.onTwo h h' ((addWrap_made ρ).spec H.out E x y)
instance (priority := 1100) evSubWrap : Ev E v (x - y) wrapped (.comp (subWrap_made ρ).code (.pair c c')) (m + m' + 1 + 629000 + 1) :=
  Ev.onTwo h h' ((subWrap_made ρ).spec H.out E x y)
end
section
variable {x y : Masked.Wraps ρ} {r r'} [h : Ev E v x r c m] [_root_.Cost.Sub r exact] [h' : Ev E v y r' c' m'] [_root_.Cost.Sub r' exact]
instance (priority := 1100) evSubWraps : Ev E v (x - y) wraps (.comp (subWraps_made ρ).code (.pair c c')) (m + m' + 1 + 153900000 + 1) :=
  Ev.onTwo h h' ((subWraps_made ρ).spec H.out E x y)
end
instance (priority := 1100) evZeroWraps : Ev E v (0 : Masked.Wraps ρ) wraps (zeroWraps_made ρ).code 170000 := (zeroWraps_made ρ).spec H.out E v
instance (priority := 1100) evSumWraps {f : Fin n → Masked.Wraps ρ} {N r} [hn : Up E v n N d j]
    {s : _root_.Cost.Held (sized (wd N) : _root_.Cost.Rep (Fin n)) → _root_.Cost.Rep (Masked.Wraps ρ)}
    [h : ∀ i : _root_.Cost.Held (sized (wd N) : _root_.Cost.Rep (Fin n)), Ev E (pair v i.w) (f i.a) (s i) c m] [e : Const s r] [t : _root_.Cost.Sub r exact] :
    Ev E v (∑ i, f i) wraps (upToBy d (zeroWraps_made ρ).code (.comp (addWraps_made ρ).code (.pair .snd (.comp c .fst))))
      (N * (1 + (1 + m + 1) + 1 + 123900000 + 1 + 2 * N.size + 17) + 170000 + j + 9) := by
  obtain rfl := e.out
  have z := Ev.sumCodes (f := f) (fun _ _ => True) (evZeroWraps (E := E) (v := v)) (fun i => (h i).into) trivial fun i x _ =>
    ⟨trivial, ((addWraps_made ρ).spec H.out E x (f i)).as fun _ g => g.1⟩
  exact Ev.fit z (size_wraps H.out _)
end
instance evMask {X r} [h : Ev E v X r c m] [_root_.Cost.Sub r exact] : Ev E v (maskOf X) five' (.comp mask_made.code c) (m + maskSteps + 1) :=
  Ev.on h (mask_made.spec E X)
theorem Ev.prf {x φ} [Lends E x φ] {K : Key} {u : Use} {r r'} (h : Ev E v K r c m) [_root_.Cost.Sub r exact] (h' : Ev E v u r' c' m') [s : _root_.Cost.Sub r' use] :
    Ev E v (x.W₀.prf.use K u) exact (.comp use_made.code (.pair c c')) (m + m' + 1 + (blocks u * (φ.ψ + blockSteps) + 200) + 1) :=
  Ev.on (Ev.codes h (h'.into (r' := use))) (use_made.spec x E φ K u (let ⟨_, _, _, g, _⟩ := h'.out; (s.out _ _ g).2))
class Reads (u : Use) (n : outParam ℕ) : Prop where out : blocks u ≤ n
instance (priority := 100) {u} : Reads u 320 := ⟨by cases u <;> simp [blocks]⟩
instance {l} : Reads (.id a l) 1 := ⟨le_rfl⟩
instance {l} : Reads (.mask a l) 99 := ⟨le_rfl⟩
instance evPrf {x φ} [Lends E x φ] {K : Key} {u : Use} {r r'} [h : Ev E v K r c m] [_root_.Cost.Sub r exact] [h' : Ev E v u r' c' m'] [_root_.Cost.Sub r' use]
    [l : Reads u n] : Ev (α := no_index u.Ans) E v (x.W₀.prf.use K u) exact (.comp use_made.code (.pair c c')) (m + m' + 1 + (n * (φ.ψ + blockSteps) + 200) + 1) :=
  (Ev.prf h h').le (by have := Nat.mul_le_mul_right (φ.ψ + blockSteps) l.out; omega)
section
variable {l : Dig} {r} [h : Ev E v l r c m] [s : _root_.Cost.Sub r exact]
include h s in
theorem ev_use (t : ℕ) {u : Use} (e : _root_.Cost.Data.code u = pair (num t) (_root_.Cost.Data.code l)) (g : UseFits u) (ht : t < 16 := by decide) :
    Ev E v u use (.pair (.num t) c) (m + 6) :=
  (h.tag t fun _ p => ⟨by rw [s.out _ _ p, e], g⟩).le (by have : t.size ≤ 4 := Nat.size_le.2 ht; omega)
instance : Ev E v (Use.piece l) use (.pair (.num 6) c) (m + 6) := ev_use 6 rfl trivial
variable {N : ℕ} [h' : Ev E v k (upto N) c' m']
instance evUseId [g : _root_.Cost.Le (N + 1) (2 ^ 32)] : Ev E v (Use.id k l) use (.pair (.num 0) (.pair c' c)) (m' + m + 3) :=
  ((h'.two h).tag 0 fun _ ⟨_, _, e, p, p'⟩ => ⟨by rw [e, p.1, s.out _ _ p']; rfl, (Nat.lt_succ_of_le p.2).trans_le g.out⟩).le (by simp; omega)
instance evUseMask [g : _root_.Cost.Le (N + 1) (2 ^ 23)] : Ev E v (Use.mask k l) use (.pair (.num 1) (.pair c' c)) (m' + m + 4) :=
  ((h'.two h).tag 1 fun _ ⟨_, _, e, p, p'⟩ => ⟨by rw [e, p.1, s.out _ _ p']; rfl, (Nat.lt_succ_of_le p.2).trans_le g.out⟩).le (by simp; omega)
end
instance evPairNo {G : Setting} [g : Fact (G.n ≤ 5)] {i j : Party G} [h : Ev E v i (sized a) c m] [h' : Ev E v j (sized b) c' m'] :
    Ev E v (pairNumber i j) (upto 20485) (.comp pairNo_made.code (.pair c c')) (m + m' + 1 + 300 + 1) :=
  Ev.onTwo h h' (pairNo_made.spec G E i j g.out)
instance evPairNo' {G : Setting} {i j : Party G} [h : Ev E v (pairNumber i j) (upto 20485) c m] :
    Ev E v (256 * pairNumber i j) (upto 5244160) (ap .shl c (.num 8)) (m + 40) :=
  ((((h.as fun _ => upto_sized).shl (ev_num 8 5) le_rfl).as fun _ p => ⟨by rw [p.1, mul_comm]; rfl, by
    have := h.most; omega⟩)).le (by rw [wd_eq, show Nat.size 20485 = 15 by decide +kernel]; omega)
instance evScaled {e r} [h : Ev E v e r c m] [s : _root_.Cost.Sub r (pairs 9)] :
    Ev E v (scaled e) (pairs 11) (.comp scaled_made.code c) (m + 360000 + 1) := h.useAs s (scaled_made.spec E e)
section
variable {x : Challenge} {r} [h : Ev E v x r c m] [s : Weight r W]
instance (priority := 1100) evScale5 {y : Vec 5 ℤ} [h' : Ev E v y (table (sized a)) c' m'] [l : _root_.Cost.Le a 26] :
    Ev E v (scale x y) (table (sized 35)) (.comp scale5_made.code (.pair c c')) (m + m' + 1 + (3120000 + 214000 * W) + 1) :=
  h.via h' fun u w p p' => scale5_made.spec W E x y u w (s.out _ _ p) fun i => sized_le l.out (p' i)
instance (priority := 1100) evScale6 {y : Vec 6 ℤ} [h' : Ev E v y (table (sized a)) c' m'] [l : _root_.Cost.Le a 26] :
    Ev E v (scale x y) (table (sized 35)) (.comp scale6_made.code (.pair c c')) (m + m' + 1 + (3720000 + 256800 * W) + 1) :=
  h.via h' fun u w p p' => scale6_made.spec W E x y u w (s.out _ _ p) fun i => sized_le l.out (p' i)
end
instance (priority := 1100) evImage {A e r r'} [h : Ev E v A r c m] [s : _root_.Cost.Sub r mat] [h' : Ev E v e r' c' m'] [s' : _root_.Cost.Sub r' (pairs 40)] :
    Ev E v (Common.image A e) six (.comp image_made'.code (.pair c c')) (m + m' + 1 + imageSteps + 1) :=
  h.via h' fun u w p p' => image_made'.spec E A e u w (s.out _ _ p) (s'.out _ _ p')
instance (priority := 1100) evZeroPair : Ev E v (0 : Pair) (pairs 0) zero_made.code 265000 := zero_made.spec E v
instance (priority := 1100) evSumPairs {f : Fin n → Pair} {N} [hn : Up E v n N d j] [l : _root_.Cost.Le N 8]
    {s : _root_.Cost.Held (sized (wd N) : _root_.Cost.Rep (Fin n)) → ℕ} [h : ∀ i : _root_.Cost.Held (sized (wd N) : _root_.Cost.Rep (Fin n)), Ev E (pair v i.w) (f i.a) (pairs (s i)) c m]
    [e : Const s b] : Ev E v (∑ i, f i) (pairs (b + 3)) (upToBy d zero_made.code (.comp addPair_made.code (.pair .snd (.comp c .fst))))
      (N * (1 + (1 + m + 1) + 1 + (940000 + 67584 * (b + 3)) + 1 + 2 * N.size + 17) + 265000 + j + 9) := by
  obtain rfl := e.out
  have all (i : Fin n) : Slim b (f i) := let ⟨_, _, _, g, _⟩ := (h (index i hn.ev.most)).out; g.2
  let P (i : ℕ) (x : Pair) := (∀ k, |x.1 k| ≤ i * (2 ^ b - 1)) ∧ ∀ k, |x.2 k| ≤ i * (2 ^ b - 1)
  have slim (i x) (g : i ≤ n) (p : P i x) : Slim (b + 3) x := by
    have : (i : ℤ) ≤ 8 := by exact_mod_cast g.trans (hn.ev.most.trans l.out)
    have : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ one_le_two
    exact ⟨fun k => (p.1 k).trans_lt (by rw [pow_add]; nlinarith), fun k => (p.2 k).trans_lt (by rw [pow_add]; nlinarith)⟩
  exact (Ev.sumCodes P evZeroPair (fun i => (h i).into) (by simp [P]) fun i x p => ⟨⟨fun k => (abs_add_le _ _).trans (by
      have := p.1 k; have := (all i).1 k; push_cast; linarith [Int.le_sub_one_of_lt this]), fun k => (abs_add_le _ _).trans (by
      have := p.2 k; have := (all i).2 k; push_cast; linarith [Int.le_sub_one_of_lt this])⟩,
    (addPair_made.spec _ E x (f i) _ _ ⟨rfl, slim i x i.2.le p⟩ ⟨rfl, (all i).mono (by omega)⟩).into⟩).as fun _ g => ⟨g.1, slim n _ le_rfl g.2⟩
instance evHigh {x r} [h : Ev E v x r c m] [ToCode r d j] :
    Ev E v (cellOf x) highs (.comp high_made'.code (.comp d c)) (m + j + 1 + 330000 + 1) := (Ev.on (Ev.toCode h) (high_made'.spec E x) :)
instance evWideOf {x r} [h : Ev E v x r c m] [ToCode r d j] : Ev E v (Wide.of x) wides (.comp d c) (m + j + 1) :=
  (Ev.toCode h).as fun _ p => ⟨p.trans (code_of x).symm, p ▸ size_list fun i => fq_size (x i)⟩
class Poly (n : ℕ) (b : outParam ℕ) : Prop where out : n ≤ 6 ∧ b = n * 256 * 25 + 1
instance : Poly 5 32001 := ⟨by decide, rfl⟩
instance : Poly 6 38401 := ⟨by decide, rfl⟩
section
variable [p : Poly n b] {x y : Vec n Fq} {r r' d' j'} [h : Ev E v x r c m] [ToCode r d j]
instance (priority := 1100) evNegVec : Ev E v (-x) (sized b) (.comp (negVec_made n).code (.comp d c)) (m + j + 1 + 500000 + 1) :=
  (Ev.on (Ev.toCode h) ((negVec_made n).spec p.out.1 E x)).as fun _ => sized_le p.out.2.ge
variable [h' : Ev E v y r' c' m'] [ToCode r' d' j']
instance (priority := 1100) evAddVec : Ev E v (x + y) (sized b) (.comp (addVec_made n).code (.pair (.comp d c) (.comp d' c')))
    (m + j + 1 + (m' + j' + 1) + 1 + 506000 + 1) :=
  (Ev.onTwo (Ev.toCode h) (Ev.toCode h') ((addVec_made n).spec p.out.1 E x y)).as fun _ => sized_le p.out.2.ge
instance (priority := 1100) evSubVec : Ev E v (x - y) (sized b) (.comp (subVec_made n).code (.pair (.comp d c) (.comp d' c')))
    (m + j + 1 + (m' + j' + 1) + 1 + 629000 + 1) :=
  (Ev.onTwo (Ev.toCode h) (Ev.toCode h') ((subVec_made n).spec p.out.1 E x y)).as fun _ => sized_le p.out.2.ge
end
instance (priority := 1100) evZeroVec [p : Poly n b] : Ev E v (0 : Vec n Fq) (sized b) (zeroVec_made n).code 140000 :=
  ((zeroVec_made n).spec p.out.1 E v).as fun _ => sized_le p.out.2.ge
instance (priority := 1100) evSumVec' [p : Poly n b] {f : Fin k → Vec n Fq} {N r d' j'} [hn : Up E v k N d j]
    {s : _root_.Cost.Held (sized (wd N) : _root_.Cost.Rep (Fin k)) → _root_.Cost.Rep (Vec n Fq)}
    [h : ∀ i : _root_.Cost.Held (sized (wd N) : _root_.Cost.Rep (Fin k)), Ev E (pair v i.w) (f i.a) (s i) c m] [e : Const s r] [t : ToCode r d' j'] :
    Ev E v (∑ i, f i) (sized b) (upToBy d (zeroVec_made n).code (.comp (addVec_made n).code (.pair .snd (.comp (.comp d' c) .fst))))
      (N * (1 + (1 + (m + j' + 1) + 1) + 1 + 506000 + 1 + 2 * N.size + 17) + 140000 + j + 9) := by
  obtain rfl := e.out
  have z := Ev.sumCodes (f := f) (fun _ _ => True) (evZeroVec (E := E) (v := v)) (fun i => Ev.toCode (h i)) trivial fun i x _ =>
    ⟨trivial, ((addVec_made n).spec p.out.1 E x (f i)).as fun _ g => g.1⟩
  exact Ev.fit z (p.out.2 ▸ vec_size _)
instance evWideXor {x y : Wide} {r r'} [h : Ev E v x r c m] [_root_.Cost.Sub r exact] [h' : Ev E v y r' c' m'] [_root_.Cost.Sub r' exact] :
    Ev E v (x.xor y) wides (.comp wideXor_made.code (.pair c c')) (m + m' + 1 + 12200000 + 1) := Ev.onTwo h h' (wideXor_made.spec E x y)
instance evWideRead {x : Wide} {r} [h : Ev E v x r c m] [_root_.Cost.Sub r exact] :
    Ev E v x.read (maybe six) (.comp wideRead_made.code c) (m + 200000 + 1) := Ev.on h (wideRead_made.spec E x)
instance evBytes' {x : B n} [h : Ev E v x (sized a) c m] : Ev E v x.bytes (sized a) c m := h.as fun _ => id
instance (priority := 1100) smallPad {W : World ρ.n} [H : Fact (ρ ∈ Rime.rows)] : _root_.Cost.Small (B (32 * (setting ρ W).width)) 3842 :=
  ⟨fun x => (Small.out x).trans (by have := width_le (W := W) H.out; omega)⟩
instance (priority := 1100) {W : World ρ.n} [H : Fact (ρ ∈ Rime.rows)] : Tight (B (32 * (setting ρ W).width)) 3842 := ⟨Small.out⟩
instance (priority := 1100) {W : World ρ.n} [H : Fact (ρ ∈ Rime.rows)] : Places (setting ρ W).width 15 := ⟨width_le H.out⟩
instance (priority := 1100) upWidth {W : World ρ.n} [H : Fact (ρ ∈ Rime.rows)] : Up E v (setting ρ W).width 15 (cst 4 (setting ρ W).width) 5 :=
  ⟨ev_cst (width_le H.out) (by decide)⟩
instance evXorBytes {x y : Bytes} [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] [l : _root_.Cost.Le b 3842] :
    Ev E v (xorBytes x y) (sized 3842) (.comp xorBytes_made.code (.pair c c')) (m + m' + 1 + (12200000 + 20 * a) + 1) :=
  h.via h' fun u w p p' => xorBytes_made.spec a E x y u w p (sized_le l.out p')
instance evFlat {l : List Key} {r} [h : Ev E v l (many r k) c m] [_root_.Cost.Sub r exact] :
    Ev E v (flat l) (sized (256 * k + 2)) (.comp flat_made.code c) (m + (k * (3000 * k + 1500) + 100) + 1) :=
  h.comp fun w p => flat_made.spec k E l w (Sub.out _ _ p)
instance evKeys {y : Bytes} [h : Ev E v y (sized a) c m] : Ev E v (keys y) (many (sized 258) (a / 256)) (.comp keys_made.code c)
    (m + (a / 256 * (8000 * (a / 256) + 9000) + 3000 * (a / 256) + 3000) + 1) :=
  h.comp fun w p => keys_made.spec _ E y w (sized_le (by omega) p)
instance evHide {G : Setting} {x : List Key} {y : Fin G.width → Key} {r r' k'} [h : Ev E v x (many r k) c m] [_root_.Cost.Sub r exact]
    [h' : Ev E v (List.ofFn y) (many r' k') c' m'] [_root_.Cost.Sub r' exact] : Ev E v (hide x y) (many (sized 258) k)
      (.comp hide_made.code (.pair c c')) (m + m' + 1 + (k * (130100 + 2 * k) + 200) + 1) :=
  h.via h' fun u w p p' => hide_made.spec k k' E x _ u w (Sub.out _ _ p) (Sub.out _ _ p')
end Rime.Counted
