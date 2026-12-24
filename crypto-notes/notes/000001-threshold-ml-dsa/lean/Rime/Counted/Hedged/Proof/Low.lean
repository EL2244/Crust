import Rime.Counted.Hedged.Proof.Twin
import Rime.Counted.Proof.Forgery.Bring
import Rime.Counted.Proof.Outer.RelabelCert
import Rime.Counted.Proof.Outer.Send
open Cost Rime.Identity
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted.Forgery
open Classical Finset Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs route pull asked)
open Cost.Data (code)
open Rime.Counted.Library.Programs (split)
open Rime.Counted.Hedged (Hedges)
open scoped ENNReal
open Rime.Counted.Outer
variable {x : Caps} {E : Library} {φ : Fees} {δ : ℝ≥0∞} {θ : Ghost x} {t v : Val} {m : ℕ}

def above' (φ : Fees) : Fees := { φ with
  call := φ.call + 40 * φ.cell + 2 ^ 16, big := φ.big + 2 ^ 16, cell := φ.cell + 2 ^ 16, bit := φ.bit + 1, long := φ.long + φ.β }
theorem lends_above [h : Lends E x φ] : Lends E x (above' φ) :=
  { h with long := ⟨by have := h.long.1; simp only [above']; nlinarith, h.long.2⟩ }
abbrev handOn : Code := .comp .ask .snd
abbrev drawn : Code := .comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))
def drawCode : Code := pick (.comp .fst (.comp .snd drawn)) (let c : Code := .comp .ask (.pair (.num 1) (.pair (.num 1) (.pair .fst drawn)))
  [c, c, c, (bytes_fixed 32).code, c]) 0
def freshCode : Code := .ite (.comp .fst .snd) handOn (.ite (.comp .fst (.comp .snd .snd)) handOn
  (pick (.comp .fst (.comp .snd (.comp .snd .snd))) (List.replicate 4 handOn ++ [drawCode] ++ List.replicate 22 handOn) 0))
instance : Sized freshCode 1600 := ⟨by
  have a : (bytes_fixed 32).code.size ≤ 400 := Sized.out.trans (by simp +ground only [wd_eq])
  unfold freshCode drawCode
  generalize (bytes_fixed 32).code = k at a ⊢
  simp only [pick, List.replicate, List.cons_append, List.nil_append, Code.size, Nat.reduceAdd]
  simp +ground only; omega⟩
theorem hand_ex {z u} (hc : (widePort θ φ).call z (.inl u)) :
    Cost.Ex E δ (widePort θ φ) (pair t u) (call z) ((widePort θ φ).reply z) handOn (1 + u.size + (widePort θ φ).fee z + 1) :=
  ex_ask (Ev.by rfl ⟨hc, le_rfl⟩)
theorem fresh_vias [Lends E x φ] (hm : m < 2 ^ 300) : Vias E δ (widePort θ (above' φ)) (widePort θ φ) (num m) (Identity.fresh m) freshCode := by
  refine Vias.of ?_ fun z u hc => ?_
  · rintro (z | z) _ (⟨hc, -⟩ | ⟨_, _, _, e⟩)
    exacts [(let ⟨_, e, _⟩ := hc; nomatch e), (nomatch e), (nomatch hc.1), (nomatch e)]
  have hc' : (widePort θ φ).call z (.inl u) := hc
  have fee (z : Ora x.T) : oraFee θ φ z + (code (back θ z)).size + 2 ^ 16 ≤ oraFee θ (above' φ) z := by
    simp only [oraFee, above']; split_ifs <;> ring_nf <;> omega
  rcases hc with ⟨hc, hr⟩ | ⟨P, rfl, o, e⟩
  swap
  · cases e
    refine ⟨_, ex_then (m := 3) (k := 1) rfl (hand_ex hc'), ?_⟩
    have := fee (.h (.publicValues P))
    change _ + (_ + _ + oraFee θ φ _ + _) + _ + _ ≤ oraFee θ (above' φ) _
    simp only [back, Val.size, show Nat.size 2 = 2 from rfl] at *; omega
  rcases z with z | c
  swap
  · obtain ⟨e, l, -⟩ := hc
    cases e
    refine ⟨_, ex_then (m := 3) (k := 0) rfl (hand_ex hc'), ?_⟩
    have : cellFee φ c + 2 ^ 16 ≤ cellFee (above' φ) c := by
      have b (y : Use) : blocks y * φ.cell + 2 ^ 16 ≤ blocks y * (φ.cell + 2 ^ 16) := by
        have := Nat.le_mul_of_pos_left (2 ^ 16) (show 0 < blocks y by cases y <;> simp [blocks]); rw [Nat.mul_add]; omega
      cases c <;> simp only [cellFee, above', Shown, if_true, if_false, Bool.false_eq_true] <;> first | exact b _ | omega | (rw [Nat.add_mul]; omega)
    change _ + (_ + _ + cellFee φ c + _) + _ + _ ≤ cellFee (above' φ) c
    simp only [Val.size, Nat.size_one]; omega
  obtain ⟨w, e, hw⟩ := hc
  cases e
  have hu := hw.1.1
  have f := fee z
  subst hu
  have far (k : ℕ) (e : (code (back θ z)).fst = num (k + 1)) (e' : Identity.fresh m (.inl z) = call (Sum.inl z)) :
      ∃ n, Cost.Ex E δ (widePort θ φ) (pair (num m) (pair (num 0) (code (back θ z)))) (Identity.fresh m (.inl z)) exact freshCode n ∧
        n + 7 ≤ oraFee θ (above' φ) z := by
    rw [e']
    refine ⟨_, ex_else (m := 3) rfl (ex_then (m := 5) (k := k) (by rw [← e]; rfl) (hand_ex hc')), ?_⟩
    change _ + (_ + (_ + _ + oraFee θ φ z + _) + _) + _ + _ ≤ _
    simp only [Val.size, Nat.size_zero]; omega
  have tag {k c n} (a : (code (back θ z)).fst = num 0) (b : (code (back θ z)).snd.fst = num k) (l : k ≤ 26)
      (e : (List.replicate 4 handOn ++ [drawCode] ++ List.replicate 22 handOn)[k]? = some c)
      (p : Cost.Ex E δ (widePort θ φ) (pair (num m) (pair (num 0) (code (back θ z)))) (Identity.fresh m (.inl z)) exact c n)
      (q : n + 800 ≤ oraFee θ (above' φ) z) : ∃ n, Cost.Ex E δ (widePort θ φ) (pair (num m) (pair (num 0) (code (back θ z))))
        (Identity.fresh m (.inl z)) exact freshCode n ∧ n + 7 ≤ oraFee θ (above' φ) z := by
    have := (Nat.size_le_size l).trans (show Nat.size 26 ≤ 5 by decide)
    have : (k + 1) * (7 + 3 * k.size + 6) ≤ 27 * 28 := Nat.mul_le_mul (by omega) (by omega)
    exact ⟨_, ex_else (m := 3) rfl (ex_else (m := 5) (by rw [← a]; rfl) (Ex.pick (k := k) (m := 7) (by rw [← b]; rfl) e p)), by omega⟩
  rcases z with z | _ | _ | _
  swap; exact far 0 rfl rfl
  swap; exact far 1 rfl rfl
  swap; exact far 2 rfl rfl
  have near : 1 + (pair (num 0) (code (back θ (.h z)))).size + (widePort θ φ).fee (.inl (.h z)) + 1 + 800 ≤ oraFee θ (above' φ) (.h z) := by
    change _ + _ + oraFee θ φ _ + _ + _ ≤ _; simp only [Val.size, Nat.size_zero]; omega
  cases z with
  | draw k V y =>
    have s := hr _ rfl rfl
    have sm := Nat.size_le.2 hm
    have g : 40 * φ.cell + 2 ^ 16 ≤ oraFee θ (above' φ) (.h (.draw k V y)) := by
      simp only [oraFee, above', Heavy, Bool.false_eq_true, if_false]; omega
    change (pair (num 0) (pair (num 4) (pair (code k) (pair (code V) (code y))))).size ≤ _ at s
    rw [Val.size, Val.size, Val.size] at s
    have := Protocol.dig_size k
    have c : Cost.Ex E δ (widePort θ φ) (pair (num m) (pair (num 0) (code (back θ (.h (.draw k V y)))))) (Keygen.cell (.draw m V y)) exact
        (.comp .ask (.pair (.num 1) (.pair (.num 1) (.pair .fst drawn)))) (20 + 2 ^ 15 + 40 * φ.cell + 1) :=
      ex_ask (J := widePort θ φ) (z := .inr (.draw m V y)) (Ev.by (w := pair (num 1) (pair (num 1) (pair (num m) (pair (code V) (code y))))) rfl
        ⟨.inl ⟨⟨rfl, by change (pair (num 1) (pair (num m) (pair (code V) (code y)))).size ≤ _; rw [Val.size, Val.size]; simp only [Val.size, Nat.size_one] at *; omega,
          trivial⟩, nofun⟩, by rw [Val.size, Val.size, Val.size]; simp only [Val.size, Nat.size_one] at *; omega⟩)
    cases y with
    | sig =>
      refine tag (k := 4) rfl rfl (by decide) rfl (Ex.pick (k := 3) (m := 13) rfl rfl (((bytes_fixed 32).spec E δ _ _ _ _).mono (fun _ _ g => g.1) le_rfl)) ?_
      simp +ground only [wd_eq]; omega
    | nonce => exact tag (k := 4) rfl rfl (by decide) rfl (Ex.pick (k := 0) (m := 13) rfl rfl c) (by simp +ground only; omega)
    | role => exact tag (k := 4) rfl rfl (by decide) rfl (Ex.pick (k := 1) (m := 13) rfl rfl c) (by simp +ground only; omega)
    | kem => exact tag (k := 4) rfl rfl (by decide) rfl (Ex.pick (k := 2) (m := 13) rfl rfl c) (by simp +ground only; omega)
    | m => exact tag (k := 4) rfl rfl (by decide) rfl (Ex.pick (k := 4) (m := 13) rfl rfl c) (by simp +ground only; omega)
  | _ => exact tag rfl rfl (Nat.le_of_ble_eq_true rfl) rfl (hand_ex hc') near

def hedgedPort (x : Caps) (φ : Fees) : Port (Hash ⊕ Bytes) (Hedges x.L) where
  call z u := u = .inl (code z) ∧ (code z).size ≤ most x φ + 8
  reply | .inl _ => exact (α := Ans x.L _) | .inr _ => sized (α := Option Bytes) (2 ^ 23)
  fee | .inl z => hashFee φ (code z).size | .inr _ => φ.req
abbrev below' (E : Library) (x : Caps) (φ : Fees) :=
  Chain.onto E (hedgedPort x φ) 64 (pieceAt (x := x) ⟨1, fun _ => none⟩) (pieceOf x.L)
def raised (φ : Fees) : Fees := { φ with call := φ.call + 100, bit := φ.bit + 1, long := φ.long + φ.β, req := φ.req + 17000 }
theorem lends_raised [h : Lends E x φ] : Lends E x (raised φ) :=
  { h with long := ⟨by have := h.long.1; simp only [raised]; nlinarith, h.long.2⟩ }
theorem tolled_raised [T : Tolled E φ] : Tolled E (raised φ) :=
  ⟨fun k => (T.long k).trans (by simp only [raised, Nat.add_mul]; omega), fun k n l => (T.bits k n l).trans (by simp only [raised, Nat.add_mul]; omega)⟩
def shedCode : Code := .ite (.comp .fst .snd)
  (.comp .ask (.pair (.num 1) (.comp format_made.code (.comp .fst (.comp .snd .snd))))) handOn
instance : Sized shedCode 150 := ⟨by
  have : format_made.code.size ≤ 120 := Sized.out
  simp only [shedCode, Code.size, Nat.size_one]; omega⟩
theorem shed_vias : Vias E δ (below E x (raised φ)) (below' E x φ) t (shed x) shedCode := by
  refine ⟨?_, ?_⟩
  · rintro ((z | ⟨⟨a, y⟩, r⟩) | p) u hc
    · obtain ⟨e, l, -⟩ := hc
      cases e
      refine (ex_else (m := 3) rfl (ex_ask (J := below' E x φ) (z := .inl (.inl z)) (c := .snd) (n := 1) (Ev.by rfl ⟨⟨rfl, l⟩, le_rfl⟩))).out.mono
        fun _ _ _ ⟨g, g'⟩ => ⟨g, ?_⟩
      change _ ≤ _ + (_ + (1 + (code z).size + 1) + (hashFee φ (code z).size + 64 + 6) + _) + _ at g'
      change _ ≤ hashFee (raised φ) (code z).size + 64 + 6
      simp only [hashFee, raised, Nat.add_mul] at *; omega
    · obtain ⟨e, -, l⟩ := hc
      cases e
      have l : a.length + y.length ≤ 128 := l _ rfl
      have k := evAfter (E := E) (v := pair t (code (Sum.inr ((a, y), r) : Hash ⊕ Signed × Key))) (c' := .comp .fst (.comp .snd .snd)) (k := 5)
        (format_made.spec E 1028 a y _ _ rfl rfl (by rw [Cost.Met.bytes_size, Cost.Met.bytes_size]; omega)) rfl
      rw [shed, if_pos (show a.length < 256 by omega)]
      refine (ex_then (m := 3) (k := 0) rfl (ex_ask (J := below' E x φ) (z := .inl (.inr (format a y))) (b := 1045)
        (((ev_num 1 2).two k).as fun _ ⟨_, _, e, p, q⟩ => ?_))).out.mono fun _ _ _ ⟨g, g'⟩ => ⟨g, ?_⟩
      · have := q.2
        obtain rfl : _ = code (Sum.inr (format a y) : Hash ⊕ Bytes) := e.trans (by rw [p.1, q.1]; rfl)
        have s : (code (Sum.inr (format a y) : Hash ⊕ Bytes)).size ≤ 1045 := by
          change 2 + (code (format a y)).size + 1 ≤ _; rw [← q.1]; omega
        exact ⟨⟨rfl, s.trans (by unfold most; omega)⟩, s⟩
      · change _ ≤ _ + (_ + _ + (φ.req + 64 + 6) + _) + _ at g'
        change _ ≤ φ.req + 17000 + 64 + 6
        simp +ground only [wd_eq] at g'; omega
    · cases hc
  · rintro ((z | z) | p) u hc
    · cases hc.1
    · cases hc.1
    · exact .ask hc fun r w hr => .ret ⟨hr, (Nat.zero_add _).le⟩
theorem via_shed : Via E δ (below' E x φ) v (shed x) (below E x (raised φ)) (.num 0) shedCode 1 := ⟨_, _, rfl, le_rfl, shed_vias⟩
end Rime.Counted.Forgery
