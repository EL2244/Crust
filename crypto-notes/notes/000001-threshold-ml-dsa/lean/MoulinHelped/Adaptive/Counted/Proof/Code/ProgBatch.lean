-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.ProgBatch`.
import Moulin.Counted.PhiState
import MoulinHelped.Adaptive.Counted.Proof.Code.ProgBlock
import MoulinHelped.Counted.Proof.Programs.BoxBase
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
namespace MoulinHelped.Adaptive.Code.Replay
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Function
open Cost.Data (code)
variable {α β γ : Type} {E : Library} {v u u' : Val} {c c' c'' : Code} {m m' m'' n d d' N M : ℕ}

abbrev Batch := Row × (ℕ → Fp) × (ℕ → Fp) × ℕ × (ℕ → ℕ)
abbrev batch : _root_.Cost.Rep Batch := _root_.Cost.both row (_root_.Cost.both (table fp) (_root_.Cost.both (table fp) (_root_.Cost.both (upto 32) (table (sized 8)))))
abbrev Tries := (ℕ → ℕ → Fp) × (ℕ → ℕ → Fp) × (ℕ → ℕ → Fp)
abbrev tried : _root_.Cost.Rep Tries := _root_.Cost.both (lower 33 (fits (2 ^ 30) (capped 2816 fp))) (_root_.Cost.both (lower 33 (capped 2816 fp)) (capped 32 (capped 256 fp)))
def shownOf (y : ℕ → ℕ → Fp) (i : ℕ) := below 2816 (after (2816 * (i % 4)) (y (i / 4)))
def nxOf (x : Batch) (y : ℕ → ℕ → Fp) (i : ℕ) := below 2816 fun g => after (2816 * x.2.2.2.2 i) x.2.1 g + shownOf y i g • (1 : Fp)
def crossed (x : Batch) (t : (ℕ → ℕ → Fp) × (ℕ → ℕ → Fp) × (ℕ → Fp)) : Program Fp Tries :=
  (all x.2.2.2.1 fun i => maskedOpen true 256 ((List.range 11).map fun b =>
    (fun k => scaleOf x.1 b • slot (t.2.1 i) b k, fun k => slot t.2.2 b (255 - k))) 0) >>= fun u => pure (t.1, t.2.1, u)
def tries (x : Batch) : Program Fp Tries :=
  (all (x.2.2.2.1 / 4) fun b => nonceBlock (after (247808 * b) x.2.2.1)
    fun g => x.2.1 (2816 * x.2.2.2.2 (4 * b + g / 2816) + g % 2816)) >>= fun y =>
  crossed x (shownOf y, nxOf x y, after (5632 * x.2.2.2.1) x.2.1)
theorem scale_made : Made 400 fun c => ∀ E (z : Held (_root_.Cost.both row (upto 11))), Ev E z.w (scaleOf z.a.1 z.a.2) fp c (2 ^ 11) :=
  ⟨_, fun E z => by unfold scaleOf; exact Ev.le gets (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_scale {r : Row} {b : ℕ} (h : Ev E v (r, b) (_root_.Cost.both row (upto 11)) c m) :
    Ev E v (scaleOf r b) fp (.comp scale_made.code c) (m + 2 ^ 11 + 1) := h.comp fun w e => scale_made.spec E ⟨(r, b), w, e⟩
theorem crossed_made : Made 100000 fun c => ∀ E (z : Held (_root_.Cost.both batch (_root_.Cost.both (lower 33 (fits (2 ^ 30) (capped 2816 fp)))
    (_root_.Cost.both (lower 33 (capped 2816 fp)) (lower 3100 fp))))), Lifted E z.w (crossed z.a.1 z.a.2) tried c (42 * 2 ^ 32) 8192 :=
  ⟨_, fun E z => Lifted.le (Lifted.bind (Lifted.all (M := 32) (by omega) Ev.want fun i => Lifted.masked (M := 256) (by omega) (ev_fixed _) fun k _ => by
      have h0 : Ev E (pair (pair z.w i.w) k.w) ((List.range 11).map fun b =>
          (scaleOf z.a.1.1 b • slot (z.a.2.2.1 i.a) b k.a, slot z.a.2.2.2 b (255 - k.a))) (many two 11) _ _ := ev_range 11 fun b _ => by
        have h1 : Ev E (pair (pair (pair z.w i.w) k.w) b.w) (scaleOf z.a.1.1 (11 - 1 - b.a)) fp _ _ := ev_scale gets
        have h2 : Ev E (pair (pair (pair z.w i.w) k.w) b.w) (slot (z.a.2.2.1 i.a) (11 - 1 - b.a) k.a) fp _ _ := ev_slot gets
        have h3 : Ev E (pair (pair (pair z.w i.w) k.w) b.w) (slot z.a.2.2.2 (11 - 1 - b.a) (255 - k.a)) fp _ _ := ev_slot gets
        exact gets
      simp only [List.map_map, Function.comp_def, Pi.zero_apply]; exact gets)
    fun u => Lifted.done Ev.want) (by decide +kernel) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem tries_made : Made (2 ^ 17 + 2 ^ 14) fun c => ∀ E (z : Held batch), Lifted E z.w (tries z.a) tried c (38 * 2 ^ 33) 188416 :=
  ⟨_, fun E z => by
    have hK : z.a.2.2.2.1 ≤ 32 := z.ok.2.2.2.1.2
    exact Lifted.le (Lifted.bind (Lifted.all (M := 8) (by omega) (Ev.upto Ev.wantCode (by omega)) fun b => Lifted.call (s := _root_.Cost.both cutAt (lower 11265 fp))
      (x := ((z.a.2.2.1, 247808 * b.a), fun g => z.a.2.1 (2816 * z.a.2.2.2.2 (4 * b.a + g / 2816) + g % 2816))) (by
        have h1 : Ev E (pair z.w b.w) (fun g => z.a.2.1 (2816 * z.a.2.2.2.2 (4 * b.a + g / 2816) + g % 2816)) (lower 11265 fp) _ _ :=
          ev_lower (ev_fixed _) fun g _ => Ev.want
        exact gets) fun w e => block_made.spec E ⟨_, w, e⟩)
      fun y => Lifted.call (x := (z.a, shownOf y.a, nxOf z.a y.a, after (5632 * z.a.2.2.2.1) z.a.2.1)) (by
        have h1 : Ev E (pair z.w y.w) (shownOf y.a) (lower 33 (fits (2 ^ 30) (capped 2816 fp))) _ _ := ev_lower (ev_fixed _) fun i _ =>
          Ev.as (ev_table_fits (f := shownOf y.a i.a) (r := fp) (ev_fixed 2816)
            (fun g l => by simp only [shownOf, below, after, if_pos l]; exact Ev.want)
            fun g l => by simp only [shownOf, below, if_neg (not_lt.2 l)]; exact Blank.out)
          fun _ u => ⟨⟨u.1, fun g l => if_neg (not_lt.2 l)⟩, u.2.trans (by decide +kernel)⟩
        have h2 : Ev E (pair z.w y.w) (nxOf z.a y.a) (lower 33 (capped 2816 fp)) _ _ := ev_lower (ev_fixed _) fun i _ =>
          ev_capped (ev_fixed 2816) (fun g l => by simp only [nxOf, shownOf, below, after, if_pos l, smul_eq_mul, mul_one]; exact gets)
            fun g l => if_neg (not_lt.2 l)
        have h3 : Ev E (pair z.w y.w) (after (5632 * z.a.2.2.2.1) z.a.2.1) (lower 3100 fp) _ _ :=
          ev_lower (ev_fixed _) fun g _ => by unfold after; exact Ev.want
        exact Ev.want) fun w e => crossed_made.spec E ⟨_, w, e⟩) (by decide +kernel) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_live {coin : ℕ → Option (ℕ → Fp)} {g : ℕ → (ℕ → Fp) → β} {x : β} {r : _root_.Cost.Rep β} (hx : r x (num 0)) (hc : Ev E v coin tossed c m)
    (h : ∀ i : Held (upto 32), ∀ y : Held (capped 121 fp), Ev E (pair (pair v i.w) y.w) (g i.a y.a) r c' m') :
    Ev E v (fun i => (coin i).elim x (g i)) (table r) (fill (.num 32) (onSome (ap .get (.comp c .fst) .snd) (.num 0) c'))
      (32 * (m + m' + 100) + 20) := by
  obtain ⟨_, _, -, ⟨-, h0⟩, -⟩ := hc.out
  refine Ev.le (ev_table (m := m + m' + 40) (ev_fixed 32) (fun i _ => Ev.le (Ev.caseOption (·.elim x (g i.a))
    (Ev.op (k := 14) .get hc.inRound (ev_snd (upto_sized i.ok)) fun _ _ a b => ⟨b.1 ▸ a.1 i.a,
      (Nat.mul_le_mul_left 2 b.2).trans (by decide +kernel)⟩) (m' := 1) ⟨_, _, rfl, hx, le_rfl⟩ (h i)) (by omega))
    fun i l => by rw [h0 i l]; exact hx) (by rw [show Nat.size 32 = 6 by decide +kernel]; omega)
def outsOf (x : Batch) (a : Tries × (ℕ → Option (ℕ → Fp))) : Outputs Fp :=
  ⟨fun i => (a.2 i).elim none fun _ => some (a.1.1 i), byName (update (update 0 1 (below 2816 (after (5632 * x.2.2.2.1) x.2.1)))
    6 (below (4 + 1284 * x.2.2.2.1) (after (6130 * x.2.2.2.1 + 2816) x.2.1)))
    (update (update (update 0 0 fun i => (a.2 i).elim 0 fun _ => a.1.2.1 i) 1 fun i => (a.2 i).elim 0 fun _ => a.1.2.2 i) 2
      fun i => (a.2 i).elim 0 id)⟩
theorem batching_eq' (x : Batch) : batchProgram x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 =
    (tries x).par (noiseAndMasks x.2.2.2.1 (tryBits (x.2.2.2.1, halfP, 1, 61952 * x.2.2.2.1, x.2.2.1))) >>= fun a => pure (outsOf x a) := by
  rw [show tryBits (x.2.2.2.1, halfP, 1, 61952 * x.2.2.2.1, x.2.2.1) = fun i j => bit (x.2.2.1 (61952 * x.2.2.2.1 + 764 * i + j)) from
    funext₂ fun _ _ => (bit_eq _).symm]
  refine congrArg₂ bind rfl (funext fun a => congrArg pure ?_)
  refine congrArg₂ Outputs.mk (funext fun i => by cases a.2 i <;> rfl) (funext fun y => ?_)
  cases y
  case noise i => show (a.2 i).getD 0 = (a.2 i).elim 0 id; cases a.2 i <;> rfl
  all_goals rfl
theorem outsOf_made : Made 4000 fun c => ∀ E (z : Held (_root_.Cost.both batch (_root_.Cost.both tried tossed))), Ev E z.w (outsOf z.a.1 z.a.2) outs c (2 ^ 24) :=
  ⟨_, fun E z => by
    have hc : Ev E z.w z.a.2.2 tossed _ _ := Ev.want
    have live {i y} (e : z.a.2.2 i = some y) : i < 33 := by
      by_contra g; rw [z.ok.2.2.2 i (by omega)] at e; cases e
    have h1 : Ev E z.w (outsOf z.a.1 z.a.2).revealed (table (maybe vecP)) _ _ := ev_live rfl hc fun i y =>
      Ev.tag 1 (Ev.want : Ev E _ (z.a.2.1.1 i.a) (fits (2 ^ 30) (capped 2816 fp)) _ _) fun _ u => ⟨rfl, u.1.1, u.2⟩
    have h2 : Ev E z.w (fun i => (z.a.2.2 i).elim 0 fun _ => z.a.2.1.2.1 i) (table (table fp)) _ _ :=
      ev_live Blank.out hc fun i y => gets
    have h3 : Ev E z.w (fun i => (z.a.2.2 i).elim 0 fun _ => z.a.2.1.2.2 i) (table (table fp)) _ _ :=
      ev_live Blank.out hc fun i y => gets
    have h4 : Ev E z.w (fun i => (z.a.2.2 i).elim 0 id) (table (table fp)) _ _ := ev_live Blank.out hc fun i y => ev_snd y.ok.1
    have h5 : Ev E z.w (below 2816 (after (5632 * z.a.1.2.2.2.1) z.a.1.2.1)) (table fp) _ _ := Ev.as (ev_capped (r := fp) (ev_fixed 2816)
      (fun g l => by simp only [below, if_pos l]; unfold after; exact Ev.want) fun g l => if_neg (not_lt.2 l)) fun _ u => u.1
    have hK : z.a.1.2.2.2.1 ≤ 32 := z.ok.1.2.2.2.1.2
    have h9 : Ev E z.w (below (4 + 1284 * z.a.1.2.2.2.1) (after (6130 * z.a.1.2.2.2.1 + 2816) z.a.1.2.1)) (table fp) _ _ :=
      Ev.as (ev_capped (r := fp) (Ev.upto (N := 41092) Ev.wantCode (by omega))
        (fun g l => by simp only [below, if_pos l]; unfold after; exact Ev.want) fun g l => if_neg (not_lt.2 l)) fun _ u => u.1
    have h6 : Ev E z.w (0 : ℕ → ℕ → Fp) (table (table fp)) _ _ := Ev.blank
    have h7 : Ev E z.w (0 : ℕ → ℕ → ℕ → Fp) (table (table (table fp))) _ _ := Ev.blank
    have h8 : Ev E z.w (outsOf z.a.1 z.a.2).shared (table (table fp)) _ _ := ev_byName Ev.want Ev.want
    refine Ev.le ((h1.two h8).as fun _ ⟨_, _, e, a, b⟩ => e ▸ ⟨a, b, fun x k l => ?_, fun i y g k l => ?_, fun i l => ?_⟩) (by decide +kernel)
    · cases x
      case keyMask => exact if_neg (by omega)
      case macKeys => exact if_neg (by omega)
      case nonce i =>
        show (z.a.2.2 i).elim 0 (fun _ => z.a.2.1.2.1 i) k = 0
        rcases e : z.a.2.2 i with _ | y; exacts [rfl, (z.ok.2.1.2.1 i (live e)).2 k (by omega)]
      case cross i =>
        show (z.a.2.2 i).elim 0 (fun _ => z.a.2.1.2.2 i) k = 0
        rcases e : z.a.2.2 i with _ | y; exacts [rfl, (z.ok.2.1.2.2.1 i).2 k (by omega)]
      case noise i =>
        show (z.a.2.2 i).elim 0 id k = 0
        have := z.ok.2.2.1 i
        rcases e : z.a.2.2 i with _ | y; exacts [rfl, (e ▸ this).2.2 k (by omega)]
      all_goals rfl
    · change (z.a.2.2 i).elim none (fun _ => some (z.a.2.1.1 i)) = some y at g
      rcases e : z.a.2.2 i with _ | y <;> rw [e] at g <;> cases g
      exact (z.ok.2.1.1 i (live e)).1.2 k l
    · show (z.a.2.2 i).elim none _ = none ∧ (z.a.2.2 i).elim 0 _ = 0 ∧ (z.a.2.2 i).elim 0 _ = 0 ∧ (z.a.2.2 i).elim 0 id = 0
      rw [z.ok.2.2.2 i l]; exact ⟨rfl, rfl, rfl, rfl⟩, Sized.out.trans (by decide +kernel)⟩
theorem batching_fl : Made (2 ^ 19) fun c => ∀ E (z : Held batch),
    Lifted E z.w (batchProgram z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2.1 z.a.2.2.2.2) outs c (43 * 2 ^ 33) (2 ^ 19) :=
  ⟨_, fun E z => by
    rw [batching_eq']
    exact Lifted.le (Lifted.bind (Lifted.par (tries_made.spec E z) (Lifted.call (x := (z.a.2.2.2.1, halfP, 1, 61952 * z.a.2.2.2.1, z.a.2.2.1)) (s := signs 32)
      (by unfold halfP; exact gets) fun w e => coins_made.spec E 32 ⟨_, w, e⟩ le_rfl)) fun a => Lifted.done (Ev.comp (e := (z.a, a.a)) (r := _root_.Cost.both batch (_root_.Cost.both tried tossed)) Ev.want
        fun w e => outsOf_made.spec E ⟨_, w, e⟩)) (by decide +kernel) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code.Replay
