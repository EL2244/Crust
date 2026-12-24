import Rime.Counted.Kept.Proof.Lib
import Rime.Counted.Proof.Chain.Forgery
open Cost Cost.Circuit Cost.Kept
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Kept
open Classical Finset Common Cost.Val Rime.Counted Cost.Circuit.Shape
open Common (Bytes)
open Cost.Circuit (Lent lay nought)
open Cost.Kept (Table value)
open Rime.Counted.Answers
open Cost.Data (code)
open Rime.Counted.Kept.Library.Sound
variable {x : Caps} {i j a g m r W ρ : ℕ} {C : Chain} {E : Library} {T : Table → Prop} {ans : Code} {φ : Shape} {s v : Val}
  {L : Lent} {V : Shape → Prop} {rho : Rime.Key} {K : Rime.Wide.Patch}

abbrev lastPart : Code := .comp .snd .fst
abbrev ownEnd : Code := .comp (.keep 17) lastPart
def passChain (j : ℕ) : Chain := ⟨.num 0, .comp (.keep 16) (.pair (.num 0) (.pair (.num j) lastPart)), true, false⟩
def ownChain : Chain := ⟨.num 0, ownEnd, false, true⟩
abbrev rebuilt : Code := .pair (.pair (.num 0) (.pair (.num 0) lastPart)) (.comp .snd .snd)
def patchChain : Chain := ⟨.num 0, .ite (.comp .fst (.comp .fst .fst)) ownEnd
  (.ite (by' .eq (.comp .snd (.comp .fst .fst)) 34) (.comp patchC rebuilt) ownEnd), false, true⟩
def rate (j : ℕ) : ℕ := if j = 0 then 1344 else 1088
def oneBill (j u : ℕ) (more : List (ℕ × ℕ × Tier)) : Bill := ⟨1, 1, 0, 1, 8, 0, 1 - j, 0, ⟨rate j + u, 0, 0, 1, rate j, 0, 1⟩, more⟩
def passBill (j : ℕ) : Bill := oneBill j 1630 []
def ownBill (j : ℕ) : Bill := oneBill j 1615 []
def patchBill : Bill := oneBill 0 1655 [(34, 34, ⟨43200, 0, 0, 0, 40320, 0, 0⟩)]
theorem ownChain_size : ownChain.step.size + ownChain.fin.size ≤ 11 := by decide
theorem patchChain_size : patchChain.step.size + patchChain.fin.size ≤ 2260 := by decide +kernel

abbrev End (m r : ℕ) (V : Shape → Prop) : Shape → Prop := Nd (Nd (Nd (Answers.Is m) (Answers.Is r)) (Reg (8 * r + 1) (8 * r + 1))) (Nd (Answers.Is 0) V)
abbrev Kind (x : Caps) (j W ρ : ℕ) : Prop := j = 0 ∧ W = 10753 ∧ ρ = 1344 ∨ j = 1 ∧ W = 8 * x.L + 1 ∧ ρ = 1088
theorem kind_of (hj : j < 2) : ∃ W, Kind x j W (rate j) := by interval_cases j; exacts [⟨_, .inl ⟨rfl, rfl, rfl⟩⟩, ⟨_, .inr ⟨rfl, rfl, rfl⟩⟩]
theorem bare_priced {u more} (hj : Kind x j W ρ) (hs : C.step = .num 0) (one : C.below.toNat + C.own.toNat = 1)
    (fin : ∀ a g m, ∀ r < block j, ∃ Q Φ, Pz (laned x i j C) a g C.fin (End m r (· = φ.fill s)) Q W Φ ∧
      ∀ n p, n ≤ ρ * p + 3 → (min n W + ρ - 2) / ρ ≤ p → Φ n ≤ (oneBill j u more).ends j a g m r p)
    (link : ∀ w m, ∀ r < block j, ∀ z : Bytes, z.length = block j * m + r → let u := (code z).nat; let b := 8 * block j * m
      Kept.value E (through j u b w) C.fin (pair (pair (code (m, r)) (num (u / 2 ^ b))) (pair (num 0) s)) =
        Kept.value E w ans (pair (pair (num 0) (pair (num j) (code z))) s)) : Priced x i j C E T ans φ (oneBill j u more) s := fun a g => by
  refine chained_of (fun _ => Answers.Is 0) (fun _ _ => num 0) rfl (fun _ _ e => e ▸ le_rfl) (e := fun _ => 1) (fun m => hs ▸ gp_num)
    (fun m => by simp only [one, Bill.takes, oneBill]; omega) (fun m r hr t e => ?_) (fun _ => rfl) (fun _ _ => hs ▸ rfl) fun w _ => link w
  obtain ⟨Q, Φ, h1, h2⟩ := fin a g m r hr
  obtain ⟨y, e1, e2⟩ := Pz.ends (ρ := ρ) (W := W) (t := endIn m r t (φ.fill s)) h1
    ⟨trivial, ⟨trivial, ⟨trivial, rfl, rfl⟩, reg_bits' (by omega) le_rfl le_rfl⟩, trivial, e, rfl⟩ (by omega) (by omega)
  refine ⟨y, e1, fun d => ?_⟩
  obtain ⟨n, a1, a2, a3⟩ := e2 d
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := hj <;> exact a3.trans (h2 n _ a1 a2)
theorem gp_last : Gp L a g lastPart (End m r V) (Reg (8 * r + 1) (8 * r + 1)) 3 := gp_fst.then gp_snd
theorem small (hr : r < block j) : r < 168 ∧ (j ≠ 0 → r < 136) := by unfold block at hr; split_ifs at hr <;> omega
theorem one_call {n p z u k} (hj : Kind x j W (rate j)) (hr : r < block j) (h1 : n ≤ rate j * p + 3) (h2 : (min n W + rate j - 2) / rate j ≤ p)
    (hz : z ≤ 8 * r + 8) (hk : k + 3 ≤ u) : 8 * r + k + min n (W + 1) + spent g z (rate j) W n ≤ (oneBill j u []).ends j a g m r p := by
  have s := spent_le (g := g) (z := z) h2
  have := small hr
  have q := Nat.mul_le_mul_left g (show (z - 1) / 1088 ≤ (1 - j) * (8 * r / 1088) by obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := hj <;> omega)
  rw [Nat.mul_add, Nat.mul_add] at s
  obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := hj <;>
    simp only [Bill.ends, oneBill, Tier.at, rate, if_true, one_ne_zero, if_false, Nat.add_mul, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero,
      List.map_nil, List.sum_nil, Nat.add_zero] at * <;> omega

theorem pass_priced (hj : j < 2) : Priced x 0 j (passChain j) E T passC φ (passBill j) s := by
  obtain ⟨W, k⟩ := kind_of (x := x) hj
  refine bare_priced k rfl rfl (fun a g m r hr => ?_) fun w m r hr z hz => ?_
  · have := small hr
    have key : Gp (laned x 0 j (passChain j)) a g (.pair (.num 0) (.pair (.num j) lastPart)) (End m r (· = φ.fill s))
        (· = node (known (num 0)) (node (known (num j)) (Shape.bits (8 * r + 1)))) 7 := (gp_num.with (gp_num.with gp_last)).into <| by
      rintro (_ | ⟨_, _ | _ | _ | _⟩ | _ | _) ⟨o1, o2, o3, o4, _, ⟨-, o5⟩, o6, o7⟩ <;> first | exact o1.elim | exact o3.elim | cases o7
      cases o2; cases o4; obtain rfl := le_antisymm o5 o6; rfl
    refine ⟨_, _, Rz.after key (pz_lane (r := 8 * r + 14) (z := 8 * r + 8) (ρ := rate j) (by omega) ?_), fun n p h1 h2 => ?_⟩
    · rintro _ rfl
      obtain ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ := k <;> refine ⟨?_, ?_, (if_neg (by simp [passChain, Shape.right, Shape.left, Shape.value])).trans rfl, fun d => ⟨rfl, rfl⟩⟩ <;>
        simp only [Shape.bits, Shape.whole, Shape.reads, Shape.text, Shape.size, Val.size, Need.cut, Need.fst, Need.snd, Nat.size_zero, Nat.size_one] <;> omega
    · have := one_call (a := a) (g := g) (m := m) (z := 8 * r + 8) (u := 1630) (k := 1624) k hr h1 h2 le_rfl (by decide)
      omega
  · intro u b
    simp only [passChain, passC, value_comp, value_pair, value_num, value_fst, value_snd, value_keep, value_ask, Option.bind_some, Option.map_some, fst_pair, snd_pair]
    exact (last_part hz).2.2.2.2 j

theorem pz_ownEnd (k : Kind x j W ρ) (h : C.own) (hr : r < block j) : Pz (laned x i j C) a g ownEnd (End m r V) (Reg W W) W
    fun n => 8 * r + 1612 + min n (W + 1) + spent g (max (8 * r + 1 + 1) 3) ρ W n :=
  (Rz.after gp_last (pz_own k h (by have := small hr; omega))).le le_rfl fun _ => ⟨by omega, le_rfl⟩
theorem value_ownEnd {z : Bytes} {w : Table} {y k : Val} (hz : z.length = block j * m + r) : let u := (code z).nat; let b := 8 * block j * m
    Kept.value E (through j u b w) ownEnd (pair (pair y (num (u / 2 ^ b))) k) =
      Kept.value E w (.comp (.keep (2 + j)) strC) (pair (pair (num 0) (pair (num j) (code z))) s) := by
  intro u b
  simp only [value_comp, value_fst, value_snd, value_keep, Option.bind_some, fst_pair, snd_pair]
  exact (last_part hz).2.2.1
theorem own_priced (hj : j < 2) : Priced x i j ownChain E T (.comp (.keep (2 + j)) strC) φ (ownBill j) s := by
  obtain ⟨W, k⟩ := kind_of (x := x) hj
  exact bare_priced k rfl rfl (fun a g m r hr => ⟨_, _, pz_ownEnd k rfl hr, fun n p h1 h2 => one_call k hr h1 h2 (by omega) le_rfl⟩)
    fun w m r hr z hz => value_ownEnd hz

theorem value_chain {w : Table} {M : ℕ} : ∀ l : List Answers.Place, (∀ p, M ≠ Answers.mark p) → Kept.value E w (chainC l) (pair (num M) v) = Kept.value E w ownC v
  | [], _ => by rw [chainC, value_comp]; rfl
  | p :: l, h => by
    rw [chainC, value_ite, ← value_chain l h]
    simp only [value_comp, value_pair, value_num, value_fst, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair, Op.run, num.injEq, if_neg (h p), if_true]
theorem value_patch {w : Table} {z : Bytes} (h : Kept rho K v) (hz : z.length ≠ 34) :
    Kept.value E w patchC (pair (pair (num 0) (pair (num 0) (code z))) v) = Kept.value E w ownC (pair (pair (num 0) (pair (num 0) (code z))) v) := by
  obtain ⟨_, -, e⟩ := to_mark (E := E) h (pack z)
  have e : Kept.value E w markC (pair (pair (num 0) (pair (num 0) (code z))) v) = some (num (markOf rho (pack z))) := by rw [Kept.value]; erw [e]; rfl
  rw [patchC, value_comp, value_pair, e]
  exact value_chain _ fun p q => hz (by rw [← (markOf_eq p).1 q, Shake.spot, List.length_append, Encoding.bytes_length]; rfl)
theorem rz_laned {c S Q k Φ} (H : Pz (lends x i) a g c S Q k Φ) : Pz (laned x i j C) a g c S Q k Φ :=
  let ⟨F, N, h1, h2⟩ := H; ⟨F, N, fun t p => let ⟨y, e1, e2⟩ := h1 t p; ⟨y, lay_laned e1, e2⟩, h2⟩
theorem pz_some {b c c' S Q k n Φ} (hn : n ≠ 0) (B : Gp L a g b S (Answers.Is n) m) (H : Pz L a g c S Q k Φ) : Pz L a g (.ite b c c') S Q k fun n => Φ n + m + 1 := by
  obtain ⟨F, N, h1, h2⟩ := H
  refine ⟨fun d => F d + m + 1, N, fun t p => ?_, fun d n l => ⟨by have := (h2 d n l).1; beta_reduce; omega, lev_top ..⟩⟩
  obtain ⟨z, e1, e2, e3⟩ := B t p; obtain ⟨y, k1, k2, k3⟩ := h1 t p
  rw [lay_then e1 (by rw [show z.out = _ from e2]; nofun) (by rw [show z.out = _ from e2]; exact fun e => hn (num.inj (Option.some.inj e))) k1]
  have : _ ≤ m := (e3 _ _ (Lazy.none_le .none)).1
  exact fine_laid k2 (fun D => by have := (k3 _ _ (Lazy.none_le D)).1; omega) fun d D e _ _ => ⟨by have := (k3 _ _ e).1; omega, (k3 _ _ e).2⟩
theorem pz_none {b c c' S Q k Φ} (B : Gp L a g b S (Answers.Is 0) m) (H : Pz L a g c' S Q k Φ) : Pz L a g (.ite b c c') S Q k fun n => Φ n + m + 1 :=
  (rz_no ((B.into (Q' := Answers.Num 0 0) fun _ e => e ▸ num_zero).pz (w := 0)) H).le le_rfl fun _ => ⟨by omega, le_rfl⟩
theorem gp_test (hr : r < 256) : Gp L a g (by' .eq (.comp .snd (.comp .fst .fst)) 34) (End m r V) (Answers.Is (if r = 34 then 1 else 0)) 33 := by
  have eq := (gp_eq (L := L) (a := a) (g := g) (p := 8) (q := 6) (s := 8) (s' := 6) (by decide)).from (P' := Nd (Answers.Is r) (Answers.Is 34)) fun _ y =>
    y.mono (fun _ => is_num (Nat.size_le.2 (show r < 2 ^ 8 from hr))) fun _ => is_num (by decide +kernel)
  exact (((gp_fst.then gp_fst).then gp_snd).with gp_num).then (eq.narrow fun t o p q => by rw [lay_known p q]; simp only [Op.run, num.injEq]; rfl)
theorem patch_priced (h : Kept rho K v) : Priced x i 0 patchChain E T patchC (latForm x) patchBill v := by
  have k : Kind x 0 10753 (rate 0) := .inl ⟨rfl, rfl, rfl⟩
  refine bare_priced k rfl rfl (fun a g m r hr => ?_) fun w m r hr z hz => ?_
  · have := small hr
    have count : Gp (laned x i 0 patchChain) a g (.comp .fst (.comp .fst .fst)) (End m r (· = (latForm x).fill v)) (Answers.Is m) 5 := (gp_fst.then gp_fst).then gp_fst
    have own := pz_ownEnd (i := i) (a := a) (g := g) (m := m) (C := patchChain) (V := (· = (latForm x).fill v)) k rfl hr
    have test := gp_test (L := laned x i 0 patchChain) (a := a) (g := g) (m := m) (V := (· = (latForm x).fill v)) (show r < 256 by omega)
    have base (n p) (h1 h2) := (one_call (a := a) (g := g) (m := m) (n := n) (p := p) (z := max (8 * r + 1 + 1) 3) (u := 1655) (k := 1652) k hr h1 h2 (by omega) le_rfl).trans
      (show _ ≤ patchBill.ends 0 a g m r p from Nat.add_le_add_left (Nat.zero_le _) _)
    by_cases c : m = 0
    swap; · exact ⟨_, _, pz_some c count own, fun n p h1 h2 => le_trans (by omega) (base n p h1 h2)⟩
    subst c
    by_cases c : r = 34
    swap; · exact ⟨_, _, pz_none count (pz_none (by rwa [if_neg c] at test) own), fun n p h1 h2 => le_trans (by omega) (base n p h1 h2)⟩
    subst c
    obtain ⟨Φ, h1, h2⟩ := patch_lay (x := x) (i := i) (a := a) (g := g) (w := 273) h
    have back : Gp (laned x i 0 patchChain) a g rebuilt (End 0 34 (· = (latForm x).fill v)) (In 0 273 (· = (latForm x).fill v)) 11 :=
      (gp_num.with (gp_num.with (gp_last.into fun _ ⟨_, o1, o2, o3⟩ => by obtain rfl := le_antisymm o1.2 o2; exact o3))).with (gp_snd.then gp_snd)
    refine ⟨_, _, pz_none count (pz_some one_ne_zero test (Rz.after back (rz_laned h1))), fun n p a1 a2 => ?_⟩
    have := h2 n p a1 a2
    simp [Bill.ends, oneBill, Tier.at, rate, patchTier, block, Nat.add_mul] at this ⊢
    omega
  · intro u b
    have own (c : z.length ≠ 34) := (value_ownEnd (E := E) (s := v) (w := w) (y := code (m, r)) (k := pair (num 0) v) hz).trans (value_patch h c).symm
    have t : Kept.value E (through 0 u b w) (by' .eq (.comp .snd (.comp .fst .fst)) 34) (pair (pair (code (m, r)) (num (u / 2 ^ b))) (pair (num 0) v)) =
        some (num (if num r = num 34 then 1 else 0)) := rfl
    have := small hr
    rw [patchChain, value_ite, show Kept.value E _ (.comp .fst (.comp .fst .fst)) _ = some (num m) from rfl, Option.bind_some, value_ite, t, Option.bind_some]
    simp only [num.injEq, block, if_true] at hz ⊢
    split_ifs with c1 c2 c3 c3
    · cases c3
    · subst c1
      rw [value_comp, ← value_noLane (c := patchC) (j := 0) (u := u) (b := b) (by decide +kernel)]
      exact congrArg (fun n => Kept.value E _ patchC (pair (pair (num 0) (pair (num 0) (num n))) v)) (Nat.div_one _)
    · exact own (by omega)
    · exact absurd rfl c3
    · exact own (by omega)
end Rime.Counted.Kept
