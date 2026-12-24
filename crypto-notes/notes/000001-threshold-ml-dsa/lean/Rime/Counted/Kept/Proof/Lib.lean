import Rime.Counted.Kept.Proof.Library.EndBase
import Rime.Counted.Kept.Proof.Library.SoundValue
import Rime.Counted.Kept.Proof.Plan
import Rime.Counted.Proof.Answers.Join
open Cost Cost.Circuit Cost.Kept
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Kept
open Classical Finset Common Cost.Val Rime.Counted Cost.Circuit.Shape
open Common (Bytes)
open Cost.Circuit (Lent lay toView beside)
open Cost.Kept (Table value Truly)
open Rime.Counted.Answers (Tier Gp Pz Nd Num Reg spent)
open Cost.Data (code)
open Rime.Counted.Kept.Library.Sound
variable {x : Caps} {i j a g q q' : ℕ} {C : Chain} {E : Library} {T : Table → Prop} {ans c : Code} {φ t : Shape} {s v : Val}
  {n n₁ : ℕ → ℕ} {n' n₁' : ℕ → ℕ → ℕ → ℕ} {w : Table} {P : Bill}

abbrev silent : Lent := ⟨fun _ _ => none, 0, 0⟩
abbrev endIn (m r : ℕ) (κ φ : Shape) : Shape := node (node (known (code (m, r))) (Shape.bits (8 * r + 1))) (node κ φ)
theorem chained_of (S : ℕ → Shape → Prop) (K : ℕ → ℕ → Val) (h0 : S 0 (known (num 0))) (cap : ∀ m t, S m t → t.whole ≤ q)
    {e : ℕ → ℕ} (step : ∀ m, Gp silent a g C.step (Nd (Nd (Answers.Is m) (Reg (8 * block j) (8 * block j))) (S m)) (S (m + 1)) (e m))
    (pay : ∀ m, e m + (C.below.toNat + C.own.toNat) * (g + 1600) ≤ n m)
    (fin : ∀ m, ∀ r < block j, ∀ t, S m t → ∃ u ∈ lay (laned x i j C) a g C.fin (endIn m r t (φ.fill s)), ∀ d,
      u.pre + (u.back d).1 ≤ n' m r (perms x j d))
    (zero : ∀ u, K u 0 = num 0) (kept : ∀ u m, Kept.value E (fun _ => none) C.step
      (pair (pair (num m) (num (u / 2 ^ (8 * block j * m) % 2 ^ (8 * block j)))) (K u m)) = some (K u (m + 1)))
    (link : ∀ w, T w → ∀ m, ∀ r < block j, ∀ z : Bytes, z.length = block j * m + r → let u := (code z).nat; let b := 8 * block j * m
      Kept.value E (through j u b w) C.fin (pair (pair (code (m, r)) (num (u / 2 ^ b))) (pair (K u m) s)) =
        Kept.value E w ans (pair (pair (num 0) (pair (num j) (code z))) s)) :
    Chained x i j C E T ans φ a g q n n' s := by
  have b : 1 ≤ 8 * block j := by unfold block; split_ifs <;> omega
  have one (m) (t : {t // S m t}) := step m (node (node (known (num m)) (Shape.bits (8 * block j))) t.1)
    ⟨trivial, ⟨trivial, rfl, Answers.reg_bits' b le_rfl le_rfl⟩, t.2⟩
  choose u h1 h2 h3 using one
  let κ (m) : {t // S m t} := Nat.rec ⟨_, h0⟩ (fun m t => ⟨(u m t).out, h2 m t⟩) m
  have k (z) : ∀ m, C.kept j E z m = some (K z m) := fun m => by
    induction m with
    | zero => rw [zero]; rfl
    | succ m ih => rw [Chain.kept, ih]; exact kept z m
  refine ⟨fun m => (κ m).1, rfl, fun m => ⟨?_, ⟨u m (κ m), h1 .., rfl, ?_⟩, fun r hr => ⟨fin m r hr _ (κ m).2, fun w hw z hz => ⟨_, k .., link w hw m r hr z hz⟩⟩⟩⟩
  · exact cap m _ (κ m).2
  · exact (Nat.add_le_add_right (h3 m (κ m) .all .all trivial).1 _).trans (pay m)
theorem Chained.mono (h : Chained x i j C E T ans φ a g q n n' s) (h₀ : q ≤ q') (h₁ : ∀ m, n m ≤ n₁ m) (h₂ : ∀ m r p, n' m r p ≤ n₁' m r p) :
    Chained x i j C E T ans φ a g q' n₁ n₁' s :=
  let ⟨κ, k0, k⟩ := h
  ⟨κ, k0, fun m => let ⟨a1, ⟨u, b1, b2, b3⟩, a3⟩ := k m
    ⟨a1.trans h₀, ⟨u, b1, b2, b3.trans (h₁ m)⟩, fun r hr => let ⟨⟨z, c1, c2⟩, c3⟩ := a3 r hr; ⟨⟨z, c1, fun d => (c2 d).trans (h₂ ..)⟩, c3⟩⟩⟩
theorem tier_le {S : Tier} {p} (f : ℕ → ℕ) (h : ∀ n < 7, (fields S).getD n 0 ≤ f (2 + n)) :
    S.at a g p ≤ f 2 + (f 3 + f 4 * a) * a + f 5 * g + (f 6 + f 7 * a + f 8 * g) * p := by
  have a0 : S.u ≤ f 2 := h 0 (by decide)
  have a1 : S.r ≤ f 3 := h 1 (by decide)
  have a2 : S.rr ≤ f 4 := h 2 (by decide)
  have a3 : S.g ≤ f 5 := h 3 (by decide)
  have a4 : S.s ≤ f 6 := h 4 (by decide)
  have a5 : S.sa ≤ f 7 := h 5 (by decide)
  have a6 : S.sg ≤ f 8 := h 6 (by decide)
  unfold Tier.at; gcongr
theorem list_le {α : Type} (f : α → ℕ) (d : α) : ∀ (l : List α) (k : ℕ) (h : ℕ → ℕ), l.length ≤ k → (∀ t < l.length, f (l.getD t d) ≤ h t) →
    (l.map f).sum ≤ ∑ t ∈ range k, h t
  | [], _, _, _, _ => Nat.zero_le _
  | e :: l, k + 1, h, hl, H => by
    have := list_le f d l k (fun t => h (t + 1)) (by simpa using hl) fun t ht => H (t + 1) (by simpa using ht)
    have : f e ≤ h 0 := H 0 (by simp)
    rw [sum_range_succ', List.map_cons, List.sum_cons]; omega
theorem Priced.under {c : ℕ → ℕ} (h : Priced x i j C E T ans φ P s) (u : P.Under c j) (a g : ℕ) :
    Chained x i j C E T ans φ a g (c (223 + 70 * j)) (takes j c g) (ends j c a g) s := by
  obtain ⟨u0, u1, u2, u3⟩ := u
  have b0 : P.t₀ ≤ c (220 + 70 * j + 0) := u0 0 (by decide)
  have b1 : P.t₁ ≤ c (220 + 70 * j + 1) := u0 1 (by decide)
  have b2 : P.t₂ ≤ c (220 + 70 * j + 2) := u0 2 (by decide)
  have b3 : P.q ≤ c (220 + 70 * j + 3) := u0 3 (by decide)
  have b4 : P.e₀ ≤ c (220 + 70 * j + 4) := u0 4 (by decide)
  have b5 : P.e₁ ≤ c (220 + 70 * j + 5) := u0 5 (by decide)
  have b6 : P.e₂ ≤ c (220 + 70 * j + 6) := u0 6 (by decide)
  have b7 : P.e₃ ≤ c (220 + 70 * j + 7) := u0 7 (by decide)
  refine (h a g).mono (b3.trans_eq (congrArg c (by omega))) (fun m => by simp only [Bill.takes, takes]; gcongr) fun m r p => ?_
  simp only [Bill.ends, ends]
  rw [sum_range_succ', Nat.add_assoc _ (P.base.at ..), Nat.add_comm (P.base.at ..)]
  refine Nat.add_le_add (by gcongr) (Nat.add_le_add (list_le _ (0, 0, .zero) _ _ _ u2 fun t ht => ?_) ?_)
  · obtain ⟨v0, v1, v2⟩ := u3 t ht
    generalize P.more.getD t (0, 0, .zero) = e at *
    split_ifs with c1 c2
    · exact tier_le (fun n => c (220 + 70 * j + (8 + 9 * (t + 1) + n))) fun n hn => (v2 n hn).trans_eq (congrArg c (by omega))
    · refine absurd (.inr ⟨?_, ?_⟩) c2
      exacts [((congrArg c (by omega)).trans_le v0).trans c1.1, c1.2.trans (v1.trans_eq (congrArg c (by omega)))]
    all_goals exact Nat.zero_le _
  · rw [if_pos (.inl rfl)]
    exact tier_le (fun n => c (220 + 70 * j + (8 + 9 * 0 + n))) fun n hn => (u1 n hn).trans_eq (congrArg c (by omega))
def Chain.viewed (C : Chain) : Chain := { C with fin := .comp C.fin (.pair .fst (.pair (.comp .fst .snd) (.comp .snd (.comp .snd .snd)))) }
theorem viewed_size : C.viewed.step.size + C.viewed.fin.size = C.step.size + C.fin.size + 12 := by
  simp only [Chain.viewed, Code.size]; omega
theorem viewed_kept (u : ℕ) : ∀ m, C.viewed.kept j E u m = C.kept j E u m
  | 0 => rfl | m + 1 => by rw [Chain.kept, Chain.kept, viewed_kept u m]; rfl
theorem Priced.view {φ₁ φ₂ : Shape} (h : Priced x i j C E T ans (node φ₁ φ₂) P s) :
    Priced x i j C.viewed E T (.comp ans toView) (Circuit.beside (node φ₁ φ₂)) (P.add 12) (pair v s) := fun a g => by
  obtain ⟨κ, k0, k⟩ := h a g
  refine ⟨κ, k0, fun m => ⟨(k m).1, (k m).2.1, fun r hr => ⟨?_, fun w hw z hz => ?_⟩⟩⟩
  · obtain ⟨u, h1, h2⟩ := ((k m).2.2 r hr).1
    have e : Gp (laned x i j C) a g (.pair .fst (.pair (.comp .fst .snd) (.comp .snd (.comp .snd .snd))))
        (Nd (· = node (known (code (m, r))) (Shape.bits (8 * r + 1))) (Nd (· = κ m) (Nd (· = known v) (· = (node φ₁ φ₂).fill s))))
        (· = endIn m r (κ m) ((node φ₁ φ₂).fill s)) 11 := by
      refine (Answers.gp_fst.with ((Answers.gp_snd.then Answers.gp_fst).with ((Answers.gp_snd.then Answers.gp_snd).then Answers.gp_snd))).into ?_
      rintro (_ | ⟨_, _ | _ | _ | _⟩ | _ | _) ⟨o1, o2, o3, o4, o5⟩ <;> first | exact o1.elim | exact o3.elim | cases o2
      all_goals cases o5
      all_goals cases o4; rfl
    obtain ⟨y, e1, e2, e3⟩ := e (endIn m r (κ m) (node (known v) ((node φ₁ φ₂).fill s))) ⟨trivial, rfl, trivial, rfl, trivial, rfl, rfl⟩
    have h1 : lay (laned x i j C) a g C.fin y.out = some u := e2 ▸ h1
    refine ⟨_, by change lay (laned x i j C) a g (.comp _ _) _ = some _; rw [lay]; erw [e1]; simp only [Option.bind_eq_bind, Option.bind_some, h1]; rfl, fun d => ?_⟩
    have := h2 d; have := (e3 _ _ (Lazy.le_refl (u.back d).2)).1
    simp only [Bill.ends, Bill.add, Tier.at] at *
    split <;> omega
  · obtain ⟨y, e1, e2⟩ := ((k m).2.2 r hr).2 w hw z hz
    refine ⟨y, by rw [viewed_kept]; exact e1, ?_⟩
    simp only [Chain.viewed, value_comp, value_pair, value_fst, value_snd, Option.bind_some, Option.map_some, fst_pair, snd_pair]
    exact e2

theorem lay_laned {u} (h : lay (lends x i) a g c t = some u) : lay (laned x i j C) a g c t = some u :=
  Library.Stream.lay_mono (L := lends x i) (L' := laned x i j C) (fun l t u => match l with
    | none | some 2 | some 3 => fun e => by simpa [called, laned] using e
    | some 0 | some 1 | some (_ + 4) => fun e => nomatch (show (none : Option Laid) = some u from e)) h
theorem through_low {u b l : ℕ} (h : l < 16) : through j u b w (.inr (l, v)) = w (.inr (l, v)) := by
  interval_cases l <;> rfl
def noLane : Code → Bool
  | .keep l => l < 16 | .pair f f' | .comp f f' => noLane f && noLane f' | .ite b f f' => noLane b && noLane f && noLane f'
  | .loop _ | .box _ | .serve .. => false | _ => true
theorem value_noLane {u b : ℕ} (h : noLane c) : Kept.value E (through j u b w) c v = Kept.value E w c v := by
  induction c generalizing v with
  | keep l => rw [value_keep, value_keep]; exact through_low (of_decide_eq_true h)
  | ask => rw [value_ask, value_ask]; rfl
  | pair f f' p q => simp only [noLane, Bool.and_eq_true] at h; simp only [value_pair, p h.1, q h.2]
  | comp f f' p q => simp only [noLane, Bool.and_eq_true] at h; rw [value_comp, value_comp, q h.2, funext fun v => p (v := v) h.1]
  | ite b f f' o p q => simp only [noLane, Bool.and_eq_true] at h; simp only [value_ite, o h.1.1, p h.1.2, q h.2]
  | loop | box | serve => cases h
  | _ => rfl
theorem Priced.both {k₀ k₁ : Code} (hj : j < 2) (h : Priced x i j C E T (if j = 0 then k₀ else k₁) φ P s) :
    Priced x i j C E T (Answers.ansC k₀ k₁) φ P s := fun a g => by
  obtain ⟨κ, k0, k⟩ := h a g
  refine ⟨κ, k0, fun m => ⟨(k m).1, (k m).2.1, fun r hr => ⟨((k m).2.2 r hr).1, fun w hw z hz => ?_⟩⟩⟩
  obtain ⟨y, e1, e2⟩ := ((k m).2.2 r hr).2 w hw z hz
  refine ⟨y, e1, e2.trans ?_⟩
  simp only [value_ite, value_comp, value_fst, value_snd, Option.bind_some, fst_pair, snd_pair, num.injEq]
  split_ifs <;> rfl
theorem last_part {z : Bytes} {m r : ℕ} (h : z.length = block j * m + r) : let u := (code z).nat; let b := 8 * block j * m
    u / 2 ^ b ≠ 0 ∧ (u / 2 ^ b).size = 8 * r + 1 ∧ through j u b w (.inr (17, num (u / 2 ^ b))) = w (.inr (2 + j, code z)) ∧
    through j u b w (.inr (16, num (u / 2 ^ b))) = w (.inl (code z)) ∧
    ∀ k, through j u b w (.inr (16, pair (num 0) (pair (num k) (num (u / 2 ^ b))))) = w (.inl (pair (num 0) (pair (num k) (code z)))) := by
  intro u b
  have e : u / 2 ^ b = pack (z.drop (block j * m)) := by
    have := pack_div (z.take (block j * m)) (z.drop (block j * m))
    rwa [List.take_append_drop, List.length_take, min_eq_left (by omega), ← Nat.mul_assoc] at this
  have sz : (u / 2 ^ b).size = 8 * r + 1 := by rw [e, size_pack, List.length_drop]; omega
  have nz : u / 2 ^ b ≠ 0 := fun q => by rw [q] at sz; cases sz
  have f : (if u / 2 ^ b = 0 then 0 else u % 2 ^ b + 2 ^ b * (u / 2 ^ b)) = u := by rw [if_neg nz, Nat.mod_add_div]
  exact ⟨nz, sz, congrArg (fun n => w (.inr (2 + j, num n))) f, congrArg (fun n => w (.inl (num n))) f,
    fun k => congrArg (fun n => w (.inl (pair (num 0) (pair (num k) (num n))))) f⟩
theorem pz_lane {L : Lent} {l r z W ρ : ℕ} {S : Shape → Prop} (hW : 1 ≤ W) (o : ∀ t, S t → t.whole ≤ r ∧ t.size ≤ z ∧ L.out (some l) t = some (Shape.bits W) ∧
      ∀ d, L.fee (some l) t (Shape.bits W) d = (Shape.bits W).reads d + 1600 ∧ L.squeeze (some l) t (Shape.bits W) d = (d.cut W + ρ - 2) / ρ) :
    Pz L a g (.keep l) S (Reg W W) W fun n => r + 1602 + min n (W + 1) + spent g z ρ W n := by
  obtain ⟨F, N, h1, h2⟩ := Answers.pz_called (L := { L with fee := fun _ _ u d => u.reads d }) (a := a) (g := g) (c := .keep l) (j := some l) (P := S) hW (fun _ => rfl)
    fun t p => let ⟨o1, o2, o3, o4⟩ := o t p; ⟨o1, o2, o3, fun d => ⟨rfl, (o4 d).2⟩⟩
  refine ⟨fun d => F d + 1600, N, fun t p => ?_, fun d n l => ⟨by have := (h2 d n l).1; beta_reduce at *; omega, (h2 d n l).2⟩⟩
  obtain ⟨y, e1, e2, e3⟩ := h1 t p
  obtain ⟨-, -, o3, o4⟩ := o t p
  simp only [lay, called, o3, Option.bind_some] at e1 ⊢
  cases e1
  refine ⟨_, rfl, e2, fun d D le => ?_⟩
  have := e3 d D le
  simp only [(o4 _).1] at this ⊢
  revert this; split <;> intro this <;> exact ⟨by have := this.1; dsimp only at *; omega, this.2⟩
theorem reg_whole {k : ℕ} (h : Reg k k t) (hk : k < 2 ^ 20) : t.whole ≤ k + 5 ∧ t.size ≤ max (k + 1) 3 := by
  have := (h.num (s := 0)).whole; omega
theorem pz_own {k W ρ : ℕ} (hj : j = 0 ∧ W = 10753 ∧ ρ = 1344 ∨ j = 1 ∧ W = 8 * x.L + 1 ∧ ρ = 1088) (h : C.own) (hk : k < 2 ^ 20) :
    Pz (laned x i j C) a g (.keep 17) (Reg k k) (Reg W W) W fun n => k + 1607 + min n (W + 1) + spent g (max (k + 1) 3) ρ W n := by
  refine (pz_lane (r := k + 5) (z := max (k + 1) 3) (ρ := ρ) (by omega) fun t p => ⟨(reg_whole p hk).1, (reg_whole p hk).2, ?_⟩).le le_rfl fun _ => ⟨by omega, le_rfl⟩
  have e : t = .bits t.width := by obtain ⟨_ | n, ⟨o, -⟩, -, rfl⟩ := p; exacts [by omega, rfl]
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := hj <;> exact ⟨(if_neg (by simp [h, ← e])).trans rfl, fun d => ⟨rfl, rfl⟩⟩
theorem pz_below {k : ℕ} (h : C.below) (hk : k < 2 ^ 20) :
    Pz (laned x 4 1 C) a g (.keep 16) (Reg k k) (Reg 2049 2049) 2049 fun n => k + 1607 + min n 2050 + spent g (max (k + 1) 3) 1088 2049 n :=
  (pz_lane (r := k + 5) (z := max (k + 1) 3) (ρ := 1088) (W := 2049) (by omega) fun t p => ⟨(reg_whole p hk).1, (reg_whole p hk).2, (if_neg (by simp [h])).trans rfl, fun d => ⟨rfl, rfl⟩⟩).le le_rfl
    fun _ => ⟨by omega, le_rfl⟩
end Rime.Counted.Kept
