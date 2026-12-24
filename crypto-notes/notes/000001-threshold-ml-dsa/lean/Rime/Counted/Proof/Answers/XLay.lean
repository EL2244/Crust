import Rime.Counted.Proof.Answers.Lp
import Rime.Counted.Proof.Answers.X
import Rime.Counted.Proof.Library.Stream.LazyOps
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Answers
open Cost.Val Cost.Circuit Cost.Circuit.Shape Cost.Circuit.Lazy
open Cost.Circuit.Ab (nat kn)
variable {L : Lent} {a g : ℕ}
section
variable {c c' : Code} {P Q Q' : Shape → Prop} {F : Need → ℕ} {N : Need → Need} {i k l m n p q s s' w : ℕ} {o : Op}

theorem Lp.narrow (h : Lp L a g c P Q F N) (e : ∀ t x, P t → lay L a g c t = some x → Q' x.out) : Lp L a g c P Q' F N := fun t p =>
  let ⟨x, h1, _, h3⟩ := h t p; ⟨x, h1, e t x p h1, h3⟩
theorem reg_bits' (h : 1 ≤ k) (h₀ : l ≤ k) (h' : k ≤ w) : Reg l w (bits k) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; exact ⟨_, ⟨h, h₀⟩, h', rfl⟩
theorem lay_wired {t : Shape} (h : Nd P Q t) (e : t.left.value = none ∨ t.right.value = none) : lay L a g (.op o) t = wired a o t.left t.right := by
  unfold lay; split
  · exact h.1.elim
  · rename_i u v; rcases e with e | e; exacts [absurd (e.symm.trans u) nofun, absurd (e.symm.trans v) nofun]
  · rfl
theorem lay_known {t : Shape} {x : Laid} (h : Nd (Is m) (Is n) t) (e : lay L a g (.op o) t = some x) : x.out = known (o.run (num m) (num n)).1 := by
  have e1 : t.left.value = some (num m) := by rw [show t.left = _ from h.2.1]; rfl
  have e2 : t.right.value = some (num n) := by rw [show t.right = _ from h.2.2]; rfl
  unfold lay at e; split at e
  · exact h.1.elim
  · rename_i u v; cases e; cases e1.symm.trans u; cases e2.symm.trans v; rfl
  · rename_i u; exact (u _ _ e1 e2).elim
theorem add_reg (h : Lp L a g (.op .add) (Nd (Num p s) (Reg l q)) Q F N) : Lp L a g (.op .add) (Nd (Num p s) (Reg l q)) (Reg (max l 1 + 1) (max p q + 1)) F N :=
  h.narrow fun t x u e => by
    obtain ⟨k, h1, h2, h3⟩ := u.2.2
    rw [lay_wired u (.inr (by rw [h3]; rfl)), h3] at e; cases e
    have : t.left.width ≤ p := u.2.1.has.width
    have := h1.1; have := h1.2
    show Reg _ _ (bits (max t.left.width k + 1))
    exact reg_bits' (by omega) (by omega) (by omega)
theorem by_reg (o : Op) (f : ℕ → ℕ) (hf : ∀ k x, wired a o (.cell k (known (num 0)) (known (num 0))) (known (num i)) = some x → x.out = bits (f k))
    {l' w' : ℕ} (b : ∀ k, 1 ≤ k → l ≤ k → k ≤ w → 1 ≤ f k ∧ l' ≤ f k ∧ f k ≤ w') (h : Lp L a g (.op o) (Nd (Reg l w) (Is i)) Q F N) :
    Lp L a g (.op o) (Nd (Reg l w) (Is i)) (Reg l' w') F N := h.narrow fun t x u e => by
  obtain ⟨k, h1, h2, h3⟩ := u.2.1
  rw [lay_wired u (.inl (by rw [h3]; rfl)), h3, show t.right = _ from u.2.2] at e
  rw [hf k x e]; have := b k h1.1 h1.2 h2; exact reg_bits' this.1 this.2.1 this.2.2
theorem nd_reg {t : Shape} (h : Nd (Reg l w) Q t) : Nd (Num w s) Q t := h.mono (fun _ => Reg.num) fun _ => id

theorem Lp.then {U} (h' : Gp L a g c' P Q m) (h : Gp L a g c Q U n) : Gp L a g (.comp c c') P U (n + m + 1) := (h'.comp h).gp fun _ => le_rfl
theorem Lp.with (h : Gp L a g c P Q m) (h' : Gp L a g c' P Q' n) : Gp L a g (.pair c c') P (Nd Q Q') (m + n + 1) := (h.pair h').gp fun _ => le_rfl
theorem gp_num : Gp L a g (.num i) P (Is i) 1 := lp_num.gp fun _ => le_rfl
theorem gp_op {r} (h : Gp L a g c P (Num p s) m) (h' : Gp L a g c' P (Num q s') n) (H : Gt L a g (.op o) (.node (Ab.nat p s) (Ab.nat q s')) (Ab.nat w r) k)
    (h1 : o ≠ .get := by nofun) (h2 : o ≠ .put := by nofun) : Gp L a g (ap o c c') P (Num w r) (m + n + k + 2) :=
  ((h.with h').then (Lp.op (.of H) h1 h2)).gp fun _ => by omega
theorem gp_by {r} (h : Gp L a g c P (Num p s) m) (H : Gt L a g (.op o) (.node (Ab.nat p s) (kn (num i))) (Ab.nat w r) k)
    (h1 : o ≠ .get := by nofun) (h2 : o ≠ .put := by nofun) : Gp L a g (by' o c i) P (Num w r) (m + k + 3) :=
  ((h.with gp_num).then (Lp.opBy (.of H) h1 h2)).gp fun _ => by omega
theorem gp_once {r} (H : Gp L a g (.op o) (Nd (Num p s) (Num q s')) (Num w r) k) (known : ∀ i j : ℕ, i.size ≤ p → j.size ≤ q → (o.run (num i) (num j)).2 + 1 ≤ n)
    (wire : ∀ x y z, Num p s x → Num q s' y → wired a o x y = some z → ∀ d, z.pre + (z.back d).1 ≤ n) :
    Gp L a g (.op o) (Nd (Num p s) (Num q s')) (Num w r) n := fun t u => by
  obtain ⟨x, h1, h2, h3⟩ := H t u
  refine ⟨x, h1, h2, fun d D l => ⟨?_, (h3 d D l).2⟩⟩
  by_cases c : t.left.value = none ∨ t.right.value = none
  · exact wire _ _ x u.2.1 u.2.2 (lay_wired u c ▸ h1) d
  · rcases u.2.1 with ⟨i, e1, -, i1⟩ | ⟨_, -, -, e⟩; swap; · exact absurd (.inl (by rw [e]; rfl)) c
    rcases u.2.2 with ⟨j, e2, -, j1⟩ | ⟨_, -, -, e⟩; swap; · exact absurd (.inr (by rw [e]; rfl)) c
    have := known i j i1 j1
    unfold lay at h1; split at h1
    · exact u.1.elim
    · rename_i a1 a2; rw [e1] at a1; rw [e2] at a2; cases a1; cases a2; cases h1; exact this
    · rename_i a1; exact (a1 (num i) (num j) (by rw [e1]; rfl) (by rw [e2]; rfl)).elim
theorem Num.whole {t : Shape} (h : Num w s t) : t.whole ≤ w + 5 + w / 2 ^ 64 ∧ t.size ≤ max (w + 1) 3 ∧ t.text ≤ w + 3 + w / 2 ^ 64 := by
  rcases h with ⟨n, rfl, -, h⟩ | ⟨k, -, h, rfl⟩ <;> simp only [Shape.whole, Shape.reads, Shape.text, Shape.size, Val.size, Need.cut, Need.fst, Need.snd, Nat.size_zero] <;> omega
theorem rule_le {u : Shape} {z : Laid} {F : Need → ℕ × Need} (e : laid u m F = some z) (h : ∀ d, m + 1 + (F d).1 ≤ n) (d) : z.pre + (z.back d).1 ≤ n := by
  cases e; have := h d; dsimp only; split <;> omega
theorem gp_add (hp : p + q < 2 ^ 30) : Gp L a g (.op .add) (Nd (Num p s) (Num q s')) (Num (max p q + 1) (sumS s s')) (p + q + 2) :=
  gp_once (Lp.op (.of lz_addNat.gt)) (fun _ _ _ _ => by simp only [Op.run, Val.nat]; omega) fun x y z hx hy e => by
    have : x.width ≤ p := hx.has.width; have : y.width ≤ q := hy.has.width
    unfold wired at e; exact rule_le e fun d => by dsimp only; split <;> omega
theorem gp_sub (hp : p + q < 2 ^ 30) : Gp L a g (.op .sub) (Nd (Num p s) (Num q s')) (Num p s) (p + q + 2) :=
  gp_once (Lp.op (.of gt_sub)) (fun _ _ _ _ => by simp only [Op.run, Val.nat]; omega) fun x y z hx hy e => by
    have : x.width ≤ p := hx.has.width; have : y.width ≤ q := hy.has.width
    rw [wired_sub] at e; exact rule_le e fun d => by dsimp only; split <;> omega
theorem gp_eq (hp : p + q < 2 ^ 30) : Gp L a g (.op .eq) (Nd (Num p s) (Num q s')) (Num 1 1) (p + q + 11) :=
  gp_once (Lp.op (.of gt_eq)) (fun _ _ _ _ => by simp only [Op.run, Val.size]; omega) fun x y z hx hy e => by
    have : x.width ≤ p := hx.has.width; have : y.width ≤ q := hy.has.width; have := hx.whole; have := hy.whole
    unfold wired at e; exact rule_le e fun d => by dsimp only; split <;> omega
theorem is_num (h : i.size ≤ k) {t} (e : Is i t) : Num k k t := .inl ⟨i, e, h, h⟩
theorem gp_top (h : Gp L a g c P (Num p s) m) (hp : p ≤ k) (hk : k < 2 ^ 28) : Gp L a g (by' .add c (2 ^ k)) P (Num (k + 2) (k + 2)) (m + 2 * k + 6) :=
  ((((h.into (Q' := Num p p) fun _ y => y.imp (fun ⟨n, e, _, u⟩ => ⟨n, e, u, u⟩) id).with (gp_num.into fun _ => is_num Nat.size_pow.le)).then (gp_add (by omega))).into fun _ y => y.mono (by omega)
    (by unfold sumS; split_ifs <;> omega)).gp fun _ => by omega
theorem gp_live {r : Code} (h : Gp L a g c P (Num p s) m) (h' : Gp L a g r P (Reg 1 q) n) (hp : p < 2 ^ 29) (hq : q < 2 ^ 30) :
    Gp L a g (live r c) P (Reg 1 (p + 1)) (m + n + s + p + 30) := by
  have x1 := gp_by h (gt_shlBy (i := 1))
  have x2 : Gp L a g (by' .low r 1) P (Reg 1 1) _ := ((h'.with gp_num).then (by_reg .low (min · 1) (fun _ _ e => by cases e; rfl)
    (fun _ _ _ _ => by omega) ((Lp.opBy (s := 0) (.of (gt_lowBy (i := 1)))).from fun _ => nd_reg)))
  have x3 := (x1.with x2).then (add_reg ((gp_add (s' := 0) (by omega)).from fun _ u => u.mono (fun _ => id) fun _ => Reg.num))
  refine ((x3.with gp_num).then (by_reg .shr (· - 1) (fun _ _ e => by cases e; rfl) (fun _ _ _ _ => by omega)
    ((Lp.opBy (s := 0) (.of (gt_shrBy (i := 1)))).from fun _ => nd_reg))).gp fun _ => ?_
  simp only [Nat.size_one]; omega
end

def X.s (K : Wd) (Γ : ℕ → ℕ × ℕ) : X → ℕ
  | var l => (Γ l).2 | st i => (K.aw i).2 | lit _ k => k
  | low e _ hi => min (e.s K Γ) hi | shr e _ lo => e.s K Γ - lo | shl e _ hi => if e.s K Γ = 0 then 0 else e.s K Γ + hi
  | add a b => sumS (a.s K Γ) (b.s K Γ) | sub a _ | mod a _ | shv a _ => a.s K Γ | eq .. => 1
  | is e _ _ z => if z ∧ e.s K Γ = 0 then 0 else 1
  | ite c a b => if c.w K Γ = 0 ∨ c.s K Γ = 0 then b.s K Γ else max (a.s K Γ) (b.s K Γ) | look .. => 0
def X.slim (K : Wd) (Γ : ℕ → ℕ × ℕ) : X → Bool
  | var _ | st _ | lit .. => true | low e .. | shr e .. | shl e .. | look _ _ e => e.slim K Γ && e.w K Γ < 2 ^ 30
  | is e _ k _ => e.slim K Γ && e.w K Γ + k < 2 ^ 30
  | add a b | sub a b | mod a b | shv a b | eq a b => a.slim K Γ && b.slim K Γ && a.w K Γ + b.w K Γ < 2 ^ 30
  | ite c a b => c.slim K Γ && a.slim K Γ && b.slim K Γ && a.w K Γ + b.w K Γ < 2 ^ 30
def X.u (K : Wd) (Γ : ℕ → ℕ × ℕ) (D : ℕ) : X → ℕ
  | var l => 2 * (D - 1 - l) + 3 | st _ => K.ak + 2 * D + 2 | lit .. => 1
  | low e .. | shr e .. => e.u K Γ D + e.s K Γ + 25 | shl e _ hi => e.u K Γ D + e.s K Γ + hi + 25
  | add a b | sub a b => a.u K Γ D + b.u K Γ D + a.w K Γ + b.w K Γ + 4
  | mod a b => a.u K Γ D + b.u K Γ D + (a.w K Γ + 1) * (b.w K Γ + 1) + (a.s K Γ + 1) * (b.s K Γ + 1) + 3
  | shv a b => a.u K Γ D + b.u K Γ D + a.w K Γ * (b.w K Γ + 1) + b.w K Γ + a.s K Γ + b.s K Γ + 4
  | eq a b => a.u K Γ D + b.u K Γ D + a.w K Γ + b.w K Γ + 13
  | is e _ k _ => e.u K Γ D + e.w K Γ + k + 14
  | ite c a b => if c.w K Γ = 0 then c.u K Γ D + b.u K Γ D + 1 else
      c.u K Γ D + a.u K Γ D + b.u K Γ D + c.w K Γ + max (a.w K Γ) (b.w K Γ) + 2 * min (a.s K Γ) (b.s K Γ) + 10
  | look t k e => e.u K Γ D + e.s K Γ + K.ak + K.tk t + 4 * k + 4 * D + 80
def X.r (K : Wd) (Γ : ℕ → ℕ × ℕ) : X → ℕ × ℕ
  | var _ | st _ | lit .. => 0 | low e .. | shr e .. | shl e .. | is e .. => e.r K Γ
  | add a b | sub a b | mod a b | shv a b | eq a b => a.r K Γ + b.r K Γ
  | ite c a b => if c.w K Γ = 0 then c.r K Γ + b.r K Γ else c.r K Γ + a.r K Γ + b.r K Γ | look t k e => e.r K Γ + (k + K.tw t + 10, 1)
def reads (a : ℕ) (r : ℕ × ℕ) : ℕ := (r.1 + 2 * r.2 * a) * a
theorem reads_add (r r' : ℕ × ℕ) : reads a (r + r') = reads a r + reads a r' := by simp only [reads, Prod.fst_add, Prod.snd_add]; ring
theorem reads_zero : reads a 0 = 0 := by simp [reads]
def stackP (Γ : ℕ → ℕ × ℕ) (T : Shape → Prop) : ℕ → Shape → Prop | 0 => T | D + 1 => Nd (Num (Γ D).1 (Γ D).2) (stackP Γ T D)
variable {C : Cx} {K : Wd} {kw : ℕ → ℕ} {Γ : ℕ → ℕ × ℕ} {T : Shape → Prop} {D : ℕ}
theorem gp_down : ∀ j D, Gp L a g (down j) (stackP Γ T (D + j)) (stackP Γ T D) (2 * j + 1)
  | 0, _ => lp_id.gp fun _ => le_rfl
  | j + 1, D => ((lp_snd.gp fun _ => le_rfl).then (gp_down j D)).gp fun _ => by omega
theorem gp_tail : Gp L a g (down D) (stackP Γ T D) T (2 * D + 1) := by have := gp_down (L := L) (a := a) (g := g) (Γ := Γ) (T := T) D 0; rwa [Nat.zero_add] at this
variable (L a g C K kw T) in
structure Lays : Prop where
  atom : ∀ i, Gp L a g (C.atom i) T (Num (K.aw i).1 (K.aw i).2) K.ak
  reg : Gp L a g (C.atom 0) T (Reg 1 (K.aw 0).1) K.ak ∧ (K.aw 0).1 < 2 ^ 30
  read : ∀ t, Gp L a g (C.read t) (Nd T (Reg 1 (kw t + 3))) (Num (K.tw t) 0) (K.tk t + reads a (kw t + K.tw t + 10, 1))
theorem X.lay (H : Lays L a g C K kw T) : ∀ e : X, e.Ok kw D → e.slim K Γ →
    Gp L a g (e.code C D) (stackP Γ T D) (Num (e.w K Γ) (e.s K Γ)) (e.u K Γ D + reads a (e.r K Γ))
  | var l, h, _ => by
    have := gp_down (L := L) (a := a) (g := g) (Γ := Γ) (T := T) (D - 1 - l) (l + 1)
    rw [show l + 1 + (D - 1 - l) = D by change l < D at h; omega] at this
    exact (this.then (lp_fst.gp fun _ => le_rfl)).gp fun _ => by simp only [u]; omega
  | st i, _, _ => (gp_tail.then (H.atom i)).gp fun _ => by simp only [u]; omega
  | lit v k, h, _ => (gp_num.into fun _ e => .inl ⟨v, e, Nat.size_le.2 h, Nat.size_le.2 h⟩).gp fun _ => by simp only [u]; omega
  | low e m hi, h, z => by
    simp only [slim, Bool.and_eq_true, decide_eq_true_eq] at z
    have := sz (h.2.1.trans_lt h.2.2); have := h.2.1
    exact ((gp_by (e.lay H h.1 z.1) gt_lowBy).into fun _ y => y.mono (by simp only [w]; omega) (by simp only [s]; omega)).gp fun _ => by simp only [u, r]; omega
  | shr e m lo, h, z => by
    simp only [slim, Bool.and_eq_true, decide_eq_true_eq] at z
    have := sz h.2.2; have := h.2.1
    exact ((gp_by (e.lay H h.1 z.1) gt_shrBy).into fun _ y => y.mono (by simp only [w]; omega) (by simp only [s]; omega)).gp fun _ => by simp only [u, r]; omega
  | shl e m hi, h, z => by
    simp only [slim, Bool.and_eq_true, decide_eq_true_eq] at z
    have := sz (h.2.1.trans_lt h.2.2); have := h.2.1; have := h.2.2
    have x := (e.lay H h.1 z.1).with (gp_num (i := m))
    refine (x.then ((Lp.opBy (.of (lz_shl (k := m)).gt)).narrow fun t o p q => ?_)).gp fun _ => by simp only [u, r]; omega
    have one : Num (e.w K Γ + m) (upS (e.s K Γ) m) o.out := by
      obtain ⟨o', q1, q2, -⟩ := Lp.opBy (L := L) (a := a) (g := g) (.of (lz_shl (k := m)).gt) (by nofun) (by nofun) t p; cases q.symm.trans q1; exact q2
    simp only [w]; split_ifs with c
    · rw [lay_known (p.mono (fun _ y => (c ▸ y).zero) fun _ => id) q]; simp only [Op.run, Val.nat, Nat.zero_mul]; exact num_zero
    · exact one.mono (by omega) (by simp only [s, upS]; split_ifs <;> omega)
  | add b c, h, z => by
    simp only [slim, Bool.and_eq_true, decide_eq_true_eq] at z
    exact (((b.lay H h.1 z.1.1).with (c.lay H h.2 z.1.2)).then (gp_add z.2)).gp fun _ => by simp only [u, r, reads_add]; omega
  | sub b c, h, z => by
    simp only [slim, Bool.and_eq_true, decide_eq_true_eq] at z
    exact (((b.lay H h.1 z.1.1).with (c.lay H h.2 z.1.2)).then (gp_sub z.2)).gp fun _ => by simp only [u, r, reads_add]; omega
  | mod b c, h, z => by
    simp only [slim, Bool.and_eq_true, decide_eq_true_eq] at z
    exact (gp_op (b.lay H h.1 z.1.1) (c.lay H h.2 z.1.2) gt_mod).gp fun _ => by simp only [u, r, reads_add]; omega
  | shv b c, h, z => by
    simp only [slim, Bool.and_eq_true, decide_eq_true_eq] at z
    exact (gp_op (b.lay H h.1 z.1.1) (c.lay H h.2 z.1.2) gt_shr).gp fun _ => by simp only [u, r, reads_add]; omega
  | eq b c, h, z => by
    simp only [slim, Bool.and_eq_true, decide_eq_true_eq] at z
    exact (((b.lay H h.1 z.1.1).with (c.lay H h.2 z.1.2)).then (gp_eq z.2)).gp fun _ => by simp only [u, r, reads_add]; omega
  | is e v k y, h, z => by
    simp only [slim, Bool.and_eq_true, decide_eq_true_eq] at z
    have := Nat.size_le.2 h.2.1
    have x := ((e.lay H h.1 z.1).with (gp_num (i := v)))
    have eq := (gp_eq (L := L) (a := a) (g := g) (s := e.s K Γ) (s' := k) z.2).from (P' := Nd _ (Is v)) fun _ y => y.mono (fun _ => id) fun _ => is_num this
    refine (x.then (eq.narrow fun t o p q => ?_)).gp fun _ => by simp only [u, r]; omega
    have one : Num 1 1 o.out := by obtain ⟨o', q1, q2, -⟩ := eq t p; cases q.symm.trans q1; exact q2
    rcases p.2.1 with ⟨n, e1, n1, n2⟩ | ⟨j, j1, j2, e1⟩
    · by_cases c : y ∧ n = 0
      · rw [lay_known (m := n) ⟨p.1, e1, p.2.2⟩ q, c.2]; simp only [Op.run, num.injEq]; rw [if_neg (h.2.2 c.1).symm]; exact num_zero
      · have : ¬ (y ∧ n.size = 0) := fun d => c ⟨d.1, Nat.size_eq_zero.1 d.2⟩
        exact one.mono (by simp only [w]; rw [if_neg fun d => this ⟨d.1, by omega⟩]) (by simp only [s]; rw [if_neg fun d => this ⟨d.1, by omega⟩])
    · rw [lay_wired p (.inl (by rw [e1]; rfl))] at q; unfold wired at q; cases q
      exact .inr ⟨1, le_rfl, by simp only [w]; rw [if_neg (by omega)], rfl⟩
  | ite b c d, h, z => by
    simp only [slim, Bool.and_eq_true, decide_eq_true_eq] at z
    have x := b.lay H h.1 z.1.1.1; have y := d.lay H h.2.2 z.1.2
    simp only [w, s, u, r]
    by_cases e : b.w K Γ = 0
    · simp only [e, if_true, true_or, reads_add]; exact (lp_no (e ▸ x) y).gp fun _ => by omega
    · simp only [e, if_false, false_or, reads_add]
      exact (lp_ite x (c.lay H h.2.1 z.1.1.2) y).gp fun d' => by have := cut_most d' (max (c.w K Γ) (d.w K Γ) + 1); omega
  | look t k e, h, z => by
    simp only [slim, Bool.and_eq_true, decide_eq_true_eq] at z
    obtain ⟨h1, rfl, h3⟩ := h
    have : (kw t).size ≤ 14 := Nat.size_le.2 h3
    have x := gp_top (gp_by (e.lay H h1 z.1) (gt_lowBy (i := kw t))) (min_le_right ..) (by omega)
    refine ((gp_tail.with (gp_live x (gp_tail.then H.reg.1) (by omega) H.reg.2)).then (H.read t)).gp fun _ => ?_
    simp only [u, r, reads_add]; omega
end Rime.Counted.Answers
