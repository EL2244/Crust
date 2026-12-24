import Model.Check
set_option linter.unusedSectionVars false
namespace MM
open Lean.Grind

section Sim
variable {F ι Val Ω V Lab Rep Com : Type} [Field F] [DecidableEq ι]

def LocP (f d : Nat) (g : (Val → F) → F) : Prop :=
  ∀ P : Val → F → F, (∀ n, IsPoly (f + 1) (P n)) → IsPoly (d + 1) fun x => g fun n => P n x

theorem Aff.locP (a : Aff Val F) (f : Nat) : LocP f f a.eval := fun P hP =>
  (IsPoly.const f a.c).add (IsPoly.lsum (l := a.ts) (g := fun t x => t.1 * P t.2 x) fun t _ => (hP t.2).smul t.1)

theorem Rel.locP (r : Rel Val F) (f : Nat) : LocP f (f + f) r.eval := fun P hP =>
  (IsPoly.lsum (l := r.prods) (g := fun p x => (p.1.eval fun n => P n x) * p.2.eval fun n => P n x) fun p _ =>
    (p.1.locP f P hP).mul (p.2.locP f P hP)).add ((r.lin.locP f P hP).mono (by omega))

end Sim

section Blocks
variable {F E Val : Type} [Field F] [Field E]

def InBlk (X : Ext F E) (blk : Nat → Nat → Val) (lo hi : Nat) (n : Val) : Prop :=
  ∃ t k, lo ≤ t ∧ t < hi ∧ k < X.dim ∧ blk t k = n

structure Masked (X : Ext F E) (N : Nat) (blk : Nat → Nat → Val) (O : Nat → (Val → F) → E) where
  lam : Nat → E
  rest : Nat → (Val → F) → E
  inj : ∀ t t' k k', t < N → t' < N → k < X.dim → k' < X.dim → blk t k = blk t' k' → t = t' ∧ k = k'
  lam_ne : ∀ t, t < N → lam t ≠ 0
  eq : ∀ t, t < N → ∀ a, O t a = lam t * X.ofCoords (fun k => a (blk t k)) + rest t a
  reads : ∀ t, t < N → ∀ a b, (∀ n, ¬ InBlk X blk t N n → a n = b n) → rest t a = rest t b

namespace Masked
variable {X : Ext F E} {N : Nat} {blk : Nat → Nat → Val} {O : Nat → (Val → F) → E} (M : Masked X N blk O)
include M

theorem solve (b : Val → F) (w : Nat → E) :
    ∃ a, (∀ n, ¬ InBlk X blk 0 N n → a n = b n) ∧ ∀ t, t < N → O t a = w t := by
  classical
  have key : ∀ m, m ≤ N → ∃ a, (∀ n, ¬ InBlk X blk 0 N n → a n = b n) ∧ ∀ t, t < m → O t a = w t := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨b, fun _ _ => rfl, fun t ht => absurd ht (by omega)⟩
    | succ m ih =>
      intro hm
      obtain ⟨a, h1, h2⟩ := ih (by omega)
      let τ := (w m - M.rest m a) * (M.lam m)⁻¹
      let a' : Val → F := fun n => if h : ∃ k, k < X.dim ∧ blk m k = n then X.coord τ (Classical.choose h) else a n
      have out : ∀ n, (¬ ∃ k, k < X.dim ∧ blk m k = n) → a' n = a n := fun n hn => by simp only [a', hn, dite_false]
      have hr : ∀ t, t ≤ m → M.rest t a' = M.rest t a := fun t ht =>
        M.reads t (by omega) _ _ fun n hn => out n fun ⟨k, hk, e⟩ => hn ⟨m, k, ht, by omega, hk, e⟩
      refine ⟨a', fun n hn => (out n fun ⟨k, hk, e⟩ => hn ⟨m, k, by omega, by omega, hk, e⟩).trans (h1 n hn), ?_⟩
      intro t ht
      rw [M.eq t (by omega), hr t (by omega)]
      by_cases e : t = m
      · subst e
        rw [X.ofCoords_congr (c' := X.coord τ) fun k hk => by
          have hx : ∃ k', k' < X.dim ∧ blk t k' = blk t k := ⟨k, hk, rfl⟩
          simp only [a', hx, dite_true]
          rw [(M.inj t t _ k hm hm (Classical.choose_spec hx).1 hk (Classical.choose_spec hx).2).2], X.ofCoords_coord]
        have := M.lam_ne t hm
        simp only [τ]; grind
      · rw [X.ofCoords_congr (c' := fun k => a (blk t k)) fun k hk => out _ fun ⟨k', hk', e'⟩ =>
          e (M.inj m t k' k hm (by omega) hk' hk e').1.symm, ← M.eq t (by omega)]
        exact h2 t (by omega)
  exact key N (Nat.le_refl N)

theorem unique {a b : Val → F} (h : ∀ n, ¬ InBlk X blk 0 N n → a n = b n) (hO : ∀ t, t < N → O t a = O t b) : a = b := by
  have key : ∀ m, m ≤ N → ∀ n, ¬ InBlk X blk m N n → a n = b n := by
    intro m
    induction m with
    | zero => exact fun _ => h
    | succ m ih =>
      intro hm n hn
      by_cases hx : InBlk X blk m N n
      · obtain ⟨t, k, h1, h2, h3, rfl⟩ := hx
        have : t = m := Classical.byContradiction fun e => hn ⟨t, k, by omega, h2, h3, rfl⟩
        subst this
        have e := hO t h2
        rw [M.eq t h2, M.eq t h2, M.reads t h2 a b (ih (by omega))] at e
        have := M.lam_ne t h2
        exact X.ofCoords_inj (c := fun k => a (blk t k)) (c' := fun k => b (blk t k)) (by grind) k h3
      · exact ih (by omega) n hx
  exact funext fun n => key N (Nat.le_refl N) n fun ⟨t, _, h1, h2, _⟩ => by omega

end Masked
end Blocks

namespace Layout
variable {F E Val : Type} [Field F] [Field E] {L : Layout F E Val}

theorem z_err (h : L.Ok) (lg : Log Val F) (hM : (rows lg).length ≤ L.M1 * L.M2) (γ γ' γ'' : E) (s2 s4 : Nat → E)
    {s s' : Val → F} (hrel : ∀ t, t < lg.R → (lg.rel t).eval s = (lg.rel t).eval s')
    (h2 : ∀ e, 0 < e → e < 2 * L.M1 - 1 → L.term1 lg γ e s = L.term1 lg γ e s')
    (h4 : ∀ ε, ε ≠ 1 → ε ≤ 2 * L.M2 → L.term2 lg γ γ' ε s = L.term2 lg γ γ' ε s') :
    L.z2 lg γ s2 γ' s4 γ'' s - L.X2 lg γ γ' s γ'' * L.Y2 lg γ' s γ''
      = L.z2 lg γ s2 γ' s4 γ'' s' - L.X2 lg γ γ' s' γ'' * L.Y2 lg γ' s' γ'' := by
  have hp1 := h.M1_pos
  have hp2 := h.M2_pos
  have e0 : L.ip0 lg γ s - L.z0 lg γ s = L.ip0 lg γ s' - L.z0 lg γ s' := by
    rw [L.weigh lg hM, L.weigh lg hM]
    exact lsum_congr fun t ht => by rw [hrel t (List.mem_range.1 ht)]
  have a1 : ∀ e, 0 < e → e < 2 * L.M1 - 1 →
      L.H1 lg γ s2 s e - L.G1 lg γ s (L.q1 e) = L.H1 lg γ s2 s' e - L.G1 lg γ s' (L.q1 e) := by
    intro e he he'
    have := h2 e he he'
    unfold term1 at this
    unfold H1 G1
    rw [if_neg (by omega), if_neg (by omega)]
    grind
  have a2 : ∀ e ∈ List.range (2 * L.M1 - 1),
      L.H1 lg γ s2 s e - L.G1 lg γ s (L.q1 e) = L.H1 lg γ s2 s' e - L.G1 lg γ s' (L.q1 e) := by
    intro e he
    by_cases e0' : e = 0
    · subst e0'
      have u : ∀ s, lsum (List.range L.M1) (fun j => L.H1 lg γ s2 s (2 * j) - L.G1 lg γ s (L.q1 (2 * j)))
          = L.z0 lg γ s - L.ip0 lg γ s := fun s => by rw [lsum_sub, sum_G1 h, sum_H1 h]
      have u1 := u s
      have u2 := u s'
      obtain ⟨n, hn⟩ : ∃ n, L.M1 = n + 1 := ⟨L.M1 - 1, by omega⟩
      rw [hn, lsum_range_succ'] at u1 u2
      rw [lsum_congr (g := fun k => L.H1 lg γ s2 s' (2 * (k + 1)) - L.G1 lg γ s' (L.q1 (2 * (k + 1)))) fun k hk =>
        a1 _ (by omega) (by have := List.mem_range.1 hk; omega)] at u1
      simp only [Nat.mul_zero] at u1 u2
      grind
    · exact a1 e (by omega) (List.mem_range.1 he)
  have f1 : ∀ s, L.z1 lg γ s2 γ' s - L.G1 lg γ s γ'
      = interp L.q1 (List.range (2 * L.M1 - 1)) (fun e => L.H1 lg γ s2 s e - L.G1 lg γ s (L.q1 e)) γ' := fun s => by
    rw [interp_sub, interp_poly h.q1_all (G1_isPoly h lg γ s) (by rw [List.length_range]; omega)]; rfl
  have e1 : L.z1 lg γ s2 γ' s - L.G1 lg γ s γ' = L.z1 lg γ s2 γ' s' - L.G1 lg γ s' γ' := by
    rw [f1, f1, interp_congr a2]
  have b1 : ∀ ε, ε ≠ 1 → ε ≤ 2 * L.M2 →
      L.H2 lg γ s2 γ' s4 s ε - L.X2 lg γ γ' s (L.q2 ε) * L.Y2 lg γ' s (L.q2 ε)
        = L.H2 lg γ s2 γ' s4 s' ε - L.X2 lg γ γ' s' (L.q2 ε) * L.Y2 lg γ' s' (L.q2 ε) := by
    intro ε he he'
    have := h4 ε he he'
    unfold term2 at this
    unfold H2
    rw [if_neg he, if_neg he]
    grind
  have b2 : ∀ ε ∈ List.range (2 * L.M2 + 1),
      L.H2 lg γ s2 γ' s4 s ε - L.X2 lg γ γ' s (L.q2 ε) * L.Y2 lg γ' s (L.q2 ε)
        = L.H2 lg γ s2 γ' s4 s' ε - L.X2 lg γ γ' s' (L.q2 ε) * L.Y2 lg γ' s' (L.q2 ε) := by
    intro ε he
    by_cases e1' : ε = 1
    · subst e1'
      have u : ∀ s, lsum (List.range L.M2) (fun k => L.H2 lg γ s2 γ' s4 s (k + 1)
          - L.X2 lg γ γ' s (L.q2 (k + 1)) * L.Y2 lg γ' s (L.q2 (k + 1))) = L.z1 lg γ s2 γ' s - L.G1 lg γ s γ' :=
        fun s => by rw [lsum_sub, sum_G2 h, sum_H2 h]
      have u1 := u s
      have u2 := u s'
      obtain ⟨n, hn⟩ : ∃ n, L.M2 = n + 1 := ⟨L.M2 - 1, by omega⟩
      rw [hn, lsum_range_succ'] at u1 u2
      rw [lsum_congr (g := fun k => L.H2 lg γ s2 γ' s4 s' (k + 1 + 1)
          - L.X2 lg γ γ' s' (L.q2 (k + 1 + 1)) * L.Y2 lg γ' s' (L.q2 (k + 1 + 1))) fun k hk =>
        b1 _ (by omega) (by have := List.mem_range.1 hk; omega)] at u1
      simp only [Nat.zero_add] at u1 u2
      grind
    · exact b1 ε e1' (by have := List.mem_range.1 he; omega)
  have f2 : ∀ s, L.z2 lg γ s2 γ' s4 γ'' s - L.X2 lg γ γ' s γ'' * L.Y2 lg γ' s γ''
      = interp L.q2 (List.range (2 * L.M2 + 1))
        (fun ε => L.H2 lg γ s2 γ' s4 s ε - L.X2 lg γ γ' s (L.q2 ε) * L.Y2 lg γ' s (L.q2 ε)) γ'' := fun s => by
    rw [interp_sub, interp_poly (h.q2_range (Nat.le_refl _)) (G2_isPoly lg γ γ' s) (by rw [List.length_range]; omega)]
    rfl
  rw [f2, f2, interp_congr b2]

/-- The weight of the random element in the second fold. -/
def lam0 (L : Layout F E Val) (ε : E) : E := lag L.q2 (List.range (L.M2 + 1)) 0 ε

theorem fold2_split (v : Nat → E) (γ' r ε : E) : L.fold2 v γ' r ε = L.lam0 ε * r + L.fold2 v γ' 0 ε := by
  unfold fold2 interp lam0
  rw [lsum_range_succ', lsum_range_succ']
  simp only [if_true, Nat.add_one_ne_zero, if_false]
  grind

theorem lam0_ne (h : L.Ok) {ε : E} (hε : ∀ j, 1 ≤ j → j ≤ L.M2 → ε ≠ L.q2 j) : L.lam0 ε ≠ 0 := by
  apply lprod_ne_zero
  intro j hj
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
  have h1 := hε j (by omega) (by omega)
  have h2 : L.q2 0 ≠ L.q2 j := fun e => by have := h.p2_inj 0 j (by omega) (by omega) (L.X.hom.inj e); omega
  grind

end Layout

/-- Places of the check: its elements, the two Combs and their blinds, the public values of one run. -/
structure Chk (F E Val : Type) [Field F] [Field E] where
  L : Layout F E Val
  nw : Nat
  work : Nat → Val
  no : Nat
  out : Nat → Val
  oblind : Nat → Val
  lg : Log Val F
  γ : E
  γ' : E
  γ'' : E
  s2 : Nat → E
  s4 : Nat → E

namespace Chk
variable {F E Val : Type} [Field F] [Field E] (K : Chk F E Val)

def blk (t k : Nat) : Val := if t ≤ K.L.eblind then K.L.el t k else K.oblind k
def N : Nat := K.L.eblind + 2
def Own (n : Val) : Prop := InBlk K.L.X K.blk 0 K.N n

def x (s : Val → F) : E := K.L.X2 K.lg K.γ K.γ' s K.γ''
def y (s : Val → F) : E := K.L.Y2 K.lg K.γ' s K.γ''
def z (s : Val → F) : E := K.L.z2 K.lg K.γ K.s2 K.γ' K.s4 K.γ'' s
def cw (s : Val → F) : E := comb K.L.X (K.L.el K.L.eblind) K.nw K.work K.γ s
def co (s : Val → F) : E := comb K.L.X K.oblind K.no K.out K.γ s

structure Ok : Prop where
  ok : K.L.Ok
  M_le : (Layout.rows K.lg).length ≤ K.L.M1 * K.L.M2
  inj : ∀ t t' k k', t < K.N → t' < K.N → k < K.L.X.dim → k' < K.L.X.dim → K.blk t k = K.blk t' k' → t = t' ∧ k = k'
  work_free : ∀ t, t < K.nw → ¬ InBlk K.L.X K.blk K.L.eblind K.N (K.work t)
  out_free : ∀ t, t < K.no → ¬ InBlk K.L.X K.blk (K.L.eblind + 1) K.N (K.out t)
  rel_free : ∀ t, t < K.lg.R → ∀ n, (K.lg.rel t).Reads n → ¬ K.Own n
  coin : ∀ j, 1 ≤ j → j ≤ K.L.M2 → K.γ'' ≠ K.L.q2 j

structure Same (s s' : Val → F) : Prop where
  coins : ∀ e, e ≤ 2 → K.L.elt e s = K.L.elt e s'
  sum2 : ∀ e, 0 < e → e < 2 * K.L.M1 - 1 → K.L.term1 K.lg K.γ e s = K.L.term1 K.lg K.γ e s'
  sum4 : ∀ ε, ε ≠ 1 → ε ≤ 2 * K.L.M2 → K.L.term2 K.lg K.γ K.γ' ε s = K.L.term2 K.lg K.γ K.γ' ε s'
  x : K.x s = K.x s'
  y : K.y s = K.y s'
  z : K.z s = K.z s'
  cw : K.cw s = K.cw s'
  co : K.co s = K.co s'

def ex (t : Nat) : Nat := if t ≤ K.L.M1 + 1 then 2 * (t - 2) else 2 * (t - K.L.M1 - 2) + 1
def ep (t : Nat) : Nat := if t = 2 * K.L.M1 + 3 then 0 else t - 2 * K.L.M1 - 2

def O (t : Nat) (s : Val → F) : E :=
  if t ≤ 2 then K.L.elt t s
  else if t ≤ 2 * K.L.M1 then K.L.term1 K.lg K.γ (K.ex t) s
  else if t = K.L.ex0 then K.x s
  else if t = K.L.ey0 then K.y s
  else if t < K.L.eblind then K.L.term2 K.lg K.γ K.γ' (K.ep t) s
  else if t = K.L.eblind then K.cw s
  else K.co s

def lam (t : Nat) : E :=
  if t ≤ 2 then 1 else if t ≤ 2 * K.L.M1 then -1 else if t = K.L.ex0 then K.L.lam0 K.γ''
  else if t = K.L.ey0 then K.L.lam0 K.γ'' else if t < K.L.eblind then -1 else 1

def rest (t : Nat) (s : Val → F) : E :=
  if t ≤ 2 then 0
  else if t ≤ 2 * K.L.M1 then K.L.G1 K.lg K.γ s (K.L.q1 (K.ex t))
  else if t = K.L.ex0 then K.L.fold2 (K.L.xv K.lg K.γ s) K.γ' 0 K.γ''
  else if t = K.L.ey0 then K.L.fold2 (K.L.yv K.lg s) K.γ' 0 K.γ''
  else if t < K.L.eblind then K.L.X2 K.lg K.γ K.γ' s (K.L.q2 (K.ep t)) * K.L.Y2 K.lg K.γ' s (K.L.q2 (K.ep t))
  else if t = K.L.eblind then lsum (List.range K.nw) fun j => K.γ ^ (j + 1) * K.L.X.emb (s (K.work j))
  else lsum (List.range K.no) fun j => K.γ ^ (j + 1) * K.L.X.emb (s (K.out j))

theorem m1_ex {t : Nat} (h3 : 3 ≤ t) (h : t ≤ 2 * K.L.M1) : K.L.m1 (K.ex t) = t := by
  unfold ex Layout.m1; split <;> split <;> omega
theorem ex_m1 {e : Nat} (h0 : 0 < e) (h : e < 2 * K.L.M1 - 1) :
    K.ex (K.L.m1 e) = e ∧ 3 ≤ K.L.m1 e ∧ K.L.m1 e ≤ 2 * K.L.M1 := by
  unfold ex Layout.m1; split <;> split <;> omega
theorem m2_ep {t : Nat} (h3 : 2 * K.L.M1 + 3 ≤ t) : K.L.m2 (K.ep t) = t := by
  unfold ep Layout.m2; split <;> omega
theorem ep_m2 {ε : Nat} (h1 : ε ≠ 1) (h : ε ≤ 2 * K.L.M2) (hp : 0 < K.L.M2) :
    K.ep (K.L.m2 ε) = ε ∧ 2 * K.L.M1 + 3 ≤ K.L.m2 ε ∧ K.L.m2 ε < K.L.eblind := by
  unfold ep Layout.m2 Layout.eblind; split <;> omega

theorem xv_congr {s s' : Val → F} (h : ∀ t, t < K.lg.R → ∀ n, (K.lg.rel t).Reads n → s n = s' n) :
    K.L.xv K.lg K.γ s = K.L.xv K.lg K.γ s' ∧ K.L.yv K.lg s = K.L.yv K.lg s' := by
  constructor <;> funext t <;> apply getD_map_congr <;> intro p hp <;> obtain ⟨t, ht, hp'⟩ := Layout.mem_rows hp
  · rw [p.2.1.eval_congr fun n hn => h t ht n (Or.inl ⟨p.2, hp', Or.inl hn⟩)]
  · rw [p.2.2.eval_congr fun n hn => h t ht n (Or.inl ⟨p.2, hp', Or.inr hn⟩)]

def masked (h : K.Ok) : Masked K.L.X K.N K.blk K.O where
  lam := K.lam
  rest := K.rest
  inj := h.inj
  lam_ne := fun t _ => by
    have := Layout.lam0_ne h.ok h.coin
    unfold lam
    repeat' split
    all_goals grind
  eq := fun t ht a => by
    have hel : t ≤ K.L.eblind → K.L.X.ofCoords (fun k => a (K.blk t k)) = K.L.elt t a := fun h => by
      simp only [blk, h, if_true]; rfl
    have hb : K.L.eblind = 2 * K.L.M1 + 2 * K.L.M2 + 3 := rfl
    have hx : K.L.ex0 = 2 * K.L.M1 + 1 := rfl
    have hy : K.L.ey0 = 2 * K.L.M1 + 2 := rfl
    unfold O lam rest
    repeat' split
    · rw [hel (by omega)]; grind
    · rw [hel (by omega)]; unfold Layout.term1 Layout.G1; rw [K.m1_ex (by omega) (by omega)]; grind
    · rename_i e; rw [hel (by omega), e]; exact Layout.fold2_split _ _ _ _
    · rename_i e; rw [hel (by omega), e]; exact Layout.fold2_split _ _ _ _
    · rw [hel (by omega)]; unfold Layout.term2; rw [K.m2_ep (by omega)]; grind
    · rename_i e; rw [hel (by omega), e]; unfold cw comb Layout.elt; grind
    · simp only [blk, show ¬ t ≤ K.L.eblind by omega, if_false]; unfold co comb; grind
  reads := fun t ht a b hab => by
    have hb : K.L.eblind = 2 * K.L.M1 + 2 * K.L.M2 + 3 := rfl
    have hx : K.L.ex0 = 2 * K.L.M1 + 1 := rfl
    have hy : K.L.ey0 = 2 * K.L.M1 + 2 := rfl
    have hN : K.N = K.L.eblind + 2 := rfl
    obtain ⟨e1, e2⟩ := K.xv_congr (s := a) (s' := b) fun u hu n hn => hab n fun ⟨t', k, _, h2⟩ =>
      h.rel_free u hu n hn ⟨t', k, Nat.zero_le _, h2⟩
    have hel : ∀ e, e < t → e ≤ K.L.eblind → K.L.elt e a = K.L.elt e b := fun e he he' =>
      K.L.X.ofCoords_congr fun k hk => hab _ fun ⟨t', k', h1, h2, h3, h4⟩ => by
        have := (h.inj t' e k' k h2 (by omega) h3 hk (by rw [h4]; simp only [blk, he', if_true])).1
        omega
    unfold rest
    repeat' split
    · rfl
    · unfold Layout.G1; rw [e1, e2]
    · rw [e1]
    · rw [e2]
    · unfold Layout.X2 Layout.Y2; rw [e1, e2, hel K.L.ex0 (by omega) (by omega), hel K.L.ey0 (by omega) (by omega)]
    · rename_i e
      exact lsum_congr fun j hj => by rw [hab _ (e ▸ h.work_free j (List.mem_range.1 hj))]
    · have e : t = K.L.eblind + 1 := by omega
      exact lsum_congr fun j hj => by rw [hab _ (e ▸ h.out_free j (List.mem_range.1 hj))]

theorem same_iff (h : K.Ok) {s s' : Val → F} (hrel : ∀ t, t < K.lg.R → (K.lg.rel t).eval s = (K.lg.rel t).eval s') :
    K.Same s s' ↔ ∀ t, t < K.N → K.O t s = K.O t s' := by
  have hb : K.L.eblind = 2 * K.L.M1 + 2 * K.L.M2 + 3 := rfl
  have hx : K.L.ex0 = 2 * K.L.M1 + 1 := rfl
  have hy : K.L.ey0 = 2 * K.L.M1 + 2 := rfl
  have hN : K.N = K.L.eblind + 2 := rfl
  have hp1 := h.ok.M1_pos
  have hp2 := h.ok.M2_pos
  constructor
  · intro S t _
    unfold O
    repeat' split
    · exact S.coins t (by assumption)
    · exact S.sum2 _ (by unfold ex; split <;> omega) (by unfold ex; split <;> omega)
    · exact S.x
    · exact S.y
    · exact S.sum4 _ (by unfold ep; split <;> omega) (by unfold ep; split <;> omega)
    · exact S.cw
    · exact S.co
  · intro H
    have h2 : ∀ e, 0 < e → e < 2 * K.L.M1 - 1 → K.L.term1 K.lg K.γ e s = K.L.term1 K.lg K.γ e s' := fun e h0 h1 => by
      obtain ⟨a1, a2, a3⟩ := K.ex_m1 h0 h1
      have := H (K.L.m1 e) (by omega)
      simp only [O, show ¬ K.L.m1 e ≤ 2 by omega, a3, if_true, if_false, a1] at this
      exact this
    have h4 : ∀ ε, ε ≠ 1 → ε ≤ 2 * K.L.M2 →
        K.L.term2 K.lg K.γ K.γ' ε s = K.L.term2 K.lg K.γ K.γ' ε s' := fun ε h0 h1 => by
      obtain ⟨a1, a2, a3⟩ := K.ep_m2 h0 h1 hp2
      have := H (K.L.m2 ε) (by omega)
      simp only [O, show ¬ K.L.m2 ε ≤ 2 by omega, show ¬ K.L.m2 ε ≤ 2 * K.L.M1 by omega,
        show ¬ K.L.m2 ε = K.L.ex0 by omega, show ¬ K.L.m2 ε = K.L.ey0 by omega, a3, if_true, if_false, a1] at this
      exact this
    have h5 : K.x s = K.x s' := by
      have := H K.L.ex0 (by omega)
      simpa only [O, show ¬ K.L.ex0 ≤ 2 by omega, show ¬ K.L.ex0 ≤ 2 * K.L.M1 by omega, if_true, if_false] using this
    have h6 : K.y s = K.y s' := by
      have := H K.L.ey0 (by omega)
      simpa only [O, show ¬ K.L.ey0 ≤ 2 by omega, show ¬ K.L.ey0 ≤ 2 * K.L.M1 by omega,
        show ¬ K.L.ey0 = K.L.ex0 by omega, if_true, if_false] using this
    refine ⟨fun e he => by simpa only [O, he, if_true] using H e (by omega), h2, h4, h5, h6, ?_, ?_, ?_⟩
    · have := Layout.z_err h.ok K.lg h.M_le K.γ K.γ' K.γ'' K.s2 K.s4 hrel h2 h4
      unfold x at h5; unfold y at h6; unfold z
      rw [h5, h6] at this; grind
    · have := H K.L.eblind (by omega)
      simpa only [O, show ¬ K.L.eblind ≤ 2 by omega, show ¬ K.L.eblind ≤ 2 * K.L.M1 by omega,
        show ¬ K.L.eblind = K.L.ex0 by omega, show ¬ K.L.eblind = K.L.ey0 by omega, Nat.lt_irrefl, if_true, if_false] using this
    · have := H (K.L.eblind + 1) (by omega)
      simpa only [O, show ¬ K.L.eblind + 1 ≤ 2 by omega, show ¬ K.L.eblind + 1 ≤ 2 * K.L.M1 by omega,
        show ¬ K.L.eblind + 1 = K.L.ex0 by omega, show ¬ K.L.eblind + 1 = K.L.ey0 by omega,
        show ¬ K.L.eblind + 1 < K.L.eblind by omega, show ¬ K.L.eblind + 1 = K.L.eblind by omega, if_false] using this

theorem adds_nothing (h : K.Ok) (a b : Val → F)
    (hrel : ∀ t, t < K.lg.R → (K.lg.rel t).eval a = (K.lg.rel t).eval b) :
    ∃ a', (∀ n, ¬ K.Own n → a' n = b n) ∧ K.Same a a' ∧
      ∀ a'', (∀ n, ¬ K.Own n → a'' n = b n) → K.Same a a'' → a'' = a' := by
  obtain ⟨a', h1, h2⟩ := (K.masked h).solve b fun t => K.O t a
  have hr : ∀ a'', (∀ n, ¬ K.Own n → a'' n = b n) →
      ∀ t, t < K.lg.R → (K.lg.rel t).eval a = (K.lg.rel t).eval a'' := fun a'' h' t ht =>
    (hrel t ht).trans ((K.lg.rel t).eval_congr fun n hn => (h' n (h.rel_free t ht n hn)).symm)
  refine ⟨a', h1, (K.same_iff h (hr a' h1)).2 fun t ht => (h2 t ht).symm, fun a'' h3 h4 => ?_⟩
  exact (K.masked h).unique (fun n hn => (h3 n hn).trans (h1 n hn).symm)
    fun t ht => ((K.same_iff h (hr a'' h3)).1 h4 t ht).symm.trans (h2 t ht).symm

end Chk

section Ideal
variable {F E ι Val Ω V Lab Rep Com : Type} [Field F] [Field E] [DecidableEq ι]

theorem locP_coord [FinT F] (X : Ext F E) {f d : Nat} {T : (Val → F) → E}
    (hT : ∀ (sh : Val → F → F) val, (∀ n, Fit (fun x => x) f (univ F) (sh n) (val n)) →
      Fit (fun x => X.emb x) d (univ F) (fun i => T fun n => sh n i) (T val)) {k : Nat} (hk : k < X.dim) :
    LocP f d fun s => X.coord (T s) k := fun P hP => by
  obtain ⟨Q, h1, h2, _⟩ := hT P (fun n => P n 0) fun n => ⟨P n, hP n, fun _ _ => rfl, rfl⟩
  exact (X.coord_isPoly h1 k hk).congr fun x => by simp only [h2 x (mem_univ x)]

theorem Chk.locP [FinT F] (K : Chk F E Val) (f : Nat) {k : Nat} (hk : k < K.L.X.dim) :
    (∀ e, LocP f f fun s => K.L.X.coord (K.L.elt e s) k) ∧
    (∀ e, LocP f (f + f) fun s => K.L.X.coord (K.L.term1 K.lg K.γ e s) k) ∧
    (∀ ε, LocP f (f + f) fun s => K.L.X.coord (K.L.term2 K.lg K.γ K.γ' ε s) k) ∧
    (LocP f f fun s => K.L.X.coord (K.x s) k) ∧ (LocP f f fun s => K.L.X.coord (K.y s) k) ∧
    (LocP f f fun s => K.L.X.coord (K.z s) k) ∧
    (LocP f f fun s => K.L.X.coord (K.cw s) k) ∧ (LocP f f fun s => K.L.X.coord (K.co s) k) :=
  ⟨fun e => locP_coord _ (fun _ _ h => Layout.fit_elt h e) hk,
   fun e => locP_coord _ (fun _ _ h => Layout.fit_term1 h _ _ e) hk,
   fun e => locP_coord _ (fun _ _ h => Layout.fit_term2 h _ _ _ e) hk,
   locP_coord _ (fun _ _ h => Layout.fit_X2 h _ _ _ _) hk, locP_coord _ (fun _ _ h => Layout.fit_Y2 h _ _ _) hk,
   locP_coord _ (fun _ _ h => Layout.fit_z2 h _ _ _ _ _ _) hk,
   locP_coord _ (fun _ _ h => fit_comb _ _ _ _ _ (fun _ _ => h _) fun _ _ => h _) hk,
   locP_coord _ (fun _ _ h => fit_comb _ _ _ _ _ (fun _ _ => h _) fun _ _ => h _) hk⟩

end Ideal

end MM
