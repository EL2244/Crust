import Gyre.Async.Proof.Model.HidingLuck
import Gyre.Async.Proof.Model.LuckChain
import Gyre.Async.Proof.Model.LuckDealChain
import Gyre.Async.Proof.Model.LuckDealSets
import Gyre.Async.Proof.Model.WholeProofGood

set_option linter.unusedSectionVars false

namespace Gyre.Async.Luck.Deal

open Gyre.Async.Whole Gyre.Async.Whole.Chain Gyre.Async.Dealing

open scoped Classical

variable {K L A P : Type} [CommRing K] [Field L] [Fintype L] [DecidableEq L] [CommRing A] [Algebra K A]
  [Algebra L A] [DecidableEq A]
  [DecidableEq P]

theorem exists_tripleAt {ι : Type} {T : List (Triple K A ι)} {p : Triple K A ι} (hp : p ∈ T) :
    ∃ t < T.length, tripleAt T t = p := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hp
  exact ⟨t, ht, by rw [tripleAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]⟩

def HasComs (s : Sid P A) (i : ℕ) (prev : List Shape) : Prop :=
  prev = [] → ∀ k < s.chunks, (Ctx.comOf s i k).isSome = true

theorem claims_of_hold (c : Ctx K A P) {s : Sid P A} {i : ℕ} {prev : List Shape} (hcom : HasComs s i prev)
    {x : Val → A} (h : ∀ p ∈ dealClaims c s i prev, evL x p.1 * evL x p.2.1 = evL x p.2.2) : c.Claims s i prev x := by
  intro h0 k hk
  obtain ⟨cm, hcm⟩ := Option.isSome_iff_exists.1 (hcom h0 k hk)
  have hmem : ∀ p ∈ [((projF (.opn k), projF (.opn k) - constF 1, 0) : Triple K A Val),
      (0, 0, (c.b1 ∘ₗ (projF (.opn k) : AForm K A Val).1, -((Ctx.comOf s i k).getD 0).1)),
      (0, 0, (c.b2 ∘ₗ (projF (.opn k) : AForm K A Val).1, -((Ctx.comOf s i k).getD 0).2) + projF (.share k))],
      p ∈ dealClaims c s i prev := fun p hp =>
    by rw [dealClaims, if_pos h0]; exact List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hp⟩
  have e1 := h _ (hmem _ List.mem_cons_self)
  have e2 := h _ (hmem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have e3 := h _ (hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  simp only [map_sub, evL_proj, evL_const, map_zero] at e1
  simp only [map_zero, zero_mul, map_add, evL_proj, hcm, Option.getD_some] at e2 e3
  simp only [evL_apply, projF, LinearMap.comp_apply, LinearMap.proj_apply] at e2 e3
  refine ⟨by linear_combination e1, ?_⟩
  rw [hcm, Ctx.com]
  congr 1
  exact Prod.ext (by linear_combination e2) (by linear_combination e3)

structure ClaimsFit (c : Ctx K A P) (cl : DealClaims K A P) : Prop where
  hold : ∀ s i prev (x : Val → A), HasComs s i prev →
    (∀ p ∈ cl s i prev, evL x p.1 * evL x p.2.1 = evL x p.2.2) → c.Claims s i prev x

theorem proves_of_claims {c : Ctx K A P} {s : Sid P A} {i : ℕ} {prev : List Shape} {x : Val → A}
    (h : ¬ c.Claims s i prev x) : s.proves prev = true := by
  by_contra hp
  refine h fun h0 k hk => absurd ?_ hp
  simp only [Sid.proves, h0, List.isEmpty_nil, Bool.true_and, decide_eq_true_eq]
  omega

def wt {m : ℕ} (θ : Fin m → L) (t : ℕ) : A := algebraMap L A (Hiding.digestWeight m θ t)

theorem bitProd_eq {m : ℕ} {θA : ℕ → A} {θ : Fin m → L} (h : ∀ b : Fin m, θA b = algebraMap L A (θ b)) (t : ℕ) :
    bitProd m θA t = wt θ t := by
  rw [bitProd, wt, Hiding.digestWeight, map_prod, Finset.prod_range]
  refine Finset.prod_congr rfl fun b _ => ?_
  split_ifs
  · exact h b
  · exact (map_one _).symm

section Read

variable {m : ℕ} (T : List (Triple K A Val)) (rd : AForm K A Val →ₗ[A] A) (θ : Fin m → L)

def rdX (t : ℕ) : A := wt θ t * rd (tripleAt T t).1

def rdY (t : ℕ) : A := rd (tripleAt T t).2.1

def rdS : A := ∑ t ∈ Finset.range T.length, wt θ t * rd (tripleAt T t).2.2

end Read

structure CallZero (P A : Type) where
  s : Sid P A
  i : ℕ
  prev : List Shape
  N : List ℕ
  roots : List (List (Leaf P A))

def CallZero.hdr (w : CallZero P A) (v : List A) (sh : List (List A)) : Header P A := ⟨w.prev, w.N, w.roots, v, sh⟩

def CallZero.cut (w : CallZero P A) : CallZero P A := ⟨w.s, w.i, w.prev, w.N, w.roots.take w.s.n⟩

variable (c : Ctx K A P) (cl : DealClaims K A P) (w : CallZero P A)

def claimsOf : List (Triple K A Val) := cl w.s w.i w.prev

def atZero (S : List ℕ) : Val → A := family c w.s w.i (w.hdr [] []) S 0

def shownAt (S : List ℕ) (v : List A) (j : ℕ) : A := atZero c w S (.mask j) + v.getD j 0

section Events

variable {m : ℕ} (θ : Fin m → L)

def dealS (S : List ℕ) (v : List A) (k : ℕ) (r : Fin m → L) : A :=
  pS (half c) m (rdS (claimsOf cl w) (evL (atZero c w S)) θ) (fun _ => shownAt c w S v) k r

def trueS (S : List ℕ) (k : ℕ) (r : Fin m → L) : A :=
  tS m (rdX (claimsOf cl w) (evL (atZero c w S)) θ) (rdY (claimsOf cl w) (evL (atZero c w S))) k r

def MeetsAt (S : List ℕ) (v : List A) (r : Fin m → L) (ζ : L) : Prop :=
  Meets (half c) m (rdX (claimsOf cl w) (evL (atZero c w S)) θ) (rdY (claimsOf cl w) (evL (atZero c w S)))
    (rdS (claimsOf cl w) (evL (atZero c w S)) θ) (fun _ => shownAt c w S v) (atZero c w S (.mask (2 * m + 2)))
    (atZero c w S (.mask (2 * m + 3))) r ζ

def FreedZero (S : List ℕ) : Prop :=
  ¬ c.Claims w.s w.i w.prev (atZero c w S) ∧ rdS (claimsOf cl w) (evL (atZero c w S)) θ =
    ∑ t ∈ Finset.range (2 ^ m), rdX (claimsOf cl w) (evL (atZero c w S)) θ t * rdY (claimsOf cl w) (evL (atZero c w S)) t

def FreedRound (v : List A) (k : Fin m) (r : Fin m → L) (z : L) (S : List ℕ) : Prop :=
  dealS c cl w θ S v k r ≠ trueS c cl w θ S k r ∧
    dealS c cl w θ S v (k + 1) (Function.update r k z) = trueS c cl w θ S (k + 1) (Function.update r k z)

def FreedEnd (v : List A) (r : Fin m → L) (ζ : L) (S : List ℕ) : Prop :=
  dealS c cl w θ S v m r ≠ trueS c cl w θ S m r ∧ MeetsAt c cl w θ S v r ζ

end Events

def Weighs {n : ℕ} (W : (Fin n → L) → ℕ → A →ₗ[K] A) (U : ℕ) : Prop :=
  ∃ (len : ℕ) (rd : ℕ → (ℕ → A) → A), len ≤ 2 ^ n ∧
    (∀ ϑ d, ∑ u ∈ Finset.range U, W ϑ u (d u) = ∑ t ∈ Finset.range len, wt ϑ t * rd t d) ∧
    ∀ d, (∀ t < len, rd t d = 0) → ∀ u < U, d u = 0

section One

variable {c cl w} {m : ℕ}

theorem readsEarlier_const (g : ℕ → A) : ReadsEarlier (K := L) m fun _ => g := fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem freedZero_card (hfit : ClaimsFit c cl) (hlen : (claimsOf cl w).length ≤ 2 ^ m)
    (hcom : HasComs w.s w.i w.prev) (S : List ℕ) :
    (Finset.univ.filter fun θ : Fin m → L => FreedZero c cl w θ S).card * Fintype.card L ≤ m * Fintype.card L ^ m := by
  by_cases hex : ∃ t < (claimsOf cl w).length, evL (atZero c w S) (tripleAt (claimsOf cl w) t).1 *
      evL (atZero c w S) (tripleAt (claimsOf cl w) t).2.1 - evL (atZero c w S) (tripleAt (claimsOf cl w) t).2.2 ≠ 0
  · refine (Nat.mul_le_mul_right _ (Finset.card_le_card fun θ hθ => ?_)).trans (Hiding.weighted_share hlen _ hex)
    obtain ⟨-, e⟩ := (Finset.mem_filter.1 hθ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp only [rdX, rdY] at e
    rw [sum_tripleAt (claimsOf cl w) (fun t p => wt θ t * evL (atZero c w S) p.1 * evL (atZero c w S) p.2.1)
      (fun t => by simp) hlen, rdS] at e
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
    exact sub_eq_zero.2 e.symm
  · push Not at hex
    rw [Finset.filter_eq_empty_iff.2 fun θ _ hθ => hθ.1 (hfit.hold _ _ _ _ hcom fun p hp => by
      obtain ⟨t, ht, rfl⟩ := exists_tripleAt hp
      exact sub_eq_zero.1 (hex t ht))]
    simp

theorem freedLeaf_card {s : Sid P A} {i n : ℕ} {H : Header P A} {W : (Fin n → L) → ℕ → A →ₗ[K] A}
    (hW : Weighs W (c.cols s H.prev).length) (S : List ℕ) (x h : ℕ) :
    (Finset.univ.filter fun ϑ : Fin n → L => FreedLeaf c s i H (W ϑ) S x h).card * Fintype.card L ≤
      n * Fintype.card L ^ n := by
  obtain ⟨len, rd, hlen, hsum, hinj⟩ := hW
  by_cases hex : ∃ ϑ, FreedLeaf c s i H (W ϑ) S x h
  swap
  · rw [Finset.filter_eq_empty_iff.2 fun ϑ _ hϑ => hex ⟨ϑ, hϑ⟩]
    simp
  obtain ⟨-, lf, h1, h2, h3, -⟩ := hex
  have hne : ∃ t < len,
      rd t (fun u => lf.frag.getD u 0 - (c.slice s H.prev (trueItem c s i H S x) h).getD u 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h3 (Slices.ext_getD (h2.trans (Slices.slice_length ..).symm) fun u hu =>
      sub_eq_zero.1 (hinj _ hall u (h2 ▸ hu)))
  refine (Nat.mul_le_mul_right _ (Finset.card_le_card fun ϑ hϑ => ?_)).trans (Hiding.weighted_share hlen _ hne)
  obtain ⟨lf', h1', -, -, e⟩ := (Finset.mem_filter.1 hϑ).2
  obtain rfl := Option.some.inj (h1.symm.trans h1')
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hsum ϑ _).symm.trans ?_⟩
  rw [Slices.weighCols_eq, Slices.weighCols_eq, h2, Slices.slice_length] at e
  simp only [map_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.2 e

theorem totalAt_length {s : Sid P A} {i x : ℕ} {H : Header P A} {tot : List A} (h : c.totalAt s i H x = some tot) :
    tot.length = s.f + 1 := by
  unfold Ctx.totalAt at h
  split_ifs at h
  · rw [← Option.some.inj h, List.length_replicate]
  · obtain ⟨lf, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (of_decide_eq_true (Option.filter_eq_some_iff.1 h1).2).2

theorem freedTotal_card {s : Sid P A} {i n : ℕ} {H : Header P A} (hf : s.f + 1 ≤ 2 ^ n) (W : ℕ → A →ₗ[K] A)
    (S : List ℕ) (x : ℕ) :
    (Finset.univ.filter fun ψ : Fin n → L => FreedTotal c s i H W (wt ψ) S x).card * Fintype.card L ≤
      n * Fintype.card L ^ n := by
  by_cases hex : ∃ ψ : Fin n → L, FreedTotal c s i H W (wt ψ) S x
  swap
  · rw [Finset.filter_eq_empty_iff.2 fun ψ _ hψ => hex ⟨ψ, hψ⟩]
    simp
  obtain ⟨-, tot, h1, h3, -⟩ := hex
  have h2 := totalAt_length h1
  have hne : ∃ g < s.f + 1, tot.getD g 0 - (c.total W s H.prev (trueItem c s i H S x)).getD g 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h3 (Slices.ext_getD (h2.trans (Slices.total_length ..).symm) fun g hg => sub_eq_zero.1 (hall g (h2 ▸ hg)))
  refine (Nat.mul_le_mul_right _ (Finset.card_le_card fun ψ hψ => ?_)).trans (Hiding.weighted_share hf _ hne)
  obtain ⟨tot', h1', -, e⟩ := (Finset.mem_filter.1 hψ).2
  obtain rfl := Option.some.inj (h1.symm.trans h1')
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [Slices.weighted_eq, Slices.weighted_eq, h2, Slices.total_length] at e
  simp only [mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.2 e

theorem freedRound_card (h2 : 2 * half c = 1) (θ : Fin m → L) (v : List A) (k : Fin m) (r : Fin m → L)
    (S : List ℕ) : (Finset.univ.filter fun z : L => FreedRound c cl w θ v k r z S).card ≤ 2 :=
  le_trans (card_mono fun _ hz => hz) (round_call (x := rdX (claimsOf cl w) (evL (atZero c w S)) θ)
    (y := rdY (claimsOf cl w) (evL (atZero c w S))) (S0 := rdS (claimsOf cl w) (evL (atZero c w S)) θ) h2
    (readsEarlier_const (shownAt c w S v)) k r)

theorem freedEnd_card (h2 : 2 * half c = 1) (θ : Fin m → L) (v : List A) (r : Fin m → L) (S : List ℕ) :
    (Finset.univ.filter fun ζ : L => FreedEnd c cl w θ v r ζ S).card ≤ 2 :=
  le_trans (card_mono fun _ hz => hz) (end_call (x := rdX (claimsOf cl w) (evL (atZero c w S)) θ)
    (y := rdY (claimsOf cl w) (evL (atZero c w S))) (S0 := rdS (claimsOf cl w) (evL (atZero c w S)) θ)
    (g := fun _ => shownAt c w S v) h2 (atZero c w S (.mask (2 * m + 2))) (atZero c w S (.mask (2 * m + 3))) r)

theorem freedRound_reads (θ : Fin m → L) {v v' : List A} (k : Fin m) {r r' : Fin m → L}
    (hr : ∀ b : Fin m, b.1 < k.1 → r b = r' b) (hv : ∀ n < 2 * k.1 + 2, v.getD n 0 = v'.getD n 0) (z : L)
    (S : List ℕ) : FreedRound c cl w θ v k r z S ↔ FreedRound c cl w θ v' k r' z S := by
  have hup : ∀ b : Fin m, b.1 < k.1 + 1 → Function.update r k z b = Function.update r' k z b := by
    intro b hb
    by_cases hbk : b = k
    · subst hbk
      simp
    · rw [Function.update_of_ne hbk, Function.update_of_ne hbk]
      exact hr b (by have : b.1 ≠ k.1 := fun e => hbk (Fin.ext e); omega)
  have hd : ∀ j ≤ k.1 + 1, ∀ q q' : Fin m → L, (∀ b : Fin m, b.1 < j → q b = q' b) →
      dealS c cl w θ S v j q = dealS c cl w θ S v' j q' := by
    intro j hj q q' hq
    simp only [dealS, pS]
    rw [sumAfter_point _ m _ _ j (q' := lift (A := A) q') fun b hb => by simp only [lift]; rw [hq b hb]]
    exact sumAfter_values _ m _ j fun n hn => by simp only [shownAt]; rw [hv n (by omega)]
  simp only [FreedRound]
  rw [hd k (by omega) r r' hr, hd (k + 1) le_rfl _ _ hup, trueS, trueS, trueS, trueS, tS_local k r r' hr,
    tS_local (k + 1) _ _ hup]

end One

section Link

variable {c cl w} (B : BoxP A P) {m : ℕ} {θ r : Fin m → L} {ζ : L} {v : List A}

structure Answers (B : BoxP A P) (w : CallZero P A) (v : List A) {m : ℕ} (θ r : Fin m → L) (ζ : L) : Prop where
  rounds : B.dealRounds w.s w.prev = m
  theta : ∀ b : Fin m, B.dealTheta w.s w.i w.prev w.N w.roots b = algebraMap L A (θ b)
  rnd : chal (B.dealCalls w.s w.i w.prev w.N w.roots).rnd v = lift (A := A) r
  zeta : (B.dealCalls w.s w.i w.prev w.N w.roots).zeta v = algebraMap L A ζ

theorem dealForms_ev (hp : w.s.proves w.prev = true) (hA : Answers B w v θ r ζ) (e : ℕ) (x : Val → A) :
    ((c.withBoxPOn B cl).forms w.s w.i w.prev w.N w.roots v e).ev x =
      ends (half c) m (lift (A := A) r) (algebraMap L A ζ) (rdX (claimsOf cl w) (evL x) θ) (rdY (claimsOf cl w) (evL x))
        (rdS (claimsOf cl w) (evL x) θ) (fun j => x (.mask j) + v.getD j 0) (x (.mask (2 * m + 2)))
        (x (.mask (2 * m + 3))) e := by
  obtain ⟨rfl, hθ, hr, hζ⟩ := hA
  show (dealForms c B cl w.s w.i w.prev w.N w.roots v e).ev x = _
  rw [dealForms, if_pos hp, chainForm_ev, hr, hζ]
  simp only [dealW, bitProd_eq hθ, thirdSum, map_sum, map_smul, smul_eq_mul]
  rfl

def LuckyZero (c : Ctx K A P) (cl : DealClaims K A P) (w : CallZero P A) (Bl : List ℕ) (θ : Fin m → L) : Prop :=
  ∃ S ∈ Bl.sublistsLen (w.s.f + 1), FreedZero c cl w θ S

def LuckyLeaf (c : Ctx K A P) (w : CallZero P A) (Bl : List ℕ) (W : ℕ → A →ₗ[K] A) : Prop :=
  ∃ y ∈ Bl.sublistsLen (w.s.f + 1) ×ˢ w.s.cyc w.i ×ˢ w.s.members, FreedLeaf c w.s w.i (w.hdr [] []) W y.1 y.2.1 y.2.2

def LuckyTotal (c : Ctx K A P) (w : CallZero P A) (Bl : List ℕ) (W : ℕ → A →ₗ[K] A) (ψ : ℕ → A) : Prop :=
  ∃ y ∈ Bl.sublistsLen (w.s.f + 1) ×ˢ w.s.cyc w.i, FreedTotal c w.s w.i (w.hdr [] []) W ψ y.1 y.2

def LuckyRound (c : Ctx K A P) (cl : DealClaims K A P) (w : CallZero P A) (Bl : List ℕ) (θ : Fin m → L) (v : List A) (k : Fin m)
    (r : Fin m → L) (z : L) : Prop :=
  ∃ S ∈ Bl.sublistsLen (w.s.f + 1), FreedRound c cl w θ v k r z S

def LuckyEnd (c : Ctx K A P) (cl : DealClaims K A P) (w : CallZero P A) (Bl : List ℕ) (θ : Fin m → L) (v : List A) (r : Fin m → L) (ζ : L) :
    Prop :=
  ∃ S ∈ Bl.sublistsLen (w.s.f + 1), FreedEnd c cl w θ v r ζ S

theorem lucky_call (hr : c.committeeOk w.s.committee = true) (hi : w.i ∈ w.s.members)
    (hA : w.s.proves w.prev = true → Answers B w v θ r ζ) {Bl : List ℕ} (hBl : Bl.Sublist w.s.members)
    {sh : List (List A)}
    (hB : w.s.f + 1 ≤ (Bl.filter fun l => decide (l ∈ (c.withBoxPOn B cl).passers w.s w.i (w.hdr v sh))).length)
    (hL : (c.withBoxPOn B cl).Lucky w.s w.i (w.hdr v sh)) :
    (LuckyZero c cl w.cut Bl θ ∨ LuckyLeaf c w.cut Bl (c.colW w.s w.i w.prev w.N w.cut.roots)) ∨
      LuckyTotal c w Bl (c.colW w.s w.i w.prev w.N w.cut.roots) (c.coefW w.s w.i w.prev w.N w.roots) ∨
      w.s.proves w.prev = true ∧ ((∃ k, LuckyRound c cl w Bl θ v k r (r k)) ∨ LuckyEnd c cl w Bl θ v r ζ) := by
  have hnd := members_nodup.sublist hBl
  obtain ⟨S, hS, hp, hor⟩ := lucky_set (c.withBoxPOn B cl) hr hnd hB hL
  obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.1 hS
  have hSnd : S.Nodup := hnd.sublist hsub
  have hSm : ∀ l ∈ S, l ∈ w.s.members := fun l hl => hBl.subset (hsub.subset hl)
  rcases hor with hc | ⟨x, hx, hxi, hor⟩
  · have hpr := proves_of_claims hc
    have hA := hA hpr
    have hM : MeetsAt c cl w θ S v r ζ := by
      have e := family_meets (c.withBoxPOn B cl) hr hSnd hlen hp
      change ((c.withBoxPOn B cl).forms w.s w.i w.prev w.N w.roots v 0).ev (atZero c w S) *
        ((c.withBoxPOn B cl).forms w.s w.i w.prev w.N w.roots v 1).ev (atZero c w S) =
        ((c.withBoxPOn B cl).forms w.s w.i w.prev w.N w.roots v 2).ev (atZero c w S) at e
      rw [dealForms_ev B hpr hA, dealForms_ev B hpr hA, dealForms_ev B hpr hA] at e
      exact e
    by_cases h0 : rdS (claimsOf cl w) (evL (atZero c w S)) θ = ∑ t ∈ Finset.range (2 ^ m),
        rdX (claimsOf cl w) (evL (atZero c w S)) θ t * rdY (claimsOf cl w) (evL (atZero c w S)) t
    · have e : atZero c w.cut S = atZero c w S :=
        congrFun (family_positionPart c (i := w.i) (H := w.hdr [] []) hSm) 0
      refine .inl (.inl ⟨S, hS, ?_⟩)
      unfold FreedZero
      rw [e]
      exact ⟨hc, h0⟩
    · refine .inr (.inr ⟨hpr, ?_⟩)
      rcases first_lucky h0 _ _ r ζ hM with ⟨k, h1, h3⟩ | h1
      · refine .inl ⟨k, _, hS, h1, ?_⟩
        rw [Function.update_eq_self]
        exact h3
      · exact .inr ⟨_, hS, h1⟩
  · have hxc := ((cyc_spec hi).2 x).2 ⟨hx, hxi⟩
    rcases hor with ⟨h, hh, hf⟩ | hf
    · exact .inl (.inr ⟨(S, x, h), List.pair_mem_product.2 ⟨hS, List.pair_mem_product.2 ⟨hxc, hh⟩⟩,
        (freedLeaf_positionPart c (H := w.hdr [] []) hSm hx).2 hf⟩)
    · exact .inr (.inl ⟨(S, x), List.pair_mem_product.2 ⟨hS, hxc⟩, hf⟩)

end Link

section Shares

variable {c cl w} {m : ℕ} {C : List ℕ}

theorem two_le_N {s : Sid P A} (hr : c.committeeOk s.committee = true) : 2 ≤ c.I.N := by
  have := sized hr
  omega

theorem three_le_card [Nontrivial A] (hI : 2 ≤ c.I.N) : 3 ≤ Fintype.card L := by
  have h2 : (2 : L) ≠ 0 := fun h => by
    have e := two_half c hI
    rw [show (2 : A) = algebraMap L A 2 from (map_ofNat (algebraMap L A) 2).symm, h, map_zero, zero_mul] at e
    exact zero_ne_one e
  have h21 : (2 : L) ≠ 1 := fun h => one_ne_zero (by linear_combination h : (1 : L) = 0)
  have e : ({0, 1, 2} : Finset L).card = 3 :=
    Finset.card_eq_three.2 ⟨0, 1, 2, zero_ne_one, h2.symm, h21.symm, rfl⟩
  exact e ▸ Finset.card_le_univ _

theorem luckyZero_card (hfit : ClaimsFit c cl) (hlen : (claimsOf cl w).length ≤ 2 ^ m) (hcom : HasComs w.s w.i w.prev) :
    (Finset.univ.filter fun θ : Fin m → L => LuckyZero c cl w (lowest w.s C) θ).card * Fintype.card L ≤
      m * setCount w.s * Fintype.card L ^ m := by
  have h := card_list ((lowest w.s C).sublistsLen (w.s.f + 1)) (fun S (θ : Fin m → L) => FreedZero c cl w θ S)
    (d := inferInstance) fun S _ => freedZero_card hfit hlen hcom S
  refine ((Nat.mul_le_mul_right _ (card_mono fun θ hθ => hθ)).trans h).trans ?_
  rw [← mul_assoc, mul_comm m]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (sets_lowest C))

theorem luckyLeaf_card {n : ℕ} {W : (Fin n → L) → ℕ → A →ₗ[K] A} (hi : w.i ∈ w.s.members)
    (hW : Weighs W (c.cols w.s w.prev).length) :
    (Finset.univ.filter fun ϑ : Fin n → L => LuckyLeaf c w (lowest w.s C) (W ϑ)).card * Fintype.card L ≤
      n * (setCount w.s * ((w.s.m - 1) * w.s.m)) * Fintype.card L ^ n := by
  have h := card_list ((lowest w.s C).sublistsLen (w.s.f + 1) ×ˢ w.s.cyc w.i ×ˢ w.s.members)
    (fun y (ϑ : Fin n → L) => FreedLeaf c w.s w.i (w.hdr [] []) (W ϑ) y.1 y.2.1 y.2.2)
    (d := inferInstance) fun y _ => freedLeaf_card (H := w.hdr [] []) hW y.1 y.2.1 y.2.2
  refine ((Nat.mul_le_mul_right _ (card_mono fun ϑ hϑ => hϑ)).trans h).trans ?_
  rw [← mul_assoc, mul_comm n, List.length_product, List.length_product, cyc_length hi]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (sets_lowest C)))

theorem luckyTotal_card {n : ℕ} (hi : w.i ∈ w.s.members) (hf : w.s.f + 1 ≤ 2 ^ n) (W : ℕ → A →ₗ[K] A) :
    (Finset.univ.filter fun ψ : Fin n → L => LuckyTotal c w (lowest w.s C) W (wt ψ)).card * Fintype.card L ≤
      n * (setCount w.s * (w.s.m - 1)) * Fintype.card L ^ n := by
  have h := card_list ((lowest w.s C).sublistsLen (w.s.f + 1) ×ˢ w.s.cyc w.i)
    (fun y (ψ : Fin n → L) => FreedTotal c w.s w.i (w.hdr [] []) W (wt ψ) y.1 y.2)
    (d := inferInstance) fun y _ => freedTotal_card hf W y.1 y.2
  refine ((Nat.mul_le_mul_right _ (card_mono fun ψ hψ => hψ)).trans h).trans ?_
  rw [← mul_assoc, mul_comm n, List.length_product, cyc_length hi]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (sets_lowest C)))

theorem luckyRound_share (hr : c.committeeOk w.s.committee = true) (θ : Fin m → L) (v : List A) (k : Fin m) (r : Fin m → L) :
    (Finset.univ.filter fun z : L => LuckyRound c cl w (lowest w.s C) θ v k r z).card ≤ 2 * setCount w.s := by
  have h := card_list ((lowest w.s C).sublistsLen (w.s.f + 1)) (fun S (z : L) => FreedRound c cl w θ v k r z S)
    (d := inferInstance) (N := 1) (b := 2) fun S _ => by
      rw [mul_one]
      exact freedRound_card (two_half c (two_le_N hr)) θ v k r S
  rw [mul_one] at h
  refine ((card_mono fun z hz => hz).trans h).trans ?_
  rw [mul_comm 2]
  exact Nat.mul_le_mul_right _ (sets_lowest C)

theorem luckyEnd_card (hr : c.committeeOk w.s.committee = true) (θ : Fin m → L) (v : List A) (r : Fin m → L) :
    (Finset.univ.filter fun ζ : L => LuckyEnd c cl w (lowest w.s C) θ v r ζ).card ≤ 2 * setCount w.s := by
  have h := card_list ((lowest w.s C).sublistsLen (w.s.f + 1)) (fun S (ζ : L) => FreedEnd c cl w θ v r ζ S)
    (d := inferInstance) (N := 1) (b := 2) fun S _ => by
      rw [mul_one]
      exact freedEnd_card (two_half c (two_le_N hr)) θ v r S
  rw [mul_one] at h
  refine ((card_mono fun z hz => hz).trans h).trans ?_
  rw [mul_comm 2]
  exact Nat.mul_le_mul_right _ (sets_lowest C)

theorem luckyEnd_share [Nontrivial A] (hr : c.committeeOk w.s.committee = true) (θ : Fin m → L) (v : List A) (r : Fin m → L) :
    (Finset.univ.filter fun ζ : L => LuckyEnd c cl w (lowest w.s C) θ v r ζ).card * Fintype.card L ≤
      3 * setCount w.s * (Fintype.card L - 1) := by
  have h3 := three_le_card (L := L) (two_le_N hr)
  have h4 : 2 * Fintype.card L ≤ 3 * (Fintype.card L - 1) := by omega
  calc _ ≤ 2 * setCount w.s * Fintype.card L := Nat.mul_le_mul_right _ (luckyEnd_card hr θ v r)
    _ = setCount w.s * (2 * Fintype.card L) := by ring
    _ ≤ setCount w.s * (3 * (Fintype.card L - 1)) := Nat.mul_le_mul_left _ h4
    _ = _ := by ring

theorem luckyRound_reads {Bl : List ℕ} (θ : Fin m → L) {v v' : List A} (k : Fin m) {r r' : Fin m → L}
    (hr : ∀ b : Fin m, b.1 < k.1 → r b = r' b) (hv : ∀ n < 2 * k.1 + 2, v.getD n 0 = v'.getD n 0) (z : L) :
    LuckyRound c cl w Bl θ v k r z ↔ LuckyRound c cl w Bl θ v' k r' z :=
  exists_congr fun τ => and_congr_right fun _ => freedRound_reads θ k hr hv z τ

end Shares

end Gyre.Async.Luck.Deal
