import Gyre.Async.Quantum.Proof.Hashed.Hosts
import Gyre.Async.Quantum.Proof.Hashed.MaskName
import Gyre.Async.Quantum.Proof.Rule.MaskHost
open Gyre.Async.Coupling Gyre.Async.Rule Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Ahead Common.Ahead Classical
open Common (mean ind mean_mono mean_congr mean_map mean_const mean_le)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {T : Finset (In (V L))} {α : Type}

namespace Mask
abbrev Z (L : Type) [Field L] [Algebra Fq L] := State ℕ (V L) × List (In (V L))
def acts (x : Call (V L)) : Bool := x matches .act ..
set_option exponentiation.threshold 1024 in
def dflt : (x : Call (V L)) → x.Reply
  | .stream .. => 0 | .hash _ => (⟨0, Nat.two_pow_pos 512⟩, 0) | .fips _ => 0 | .act .. => none
variable (E : Coupling.Env L) (C : Finset (Call (V L))) (wit : Wit L)
def Refused (x : Call (V L)) (n : ℕ) : Prop := x ∉ C ∨ (acts x = true ∧ n = 0)
def fence : Coin.Prog (Call (V L)) Call.Reply α → ℕ → Coin.Prog (Call (V L)) Call.Reply α
  | .ret a, _ => .ret a
  | .coin m k, n => .coin m fun i => fence (k i) n
  | .ask x k, n => if Refused C x n then fence (k (dflt x)) n else .ask x fun r => fence (k r) (n - (acts x).toNat)
def host (b : Bool) (x : Call (V L)) (s : Wide I T × Z L × ℕ) : x.Reply × Wide I T × Z L × ℕ :=
  if Refused C x s.2.2 then (dflt x, s) else
    let r := if b = true ∧ ¬ Bad s.1 wit s.2.1.2 then realK E s.1 x s.2.1 else maskK E s.1 x s.2.1
    (r.1, s.1, r.2, s.2.2 - (acts x).toNat)
variable {E C wit}
theorem fence_plain : ∀ {P : Coin.Prog (Call (V L)) Call.Reply α} (n), Base.Plain P → Base.Plain (fence C P n)
  | .ret _, _, _ => trivial
  | .coin .., _, h => h.elim
  | .ask x k, n, h => by
    unfold fence
    split_ifs
    · exact fence_plain _ (h _)
    · exact fun r => fence_plain _ (h r)
theorem fence_within {σ : Type} (k : (x : Call (V L)) → σ → x.Reply × σ) :
    ∀ (P : Coin.Prog (Call (V L)) Call.Reply α) (n) (s : σ), Within C k (fence C P n) s
  | .ret _, _, _ => trivial
  | .coin _ a, n, s => fun i => fence_within k (a i) n s
  | .ask x a, n, s => by
    unfold fence
    split_ifs with h
    · exact fence_within k _ _ s
    · exact ⟨not_not.1 fun e => h (.inl e), fence_within k _ _ _⟩
theorem fence_calls : ∀ (P : Coin.Prog (Call (V L)) Call.Reply α) (n), (fence C P n).Calls acts n
  | .ret _, _ => trivial
  | .coin _ k, n => fun i => fence_calls (k i) n
  | .ask x k, n => by
    unfold fence
    split_ifs with h
    · exact fence_calls _ _
    · refine ⟨?_, fun r => fence_calls _ _⟩
      cases e : acts x
      · exact Nat.zero_le _
      · exact Nat.one_le_iff_ne_zero.2 fun e' => h (.inr ⟨e, e'⟩)
theorem not_acts {x : Call (V L)} (hx : oracle x = true) : acts x = false := by
  cases x
  case act => cases hx
  all_goals rfl
theorem hid_oracle {w : Wide I T} {x : Call (V L)} (h : Hid E w x) : oracle x = true := by
  cases x
  case act => exact (h : False).elim
  all_goals rfl
theorem hid_stem {w : Wide I T} (x : Call (V L)) : Hid E w (stem x) ↔ Hid E w x := by
  cases x <;> exact Iff.rfl
omit [Field L] [Algebra Fq L] in
theorem stem_stem (x : Call (V L)) : stem (stem x) = stem x := by
  cases x <;> rfl
theorem real_still {w : Wide I T} {x : Call (V L)} (hx : oracle x = true) (z : Z L) : (realK E w x z).2 = z := by
  have h := (hosts (L := L) E.p E.u I.H w.h w.h w.1.τ w.1.τ' w.1.ς w.1.π).1 x z.1 hx
  simp only [realK, Link.Look.kept, look, hx, if_true]
  exact Prod.ext h rfl
theorem mask_still {w : Wide I T} {x : Call (V L)} (hx : oracle x = true) (z : Z L) : (maskK E w x z).2 = z := by
  unfold maskK
  split_ifs
  exacts [rfl, real_still hx z]
def pick (C : Finset (Call (V L))) (x : Call (V L)) : Option (Call (V L)) :=
  if h : ∃ y ∈ C, stem y = stem x then some h.choose else none
theorem pair : Ahead.Pair oracle (host (I := I) (T := T) E C wit)
    fun s x => (∃ y ∈ C, stem y = stem x) ∧ Hid E s.1 x ∧ ¬ Bad s.1 wit s.2.1.2 where
  keep b x s hx := by
    unfold host
    split_ifs
    · rfl
    · simp only [real_still hx, not_acts hx, Bool.toNat_false, Nat.sub_zero]
    · simp only [mask_still hx, not_acts hx, Bool.toNat_false, Nat.sub_zero]
  same x s h := by
    unfold host
    split_ifs with h1 h2 h3 h3
    · rfl
    · exact absurd h3.1 (by simp)
    · have hn : ¬ Hid E s.1 x := fun hh => h ⟨hid_oracle hh, ⟨x, not_not.1 fun e => h1 (.inl e), rfl⟩, hh, h2.2⟩
      simp only [maskK, if_neg hn]
    · exact absurd h3.1 (by simp)
    · rfl
theorem false_eq (w : Wide I T) (g : α → Z L → ℝ≥0∞) (P : Coin.Prog (Call (V L)) Call.Reply α) : ∀ z n,
    worth (host E C wit false) (fun r s => g r s.2.1) P (w, z, n) = worth (maskK E w) g (fence C P n) z := by
  induction P with
  | ret a => exact fun _ _ => rfl
  | coin m k ih => exact fun z n => mean_congr _ fun i _ => ih i z n
  | ask x k ih =>
    intro z n
    unfold fence
    by_cases h : Refused C x n
    · simp only [worth, host, if_pos h, ih]
    · simp only [worth, host, if_neg h, Bool.false_eq_true, false_and, if_false, ih]
theorem not_refused {x : Call (V L)} {n : ℕ} (hx : x ∈ C) (hn : (acts x).toNat ≤ n) : ¬ Refused C x n := by
  rintro (h | ⟨h, rfl⟩)
  · exact h hx
  · simp [h] at hn
theorem fence_eq {σ : Type} (k : (x : Call (V L)) → σ → x.Reply × σ) (g : α → σ → ℝ≥0∞)
    (P : Coin.Prog (Call (V L)) Call.Reply α) : ∀ s n, Within C k P s → P.Calls acts n →
    worth k g (fence C P n) s = worth k g P s := by
  induction P with
  | ret a => exact fun _ _ _ _ => rfl
  | coin m a ih => exact fun s n hv hn => mean_congr _ fun i _ => ih i s n (hv i) (hn i)
  | ask x a ih =>
    intro s n hv hn
    rw [fence, if_neg (not_refused hv.1 hn.1)]
    exact ih _ _ _ hv.2 (hn.2 _)
theorem bad_mono {w : Wide I T} {U U' : List (In (V L))} (h : ∀ y ∈ U, y ∈ U') (hb : Bad w wit U) : Bad w wit U' := by
  have hs : Link.graph w.h U ⊆ Link.graph w.h U' := fun e he => by
    simp only [Link.graph, List.mem_toFinset, List.mem_map] at he ⊢
    obtain ⟨y, hy, rfl⟩ := he
    exact ⟨y, h y hy, rfl⟩
  rcases hb with ⟨a, ha, c, hc, h1, h2⟩ | ⟨D', hD, x, hx⟩
  · exact .inl ⟨a, hs ha, c, hs hc, h1, h2⟩
  · exact .inr ⟨D', hD.trans hs, x, hx⟩
theorem real_grows (w : Wide I T) (x : Call (V L)) (z : Z L) : ∀ y ∈ z.2, y ∈ (realK E w x z).2.2 := fun y hy => by
  simp only [realK, Link.Look.kept]
  split_ifs
  · exact hy
  · exact List.mem_append_right _ hy
theorem real_zero (w : Wide I T) (X : α → Z L → Prop) (P : Coin.Prog (Call (V L)) Call.Reply α) : ∀ z, Bad w wit z.2 →
    worth (realK E w) (fun f z => ind (X f z ∧ ¬ Bad w wit z.2)) P z = 0 := by
  induction P with
  | ret a => exact fun z h => if_neg fun k => k.2 h
  | coin m k ih => exact fun z h => (mean_congr _ fun i _ => ih i z h).trans (mean_const _ _)
  | ask x k ih => exact fun z h => ih _ _ (bad_mono (real_grows w x z) h)
theorem le_true (w : Wide I T) (X : α → Z L → Prop) (P : Coin.Prog (Call (V L)) Call.Reply α) : ∀ z n,
    Within C (realK E w) P z → P.Calls acts n →
    worth (realK E w) (fun f z => ind (X f z ∧ ¬ Bad w wit z.2)) P z ≤
      worth (host E C wit true) (fun f s => ind (X f s.2.1 ∧ ¬ Bad w wit s.2.1.2)) P (w, z, n) := by
  induction P with
  | ret a => exact fun _ _ _ _ => le_rfl
  | coin m k ih => exact fun z n hv hn => mean_mono _ fun i _ => ih i z n (hv i) (hn i)
  | ask x k ih =>
    intro z n hv hn
    by_cases hl : Bad w wit z.2
    · rw [real_zero w X _ z hl]
      exact zero_le
    · have e : host E C wit true x (w, z, n) = ((realK E w x z).1, w, (realK E w x z).2, n - (acts x).toNat) := by
        simp only [host, if_neg (not_refused hv.1 hn.1), hl, not_false_eq_true, and_self, if_true]
      rw [worth, worth, e]
      exact ih _ _ _ hv.2 (hn.2 _)
theorem pay_first (b : Bool) (w : Wide I T) (g : Wide I T → α → Z L → ℝ≥0∞) (P : Coin.Prog (Call (V L)) Call.Reply α) :
    ∀ z n, worth (host E C wit b) (fun r s => g s.1 r s.2.1) P (w, z, n) =
      worth (host E C wit b) (fun r s => g w r s.2.1) P (w, z, n) := by
  induction P with
  | ret a => exact fun _ _ => rfl
  | coin m k ih => exact fun z n => mean_congr _ fun i _ => ih i z n
  | ask x k ih =>
    intro z n
    by_cases h : Refused C x n
    · simp only [worth, host, if_pos h, ih]
    · simp only [worth, host, if_neg h, ih]
end Mask
open Gyre.Async.Hashed.Mask Gyre.Async.Hashed.Name in
variable (L) in
theorem masked [Fintype L] (hN : Named L) : Masked L := by
  intro E I T C b wit a x e test hE hr hb hC hR hW
  have key := hr _ ((unif (Wide I T)).map fun w => (w, ((.init, []) : Z L), b)) (Hashed.Mask.host E C wit) _
    (fun f s => realPay E s.1 test f s.2.1.1 ∧ ¬ Bad s.1 wit s.2.1.2) Hashed.Mask.pair (fun s y => by rw [Hashed.Mask.stem_stem, Hashed.Mask.hid_stem])
    fun P hP => by
      rw [mean_map]
      refine le_trans (mean_mono _ fun w _ => ?_) ((mean_wide _).symm.trans_le (hN E I T C b wit
        (Hashed.Mask.fence C ((·.bind (Hashed.Mask.pick C)) <$> P) b) hE (Hashed.Mask.fence_plain b (hP.map _)) hC hR (Hashed.Mask.fence_calls _ b)
        fun w => Hashed.Mask.fence_within _ _ b _))
      rw [← Hashed.Mask.false_eq, worth_after]
      refine (Hashed.Mask.pay_first false w (fun w r z => ind (∃ y ∈ r, oracle y = true ∧ (∃ y' ∈ C, stem y' = stem y) ∧
        Hid E w y ∧ ¬ Bad w wit z.2)) P _ _).trans_le (worth_mono _ (fun r s => ind_mono ?_) P _)
      exact fun ⟨y, h1, _, h2, h3, h4⟩ => ⟨h2.choose, Option.mem_bind_iff.2 ⟨y, h1, dif_pos h2⟩, h2.choose_spec.1,
        (Hashed.Mask.hid_stem _).1 (by rw [h2.choose_spec.2]; exact (Hashed.Mask.hid_stem y).2 h3), h4⟩
  rw [mean_map, mean_map] at key
  have e1 : (mean (unif (Wide I T)) fun w => worth (Hashed.Mask.host E C wit false)
      (fun f s => ind (realPay E s.1 test f s.2.1.1 ∧ ¬ Bad s.1 wit s.2.1.2)) a (w, ((.init, []) : Z L), b)) =
      avg I T fun w => worth (maskK E w) (fun f z => ind (realPay E w test f z.1 ∧ ¬ Bad w wit z.2)) a (.init, []) := by
    rw [mean_wide]
    exact mean_congr _ fun w _ => (Hashed.Mask.pay_first false w (fun w f z => ind (realPay E w test f z.1 ∧ ¬ Bad w wit z.2)) a _ _).trans
      ((Hashed.Mask.false_eq (wit := wit) w (fun f z => ind (realPay E w test f z.1 ∧ ¬ Bad w wit z.2)) a _ _).trans
        (Hashed.Mask.fence_eq _ _ a _ _ (hW w).2 hb))
  rw [e1] at key
  refine le_trans (Real.sqrt_le_sqrt (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le _ fun w _ => worth_le_one _ (fun _ _ => ind_le_one _) a _)) ?_)) key
  rw [mean_wide]
  exact mean_mono _ fun w _ => (Hashed.Mask.le_true w _ a _ b (hW w).1 hb).trans_eq
    (Hashed.Mask.pay_first true w (fun w f z => ind (realPay E w test f z.1 ∧ ¬ Bad w wit z.2)) a _ _).symm
end Gyre.Async.Hashed
