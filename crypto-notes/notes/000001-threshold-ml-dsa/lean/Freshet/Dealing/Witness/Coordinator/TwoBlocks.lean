import Freshet.Dealing.Witness.Coordinator.Twice
import Freshet.Dealing.Proof.CountsTools
import Freshet.Dealing.Witness.CommitteeFit
import Freshet.Proof.RowsImage
import Common.Tools.OracleTable
import Common.Tools.Entropy
import Common.Tools.GaussVec
import Common.Tools.Ratio
/-! # Two sessions on different blocks of one view, and the record of votes: proofs -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Freshet.Dealing.Witness.Coordinator
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {κ κ' : Fin G.U} {π : Plan G} {entries : Entries G} {v v' n n' : Fin G.V} {w1 w1' : Vec 6 (ZMod 16)}
  {M M' : Bytes} {who : Fin G.D ↪ Party G} {bad : G.Γ.Sig} {α : Type}

/-! ## The first session that holds the key -/
theorem served_le {a : Rho × Mat} {s : State G} {F : Forgery G} {τ σ : Fin G.U} (h : served a s F = some τ)
    (hσ : Serves a s F σ) : τ ≤ σ := by
  obtain ⟨-, i, hi, e, lt⟩ := List.find?_eq_some_iff_getElem.1 h
  by_contra c
  have e' : i = τ.val := by rw [← e]; simp
  have := lt σ.val (by have := not_le.1 c; omega)
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
  exact this hσ
theorem served_serves {a : Rho × Mat} {s : State G} {F : Forgery G} {τ : Fin G.U} (h : served a s F = some τ) :
    Serves a s F τ := by
  have := List.find?_some h
  exact of_decide_eq_true this
theorem vote_eq {g : Oracles G} {a : Rho × Mat} {l : Party G} {u : Fin G.V} {X : Bytes}
    (h : (P7 g a κ π entries v M l).v3 u = some X) : u = v ∧ X = M := by
  by_cases c : u = v
  · subst c; exact ⟨rfl, Option.some.inj (h.symm.trans (update_self (f := fun _ => none) ..))⟩
  · cases h.symm.trans (update_of_ne (f := fun _ => none) c _)
section Ended
variable {g : Oracles G} {b : State G} {e : Ending G}
theorem Ended.serves (hG : G.Valid) (h : Ended g κ π entries v M n w1 who bad b e) : Serves e.a e.s e.F κ := by
  obtain ⟨m, hm⟩ := hG.some_honest e.F.who.injective
  obtain ⟨_, _, -, -, e1, -⟩ := h.out
  refine ⟨m, hm, keyOf v, keyAt g e.a κ π (keyOf v), tabAt g e.a κ π entries, ?_, ?_⟩
  · rw [h.was.proc _ hm]; rfl
  · rw [e1]; rfl
/-- The run ends with consent, unless the other session is the first that holds the key. -/
theorem Ended.consented_or (hG : G.Valid) (hM : G.view M = G.global κ v) (h : Ended g κ π entries v M n w1 who bad b e)
    (hb : Was κ' (· ∉ G.C) (P7 g e.a κ' π entries v' M') b) : e.Consented ∨ served e.a e.s e.F = some κ' := by
  rcases hs : served e.a e.s e.F with _ | τ
  · exact absurd (decide_eq_true (h.serves hG)) (List.find?_eq_none.1 hs κ (List.mem_finRange κ))
  by_cases c : τ = κ
  · subst c
    refine .inl ⟨τ, hs, v, by rw [h.block, hM], le_trans ?_
      (card_le_card (s := G.Cᶜ) fun l hl => mem_filter.2 ⟨mem_univ _, mem_compl.1 hl, ?_⟩)⟩
    · rw [card_honest hG]; omega
    · rw [h.block]; exact h.voted (mem_compl.1 hl)
  by_cases c' : τ = κ'
  · exact .inr (congrArg some c')
  obtain ⟨m, -, k, t, -, hk, -⟩ := served_serves hs
  rw [h.was.other τ c, hb.other τ c'] at hk
  cases hk
end Ended

/-! ## Two sessions rarely hold one key -/
/-- The two sessions have a key in common, under the values `g`. -/
def Same (g : Oracles G) (a : Rho × Mat) (κ κ' : Fin G.U) (π : Plan G) (k₀ : Fin G.K) : Prop :=
  ∃ k, high (keyAt g a κ π k₀) = high (keyAt g a κ' π k)
def lotP (κ : Fin G.U) (e : Party G × Lot G) : O G Pair := do
  let c ← read (.coins κ e.1); let d ← read (.draw (κ, e) (c.seed e.2).1); pure (G.shape e.2 d.1)
/-- All lots of the keys but the first lot of key `k₀` in session `κ`, and the seed of this lot. -/
def others (A : Mat) (κ κ' : Fin G.U) (π : Plan G) (k₀ : Fin G.K) : O G ((Fin G.K → Vec 6 Fq) × Vec 6 Fq × Op) := do
  let s' ← each G.K fun k => each G.D fun i => lotP κ' (π.place (.inl k) i)
  let s ← each G.f fun i => lotP κ (π.place (.inl k₀) i.succ)
  let c ← read (.coins κ (π.place (.inl k₀) 0).1)
  pure (fun k => image A (∑ i, s' k i), image A (∑ i, s i), (c.seed (π.place (.inl k₀) 0).2).1)
def sameP (κ κ' : Fin G.U) (π : Plan G) (k₀ : Fin G.K) : O G Prop := do
  let a ← sample (unif (Rho × Mat))
  let x ← others a.2 κ κ' π k₀
  let d ← read (.draw (κ, π.place (.inl k₀) 0) x.2.2)
  pure (∃ k, high (image a.2 (G.shape (π.place (.inl k₀) 0).2 d.1) + x.2.1) = high (x.1 k))
theorem fixed_sameP (ho : Outline π) (g : Oracles G) (k₀ : Fin G.K) :
    mean (fixed g (sameP κ κ' π k₀)) ind = mean (unif (Rho × Mat)) fun a => ind (Same g a κ κ' π k₀) := by
  refine (mean_bind _ _ _).trans (congrArg _ (funext fun a => ?_))
  have e : fixed g (others a.2 κ κ' π k₀) = .pure (fun k => image a.2 (∑ i, lotAt g κ' (π.place (.inl k) i)),
      image a.2 (∑ i : Fin G.f, lotAt g κ (π.place (.inl k₀) i.succ)),
      ((g (.coins κ (π.place (.inl k₀) 0).1)).seed (π.place (.inl k₀) 0).2).1) :=
    (fixed_then (fixed_each (v := fun k i => lotAt g κ' (π.place (.inl k) i)) fun _ => fixed_each fun _ => rfl) _).trans
      (fixed_then (fixed_each (v := fun i : Fin G.f => lotAt g κ (π.place (.inl k₀) i.succ)) fun _ => rfl) _)
  refine (congrArg (mean · ind) (fixed_then e _)).trans ((mean_pure _ _).trans (ind_congr (exists_congr fun k => ?_)))
  rw [key_eq g a κ ho, key_eq g a κ' ho, Fin.sum_univ_succ, image_add]; rfl

theorem unread {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {o : Z → Bool} {p : Prog Z V α} (h : p.Calls o 0)
    (T : Tab V) : ∀ r ∈ (lawWith (ro ν) p T).support, ∀ z, o z → r.2 z = T z := by
  induction p generalizing T with
  | ret a => intro r hr z _; rw [(PMF.mem_support_pure_iff _ _).1 hr]
  | draw l k ih =>
    intro r hr
    obtain ⟨x, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih x (h x) T r hr
  | ask y k ih =>
    intro r hr z hz
    obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have hy : o y = false := by
      have := h.1
      cases e : o y <;> simp_all
    rw [ih x.1 (by simpa using h.2 x.1) x.2 r hr z hz, (mem_ro ν hx).1, update_of_ne fun c => by simp_all]
theorem share_mass {W : Widths} {eS μ : ℝ} (hS : G.views.S.Fit W eS μ) (hW : 64 ≤ W.s1) : ∃ m : Mat → ℝ≥0∞,
    (∀ A o t, mean G.share (fun s => ind (high (image A s + o) = t)) ≤ .ofReal (1 + eS) * m A) ∧
    mean (unif Mat) m ≤ 2⁻¹ ^ 1000 := by
  obtain ⟨m, h1, h2⟩ := spread_gauss hW
  refine ⟨m, fun A o t => (hS.share.mean_le _).trans (mul_le_mul_right ?_ _), h2⟩
  rw [Gauss.mean_gauss₂, mean_comm]
  refine mean_le _ fun y _ => le_trans (le_of_eq ?_) ((h1 A (modq y + o)).2 t)
  rw [mean_map]
  simp only [Common.image, add_assoc]
theorem same_rare (hG : G.Valid) (hκ : κ ≠ κ') (ho : Outline π) (k₀ : Fin G.K) {W : Widths} {eS μ : ℝ}
    (hS : G.views.S.Fit W eS μ) (hW : 64 ≤ W.s1) :
    mean (lazy Point.law (sameP κ κ' π k₀) fun _ => none) ind ≤ G.K * (.ofReal (1 + eS) * 2⁻¹ ^ 1000) := by
  obtain ⟨m, h1, h2⟩ := share_mass hS hW
  let o : Point G → Bool := fun z => match z with | .draw e _ => decide (e = (κ, π.place (.inl k₀) 0)) | _ => false
  have lot : ∀ τ e, (τ, e) ≠ (κ, π.place (.inl k₀) 0) → (lotP τ e).Calls o 0 := fun τ e c =>
    Count.calls0_bind (Prog.Calls.call_zero rfl 0) fun _ =>
      Count.calls0_bind (Prog.Calls.call_zero (o := o) (x := .draw (τ, e) _) (decide_eq_false c) 0) fun _ => trivial
  have quiet : ∀ A, (others A κ κ' π k₀).Calls o 0 := fun A =>
    Count.calls0_bind (Count.calls0_each fun _ => Count.calls0_each fun _ => lot _ _ fun c => hκ (congrArg Prod.fst c).symm)
      fun _ => Count.calls0_bind (Count.calls0_each fun i => lot _ _ fun c =>
        Fin.succ_ne_zero i ((π.Kd k₀).injective (congrArg (fun x => x.2.1) c))) fun _ =>
      Count.calls0_bind (Prog.Calls.call_zero rfl 0) fun _ => trivial
  have law : (unif G.Bits).map (G.shape (π.place (.inl k₀) 0).2) = G.share :=
    (hG.2.2.2.2.2.2.2.2.2.1 _).trans (if_pos ((ho.2.1.2 _).1 k₀))
  rw [lazy_eq_lawWith, mean_map]
  refine (mean_lawWith_sample_seq _ _ _ _ _).le.trans
    ((mean_mono (g' := fun a => G.K * (.ofReal (1 + eS) * m a.2)) _ fun a _ => ?_).trans ?_)
  · refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun r hr => ?_)
    have e := unread (quiet a.2) _ r hr (.draw (κ, π.place (.inl k₀) 0) r.1.2.2) (decide_eq_true rfl)
    refine (mean_lawWith_call_seq _ _ _ _ _).le.trans ?_
    refine (congrArg (mean · _) (ro_none Point.law e)).le.trans ((mean_map _ _ _).le.trans ?_)
    refine (mean_unif_prod _).le.trans ((mean_mono (g' := fun x => ind (∃ k, high (image a.2
      (G.shape (π.place (.inl k₀) 0).2 x) + r.1.2.1) = high (r.1.1 k))) _ fun x _ =>
        mean_le _ fun y _ => (mean_lawWith_pure _ _ _ _).le).trans ?_)
    refine le_trans (mean_mono (g' := fun x => ind (∃ k ∈ univ, high (image a.2 (G.shape (π.place (.inl k₀) 0).2 x) + r.1.2.1) =
      high (r.1.1 k))) _ fun x _ => ind_mono fun ⟨k, c⟩ => ⟨k, mem_univ _, c⟩) ((mean_ind_exists_le _ _ _).trans ?_)
    refine (sum_le_card_nsmul _ _ (.ofReal (1 + eS) * m a.2) fun k _ => ?_).trans (by simp)
    have := h1 a.2 r.1.2.1 (high (r.1.1 k))
    rwa [← law, mean_map] at this
  · rw [mean_mul, mean_mul, mean_unif_prod]
    simp only [mean_const]
    gcongr

/-- An event that fails only where a test of the matrix holds. -/
theorem fails_le {𝒜 : Adversary G} {E : Ending G → Prop} {B : Oracles G → Rho × Mat → Prop} {p : O G Prop} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ g, ∀ e ∈ (fixed g (game 𝒜)).support, E e ∨ B g e.a)
    (hp : ∀ g, mean (fixed g p) ind = mean (unif (Rho × Mat)) fun a => ind (B g a))
    (hB : mean (lazy Point.law p fun _ => none) ind ≤ .ofReal c) : 1 - chance 𝒜 E ≤ c := by
  have := averaged (Point G) Prop Prop Point.Ans Point.law (E <$> game 𝒜) p (fun x => ind (¬ x)) ind fun g => by
    refine le_trans ?_ (hp g).ge
    show mean _ _ ≤ _
    rw [ShortLived.Witness.fixed_map, mean_bind]
    simp only [mean_pure]
    refine (mean_mono (g' := fun e => ind (B g e.a)) _ fun e he => ind_mono fun c => (h g e he).resolve_left c).trans ?_
    refine (mean_bind _ _ _).le.trans (mean_mono _ fun a _ => mean_le _ fun e he => ?_)
    replace he : e ∈ (fixed g (play a 𝒜)).support := he
    unfold play at he
    simp only [fixed_bind', PMF.mem_support_bind_iff] at he
    obtain ⟨_, -, _, -, _, -, he⟩ := he
    rw [(PMF.mem_support_pure_iff _ _).1 he]
  have one : mean (lazy Point.law (E <$> game 𝒜) fun _ => none) ind +
      mean (lazy Point.law (E <$> game 𝒜) fun _ => none) (fun x => ind (¬ x)) = 1 := by
    rw [← mean_add]; simp only [ind_add_ind_not, mean_const]
  have le : (1 : ℝ≥0∞) ≤ lazy Point.law (E <$> game 𝒜) (fun _ => none) True + .ofReal c := by
    rw [← one, mean_ind_true]; exact add_le_add le_rfl (this.trans hB)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) le
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc, ENNReal.toReal_one] at this
  unfold chance
  linarith

theorem two_blocks (hc : VotesCarry) (hr : RestCarries) : TwoBlocks := by
  refine ⟨fun G hG κ κ' π entries v v' M M' who bad hκ ho he hv hv' hM hM' => ?_, fun w hw => ?_, ?_⟩
  · obtain ⟨⟨n, w1⟩, hv⟩ := Option.isSome_iff_exists.1 hv
    obtain ⟨⟨n', w1'⟩, hv'⟩ := Option.isSome_iff_exists.1 hv'
    have h2 := hc G hG (twice κ' v' M' κ π entries v M who bad) _ _ twice_hash twice_other
    refine ⟨fun lt => ?_, fun W eS μ hS hW => ?_⟩
    · have h1 : chance (twice κ' v' M' κ π entries v M who bad) Ending.Consented = 1 := sure_of fun g e h => by
        obtain ⟨b, hb, h⟩ := twice_ends hG.1 hκ ho he hv hv' hM hM' g h
        exact (h.consented_or hG.1 hM hb).resolve_right fun c => absurd lt (not_lt.2 (served_le c (h.serves hG.1)))
      exact ⟨h1, by rw [h1] at h2; linarith⟩
    · have h0 : 0 ≤ eS := hS.widths.1
      have h1 : 1 - chance (twice κ' v' M' κ π entries v M who bad) Ending.Consented ≤ G.K * (1 + eS) / 2 ^ 1000 := by
        refine fails_le (B := fun g a => Same g a κ κ' π (keyOf v)) (by positivity) (fun g e h => ?_)
          (fun g => fixed_sameP ho g _) ((same_rare hG.1 hκ ho _ hS hW).trans (le_of_eq ?_))
        · obtain ⟨b, hb, h⟩ := twice_ends hG.1 hκ ho he hv hv' hM hM' g h
          refine (h.consented_or hG.1 hM hb).imp_right fun c => ?_
          obtain ⟨m, hm, k, t, tab, hk, hs⟩ := served_serves c
          rw [h.was.other κ' hκ.symm, hb.proc _ hm] at hk
          obtain rfl : keyAt g e.a κ' π k = t := Option.some.inj hk
          obtain ⟨_, _, -, -, e1, -⟩ := h.out
          have := (PK.encode_inj (hG.2.2.1 _ _ _ _ hs).1).2
          rw [e1] at this
          exact ⟨k, this⟩
        · rw [mul_div_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
            div_eq_mul_inv, ENNReal.inv_pow]
      exact ⟨h1, by linarith⟩
  · have : w.s1 = [1, 7] := by
      simp only [Rows.rows, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> rfl
    show 64 ≤ Draw.spread w.s1
    rw [this]
    exact Rows.spread_ge_of (n := 25) (by norm_num) (by norm_num) (by decide)
  obtain ⟨π, ent, v, who, ho, he, hv, blocks, ends⟩ := zeroTwo_run
  refine ⟨π, ent, v, who, none, blocks, fun κ κ' M M' lt ne hM hM' => ?_⟩
  have hκ : κ ≠ κ' := ne_of_gt lt
  refine ⟨sure_of fun g e run => ?_, ?_⟩
  · obtain ⟨b, -, h⟩ := twice_ends zeroTwo_valid hκ ho he hv hv hM hM' g run
    exact ⟨(ends κ κ' M M' hκ hM hM' g e run).1, h.no_forgery zeroTwo_valid hM⟩
  have h1 : chance (twice κ' v M' κ π ent v M who none) (fun e => e.Passed ∧ ¬ e.Consented) = 1 := sure_of fun g e run => by
    refine ⟨(ends κ κ' M M' hκ hM hM' g e run).1, fun ⟨τ, hs, u, _, hu⟩ => ?_⟩
    obtain ⟨b, hb, h⟩ := twice_ends zeroTwo_valid hκ ho he hv hv hM hM' g run
    have sv : Serves e.a e.s e.F κ' := by
      obtain ⟨m, hm⟩ := zeroTwo_valid.some_honest e.F.who.injective
      obtain ⟨_, _, -, -, e1, -⟩ := h.out
      refine ⟨m, hm, keyOf v, keyAt g e.a κ' π (keyOf v), tabAt g e.a κ π ent, ?_, ?_⟩
      · rw [h.was.other κ' hκ.symm, hb.proc _ hm]; rfl
      · rw [e1, key_zero zeroTwo_valid rfl ho]
        show zeroTwo.str (PK.of e.a (keyAt g e.a κ π (keyOf v))) _ = _
        rw [key_zero zeroTwo_valid rfl ho]; rfl
    have : τ = κ' := by
      have h1 : τ.val ≤ κ'.val := served_le (Option.mem_def.1 hs) sv
      have h2 : κ'.val < κ.val := lt
      have h3 : κ.val < 2 := κ.isLt
      exact Fin.ext (by omega)
    subst this
    have hf : zeroTwo.f = 8 := design_f (U := 2) (K := 1) (pre := []) (first := fun _ => 0)
    have hN : zeroTwo.N = 25 := rfl
    obtain ⟨l, hl⟩ := card_pos.1 (lt_of_lt_of_le (by rw [hf, hN]; norm_num) hu)
    obtain ⟨-, hl, h3⟩ := mem_filter.1 hl
    rw [h.was.other τ hκ.symm, hb.proc l hl, h.block] at h3
    exact ne (vote_eq h3).2
  have h2 := hr zeroTwo zeroTwo_fit (twice κ' v M' κ π ent v M who none) _ _ twice_hash twice_other
  rw [h1] at h2
  have := zeroTwo_loss
  linarith

/-! ## The record of votes -/
theorem record_run (hG : G.Valid) (same : Bytes → Bytes → Prop) (hκ : κ ≠ κ') (ho : Outline π) (he : π.Entries entries)
    (hv : (entries v).isSome) (hv' : (entries v').isSome) (hM : G.view M = G.global κ v) (hM' : G.view M' = G.global κ' v') :
    chance (twice κ' v' M' κ π entries v M who bad) (fun e =>
      (∃ pk pk', G.N - 2 * G.f ≤ #(e.s.finalizers e.a pk M) ∧ G.N - 2 * G.f ≤ #(e.s.finalizers e.a pk' M')) ∧
      (e.s.OneVote same ↔ M = M' ∨ ¬ same M M' ∧ ¬ same M' M)) = 1 := by
  obtain ⟨⟨n, w1⟩, hv⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨⟨n', w1'⟩, hv'⟩ := Option.isSome_iff_exists.1 hv'
  refine sure_of fun g e run => ?_
  obtain ⟨b, hb, h⟩ := twice_ends hG hκ ho he hv hv' hM hM' g run
  have p' : ∀ l ∉ G.C, e.s.proc κ' l = P7 g e.a κ' π entries v' M' l := fun l hl => by
    rw [h.was.other κ' hκ.symm, hb.proc l hl]
  have all : ∀ τ u X, G.view X = G.global τ u → (∀ l ∉ G.C, e.s.proc τ l = P7 g e.a τ π entries u X l) →
      G.N - 2 * G.f ≤ #(e.s.finalizers e.a (pkAt g e.a τ π u) X) := fun τ u X hX hp => by
    refine le_trans ?_ (card_le_card (s := G.Cᶜ) fun l hl => ?_)
    · rw [card_honest hG]; omega
    · have hl := mem_compl.1 hl
      simp only [State.finalizers, mem_filter, mem_univ, true_and]
      exact ⟨hl, τ, u, keyAt g e.a τ π (keyOf u), hX.symm, by rw [hp l hl]; rfl, rfl,
        by rw [hp l hl]; exact update_self (f := fun _ => none) ..⟩
  have two : ∀ l ∉ G.C, ∀ τ u X, (e.s.proc τ l).v3 u = some X → X = M ∨ X = M' := fun l hl τ u X c => by
    by_cases c1 : τ = κ
    · rw [c1, h.was.proc l hl] at c; exact .inl (vote_eq c).2
    by_cases c2 : τ = κ'
    · rw [c2, p' l hl] at c; exact .inr (vote_eq c).2
    rw [h.was.other τ c1, hb.other τ c2] at c
    cases c
  refine ⟨⟨_, _, all κ v M hM h.was.proc, all κ' v' M' hM' p'⟩, fun once => ?_, fun c l hl τ τ' u u' X X' s c1 c2 => ?_⟩
  · obtain ⟨m, hm⟩ := hG.some_honest e.F.who.injective
    exact or_iff_not_imp_left.2 fun ne => ⟨fun s => ne (once _ hm κ κ' v v' M M' s (h.voted hm) (h.before hκ hb hm)),
      fun s => ne (once _ hm κ' κ v' v M' M s (h.before hκ hb hm) (h.voted hm)).symm⟩
  · rcases two l hl τ u X c1 with rfl | rfl <;> rcases two l hl τ' u' X' c2 with rfl | rfl
    · rfl
    · exact c.resolve_right fun d => d.1 s
    · exact (c.resolve_right fun d => d.2 s).symm
    · rfl
theorem record_kept : RecordKept := by
  refine ⟨fun G hG same κ κ' π entries v v' M M' who bad => record_run hG same, fun N C K pre h4 h128 hC hK => ?_⟩
  intro G M
  have hG : G.Valid := committee_valid h4 h128 hC hK
  have hL : 1 ≤ (rowOf ((N - 1) / 3)).L := hG.2.2.2.2.2.2.2.1
  have hy : 1 ≤ Witness.keptAt N K := by
    unfold Witness.keptAt
    refine (Nat.le_div_iff_mul_le (by omega)).2 ?_
    have : 1 ≤ K * (rowOf ((N - 1) / 3)).L * ((N - 1) / 3 + 1) := Nat.mul_pos (Nat.mul_pos hK hL) (Nat.succ_pos _)
    omega
  obtain ⟨π, ho, hs⟩ := outline_of G hG (show K ≤ keyLots K by unfold keyLots; omega) hy
    (show keyLots K + Witness.keptAt N K ≤ keyLots K + Witness.keptAt N K + 48 by omega)
  let v : Fin G.V := ⟨0, Nat.mul_pos hK hL⟩
  have view : ∀ κ note rest, G.view (M note rest) = G.global κ v := fun κ note rest => by
    show numOf _ - 1 = 0 * _ + 0
    rw [Nat.zero_mul]; rfl
  have r3 : ¬ sameView (M 7 0) (M 8 0) := by unfold sameView; decide
  have r4 : sameView (M 7 0) (M 7 1) := by unfold sameView; decide
  have r5 : M 7 0 ≠ M 7 1 := by decide
  have up : ∀ (A : Adversary G) (E E' : Ending G → Prop), (∀ e, E e ↔ E' e) → chance A E = 1 → chance A E' = 1 :=
    fun A E E' h c => (funext fun e => propext (h e) : E = E') ▸ c
  have ne : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨π, fun u => if u.val = 0 then some (u, 0) else none, v, fun who bad => ⟨?_, ?_⟩⟩
  · exact up _ _ _ (fun e => and_congr_right fun _ => iff_true_right (.inr ⟨r3, fun s => r3 s.symm⟩))
      (record_run hG sameView ne ho (entries_first π hs 0) rfl rfl (view _ 7 0) (view _ 8 0))
  · exact up _ _ _ (fun e => and_congr_right fun _ => iff_false_right fun o => o.elim r5 fun d => d.1 r4)
      (record_run hG sameView ne ho (entries_first π hs 0) rfl rfl (view _ 7 0) (view _ 7 1))
end Freshet.Dealing.Witness.Coordinator
