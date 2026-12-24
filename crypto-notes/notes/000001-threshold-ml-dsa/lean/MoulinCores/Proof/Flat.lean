import MoulinCores.Proof.Flat.Late

/-! # The summed image is drawn first -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {N : Counts} {key : Key}
namespace Flat

/-- The centres of all honest signers sum to `Δ x + o`, up to multiples of `q`. -/
theorem centres_sum (π : Plan p) (h : ∑ j ∈ π.honest, π.split.unit j = 1) (x : Vec 5 ℤ) (m : Vec 5 ℝ) (i) :
    ∑ j ∈ π.honest, (q * (π.split.share x j i).val / 2 ^ 17 : ℝ) + m i = stepSize p.k * x i + π.offset m i + π.wrap x i := by
  have d : ((2 ^ 17 : ℕ) : ℤ) ∣ ∑ j ∈ π.honest, ((π.split.share x j i).val : ℤ) - p.k * x i - (∑ j ∈ π.honest, π.split.base j i).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, Split.share, sum_add_distrib, ← sum_mul, h]
    ring
  rw [Plan.wrap, Int.cast_mul, Int.cast_div (by exact_mod_cast d) (by norm_num), stepSize, Plan.offset, ← sum_div, ← mul_sum]
  push_cast
  ring

theorem last_ratio (ok : p.Ok) (g : Good key.1.2) {s : Seen p} {V : Vault p} {law} (i : Mid.Inv ((s, V), law)) {a j R u}
    (al : s.Allows N (.enter a j R u)) (c : insert j (V.tries a).entered = (V.tries a).plan.honest) :
    RatioLe (.ofReal smoothFactor) (midAnswer key s law (.enter a j R u) V) (flatAnswer key s (.enter a j R u) V) := by
  have vp : (V.tries a).plan = s.plan a := i.plan a
  have ve : (V.tries a).entered = s.entered a := i.entered a
  have st := Seen.plans_of_mem al.1
  obtain ⟨n0, sp⟩ : (V.tries a).noise = 0 ∧ Spread p.dev (law a) #(s.entered a) (centre s V a) :=
    i.pending a st fun e => al.2 (e ▸ al.1)
  obtain ⟨-, hs, h256, one⟩ := i.orderly.sized a _ (Seen.plans_eq st)
  rw [← vp] at hs h256 one
  have c' := c
  let t := V.tries a
  let x := (V.nonces t.plan.nonce).x
  change insert j t.entered = t.plan.honest at c
  change t.plan = _ at vp
  change t.entered = _ at ve
  change t.noise = _ at n0
  change p.sure ≤ #t.plan.honest at hs
  change #t.plan.honest ≤ 256 at h256
  have card : #(s.entered a) + 1 = #t.plan.honest := by rw [← c, ve, card_insert_of_notMem al.2]
  have pos : 0 < #t.plan.honest := by omega
  let o := t.plan.offset (s.moves a + u)
  have r1 : RatioLe slight (conv (law a) (p.noise (t.plan.split.share x j) u))
      ((wide p.dev #t.plan.honest fun l => stepSize p.k * x l + o l).map (· + (t.plan.wrap x, 0))) := by
    have := sp.step ok.dev_ge.1 ok.dev_ge.2 fun l => q * (t.plan.split.share x j l).val / 2 ^ 17 + u l
    rw [card] at this
    rw [noise_eq, ← wide_add_int (by linarith [ok.dev_ge.1]) pos]
    refine (this.mono (ripple_pow_le (by omega))).trans (.of_eq (congrArg _ (funext fun l => ?_)) le_rfl) |>.mono (mul_one _).le
    rw [← centres_sum _ one, ← c, ve, sum_insert al.2]
    simp only [centre, ← vp, Pi.add_apply]
    ring
  let G (w : Vec 6 Fq × Pair) : Vec 6 Fq × Vault p :=
    let d := w.1 + (fun l => (t.dither.modq l - (V.cores (t.plan.block l)).residue l) * 16⁻¹) + R - t.terms
    (d, { V with tries := update V.tries a { t with entered := insert j t.entered, noise := w.2, terms := t.terms + d } })
  have r2 : RatioLe (slight * evenFactor) ((wide p.dev #t.plan.honest fun l => stepSize p.k * x l + o l).map fun y => (image key.1.2 y, y))
      ((smoothed p.k o x).bind fun z => (unif _).bind fun Ω => (given (t.plan.rest z) (image key.1.2 · = Ω)).map (Ω, ·)) := by
    refine ((twoSteps ok hs o x).1.map _).trans ?_
    rw [PMF.map_bind]
    exact .bind_right _ fun z _ => ratioLe_split (rest_even ok hs g z).1
  have e2 : flatAnswer key s (.enter a j R u) V =
      ((smoothed p.k o x).bind fun z => (unif _).bind fun Ω => (given (t.plan.rest z) (image key.1.2 · = Ω)).map (Ω, ·)).map G := by
    refine ext_mean fun φ => ?_
    simp only [flatAnswer, if_pos c', mean_map, mean_bind, mean_bind', mean_pure']
    exact mean_comm _ _ _
  rw [e2]
  simp only [midAnswer, if_pos c']
  refine ((r1.map _).trans (k' := slight * evenFactor) ?_).mono ?_
  · refine (RatioLe.of_eq ?_ le_rfl).trans (r2.map G) |>.mono (one_mul _).le
    rw [PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun y => ?_)
    have im : image key.1.2 (y + (t.plan.wrap x, 0)) = image key.1.2 y := by
      simp only [image, Prod.fst_add, Prod.snd_add, modq_add, modq_wrap, add_zero]
    have n0' : (V.tries a).noise = 0 := n0
    have w : y + (t.plan.wrap x, 0) - ((V.tries a).plan.wrap (V.nonces (V.tries a).plan.nonce).x, 0) = y := add_sub_cancel_right _ _
    simp only [comp_def, G, n0', zero_add, w, im]
    rfl
  · refine le_trans (le_of_eq ?_) (factor_le' (n := 2) (by norm_num))
    ring

/-- The attempts that have started and lack an entry. -/
def pending (s : Seen p) : Set Name := {a | s.plans a ≠ none ∧ s.entered a ≠ (s.plan a).honest}
/-- The last entries that may still come. -/
def left (N : Counts) (u : Mid p) : ℕ := N.tries - u.1.1.tries + (pending u.1.1).ncard
theorem pending_finite {s : Seen p} (o : s.Orderly) : (pending s).Finite := o.finite.subset fun _ h => h.1
theorem quiet_tries {x : Ask p} (h : x.Idle ∨ ∃ a v, x = .verdict a v) (s : Seen p) (r) : (s.note x r).tries = s.tries := by
  cases x with
  | start => rcases h with h | ⟨_, _, h⟩; exacts [h.elim, nomatch h]
  | truth => simp only [Seen.note]; split_ifs <;> rfl
  | _ => rfl

theorem step (ok : p.Ok) (g : Good key.1.2) (x : Ask p) (u : Mid p) (i : u.Inv) :
    mid N key x u = flatMid N key x u ∧ (∀ r ∈ (mid N key x u).support, left N r.2 ≤ left N u) ∨
      RatioLe (.ofReal smoothFactor) (mid N key x u) (flatMid N key x u) ∧ ∀ r ∈ (mid N key x u).support, left N r.2 < left N u := by
  obtain ⟨⟨s, V⟩, law⟩ := u
  by_cases al : s.Allows N x
  swap
  · have e : mid N key x ((s, V), law) = pure (x.refuse, (s, V), law) := if_neg al
    refine .inl ⟨e.trans (if_neg al).symm, fun r hr => ?_⟩
    rw [e] at hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    rfl
  have ef : flatMid N key x ((s, V), law) = (flatAnswer key s x V).map fun r => (r.1, (s.note x r.1, r.2), lawAfter V law x) := if_pos al
  have fin := pending_finite i.orderly
  rw [mid_allowed al, ef]
  simp only [PMF.mem_support_map_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, left]
  rcases x.kinds with h | ⟨a, π, rfl⟩ | ⟨a, j, R, u, rfl⟩
  · obtain ⟨e1, e2, -⟩ := quiet_eqs (key := key) h s law V
    refine .inl ⟨by rw [e1, e2], fun r hr => le_of_eq ?_⟩
    obtain ⟨-, -, k1, k2, -⟩ := quiet h al (e1 ▸ hr)
    simp only [quiet_tries h, pending, Seen.plan, k1, k2]
  · refine .inl ⟨rfl, fun r _ => ?_⟩
    have sub : pending (s.note (.start a π) r.1) ⊆ insert a (pending s) := fun b hb => by
      by_cases c : b = a
      · exact .inl c
      · exact .inr (by simpa [pending, Seen.note, Seen.plan, c] using hb)
    have := (Set.ncard_le_ncard sub (fin.insert a)).trans (Set.ncard_insert_le a _)
    have t : (s.note (.start a π) r.1).tries = s.tries + 1 := rfl
    have := al.2.1
    omega
  · have was : a ∈ pending s := ⟨Seen.plans_of_mem al.1, fun e => al.2 (e ▸ al.1)⟩
    have t (r) : (s.note (.enter a j R u) r).tries = s.tries := rfl
    have other (r b) (c : b ≠ a) (hb : b ∈ pending (s.note (.enter a j R u) r)) : b ∈ pending s := by
      simpa [pending, Seen.note, Seen.plan, c] using hb
    by_cases c : insert j (V.tries a).entered = (V.tries a).plan.honest
    · refine .inr ⟨(last_ratio ok g i al c).map _, fun r _ => ?_⟩
      have sub : pending (s.note (.enter a j R u) r.1) ⊆ pending s \ {a} := fun b hb => by
        have ne : b ≠ a := fun e => hb.2 (by
          rw [show (V.tries a).plan = s.plan a from i.plan a, show (V.tries a).entered = s.entered a from i.entered a] at c
          subst e
          simpa [Seen.note, Seen.plan] using c)
        exact ⟨other _ b ne hb, ne⟩
      have := (Set.ncard_le_ncard sub fin.diff).trans_lt (Set.ncard_diff_singleton_lt_of_mem was fin)
      rw [t]; omega
    · refine .inl ⟨by simp only [midAnswer, if_neg c], fun r _ => ?_⟩
      have sub : pending (s.note (.enter a j R u) r.1) ⊆ pending s := fun b hb => by
        by_cases e : b = a
        · exact e ▸ was
        · exact other _ b e hb
      have := Set.ncard_le_ncard sub fin
      rw [t]; omega
end Flat

theorem stepFlat : StepFlat := by
  intro p N key ok g D
  have one := ruled_eq_mid (N := N) (key := key) ok D
  have two := ratioLe_left (h := mid N key) (h' := flatMid N key) (ENNReal.one_le_ofReal.2 one_le_smoothFactor) Mid.Inv (Flat.left N)
    (fun x u i => ⟨fun r hr => i.keeps ok x hr, Flat.step ok g.1 x u i⟩) D (fun r => ind r.1) _ Mid.inv_start
  have three := lawWith_abs (h := flatMid (p := p) N key) (h' := flat N key) (·.1) (fun x u => by
    simp only [flatMid, carry, flat]
    split_ifs
    · rw [PMF.map_comp]; rfl
    · exact PMF.pure_map _ _) D (({}, {}), fun _ => pure 0)
  have l : Flat.left N (p := p) (({}, {}), fun _ => pure 0) = N.tries := by simp [Flat.left, Flat.pending]
  have a := congrArg (mean · ind) one
  have b := congrArg (mean · fun r => ind r.1) three
  simp only [mean_map] at a b
  rw [l, ← a, b, mean_ind, mean_ind, ← ENNReal.ofReal_pow (zero_le_one.trans one_le_smoothFactor)] at two
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [← mean_ind]; exact mean_ind_ne_top _ _)) two
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (zero_le_one.trans one_le_smoothFactor) _)] at this

end MoulinCores
