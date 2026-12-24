import Moulin.Proof.StreamsGate
/-! # Mask streams: the calls under the label mask -/
noncomputable section
namespace Moulin.Streams
open Classical Common Finset Function
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {n N : ℕ} [Nonempty (Fin N)]

/-- The coins with given honest streams. -/
def Ideal.plusS (t : Ideal n N) (ν : Noise n N) (S : Fin n → Fin N → Digits) : Coins n N :=
  (t.seed ν, fun x => if t.Hid ν x then (((t.p x.1).first.getD 0).1 x.2.1, S x.1 x.2.1) else (t.s.M x).getD (ν.1.2.1 x),
    t.gateOf ν, t.parts ν)
/-- The state after the stream of `i` is read as `s`. -/
def Ideal.withStr (t : Ideal n N) (a : Fin n) (i : Fin N) (s : Digits) : Ideal n N :=
  { t with s := { t.s with str := update t.s.str a (update (t.s.str a) i (some s)) } }
def Ideal.withM (t : Ideal n N) (M : MaskIn n N → Option Mask) : Ideal n N := { t with s := { t.s with M := M } }
section
variable {t : Ideal n N} {a : Fin n} {i : Fin N}
theorem unread_withStr (s : Digits) : (t.withStr a i s).unread a = (t.unread a).erase i := by
  ext k; by_cases e : k = i <;> simp [Ideal.unread, Ideal.withStr, e]
theorem left_withStr (hi : i ∈ (t.p a).H) (h : t.s.str a i = none) (s : Digits) : (t.withStr a i s).left a = t.left a - s := by
  have : ∑ k ∈ (t.p a).H, (update (t.s.str a) i (some s) k).getD 0 = ∑ k ∈ (t.p a).H, (t.s.str a k).getD 0 + s := by
    rw [← add_sum_erase _ _ hi, ← add_sum_erase (t.p a).H _ hi, update_self, h, Option.getD_some, Option.getD_none, zero_add, add_comm]
    exact congrArg (· + s) (sum_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)])
  simp only [Ideal.left, Ideal.withStr, update_self, this]; abel
theorem streams_other {b : Fin n} (e : b ≠ a) (s : Digits) (ν) : (t.withStr a i s).streams ν b = t.streams ν b := by
  simp only [Ideal.streams, Ideal.unread, Ideal.left, Ideal.withStr, update_of_ne e]
theorem good_withStr (G : t.Good) (sh : (t.p a).Shows i) (s : Digits)
    (h : (t.withStr a i s).unread a = ∅ → (t.withStr a i s).left a = 0) : (t.withStr a i s).Good := by
  refine ⟨G.1, G.2, fun b k hk => ?_, fun b hb => ?_, G.5, G.6, G.7, G.8, G.9⟩
  · by_cases e : b = a
    · subst e
      by_cases e : k = i
      · subst e; exact sh
      · exact G.read b k (by simpa only [Ideal.withStr, update_self, update_of_ne e] using hk)
    · exact G.read b k (by simpa only [Ideal.withStr, update_of_ne e] using hk)
  · by_cases e : b = a
    · subst e; exact h
    · simpa only [Ideal.unread, Ideal.left, Ideal.withStr, update_of_ne e] using G.all b hb
theorem Ideal.Good.first (G : t.Good) (sh : (t.p a).Shows i) : (t.p a).first.isSome := by
  obtain ⟨-, d, ⟨k, e⟩, -⟩ := sh; exact G.began a (G.sent a i (by rw [e]; rfl)).2
end

theorem couples_mask (x : MaskIn n N) : Couples 1 (fun ω p => answer ω (.mask x) p) (simulate (.mask x)) := by
  refine couples_of fun t G => ?_
  obtain ⟨a, i, w⟩ := x
  by_cases c : (t.p a).Shows i ∧ w = t.s.ws (a, i)
  · have hid (ν) : t.Hid ν (a, i, w) := ⟨c.1.1, G.first c.1, c.2.trans (if_pos c.1).symm⟩
    have e : simulate (.mask (a, i, w)) t = ((t.s.str a i).elim (if ∀ j ∈ (t.p a).H.erase i, (t.s.str a j).isSome then
        .pure (((t.p a).first.getD 0).2 - (t.sum a).getD 0 - ∑ j ∈ (t.p a).H.erase i, (t.s.str a j).getD 0) else unif Digits) .pure).map
        fun s => ((((t.p a).first.getD 0).1 i, s), t.withStr a i s) := by
      simp only [simulate, Sim.mask, if_pos c, PMF.map_comp]; rfl
    refine ⟨0, 0, fun V V1 => le_trans (le_of_eq ?_) le_self_add, fun m r hr => ?_⟩
    swap
    · rw [e, PMF.mem_support_map_iff] at hr
      obtain ⟨s, -, rfl⟩ := hr
      refine ⟨?_, by show m + t.cT + 0 ≤ _; omega⟩
      show m * t.sM + m.choose 2 + 2 * m + 2 * t.cM + 0 ≤ _
      rw [choose_two]; nlinarith
    have lhs : (t.avg fun ω => V (answer ω (.mask (a, i, w)) t.p).1 ω (answer ω (.mask (a, i, w)) t.p).2) =
        mean (unif (Noise n N)) fun ν => V (((t.p a).first.getD 0).1 i, t.streams ν a i) (t.plus ν) t.p :=
      congrArg (mean _) (funext fun ν => by simp only [answer, Ideal.plus, Ideal.maskOf, if_pos (hid ν)])
    rw [lhs, e, mean_map]
    rcases hs : t.s.str a i with _ | s
    · have iu : i ∈ t.unread a := mem_filter.2 ⟨c.1.1, hs⟩
      rw [Option.elim_none]
      split_ifs with last
      · have un : t.unread a = {i} := eq_singleton_iff_unique_mem.2 ⟨iu, fun k hk => by
          by_contra ne
          have := last k (mem_erase.2 ⟨ne, (mem_filter.1 hk).1⟩)
          rw [(mem_filter.1 hk).2] at this; cases this⟩
        have op : (t.p a).Opened := G.opened (G.first c.1) fun j hj => by
          by_cases e : j = i
          · exact e ▸ c.1
          · exact G.read a j (last j (mem_erase.2 ⟨e, hj⟩))
        have val : ((t.p a).first.getD 0).2 - (t.sum a).getD 0 - ∑ j ∈ (t.p a).H.erase i, (t.s.str a j).getD 0 = t.left a := by
          rw [Ideal.sum, if_pos op, Ideal.left, ← add_sum_erase (t.p a).H (fun j => (t.s.str a j).getD 0) c.1.1, hs]; simp
        rw [mean_pure, val, after_good (good_withStr G c.1 _ fun _ => by rw [left_withStr c.1.1 hs, sub_self])]
        refine congrArg (mean _) (funext fun ν => ?_)
        have st : (t.withStr a i (t.left a)).streams ν = t.streams ν := funext fun b => by
          by_cases e : b = a
          · subst e
            funext k
            rw [Ideal.streams, Ideal.streams, unread_withStr, un, erase_singleton]
            by_cases e : k = i
            · subst e; rw [fill_single]; simp [fill, Ideal.withStr]
            · simp [fill, Ideal.withStr, e]
          · exact streams_other e ..
        have : t.streams ν a i = t.left a := by rw [Ideal.streams, un, fill_single]
        rw [this]
        exact congrArg (V _ · t.p) (congrArg (t.plusS ν) st.symm)
      · push Not at last
        obtain ⟨j, hj, nj⟩ := last
        have ne : ((t.unread a).erase i).Nonempty :=
          ⟨j, mem_erase.2 ⟨ne_of_mem_erase hj, mem_filter.2 ⟨mem_of_mem_erase hj, by simpa using nj⟩⟩⟩
        have good (s) : (t.withStr a i s).Good := good_withStr G c.1 s fun h => by
          rw [unread_withStr] at h; exact absurd h ne.ne_empty
        simp only [after_good (good _), Ideal.avg]
        let F (ν : Noise n N) (g : Fin N → Digits) := V (((t.p a).first.getD 0).1 i, g i) (t.plusS ν (update (t.streams ν) a g)) t.p
        rw [(lStr a).redraw]
        trans mean (unif (Noise n N)) fun ν => mean (unif Digits) fun s => mean (unif (Fin N → Digits)) fun u =>
          F ν (fill ((t.unread a).erase i) (t.left a - s) (update (t.s.str a) i (some s)) u)
        · refine congrArg (mean _) (funext fun ν => ?_)
          rw [← mean_fill iu ne]
          refine congrArg (mean _) (funext fun u => ?_)
          have : t.streams ((lStr a).set ν u) = update (t.streams ν) a (fill (t.unread a) (t.left a) (t.s.str a) u) :=
            funext fun b => by by_cases e : b = a <;> simp [Ideal.streams, lStr, e]
          show V (_, t.streams ((lStr a).set ν u) a i) (t.plusS ν (t.streams ((lStr a).set ν u))) _ = _
          rw [this, update_self]
        rw [mean_comm]
        refine congrArg (mean _) (funext fun s => ?_)
        rw [(lStr a).redraw fun ν => V _ ((t.withStr a i s).plus ν) _]
        refine congrArg (mean _) (funext fun ν => congrArg (mean _) (funext fun u => ?_))
        have : (t.withStr a i s).streams ((lStr a).set ν u) = update (t.streams ν) a
            (fill ((t.unread a).erase i) (t.left a - s) (update (t.s.str a) i (some s)) u) := funext fun b => by
          by_cases e : b = a
          · subst e
            rw [update_self, Ideal.streams, unread_withStr, left_withStr c.1.1 hs]
            simp only [Ideal.withStr, lStr, update_self]
          · rw [streams_other e, update_of_ne e]; simp only [Ideal.streams, lStr, update_of_ne e]
        show V _ _ _ = V _ (t.plusS ν ((t.withStr a i s).streams ((lStr a).set ν u))) _
        rw [this]
        refine congrArg (fun z => V (_, z) _ t.p) ?_
        simp [fill]
    · have : t.withStr a i s = t := by rw [Ideal.withStr, ← hs, update_eq_self, update_eq_self]
      rw [Option.elim_some, mean_pure, this, after_good G]
      refine congrArg (mean _) (funext fun ν => ?_)
      have : i ∉ t.unread a := fun h => by rw [(mem_filter.1 h).2] at hs; cases hs
      rw [Ideal.streams, fill, if_neg this, hs]; rfl
  have e : simulate (.mask (a, i, w)) t = (lookup t.s.M (a, i, w)).map fun r => (r.1, t.withM r.2) := by
    simp only [simulate, Sim.mask, if_neg c, PMF.map_comp]; rfl
  let B : Finset (Bits 512) := if i ∈ (t.p a).H then (t.p a).first.elim ∅ fun f => {f.1 i} else
    (t.p a).loaded.elim (({x | t.s.M x ≠ none} : Finset _).image fun x => ((t.s.M x).getD 0).1) fun l => {l.2 i}
  let h : ℕ := if i ∈ (t.p a).H ∧ (t.p a).first.isSome then 1 else 0
  have good (v : Mask) (hv : v.1 ∉ B) : (t.withM (update t.s.M (a, i, w) (some v))).Good := by
    have at' {y u} (hu : u ∈ update t.s.M (a, i, w) (some v) y) : (y = (a, i, w) ∧ u = v) ∨ u ∈ t.s.M y := by
      by_cases e : y = (a, i, w)
      · subst e; rw [update_self] at hu; exact .inl ⟨rfl, (Option.some.inj hu).symm⟩
      · rw [update_of_ne e] at hu; exact .inr hu
    refine ⟨G.1, G.2, G.3, G.4, fun b k hk f hf y u hu => ?_, fun b k hk l y y' u hu u' hu' e => ?_, fun b l hl => ?_, G.8, G.9⟩
    · rcases at' hu with ⟨e, rfl⟩ | o
      · cases e
        have hf : (t.p a).first = some f := hf
        have hk : i ∈ (t.p a).H := hk
        simpa [B, hk, hf] using hv
      · exact G.own b k hk f hf y u o
    · have l : (t.p b).loaded = none := l
      have new {y u} (o : u ∈ t.s.M y) (hb : b = a) (hk' : k = i) : u.1 ≠ v.1 := fun ee => hv (by
        subst hb hk'
        simp only [B, if_neg (show k ∉ (t.p b).H from hk)]
        rw [show (t.p b).loaded = none from l, Option.elim_none]
        have o : t.s.M y = some u := o
        rw [mem_image]
        exact ⟨y, by simp [o], by rw [o]; exact ee⟩)
      rcases at' hu with ⟨e1, rfl⟩ | o <;> rcases at' hu' with ⟨e2, rfl⟩ | o'
      · rfl
      · cases e1; exact absurd e.symm (new o' rfl rfl)
      · cases e2; exact absurd e (new o rfl rfl)
      · exact G.apart b k hk l y y' u o u' o' e
    · obtain ⟨h1, f, h2, h3⟩ := G.fixed b l hl
      refine ⟨h1, f, h2, fun k hk y u hu e => ?_⟩
      rcases at' hu with ⟨e1, rfl⟩ | o
      · cases e1
        have hl : (t.p a).loaded = some l := hl
        have hk : i ∉ (t.p a).H := hk
        exact absurd e (by simpa [B, hk, hl] using hv)
      · exact h3 k hk y u o e
  refine ⟨h + #B, 0, fun V V1 => ?_, fun m r hr => ?_⟩
  · have hit : mean (unif (Noise n N)) (fun ν => ind (t.Hid ν (a, i, w))) ≤ (h : ℝ≥0∞) * ε := by
      by_cases o : (i ∈ (t.p a).H ∧ (t.p a).first.isSome) ∧ ¬ (t.p a).Shows i
      · rw [(lSeed.at (a, i)).redraw]
        refine mean_le _ fun ν _ => le_trans (mean_ind_mono _ fun v _ k => ?_) ((mean_mem {w}).trans_eq ?_)
        · refine mem_singleton.2 (k.2.2.trans ?_).symm
          simp only [Ideal.seed, if_neg o.2, Lens.at, lSeed, update_self]
        · simp only [h, if_pos o.1, card_singleton, ε]
      · refine (mean_le _ fun ν _ => (ind_neg fun k => o ⟨⟨k.1, k.2.1⟩, fun s => c ⟨s, k.2.2.trans (if_pos s)⟩⟩).le).trans zero_le
    refine (mean_le_add_bad _ (g' := fun ν => V ((t.s.M (a, i, w)).getD (ν.1.2.1 (a, i, w))) (t.plus ν) t.p)
      (B := fun ν => t.Hid ν (a, i, w)) (fun _ => V1 ..) fun ν _ h => le_of_eq ?_).trans ?_
    · simp only [answer, Ideal.plus, Ideal.maskOf, if_neg h]
    rw [Nat.cast_add, add_mul, Nat.cast_zero, zero_mul, add_zero, add_comm (_ * ε), ← add_assoc]
    refine add_le_add ?_ hit
    rw [e, mean_map, lookup]
    rcases hT : t.s.M (a, i, w) with _ | v
    · rw [Option.elim_none, mean_map, (lMask.at (a, i, w)).redraw, mean_comm]
      refine (mean_le_add_bad _ (B := fun v : Mask => v.1 ∈ B) (fun _ => mean_le_one _ fun _ => V1 ..) fun v _ hv =>
        le_of_eq ?_).trans (add_le_add le_rfl ?_)
      · rw [after_good (good v hv)]
        refine congrArg _ (funext fun ν => ?_)
        have : t.plus ((lMask.at (a, i, w)).set ν v) = (t.withM (update t.s.M (a, i, w) (some v))).plus ν := by
          refine Prod.ext rfl (Prod.ext (funext fun z => ?_) rfl)
          refine if_congr Iff.rfl rfl ?_
          by_cases c : z = (a, i, w)
          · subst c; simp only [hT, Lens.at, lMask, Ideal.withM, update_self, Option.getD_none, Option.getD_some]
          · simp only [Lens.at, lMask, Ideal.withM, update_of_ne c]
        rw [this]; simp only [Lens.at, lMask, update_self, Option.getD_none]; rfl
      · rw [mean_unif_prod]; simp only [mean_const]; exact mean_mem B
    · rw [Option.elim_some, mean_pure, show t.withM t.s.M = t from rfl, after_good G]; exact le_self_add
  · rw [e, PMF.mem_support_map_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    refine ⟨?_, by show m + t.cT + 0 ≤ _; omega⟩
    have two : (t.withM u.2).sM ≤ t.sM + 1 ∧ (t.withM u.2).cM ≤ t.cM + if (t.p a).first = none then 1 else 0 := by
      rw [lookup] at hu
      rcases hT : t.s.M (a, i, w) with _ | v <;> rw [hT] at hu
      · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
        constructor
        · have := card_update_le t.s.M (a, i, w) v fun _ => True
          simp only [and_true, if_true] at this
          unfold Ideal.sM Ideal.withM; convert this
        · unfold Ideal.cM Ideal.withM; dsimp only; convert card_update_le t.s.M (a, i, w) v fun y => (t.p y.1).first = none
      · cases (PMF.mem_support_pure_iff ..).1 hu; exact ⟨le_self_add, le_self_add⟩
    have three : 2 * (if (t.p a).first = none then 1 else 0) + (h + #B) ≤ t.sM + 2 := by
      by_cases hi : i ∈ (t.p a).H
      · rcases hf : (t.p a).first with _ | f <;> simp [h, B, hi, hf]
      · rcases hl : (t.p a).loaded with _ | l <;> simp only [h, B, hi, hl, false_and, if_false, Option.elim]
        · have : #(({x | t.s.M x ≠ none} : Finset _).image fun x => ((t.s.M x).getD 0).1) ≤ t.sM :=
            card_image_le.trans (by unfold Ideal.sM; convert le_rfl)
          split_ifs <;> omega
        · have := G.began a (by rw [hl]; rfl)
          rw [if_neg (Option.isSome_iff_ne_none.1 this)]; simp
    have := Nat.mul_le_mul_left m two.1
    have := two.2
    dsimp only
    rw [choose_two]; nlinarith
end Moulin.Streams
