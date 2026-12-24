import Moulin.Proof.StreamsLink
import Moulin.Proof.Gate
/-! # Mask streams: the calls under the label gate, and the end of loading -/
noncomputable section
namespace Moulin.Streams
open Classical Common Finset Function
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {n N : ℕ} [Nonempty (Fin N)]

theorem Record.On.unique {p : Record N} {i : Fin N} {d d' : Bits 512} (h : p.On i d) (h' : p.On i d') : d = d' := by
  obtain ⟨k, e⟩ := h; obtain ⟨k', e'⟩ := h'; rw [e] at e'; cases e'; rfl
theorem Record.Shows.guard {p : Record N} {i j : Fin N} {d : Bits 512} (h : p.Shows i) (o : p.On i d) (hj : j ∈ p.guards i) :
    p.On j d := by
  obtain ⟨-, d', o', g⟩ := h; exact o'.unique o ▸ g j hj
theorem opened_of_shows {p : Record N} (hH : p.H.Nonempty) (lt : ∀ i ∈ p.H, i.val < p.size) (h : ∀ i ∈ p.H, p.Shows i) :
    p.Opened := by
  obtain ⟨i, hi⟩ := id hH
  obtain ⟨-, d, hd, hg⟩ := h i hi
  refine ⟨hH, d, fun j hj => ?_⟩
  by_cases e : j = i
  · exact e ▸ hd
  by_cases g : Gate.Guards p.size j i
  · exact hg j (mem_filter.2 ⟨hj, g⟩)
  · obtain ⟨-, d', hd', hg'⟩ := h j hj
    exact (hg' i (mem_filter.2 ⟨hi, (Gate.oneGuard _ i j (lt i hi) (lt j hj) fun k => e (Fin.ext k).symm).2 g⟩)).unique hd ▸ hd'
theorem Ideal.Good.opened {t : Ideal n N} (G : t.Good) {a} (f : (t.p a).first.isSome) (h : ∀ i ∈ (t.p a).H, (t.p a).Shows i) :
    (t.p a).Opened := opened_of_shows ((G.fit a).2.1 f) (G.fit a).2.2 h
theorem after_good {α : Type} {V : α → Coins n N → Recs n N → ℝ≥0∞} {a : α} {t : Ideal n N} (G : t.Good) :
    after V (a, t) = t.avg fun ω => V a ω t.p := if_pos G
theorem gk_shown {t : Ideal n N} (G : ¬ Clash t.p) {a d i} (h : (t.p a).Shows i) (o : (t.p a).On i d) (ν) :
    t.gk ν a d i = t.s.key (t.p a) a i :=
  congrArg _ (sum_congr rfl fun _ hj => by rw [Ideal.parts, Ideal.at_eq G (h.guard o hj)]; rfl)
/-- While an honest guard has not sent on the digest, the gate key is uniform. -/
theorem mean_key (t : Ideal n N) {d i j} {U : Finset (Fin N)} (hj : j ∈ U) (no : t.at d j = none) (base : Bits 256) (S : Finset (Bits 256)) :
    mean (unif (Noise n N)) (fun ν => ind (base + ∑ g ∈ U, t.parts ν (d, g, i) ∈ S)) ≤ #S * δ := by
  rw [(lPart.at (d, j, i)).redraw]
  refine mean_le _ fun ν _ => le_of_eq_of_le ?_ ((mean_unif_equiv (Equiv.addLeft (base + ∑ g ∈ U.erase j,
    t.parts ν (d, g, i))) fun x => ind (x ∈ S)).trans_le (mean_mem S))
  refine congrArg _ (funext fun v => ?_)
  rw [← add_sum_erase _ _ hj, Equiv.coe_addLeft]
  dsimp only
  rw [add_assoc, add_comm _ v]
  congr 4
  · simp only [Ideal.parts, no, Option.elim_none, Lens.at, lPart, update_self]
  · refine sum_congr rfl fun g hg => ?_
    simp only [Ideal.parts, Lens.at, lPart]
    rw [update_of_ne fun e => ne_of_mem_erase hg (congrArg (·.2.1) e)]
theorem hidden_guard {t : Ideal n N} (G : t.Good) {a d i} (o : (t.p a).On i d) (h : ¬ (t.p a).Shows i) :
    ∃ j ∈ (t.p a).guards i, t.at d j = none := by
  by_contra c; push Not at c
  obtain ⟨k, e⟩ := id o
  refine h ⟨(G.sent a i (by rw [e]; rfl)).1, d, o, fun j hj => ?_⟩
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (c j hj)
  obtain rfl : b = a := by_contra fun ne => G.alone ⟨b, a, j, i, d, ne, Ideal.at_on hb, o⟩
  exact Ideal.at_on hb
theorem card_update_le {X Y : Type} [Fintype X] [DecidableEq X] (T : X → Option Y) (x : X) (v : Y) (P : X → Prop) :
    #{z | update T x (some v) z ≠ none ∧ P z} ≤ #{z | T z ≠ none ∧ P z} + if P x then 1 else 0 := by
  split_ifs with h
  · refine (card_le_card (t := insert x _) fun z hz => ?_).trans (card_insert_le ..)
    by_cases e : z = x
    · exact mem_insert.2 (.inl e)
    · rw [mem_filter, update_of_ne e] at hz; exact mem_insert_of_mem (mem_filter.2 hz)
  · refine card_le_card fun z hz => ?_
    have e : z ≠ x := fun e => h (e ▸ (mem_filter.1 hz).2.2)
    rw [mem_filter, update_of_ne e] at hz; exact mem_filter.2 hz
theorem choose_two (m : ℕ) : (m + 1).choose 2 = m + m.choose 2 := by rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]

theorem couples_gate (y : GateIn N) : Couples (n := n) 1 (fun ω p => answer ω (.gate y) p) (simulate (.gate y)) := by
  refine couples_of fun t G => ?_
  obtain ⟨d, i, k⟩ := y
  have nat (m : ℕ) : m * t.sM + m.choose 2 + 2 * m + 2 * t.cM + 0 ≤
      (m + 1) * t.sM + (m + 1).choose 2 + 2 * (m + 1) + 2 * t.cM := by rw [choose_two]; nlinarith
  by_cases c : ∃ a, (t.p a).Shows i ∧ (t.p a).On i d ∧ k = t.s.key (t.p a) a i
  · have e : simulate (.gate (d, i, k)) t = .pure (t.s.c (c.choose, i) - t.s.ws (c.choose, i), t) := by
      simp only [simulate, Sim.gate, dif_pos c, PMF.pure_map]
    have c' := c.choose_spec
    generalize c.choose = a at e c'
    clear c; rename' c' => c
    have ea := Ideal.at_eq G.alone c.2.1
    refine ⟨0, 0, fun V V1 => ?_, fun m r hr => ?_⟩
    · rw [e, mean_pure, after_good G]
      refine le_trans (le_of_eq (avg_congr fun ν => ?_)) le_self_add
      have : t.Key ν (d, i, k) := ⟨a, ea, c.2.2.trans (gk_shown G.alone c.1 c.2.1 ν).symm⟩
      simp only [answer, Ideal.plus, Ideal.gateOf, if_pos this, ea, Option.elim_some, Ideal.seed, if_pos c.1]
    · rw [e, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨nat m, by show m + t.cT + 0 ≤ _; omega⟩
  have e : simulate (.gate (d, i, k)) t =
      (lookup t.s.T (d, i, k)).map fun r => (r.1, { t with s := { t.s with T := r.2 } }) := by
    simp only [simulate, Sim.gate, dif_neg c, PMF.map_comp]; rfl
  have good (T) : ({ t with s := { t.s with T := T } } : Ideal n N).Good := ⟨G.1, G.2, G.3, G.4, G.5, G.6, G.7, G.8, G.9⟩
  refine ⟨0, if t.at d i = none then 0 else 1, fun V V1 => ?_, fun m r hr => ?_⟩
  · have hit : mean (unif (Noise n N)) (fun ν => ind (t.Key ν (d, i, k))) ≤
        ((if t.at d i = none then 0 else 1 : ℕ) : ℝ≥0∞) * δ := by
      rcases ea : t.at d i with _ | a
      · exact (mean_le _ fun ν _ => (ind_neg fun ⟨_, h, _⟩ => by rw [ea] at h; cases h).le).trans zero_le
      have o := Ideal.at_on ea
      have one {ν} (h : t.Key ν (d, i, k)) : k = t.gk ν a d i := by obtain ⟨b, hb, h⟩ := h; rw [ea] at hb; cases hb; exact h
      by_cases s : (t.p a).Shows i
      · exact (mean_le _ fun ν _ => (ind_neg fun h => c ⟨a, s, o, (one h).trans (gk_shown G.alone s o ν)⟩).le).trans zero_le
      obtain ⟨j, hj, no⟩ := hidden_guard G o s
      rw [if_neg nofun]
      refine le_trans (mean_ind_mono _ fun ν _ h => ?_) (mean_key (i := i) t hj no (((t.p a).sent i).getD 0).2 {k})
      exact mem_singleton.2 (one h).symm
    refine (mean_le_add_bad _ (g' := fun ν => V ((t.s.T (d, i, k)).getD (ν.1.2.2.1 (d, i, k))) (t.plus ν) t.p)
      (B := fun ν => t.Key ν (d, i, k)) (fun _ => V1 ..) fun ν _ h => le_of_eq ?_).trans
      (add_le_add (le_of_eq ?_) (hit.trans le_add_self))
    · simp only [answer, Ideal.plus, Ideal.gateOf, if_neg h]
    rw [e, mean_map, lookup]
    rcases hT : t.s.T (d, i, k) with _ | v
    · rw [Option.elim_none, mean_map, (lGate.at (d, i, k)).redraw, mean_comm]
      refine congrArg _ (funext fun v => ?_)
      rw [after_good (good _)]
      refine congrArg _ (funext fun ν => ?_)
      have : t.plus ((lGate.at (d, i, k)).set ν v) =
          ({ t with s := { t.s with T := update t.s.T (d, i, k) (some v) } } : Ideal n N).plus ν := by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun z => ?_) rfl))
        refine if_congr Iff.rfl rfl ?_
        by_cases c : z = (d, i, k)
        · subst c; simp only [hT, Lens.at, lGate, update_self, Option.getD_none, Option.getD_some]
        · simp only [Lens.at, lGate, update_of_ne c]
      rw [this]; simp only [Lens.at, lGate, update_self, Option.getD_none]
    · rw [Option.elim_some, mean_pure, after_good (good _)]; rfl
  · rw [e, PMF.mem_support_map_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    refine ⟨nat m, ?_⟩
    have : ({ t with s := { t.s with T := u.2 } } : Ideal n N).cT ≤ t.cT + if t.at d i = none then 1 else 0 := by
      rw [lookup] at hu
      rcases hT : t.s.T (d, i, k) with _ | v <;> rw [hT] at hu
      · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
        unfold Ideal.cT; convert card_update_le t.s.T (d, i, k) v fun y => t.at y.1 y.2.1 = none
      · cases (PMF.mem_support_pure_iff ..).1 hu; exact le_self_add
    dsimp only at this ⊢
    split_ifs at this ⊢ <;> omega

theorem couples_loaded (a : Fin n) (dw) (list : Fin N → Bits 512) :
    Couples 0 (fun ω p => answer ω (.loaded a dw list) p) (simulate (.loaded a dw list)) := by
  refine couples_of fun t G => ?_
  by_cases c : (t.p a).Takes list
  swap
  · refine ⟨0, 0, fun V V1 => ?_, fun m r hr => ?_⟩
    · simp only [simulate, answer, if_neg c, mean_pure, after_good G]; exact le_self_add
    · simp only [simulate, if_neg c, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨le_rfl, by rw [add_zero, add_zero]⟩
  let t' : Ideal n N := { t with p := update t.p a { t.p a with loaded := some (dw, list) }
                                 rest := update t.rest a (t.s.rest (t.p a) a dw list) }
  have f (b) : (t'.p b).first = (t.p b).first ∧ (t'.p b).sent = (t.p b).sent := by
    by_cases e : b = a
    · subst e; simp only [t', update_self, and_self]
    · simp only [t', update_of_ne e, and_self]
  have pat (b) : (t'.p b).H = (t.p b).H ∧ (t'.p b).size = (t.p b).size := by
    by_cases e : b = a
    · subst e; simp only [t', update_self, and_self]
    · simp only [t', update_of_ne e, and_self]
  have gd (b i) : (t'.p b).guards i = (t.p b).guards i := by simp only [Record.guards, pat]
  have ons (b i d) : (t'.p b).On i d ↔ (t.p b).On i d := by simp only [Record.On, (f b).2]
  have sh (b i) : (t'.p b).Shows i ↔ (t.p b).Shows i := by simp only [Record.Shows, ons, gd, (pat b).1]
  have ats (d i) : t'.at d i = t.at d i := Ideal.at_congr (t := t) (t' := t') fun b => ons b i d
  have e : simulate (.loaded a dw list) t = .pure ((), t') := by simp only [simulate, if_pos c, t']
  obtain ⟨l0, fi, hf, own⟩ := id c
  have G' : t'.Good := by
    refine ⟨fun b h => ?_, fun b i h => ?_, fun b i h => (sh b i).2 (G.read b i h), fun b h => ?_, fun b i hi => ?_, fun b j hj h => ?_,
      fun b l hl => ?_, fun b => by rw [(f b).1, (pat b).1, (pat b).2]; exact G.fit b,
      fun ⟨a, b, i, j, d, ne, o, o'⟩ => G.alone ⟨a, b, i, j, d, ne, (ons ..).1 o, (ons ..).1 o'⟩⟩
    · rw [(f b).1]
      by_cases e : b = a
      · subst e; rw [hf]; rfl
      · exact G.began b (by simpa only [t', update_of_ne e] using h)
    · rw [(f b).2] at h
      refine ⟨(pat b).1 ▸ (G.sent b i h).1, ?_⟩
      by_cases e : b = a
      · subst e; simp only [t', update_self]; rfl
      · simpa only [t', update_of_ne e] using (G.sent b i h).2
    · rw [(f b).1] at h; simp only [Ideal.unread, Ideal.left, (f b).1, (pat b).1]; exact G.all b h
    · rw [(f b).1]; exact G.own b i ((pat b).1 ▸ hi)
    · by_cases e : b = a
      · subst e; simp only [t', update_self] at h; cases h
      · exact G.apart b j ((pat b).1 ▸ hj) (by simpa only [t', update_of_ne e] using h)
    · rw [(f b).1]
      by_cases e : b = a
      · subst e
        simp only [t', update_self] at hl ⊢
        cases hl
        refine ⟨fun i hi => by rw [hf]; exact own i hi, fun j => t.s.under b j (list j), rfl, fun j hj w v hv e => ?_⟩
        have ex : ∃ z : Bits 512 × Digits, t.s.M (b, j, z.1) = some (list j, z.2) := ⟨(w, v.2), by rw [show list j = v.1 from e.symm]; exact hv⟩
        show _ = t.s.under b j (list j)
        rw [Sim.under, dif_pos ex]
        exact G.apart b j hj l0 _ _ v hv (list j, ex.choose.2) ex.choose_spec e
      · simp only [t', update_of_ne e] at hl ⊢; exact G.fixed b l hl
  refine ⟨0, 0, fun V V1 => ?_, fun m r hr => ?_⟩
  · rw [e, mean_pure, after_good G']
    refine le_trans (le_of_eq (avg_congr fun ν => ?_)) le_self_add
    have : t'.plus ν = t.plus ν := by
      have s : t'.seed ν = t.seed ν := funext fun z => if_congr (sh ..) rfl rfl
      have pa : t'.parts ν = t.parts ν := funext fun z => by rw [Ideal.parts, Ideal.parts, ats]
      refine Prod.ext s (Prod.ext (funext fun z => ?_) (Prod.ext (funext fun z => ?_) pa))
      · exact if_congr (by simp only [Ideal.Hid, s, (f _).1, (pat _).1])
          (by simp only [Ideal.streams, Ideal.unread, Ideal.left, (f _).1, (pat _).1]; rfl) rfl
      · exact if_congr (by simp only [Ideal.Key, Ideal.gk, pa, ats, gd, (f _).2]) (by rw [s, ats]) rfl
    simp only [answer, if_pos c, this]; rfl
  · rw [e, PMF.mem_support_pure_iff] at hr; subst hr
    simp only [Ideal.cM, Ideal.cT, (f _).1, ats]; exact ⟨le_rfl, by rw [add_zero, add_zero]⟩
end Moulin.Streams
