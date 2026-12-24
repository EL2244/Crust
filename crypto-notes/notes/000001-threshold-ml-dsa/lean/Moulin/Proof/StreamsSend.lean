import Moulin.Proof.StreamsLoad
/-! # Mask streams: round 1 -/
noncomputable section
namespace Moulin.Streams
open Classical Common Finset Function
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {n N : ℕ} [Nonempty (Fin N)]

theorem mask_eq {t t' : Ideal n N} {ν ν' : Noise n N} (h1 : ∀ b, (t'.p b).first = (t.p b).first) (h0 : ∀ b, (t'.p b).H = (t.p b).H) (h2 : t'.s.M = t.s.M)
    (h3 : t'.x = t.x) (h4 : t'.s.str = t.s.str) (h5 : t'.seed ν' = t.seed ν) (h6 : ν'.1.2.1 = ν.1.2.1) (h7 : ν'.2 = ν.2) :
    t'.maskOf ν' = t.maskOf ν := funext fun z =>
  if_congr (by simp only [Ideal.Hid, h0, h1, h5]) (by simp only [Ideal.streams, Ideal.unread, Ideal.left, h0, h1, h3, h4, h7]) (by rw [h2, h6])
theorem not_guards_self {p : Record N} (i : Fin N) : i ∉ p.guards i := fun h => by
  have := (mem_filter.1 h).2
  simp [Gate.Guards] at this
section
variable {p : Record N} {i : Fin N} {d : Bits 512} {known : Bits 256} (h : p.sent i = none)
include h
theorem on_send (k e) : (p.send i d known).On k e ↔ p.On k e ∨ k = i ∧ e = d := by
  by_cases c : k = i
  · subst c; simp [Record.On, Record.send, h, eq_comm]
  · simp [Record.On, Record.send, c]
theorem not_on (e) : ¬ p.On i e := fun ⟨k, c⟩ => by rw [h] at c; cases c
theorem shows_send {k} (s : p.Shows k) : (p.send i d known).Shows k := by
  obtain ⟨a, e, b, c⟩ := s
  exact ⟨a, e, (on_send h ..).2 (.inl b), fun j hj => (on_send h ..).2 (.inl (c j hj))⟩
end
theorem card_split {X K : Type} [Fintype X] {P P' : X → Prop} {_ : DecidablePred P} {_ : DecidablePred P'} (S : Finset K) (e : K → X)
    (inj : Injective e) (h₁ : ∀ z, P' z → P z) (h₂ : ∀ k ∈ S, P (e k) ∧ ¬ P' (e k)) : #{z | P' z} + #S ≤ #{z | P z} := by
  rw [← card_image_of_injective S inj, ← card_union_of_disjoint]
  · refine card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, (mem_union.1 hz).elim (fun h => h₁ z (mem_filter.1 h).2) fun h => ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.1 h; exact (h₂ y hy).1
  · refine disjoint_left.2 fun z hz h => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 h; exact (h₂ y hy).2 (mem_filter.1 hz).2
abbrev Draws (N : ℕ) := (Fin N → Bits 256) × (Fin N → Bits 512) × Bits 512
def Ideal.seeds (t : Ideal n N) (a : Fin n) (w : Fin N → Bits 512) (z : Fin n × Fin N) : Bits 512 :=
  if z.1 = a ∧ ¬ (t.p a).Shows z.2 then w z.2 else t.s.ws z
def Ideal.masked (t : Ideal n N) (a : Fin n) (i : Fin N) (d : Bits 512) (known : Bits 256) (u : Draws N) : Bits 512 :=
  ((t.s.T (d, i, t.s.key ((t.p a).send i d known) a i)).filter fun _ => ((t.p a).send i d known).Shows i).elim u.2.2
    (t.seeds a u.2.1 (a, i) + ·)
def Ideal.sentBy (t : Ideal n N) (a : Fin n) (i : Fin N) (d : Bits 512) (known : Bits 256) (u : Draws N) : Ideal n N :=
  { t with p := update t.p a ((t.p a).send i d known)
           s := { t.s with ws := t.seeds a u.2.1, part := update t.s.part (a, i) u.1,
                           c := update t.s.c (a, i) (t.masked a i d known u) } }

theorem couples_send (a : Fin n) (i : Fin N) (d known) :
    Couples 0 (fun ω p => if Clashes (.send a i d known) p then (none, p) else answer ω (.send a i d known) p)
      fun t => if Clashes (.send a i d known) t.p then .pure (none, t) else simulate (.send a i d known) t := by
  refine couples_of fun t G => ?_
  by_cases cl : Clashes (.send a i d known) t.p
  · refine ⟨0, 0, fun V V1 => ?_, fun m r hr => ?_⟩
    · simp only [if_pos cl, mean_pure, after_good G]; exact le_self_add
    · simp only [if_pos cl, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨le_rfl, by rw [add_zero, add_zero]⟩
  simp only [if_neg cl]
  by_cases c : (t.p a).Sends i
  swap
  · refine ⟨0, 0, fun V V1 => ?_, fun m r hr => ?_⟩
    · simp only [simulate, answer, if_neg c, mean_pure, after_good G]; exact le_self_add
    · simp only [simulate, if_neg c, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨le_rfl, by rw [add_zero, add_zero]⟩
  let cut (u : Fin N → Bits 256) : Fin N → Bits 256 := fun k => if i ∈ (t.p a).guards k ∧ k ∈ (t.p a).H then u k else 0
  let T := t.sentBy a i d known
  have es : simulate (.send a i d known) t = (unif (Draws N)).map fun u => (some (t.masked a i d known u, cut u.1), T u) := by
    rw [simulate, if_pos c, Sim.send, PMF.map_comp]; rfl
  have ns := c.2.2
  have pa (u) : (T u).p a = (t.p a).send i d known := update_self ..
  have pb (u) {b} (e : b ≠ a) : (T u).p b = t.p b := update_of_ne e ..
  have fl (u b) : ((T u).p b).first = (t.p b).first ∧ ((T u).p b).loaded = (t.p b).loaded := by
    by_cases e : b = a
    · subst e; rw [pa]; exact ⟨rfl, rfl⟩
    · rw [pb u e]; exact ⟨rfl, rfl⟩
  have pat (u b) : ((T u).p b).H = (t.p b).H ∧ ((T u).p b).size = (t.p b).size := by
    by_cases e : b = a
    · subst e; rw [pa]; exact ⟨rfl, rfl⟩
    · rw [pb u e]; exact ⟨rfl, rfl⟩
  have gd (u b k) : ((T u).p b).guards k = (t.p b).guards k := by simp only [Record.guards, pat]
  have ons (u b k e) : ((T u).p b).On k e ↔ (t.p b).On k e ∨ b = a ∧ k = i ∧ e = d := by
    by_cases q : b = a
    · subst q; rw [pa, on_send ns]; simp
    · rw [pb u q]; simp [q]
  have mine {b k} (o : (t.p b).On k d) : b = a := by_contra fun q => cl ⟨c, b, k, q, o⟩
  have alone (u) : ¬ Clash (T u).p := fun ⟨b, b', k, k', e, ne, o, o'⟩ => by
    rcases (ons ..).1 o with o | ⟨rfl, rfl, rfl⟩ <;> rcases (ons ..).1 o' with o' | ⟨q, -, q'⟩
    exacts [G.alone ⟨b, b', k, k', e, ne, o, o'⟩, ne ((mine (q' ▸ o)).trans q.symm), ne (mine o').symm, ne q.symm]
  have on' (u) : ((T u).p a).On i d := (ons ..).2 (.inr ⟨rfl, rfl, rfl⟩)
  have here (u) : (T u).at d i = some a := Ideal.at_eq (alone u) (on' u)
  have gone : t.at d i = none := t.at_none.2 fun b o => not_on ns d (mine o ▸ o)
  have ats (u) {e k} (q : ¬ (k = i ∧ e = d)) : (T u).at e k = t.at e k := Ideal.at_congr fun b => by rw [ons]; simp [q]
  have off {e k b} (h : t.at e k = some b) : (b, k) ≠ (a, i) := fun q => by cases q; exact not_on ns e (Ideal.at_on h)
  have good (u) : (T u).Good := by
    refine ⟨fun b h => ?_, fun b k h => ?_, fun b k h => ?_, fun b h => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, alone u⟩
    · rw [(fl u b).1]; rw [(fl u b).2] at h; exact G.began b h
    · rw [(fl u b).2, (pat u b).1]
      by_cases e : b = a
      · subst e
        by_cases e : k = i
        · subst e; exact ⟨c.1, c.2.1⟩
        · rw [pa, Record.send] at h; exact G.sent b k (by simpa only [update_of_ne e] using h)
      · rw [pb u e] at h; exact G.sent b k h
    · by_cases e : b = a
      · subst e; rw [pa]; exact shows_send ns (G.read b k h)
      · rw [pb u e]; exact G.read b k h
    · rw [(fl u b).1] at h; simp only [Ideal.unread, Ideal.left, (fl u b).1, (pat u b).1]; exact G.all b h
    · rw [(fl u b).1, (pat u b).1]; exact G.own b
    · rw [(fl u b).2, (pat u b).1]; exact G.apart b
    · rw [(fl u b).1, (fl u b).2, Record.places, (pat u b).1, (pat u b).2]; exact G.fixed b
    · rw [(fl u b).1, (pat u b).1, (pat u b).2]; exact G.fit b
  obtain ⟨S, memS⟩ : ∃ S : Finset (Bits 256), ∀ k, k ∈ S ↔ t.s.T (d, i, k) ≠ none :=
    ⟨univ.filter fun k => t.s.T (d, i, k) ≠ none, fun k => by simp only [mem_filter, mem_univ, true_and]⟩
  refine ⟨0, #S, fun V V1 => ?_, fun m r hr => ?_⟩
  swap
  · rw [es, PMF.mem_support_map_iff] at hr
    obtain ⟨u, -, rfl⟩ := hr
    have t1 : (T u).cM = t.cM := by simp only [Ideal.cM, (fl u _).1]; rfl
    have t2 : (T u).cT + #S ≤ t.cT := card_split S (fun k => ((d, i, k) : GateIn N)) (fun k k' h => congrArg (·.2.2) h)
      (fun z h => ⟨h.1, t.at_none.2 fun b o => (T u).at_none.1 h.2 b ((ons ..).2 (.inl o))⟩)
      fun y hy => ⟨⟨(memS y).1 hy, gone⟩, fun h => by have := h.2; rw [here] at this; cases this⟩
    refine ⟨?_, by dsimp only; omega⟩
    show m * t.sM + _ + _ + 2 * (T u).cM + _ ≤ m * t.sM + m.choose 2 + 2 * m + _
    omega
  let gk (ν : Noise n N) : Bits 256 := known + ∑ j ∈ (t.p a).guards i, t.parts ν (d, j, i)
  let Z (u : Draws N) (ν : Noise n N) := V (some (t.masked a i d known u, cut u.1)) ((T u).plus ν) (T u).p
  let of (ν : Noise n N) (c0 : Bits 512) : Draws N := (fun k => ν.1.2.2.2 (d, i, k), fun k => ν.1.1 (a, k), c0)
  have nsh : ¬ (t.p a).Shows i := fun ⟨_, e, o, _⟩ => not_on ns e o
  have other (u ν) {e j} (k) (q : ¬ (j = i ∧ e = d)) : (T u).parts ν (e, j, k) = t.parts ν (e, j, k) := by
    rw [Ideal.parts, Ideal.parts, ats u q]
    rcases h : t.at e j with _ | b
    · rfl
    · exact congrFun (update_of_ne (off h) u.1 t.s.part) k
  have gk' (u ν) : (T u).gk ν a d i = gk ν := by
    rw [Ideal.gk, gd, pa, Record.send]
    simp only [update_self, Option.getD_some]
    refine congrArg _ (sum_congr rfl fun j hj => ?_)
    exact other u ν i fun q => not_guards_self i (q.1 ▸ hj)
  have key (u ν) : (T u).Key ν (d, i, gk ν) := ⟨a, here u, (gk' u ν).symm⟩
  have bad : mean (unif (Noise n N)) (fun ν => ind (¬ ((t.p a).send i d known).Shows i ∧ gk ν ∈ S)) ≤ #S * δ := by
    by_cases s : ((t.p a).send i d known).Shows i
    · exact (mean_le _ fun ν _ => (ind_neg fun h => h.1 s).le).trans zero_le
    · obtain ⟨j, hj, no⟩ := hidden_guard (good 0) (on' 0) (by rwa [pa])
      rw [gd] at hj
      rw [ats 0 fun q => not_guards_self i (q.1 ▸ hj)] at no
      exact (mean_ind_mono _ fun ν _ h => h.2).trans (mean_key t hj no known S)
  refine (mean_le_add_bad _ (g' := fun ν => Z (of ν (ν.1.1 (a, i) + ν.1.2.2.1 (d, i, gk ν))) ν)
    (B := fun ν => ¬ ((t.p a).send i d known).Shows i ∧ gk ν ∈ S) (fun _ => V1 ..) fun ν _ h => le_of_eq ?_).trans
    (add_le_add (le_of_eq ?_) (bad.trans le_add_self))
  · generalize hu : of ν (ν.1.1 (a, i) + ν.1.2.2.1 (d, i, gk ν)) = u
    have u1 : u.1 = fun k => ν.1.2.2.2 (d, i, k) := by rw [← hu]
    have u2 : u.2.1 = fun k => ν.1.1 (a, k) := by rw [← hu]
    have u3 : u.2.2 = ν.1.1 (a, i) + ν.1.2.2.1 (d, i, gk ν) := by rw [← hu]
    have val : t.masked a i d known u = ν.1.1 (a, i) + (t.s.T (d, i, gk ν)).getD (ν.1.2.2.1 (d, i, gk ν)) := by
      rw [Ideal.masked]
      by_cases s : ((t.p a).send i d known).Shows i
      · have : t.s.key ((t.p a).send i d known) a i = gk ν := by
          rw [← gk' u ν, gk_shown (alone u) (by rwa [pa]) (on' u), pa]
          refine congrArg _ (sum_congr rfl fun j hj => ?_)
          exact (congrFun (update_of_ne (fun e => not_guards_self i (by rwa [show j = i from congrArg Prod.snd e] at hj)) ..) _).symm
        rw [this]
        rcases t.s.T (d, i, gk ν) with _ | v
        · exact u3
        · simp [Option.filter, s, Ideal.seeds, nsh, u2]
      · have : t.s.T (d, i, gk ν) = none := by
          by_contra k; exact h ⟨s, (memS _).2 k⟩
        rw [this, Option.getD_none, ← u3]
        rcases t.s.T (d, i, t.s.key ((t.p a).send i d known) a i) with _ | v <;> simp [Option.filter, s]
    have sd : (T u).seed ν = t.seed ν := funext fun ⟨b, k⟩ => by
      by_cases e : b = a
      · subst e
        by_cases s : (t.p b).Shows k
        · simp only [Ideal.seed, pa, if_pos s, if_pos (shows_send ns s)]; exact if_neg fun h => h.2 s
        · simp only [Ideal.seed, if_neg s]
          split_ifs
          · exact (if_pos ⟨rfl, s⟩).trans (congrFun u2 k)
          · rfl
      · exact if_congr (by rw [pb u e]) (if_neg fun h => e h.1) rfl
    have pt : (T u).parts ν = t.parts ν := funext fun ⟨e, j, k⟩ => by
      by_cases c : j = i ∧ e = d
      · obtain ⟨rfl, rfl⟩ := c
        rw [Ideal.parts, Ideal.parts, here, gone]
        exact (congrFun (update_self (a, j) u.1 t.s.part) k).trans (congrFun u1 k)
      · exact other u ν k c
    have nk (k) : ¬ t.Key ν (d, i, k) := fun ⟨_, h, _⟩ => by rw [gone] at h; cases h
    have sai : t.seed ν (a, i) = ν.1.1 (a, i) := if_neg nsh
    have gt : (T u).gateOf ν = t.gateOf ν := funext fun ⟨e, j, k⟩ => by
      by_cases c : j = i ∧ e = d
      · obtain ⟨rfl, rfl⟩ := c
        rw [Ideal.gateOf, Ideal.gateOf, if_neg (nk k)]
        split_ifs with c
        · obtain ⟨b, hb, e2⟩ := c
          rw [here] at hb; cases hb
          replace e2 : k = gk ν := e2.trans (gk' u ν)
          subst e2
          rw [here, Option.elim_some, sd, sai]
          have : (T u).s.c (a, j) = t.masked a j e known u := update_self (a, j) _ t.s.c
          exact (congrArg (· - _) (this.trans val)).trans (add_sub_cancel_left ..)
        · rfl
      · have s {b} (hb : t.at e j = some b) : ((T u).p b).sent j = (t.p b).sent j := by
          by_cases q : b = a
          · rw [q, pa]; exact update_of_ne (fun r => off hb (Prod.ext q r)) ..
          · rw [pb u q]
        refine if_congr (exists_congr fun b => ?_) ?_ rfl
        · rw [ats u c]; exact and_congr_right fun h => by simp only [Ideal.gk, s h, pt, gd]
        · rw [ats u c, sd]
          rcases h : t.at e j with _ | b
          · rfl
          · exact congrArg (· - _) (update_of_ne (off h) _ t.s.c)
    have pl : (T u).plus ν = t.plus ν :=
      Prod.ext sd (Prod.ext (mask_eq (fun b => (fl u b).1) (fun b => (pat u b).1) rfl rfl rfl sd rfl rfl) (Prod.ext gt pt))
    simp only [answer, if_pos c, Z, pl, val]
    congr 3
    · show t.seed ν (a, i) + t.gateOf ν (d, i, gk ν) = _
      rw [sai, Ideal.gateOf, if_neg (nk _)]
    · funext k
      exact if_congr Iff.rfl ((by show t.parts ν (d, i, k) = _; rw [Ideal.parts, gone]; rfl : _ = _).trans (congrFun u1 k).symm) rfl
  rw [es, mean_map]
  simp only [after_good (good _)]
  change _ = mean (unif (Draws N)) fun u => mean (unif (Noise n N)) (Z u)
  trans mean (unif (Bits 512)) fun c0 => mean (unif (Noise n N)) fun ν => Z (of ν c0) ν
  · rw [lGate.resample (fun ν (_ : Unit) => (d, i, gk ν)) (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun _ => True]
    trans mean (unif (Unit → Bits 512)) fun v => mean (unif (Noise n N)) fun ν => Z (of ν (ν.1.1 (a, i) + v ())) ν
    · refine congrArg (mean _) (funext fun v => congrArg (mean _) (funext fun ν => ?_))
      have at' := patch_at (g := lGate.get ν) (e := fun _ : Unit => (d, i, gk ν)) (fun _ _ _ => rfl) (S := fun _ => True) v (k := ()) trivial
      show Z (of ν (ν.1.1 (a, i) + patch (lGate.get ν) (fun _ : Unit => (d, i, gk ν)) (fun _ => True) v (d, i, gk ν))) _ = _
      rw [at']
      refine congrArg (V _ · _) (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun z => ?_) rfl)))
      by_cases k : (T (of ν (ν.1.1 (a, i) + v ()))).Key ν z
      · exact (if_pos k).trans (if_pos k).symm
      · refine (if_neg k).trans ((congrArg _ ?_).trans (if_neg k).symm)
        exact patch_off v fun _ _ e => k (e ▸ key _ ν)
    rw [mean_fun_unit fun v => mean (unif (Noise n N)) fun ν => Z (of ν (ν.1.1 (a, i) + v)) ν, mean_comm, mean_comm (unif (Bits 512))]
    exact congrArg (mean _) (funext fun ν => mean_unif_equiv (Equiv.addLeft (ν.1.1 (a, i))) fun c0 => Z (of ν c0) ν)
  rw [mean_unif_prod]
  simp only [mean_unif_prod (α := Fin N → Bits 512)]
  trans mean (unif (Bits 512)) fun c0 => mean (unif (Fin N → Bits 256)) fun pr => mean (unif (Fin N → Bits 512)) fun w =>
    mean (unif (Noise n N)) (Z (pr, w, c0))
  swap
  · rw [mean_comm]; exact congrArg (mean _) (funext fun pr => mean_comm ..)
  refine congrArg (mean _) (funext fun c0 => ?_)
  have inj1 : Injective fun k => ((d, i, k) : PartIn N) := fun _ _ h => congrArg (·.2.2) h
  rw [lPart.resample (fun _ k => (d, i, k)) (fun _ => inj1) (fun _ _ => rfl) fun _ => True]
  refine congrArg (mean _) (funext fun pr => ?_)
  trans mean (unif (Noise n N)) fun ν => Z (pr, fun k => ν.1.1 (a, k), c0) ν
  · refine congrArg (mean _) (funext fun ν => ?_)
    have : of (lPart.set ν (patch (lPart.get ν) (fun k => (d, i, k)) (fun _ => True) pr)) c0 = (pr, fun k => ν.1.1 (a, k), c0) :=
      Prod.ext (funext fun k => patch_at inj1 pr trivial) rfl
    rw [this]
    have pt : (T (pr, fun k => ν.1.1 (a, k), c0)).parts (lPart.set ν (patch (lPart.get ν) (fun k => (d, i, k)) (fun _ => True) pr)) =
        (T (pr, fun k => ν.1.1 (a, k), c0)).parts ν := funext fun z => by
      rw [Ideal.parts, Ideal.parts]
      rcases k : (T (pr, fun k => ν.1.1 (a, k), c0)).at z.1 z.2.1 with _ | b
      · exact patch_off (e := fun k => ((d, i, k) : PartIn N)) pr fun _ _ e => by subst e; rw [here] at k; cases k
      · rfl
    refine congrArg (V _ · _) (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun z => ?_) pt)))
    exact if_congr (by simp only [Ideal.Key, Ideal.gk, pt]) rfl rfl
  have inj2 : Injective fun k => ((a, k) : Fin n × Fin N) := fun _ _ h => congrArg Prod.snd h
  rw [lSeed.resample (fun _ k => (a, k)) (fun _ => inj2) (fun _ _ => rfl) fun k => ((t.p a).send i d known).Shows k]
  refine congrArg (mean _) (funext fun w => congrArg (mean _) (funext fun ν => ?_))
  generalize hν : lSeed.set ν (patch (lSeed.get ν) (fun k => (a, k)) (fun k => ((t.p a).send i d known).Shows k) w) = ν'
  have n1 (k) (s : ((t.p a).send i d known).Shows k) : ν'.1.1 (a, k) = w k := by rw [← hν]; exact patch_at inj2 w s
  have n2 (z : Fin n × Fin N) (s : ¬ (z.1 = a ∧ ((t.p a).send i d known).Shows z.2)) : ν'.1.1 z = ν.1.1 z := by
    rw [← hν]; exact patch_off w fun k hk e => s (by subst e; exact ⟨rfl, hk⟩)
  have n3 : ν'.1.2 = ν.1.2 ∧ ν'.2 = ν.2 := by rw [← hν]; exact ⟨rfl, rfl⟩
  have ms : t.masked a i d known (pr, fun k => ν'.1.1 (a, k), c0) = t.masked a i d known (pr, w, c0) := by
    by_cases s : ((t.p a).send i d known).Shows i
    · simp only [Ideal.masked, Ideal.seeds, n1 i s]
    · simp only [Ideal.masked]
      rcases t.s.T (d, i, t.s.key ((t.p a).send i d known) a i) with _ | v <;> simp [Option.filter, s]
  have sd : (T (pr, fun k => ν'.1.1 (a, k), c0)).seed ν' = (T (pr, w, c0)).seed ν := funext fun ⟨b, k⟩ => by
    by_cases e : b = a
    · subst e
      by_cases s : ((t.p b).send i d known).Shows k
      · simp only [Ideal.seed, pa, if_pos s]
        exact if_congr Iff.rfl (n1 k s) rfl
      · simp only [Ideal.seed, pa, if_neg s]; exact n2 _ fun h => s h.2
    · exact if_congr (by rw [pb _ e, pb _ e]) ((if_neg fun h => e h.1).trans (if_neg fun h => e h.1).symm) (n2 _ fun h => e h.1)
  have pt : (T (pr, fun k => ν'.1.1 (a, k), c0)).parts ν' = (T (pr, w, c0)).parts ν := funext fun z => by
    rw [Ideal.parts, Ideal.parts, n3.1]; rfl
  simp only [Z, ms]
  refine congrArg (V _ · _) (Prod.ext sd (Prod.ext (mask_eq (fun _ => rfl) (fun _ => rfl) rfl rfl rfl sd (by rw [n3.1]) n3.2)
    (Prod.ext (funext fun z => ?_) pt)))
  refine if_congr (by simp only [Ideal.Key, Ideal.gk, pt]; rfl) ?_ (by rw [n3.1]; rfl)
  rw [sd]; simp only [T, Ideal.sentBy, ms]
end Moulin.Streams
