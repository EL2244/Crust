import Twins.HistoryBothBindings
/-! The event bound, the cell count of a run of TV, and the unfolding theorem for TVBoth, with history formats. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {U : HTy} {S : Sys T} {b : Com T} {Hs : List (HSys T U)} {D D' E D0 : L T} [Nonempty T.V]
theorem alwaysBothH (Z : S.SoundBoth b) (ZH : S.SoundH b Hs) (K : S.Keys D0) (h : Free (S.EvHBoth b Hs) E) :
    S.AlwaysBoth b ((S.plus Hs).AccBoth b) D0 E ∧ S.HistsBoth b Hs D0 E := by
  refine ⟨fun D s1 s2 => ⟨fun u x => (alwaysC Z K (EvHBoth.ev h) D s1 s2).1 u
    (accH_accC Z ZH (K.mono (h.suffix s2) s1) (h.suffix s2) x), (alwaysC Z K (EvHBoth.ev h) D s1 s2).2⟩,
    fun D s1 s2 u x a r W t z y H m c hc => ?_⟩
  have k := K.mono (h.suffix s2) s1
  obtain ⟨o, p, s⟩ := accH_reach Z ZH k (h.suffix s2) x r
  obtain ⟨-, -, -, z', y', g⟩ := seenH_step Z ZH k (h.suffix s2) p s t
  cases y.uniq y'
  obtain ⟨g, w, e⟩ := g H m c hc
  exact ⟨g, w, e, fun D' i j => HSys.tab_fixed (ZH H m).1.toForm (HSys.freeClash (EvHBoth.h (h.suffix j) m)) i e.1⟩
theorem cell_count_hist_both (Z : S.SoundBoth b) (ZH : S.SoundH b Hs) (K : S.Keys D) {k M u Rs r} (a : Len (S.ver S.reg u) k)
    (x : Ends ((S.plus Hs).TVBoth b M u Rs) D r E) (s : D' <:+ E) (f : Free (S.EvHBoth b Hs) D'.tail) :
    S.sizeH Hs D' ≤ S.sizeH Hs D + k + 1 := by
  simp only [TVBoth, plus_ver] at x
  rcases x.of_bind with x | ⟨o, D1, x, y⟩
  · exact (sizeH_suf s).trans ((sizeH_add x.suf (a _ _ _ x)).trans (Nat.le_succ _))
  have e := sizeH_add (S := S) (Hs := Hs) x.suf (a _ _ _ x)
  rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
  · exact (sizeH_suf c).trans (e.trans (Nat.le_succ _))
  rcases suffix_tail c with rfl | c
  · exact e.trans (Nat.le_succ _)
  refine le_trans ?_ (Nat.succ_le_succ e)
  have c1 : ∀ p, S.sizeH Hs (p :: D1) ≤ S.sizeH Hs D1 + 1 := fun p => sizeH_add (List.suffix_cons _ _) le_rfl
  rcases Tight.test (fun t => .bind (visitH_tight Z ZH (K.ends x) (f.suffix c) fun l m =>
    .inl ⟨u, o, ⟨x.ran, t⟩, List.mem_singleton.1 m⟩) fun _ _ => .ret) _ _ y with rfl | ⟨p, a, ⟨rfl, -⟩ | c⟩
  · exact (sizeH_suf s).trans (Nat.le_succ _)
  · exact (sizeH_suf s).trans (c1 p)
  · rcases List.suffix_or_suffix_of_suffix s a with d | d
    · exact (sizeH_suf d).trans (c1 p)
    · rcases suffix_tail d with rfl | d
      exacts [c1 p, absurd (f.suffix d) c]
theorem spentHBoth (Z : S.SoundBoth b) (ZH : S.SoundH b Hs) {k} (W : WorldMemo T) {M q n} (a : W.Cheap S k) (w : W.Bound q n)
    (K : S.Keys D) : S.SpentHBoth b Hs (W.prog (S.plus Hs) b M) D (S.sizeH Hs D + q + n * (k + 1)) := by
  intro r E x D' s f
  induction W generalizing q n D M with
  | stop => cases x; exact (sizeH_suf s).trans (by omega)
  | call c j ih =>
    obtain ⟨b1, w⟩ := w
    cases x with
    | old e x => exact (ih _ (a _) (w _) K x).trans (by omega)
    | @new _ _ v _ _ _ e x =>
      have := ih _ (a _) (w _) (K.ends (P := .call c .ret) (.new e .ret)) x
      have := sizeH_add (S := S) (Hs := Hs) (n := 1) (List.suffix_cons (c, v) D) le_rfl
      omega
  | check u Rs j ih =>
    obtain ⟨b1, w⟩ := w
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b1.ne'
    rw [Nat.succ_mul]
    rcases x.of_bind with x | ⟨o, D1, x, y⟩
    · obtain ⟨_, e, -⟩ := x.of_try; cases e
    obtain ⟨_, -, x⟩ := x.of_try
    rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
    · have := cell_count_hist_both Z ZH K a.1 x c f; omega
    · have := cell_count_hist_both Z ZH K a.1 x List.suffix_rfl
        ((suffix_tail c).elim (fun e => e ▸ f) fun e => (f.suffix e).suffix (List.tail_suffix _))
      have := ih _ (a.2 _) (w _) (K.ends x) y
      simp only [Nat.succ_sub_one] at this
      omega
omit [Nonempty T.V] in
theorem gr_from {X : Node T → Prop} (c : ∀ u a, X u → S.Child D u a → X a) (n : ℕ) {us : List (Node T)} {l : List (Row T)} (x : ∀ u ∈ us, X u)
    (y : ∀ r ∈ l, ∃ a, X a ∧ r.id = a.id ∧ S.tab D a = some r.W) :
    ∀ r ∈ us.foldl (S.grow D n) l, ∃ a, X a ∧ r.id = a.id ∧ S.tab D a = some r.W := by
  induction n generalizing us l with
  | zero =>
    induction us with
    | nil => exact y
    | cons u us ih => exact ih fun u m => x u (List.mem_cons_of_mem _ m)
  | succ n ih =>
    induction us generalizing l with
    | nil => exact y
    | cons u us ih' =>
      refine ih' (fun u m => x u (List.mem_cons_of_mem _ m)) ?_
      have xu := x u List.mem_cons_self
      unfold grow; split
      · rename_i o W _ t
        dsimp only; split_ifs
        exacts [y, List.forall_mem_cons.2 ⟨⟨u, xu, rfl, t⟩, ih (fun a m => c u a xu ⟨W, t, m⟩) y⟩]
      · exact y
/-- light formats, any list of rows on logged calls -/
theorem lk_hist (Z : ∀ H ∈ Hs, H.Sound S ∧ H.ls = none ∧ Free (H.Ev S) D) (c : S.Const (get D)) {l}
    (d : S.Lk (get D) l) : S.HRows Hs (get D) l fun H => H.tab S D := by
  induction l with
  | nil => exact fun _ m => nomatch m
  | cons r l ih =>
    refine List.forall_mem_cons.2 ⟨fun H h x hx => ?_, ih d.2.2⟩
    obtain ⟨⟨⟨_, va⟩, g, -⟩, -⟩ := d
    obtain ⟨Z, l, f⟩ := Z H h
    obtain ⟨out, a, -⟩ := hist_run Z c (fun _ _ => id) va g
    obtain ⟨w, w1, w2, -⟩ := HSys.readout Z f (a x hx) (by simp [HSys.link, l])
    exact ⟨w, w1, w2, fun n => absurd l n⟩
variable [Fintype T.V] {J : Type} [Fintype J] {fam : T.PD → J} {p εf εh : ℝ} {ε : J → ℝ} {t : J → ℕ} {a nJ Q : ℕ}
  {α : Type} {P : P T α} (Z : S.SoundBoth b) (ZH : S.SoundH b Hs) (R : S.RareRows fam p ε t εf a)
  (hJ : ∀ i m U, (b.cand i m U).length ≤ nJ) (e0 : 0 ≤ εh) (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh)
include ZH R hJ e0 RH
theorem eventHBoth_le (f : Free (S.EvHBoth b Hs) D0) (s : S.SpentHBoth b Hs P D0 Q) : pr P D0 (fun E => ¬ Free (S.EvHBoth b Hs) E) ≤
    kapRows p ε t εf a Q + nJ * Q * p + Hs.length * (Q * εh + Q ^ 2 * p / 2) := by
  have u : ∀ l : List (HSys T U), l ⊆ Hs → pr P D0 (fun E => ∃ H ∈ l, ∃ D, D <:+ E ∧ H.size S D ≤ Q ∧ ¬ Free (H.Ev S) D) ≤
      l.length * (Q * εh + Q ^ 2 * p / 2) := fun l m => by
    induction l with
    | nil => rw [pr_zero (by simp)]; simp
    | cons H l ih =>
      have h := m List.mem_cons_self
      simp only [List.exists_mem_cons_iff, List.length_cons]
      refine pr_or.trans ((add_le_add (HSys.budget (ZH H h).1.toForm R.dg e0 (RH H h) P (EvHBoth.h f h) Q)
        (ih fun _ x => m (List.mem_cons_of_mem _ x))).trans_eq (by push_cast; ring))
  refine le_trans (pr_mono fun r E e n => ?_) (pr_or.trans (add_le_add (shows_or (fun _ _ _ => Iff.rfl) (EvHBoth.ev f)
    (fun f => budget_bound R P f Q) (rowAnchor ((dens_nonneg _).trans (R.dg S.zero)) R.ok hJ)) (u Hs fun _ => id)))
  obtain ⟨D, x, y, z⟩ := first_event n
  have q := s r E e D x y
  rcases D with _ | ⟨c, D⟩
  · exact (z trivial).elim
  by_cases i : Free (S.EvBoth b) (c :: D)
  · obtain ⟨H, h, w⟩ := (not_not.1 fun w => z ⟨i.1, w, y⟩ : S.EvHBoth b Hs D c.1 c.2).resolve_left i.2.1
    refine .inr ⟨H, h, _, x, le_trans (List.countP_mono_left fun p _ j => ?_) q, fun g => g.2.1 w⟩
    simp only [decide_eq_true_eq] at j ⊢
    exact j.symm.imp (fun j => by rw [j.2]; simp) fun j => ⟨H, h, j⟩
  · exact .inl ⟨_, x, le_trans (List.countP_mono_left fun p _ j => by simpa using .inl (by simpa using j)) q, i⟩
include Z
/-- **The unfolding theorem**: TVBoth, any of the four twins, history proofs in formats -/
theorem unfolding_hist_both (K : S.Keys D0) (f : Free (S.EvHBoth b Hs) D0) (s : S.SpentHBoth b Hs P D0 Q) :
    pr P D0 (fun E => ¬ (S.AlwaysBoth b ((S.plus Hs).AccBoth b) D0 E ∧ S.HistsBoth b Hs D0 E)) ≤
      kapRows p ε t εf a Q + nJ * Q * p + Hs.length * (Q * εh + Q ^ 2 * p / 2) :=
  (pr_mono fun _ _ _ n f => n (alwaysBothH Z ZH K f)).trans (eventHBoth_le ZH R hJ e0 RH f s)
end LazyTwins.Sys
