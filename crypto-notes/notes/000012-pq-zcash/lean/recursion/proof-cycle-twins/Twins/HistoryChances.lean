import Twins.HistorySettled
/-! The cell count of a run of TV, the event bound and the unfolding theorem with history formats: chances. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {U : HTy} {S : Sys T} {H : HSys T U} {Hs : List (HSys T U)} {D D' E D0 : L T}
theorem _root_.LazyTwins.HSys.chain_has (F : H.Form S) {bs t n b} (a : run (get D) (H.chain S bs) = some t) (e : nth bs n = some b) :
    ∃ v, H.Has D (H.stp n) b v := by
  induction bs generalizing t with
  | nil => cases e
  | cons x bs ih =>
    simp only [HSys.chain, run_bind_some] at a
    obtain ⟨t, a1, -, -, v, a3, -⟩ := a
    unfold nth at e; split_ifs at e with i
    · cases e; exact ⟨v, i ▸ HSys.ask_has F a3⟩
    · exact ih a1 e
/-- λ of an accepted history proof is barred for new record cells -/
theorem lam_barred (F : H.Form S) {c t l z v} (a : run (get D) (H.ver S c) = some t) (e : l ∈ H.link c t)
    (p : S.cls z = .rcd) (g : S.dg v = l.lam) : H.Clash S D z v := by
  simp only [HSys.ver, run_bind_some] at a
  obtain ⟨-, -, t', a, -⟩ := a
  obtain ⟨b, x, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨n, x1, x2⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨w, y, y1, y2⟩ := HSys.chain_has F a x2
  have : H.parse z = none := by
    cases i : H.parse z with
    | none => rfl
    | some y => exact absurd p (F.apart _ _ _ (HSys.enc_parse i))
  exact ⟨_, y1, by simp [HSys.bar, y2, this, p, x1, g]⟩
theorem sizeH_suf (h : D <:+ D') : S.sizeH Hs D ≤ S.sizeH Hs D' := h.sublist.countP_le
theorem sizeH_add (h : D <:+ E) {n} (l : E.length ≤ D.length + n) : S.sizeH Hs E ≤ S.sizeH Hs D + n := by
  obtain ⟨F, rfl⟩ := h
  have := List.countP_le_length (p := fun p : T.C × T.V => decide (S.cls p.1 ≠ .free ∨ ∃ H ∈ Hs, H.parse p.1 ≠ none)) (l := F)
  simp only [sizeH, List.countP_append, List.length_append] at *
  omega
def OneH (S : Sys T) (Hs : List (HSys T U)) (D E : L T) : Prop :=
  E = D ∨ ∃ p, p :: D <:+ E ∧ (E = p :: D ∨ ¬ Free (S.EvH Hs) (p :: D))
theorem OneH.size (o : S.OneH Hs D E) (s : D' <:+ E) (f : Free (S.EvH Hs) D'.tail) : S.sizeH Hs D' ≤ S.sizeH Hs D + 1 := by
  have c1 : ∀ p, S.sizeH Hs (p :: D) ≤ S.sizeH Hs D + 1 := fun p => sizeH_add (List.suffix_cons _ _) le_rfl
  rcases o with rfl | ⟨p, a, rfl | b⟩
  · exact (sizeH_suf s).trans (Nat.le_succ _)
  · exact (sizeH_suf s).trans (c1 p)
  · rcases List.suffix_or_suffix_of_suffix s a with c | c
    · exact (sizeH_suf c).trans (c1 p)
    · rcases suffix_tail c with rfl | c
      exacts [c1 p, absurd (f.suffix c) b]
variable [Nonempty T.V]
theorem visit_oneH (Z : S.Sound) (ZH : ∀ H ∈ Hs, H.Sound S ∧ ∀ R, (S.plus Hs).links H.hid R = []) (k : S.Keys D)
    (h : Free (S.EvH Hs) D) {Rs A ls r}
    (s : ∀ l ∈ ls, (∃ c o, S.Semi D c o ∧ l = S.link c o.2) ∨ ∃ H ∈ Hs, ∃ c t, run (get D) (H.ver S c) = some t ∧ l ∈ H.link c t)
    (x : Ends ((S.plus Hs).visit Rs A ls) D r E) : S.OneH Hs D E := by
  induction A, ls using (S.plus Hs).visit_ind Rs with
  | nil A => rw [visit] at x; cases x; exact .inl rfl
  | cons A l ls ih1 ih2 =>
    obtain ⟨a, s'⟩ := List.forall_mem_cons.1 s
    rw [visit] at x
    split at x
    · cases x; exact .inl rfl
    rename_i R _
    cases e : (S.plus Hs).enc none (.rcd l.id R) with
    | none => simp only [ask, e, Prog.bind] at x; cases x; exact .inl rfl
    | some z =>
      have p := parse_cell k (e := .rcd l.id R) e
      simp only [ask, e, Prog.bind] at x
      cases x with
      | @old _ _ v _ _ _ g x =>
        rcases x.of_test with ⟨-, rfl⟩ | ⟨⟨b, v0⟩, x1⟩
        · exact .inl rfl
        by_cases m : l.lam ∈ A
        · erw [dif_pos m] at x1
          rcases pairs_one Z (EvH.ev h) (get_mem g) (l := S.pairs l.id R) (by simp only [late, p]) x1 with y | ⟨t, x2⟩
          · exact y.imp_right fun ⟨p, a, b⟩ => ⟨p, a, b.imp_right fun n f => n (EvH.ev f)⟩
          refine ih1 R m (fun j q => (List.mem_append.1 q).elim (fun q => ?_) (s' j)) x2
          rcases a with ⟨c, o, a, rfl⟩ | ⟨H, hH, c, o, -, a⟩
          · obtain ⟨W, y, f, rfl, out, n, i⟩ := step Z k (EvH.ev h) a (ask_iff.2 ⟨z, e, g⟩) b v0 t
            rcases List.mem_append.1 q with q | q
            · obtain ⟨y, y1, rfl⟩ := List.mem_map.1 (n ▸ q)
              exact .inl ⟨y, out y, (i y y1).1, rfl⟩
            · obtain ⟨H, hH, q⟩ := List.mem_flatMap.1 q
              obtain ⟨_, -, va, -⟩ := f.valid
              obtain ⟨out, a, b⟩ := hist_run (ZH H hH).1 (k.const h) (fun _ _ => id) va t
              obtain ⟨y, y1, y2⟩ := List.mem_filterMap.1 (b ▸ q)
              exact .inr ⟨H, hH, y, _, a y y1, y2⟩
          · rw [link_id a, (ZH H hH).2] at q; cases q
        · erw [dif_neg m] at x1; exact ih2 s' x1
      | @new _ _ v _ _ _ g x =>
        refine .inr ⟨_, x.suf, ?_⟩
        rcases x.of_test with ⟨-, rfl⟩ | ⟨⟨b, -⟩, -⟩
        · exact .inl rfl
        refine .inr fun F => F.2.1 ?_
        rcases a with ⟨c, o, a, rfl⟩ | ⟨H, hH, c, o, a, a'⟩
        · refine .inl (.inl (.inr (.inl ?_)))
          rw [cls_of_parse p, show S.dg v = _ from b]; exact a.armed k
        · exact .inr ⟨H, hH, .inl (lam_barred (ZH H hH).1.toForm a a' (cls_of_parse p) b)⟩
/-- **The cell count of a run of TV** with history links -/
theorem cell_count_hist (Z : S.Sound) (ZH : ∀ H ∈ Hs, H.Sound S ∧ ∀ R, (S.plus Hs).links H.hid R = []) (K : S.Keys D) {k u Rs r}
    (a : Len (S.ver S.reg u) k) (x : Ends ((S.plus Hs).TV u Rs) D r E)
    (s : D' <:+ E) (f : Free (S.EvH Hs) D'.tail) : S.sizeH Hs D' ≤ S.sizeH Hs D + k + 1 := by
  rw [TV, plus_ver] at x
  rcases x.of_bind with x | ⟨o, D1, x, y⟩
  · exact (sizeH_suf s).trans ((sizeH_add x.suf (a _ _ _ x)).trans (Nat.le_succ _))
  have b := sizeH_add (S := S) (Hs := Hs) x.suf (a _ _ _ x)
  rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
  · exact (sizeH_suf c).trans (b.trans (Nat.le_succ _))
  rcases suffix_tail c with rfl | c
  · exact b.trans (Nat.le_succ _)
  rcases y.of_test with ⟨-, rfl⟩ | ⟨t, y⟩
  · exact (sizeH_suf s).trans (b.trans (Nat.le_succ _))
  exact ((visit_oneH Z ZH (K.ends x) (f.suffix c) (fun l m => .inl ⟨u, o, ⟨x.ran, t⟩, List.mem_singleton.1 m⟩) y).size
    s f).trans (Nat.succ_le_succ b)
/-- validators are run only on objects whose native verifier makes at most k calls -/
def _root_.LazyTwins.World.Cheap (S : Sys T) (k : ℕ) : World T → Prop
  | .stop => True
  | .call _ j => ∀ v, (j v).Cheap S k
  | .check u _ j => Len (S.ver S.reg u) k ∧ ∀ b, (j b).Cheap S k
omit [Nonempty T.V] in
/-- k for one id -/
theorem len_verH {u : Node T} {k} (h : ∀ t, 2 + (S.len u.id + 1) + (((S.qs u.id t).map (·.1)).toFinset.card +
    ((S.qs u.id t).map fun q => q.2.2.length + 1).sum) ≤ k) : Len (S.ver S.reg u) k := by
  refine Len.le (n := 1 + (1 + (S.len u.id + 1 + (k - (2 + (S.len u.id + 1)))))) ?_ (by have := h []; omega)
  refine Len.key.bind fun _ => Len.stm.bind fun _ => .test_bind fun e => (Len.chain.le e.1.le).bind fun o => ?_
  exact Len.le (Len.bind (m := 0) (Len.opns _) fun _ => Len.test_bind fun _ => .ret) (by have := h o.2; omega)
theorem spentH (Z : S.Sound) (ZH : ∀ H ∈ Hs, H.Sound S ∧ ∀ R, (S.plus Hs).links H.hid R = []) {k} (W : World T) {q n}
    (a : W.Cheap S k) (b : W.Bound q n) (K : S.Keys D) :
    S.SpentH Hs (W.prog (S.plus Hs)) D (S.sizeH Hs D + q + n * (k + 1)) := by
  intro r E x D' s f
  induction W generalizing q n D with
  | stop => cases x; exact (sizeH_suf s).trans (by omega)
  | call c j ih =>
    obtain ⟨b1, b⟩ := b
    cases x with
    | old e x => exact (ih _ (a _) (b _) K x).trans (by omega)
    | @new _ _ v _ _ _ e x =>
      have := ih _ (a _) (b _) (K.ends (P := .call c .ret) (.new e .ret)) x
      have := sizeH_add (S := S) (Hs := Hs) (n := 1) (List.suffix_cons (c, v) D) le_rfl
      omega
  | check u Rs j ih =>
    obtain ⟨b1, b⟩ := b
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b1.ne'
    rw [Nat.succ_mul]
    rcases x.of_bind with x | ⟨o, D1, x, y⟩
    · obtain ⟨_, e, -⟩ := x.of_try; cases e
    obtain ⟨_, -, x⟩ := x.of_try
    rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
    · have := cell_count_hist Z ZH K a.1 x c f; omega
    · have := cell_count_hist Z ZH K a.1 x List.suffix_rfl ((suffix_tail c).elim (fun e => e ▸ f) fun e => (f.suffix e).suffix (List.tail_suffix _))
      have := ih _ (a.2 _) (b _) (K.ends x) y
      simp only [Nat.succ_sub_one] at this
      omega
variable [Fintype T.V] {J : Type} [Fintype J] {fam : T.PD → J} {p εf εh : ℝ} {ε : J → ℝ} {t : J → ℕ} {a s Q : ℕ} {α : Type} {P : P T α}
/-- **The event bound** with one more term for each history format -/
theorem eventH_le (R : S.RareRows fam p ε t εf a) (e0 : 0 ≤ εh) (F : ∀ H ∈ Hs, H.Form S ∧ ∀ t b x, dens (H.bad t b x) ≤ εh)
    (f : Free (S.EvH Hs) D0) (b : S.SpentH Hs P D0 Q) :
    pr P D0 (fun E => ¬ Free (S.EvH Hs) E) ≤ kapRows p ε t εf a Q + Hs.length * (Q * εh + Q ^ 2 * p / 2) := by
  have u : ∀ l : List (HSys T U), l ⊆ Hs → pr P D0 (fun E => ∃ H ∈ l, ∃ D, D <:+ E ∧ H.size S D ≤ Q ∧ ¬ Free (H.Ev S) D) ≤
      l.length * (Q * εh + Q ^ 2 * p / 2) := fun l m => by
    induction l with
    | nil => rw [pr_zero (by simp)]; simp
    | cons H l ih =>
      have h := m List.mem_cons_self
      simp only [List.exists_mem_cons_iff, List.length_cons]
      refine pr_or.trans ((add_le_add (HSys.budget (F H h).1 R.dg e0 (F H h).2 P (EvH.h f h) Q)
        (ih fun _ x => m (List.mem_cons_of_mem _ x))).trans_eq (by push_cast; ring))
  refine le_trans (pr_mono fun r E e n => ?_) (pr_or.trans (add_le_add (budget_bound R P (EvH.ev f) Q) (u Hs fun _ => id)))
  obtain ⟨D, x, y, z⟩ := first_event n
  have q := b r E e D x y
  rcases D with _ | ⟨c, D⟩
  · exact (z trivial).elim
  by_cases i : Free S.Ev (c :: D)
  · obtain ⟨H, h, w⟩ := (not_not.1 fun w => z ⟨i.1, w, y⟩ : S.EvH Hs D c.1 c.2).resolve_left i.2.1
    refine .inr ⟨H, h, _, x, le_trans (List.countP_mono_left fun p _ j => ?_) q, fun g => g.2.1 w⟩
    simp only [decide_eq_true_eq] at j ⊢
    exact j.symm.imp (fun j => by rw [j.2]; simp) fun j => ⟨H, h, j⟩
  · exact .inl ⟨_, x, le_trans (List.countP_mono_left fun p _ j => by simpa using .inl (by simpa using j)) q, i⟩
/-- **The unfolding theorem with history proofs in formats**, light or full, any caller -/
theorem unfolding_hist (Z : S.Sound) (R : S.RareRows fam p ε t εf a) (e0 : 0 ≤ εh)
    (ZH : ∀ H ∈ Hs, H.Sound S ∧ ∀ t b x, dens (H.bad t b x) ≤ εh) (hs : ∀ i, s ≤ S.len i + 1)
    (K : S.Keys D0) (f : Free (S.EvH Hs) D0) (b : S.SpentH Hs P D0 Q) :
    pr P D0 (fun E => ¬ S.AlwaysH Hs s D0 E) ≤ kapRows p ε t εf a Q + Hs.length * (Q * εh + Q ^ 2 * p / 2) :=
  (pr_mono fun _ _ _ n f => n (alwaysH Z (fun H h => (ZH H h).1) K f hs)).trans
    (eventH_le R e0 (fun H h => ⟨(ZH H h).1.toForm, (ZH H h).2⟩) f b)
end LazyTwins.Sys
