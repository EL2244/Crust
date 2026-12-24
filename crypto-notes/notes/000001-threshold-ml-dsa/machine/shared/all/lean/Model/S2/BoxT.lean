import Model.S2.BoxE
import Model.S2.BoxM
namespace E2E.S2.Bx
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
variable {K : Kem1} {R : OReg K} {zs : List (Call K)} {cd : Codec} {nk cm : Nat}
variable {Ψ : Fam R} {s s' : ISt K} {M : Nat}

theorem own_upd (s : ISt K) (t : Tab K) (l : List Y) (p) : own { s with ro := t, seen := l, priv := p } = own s :=
  funext fun c => by cases c <;> rfl
theorem need_upd (s : ISt K) (t : Tab K) (l : List Y) (p) (q : BQ K) : need { s with ro := t, seen := l, priv := p } q = need s q := by
  cases q <;> rfl
theorem record_eq (s : ISt K) (x : Call K) (b : Big) : ∃ l, record s x b = { s with ro := (x, b) :: s.ro, seen := l, priv := s.priv } := by
  unfold record; split
  · exact ⟨_, rfl⟩
  · exact ⟨s.seen, rfl⟩
theorem record_ro (x : Call K) (b : Big) : (record s x b).ro = (x, b) :: s.ro := by
  obtain ⟨l, e⟩ := record_eq s x b; rw [e]
theorem record_priv (x : Call K) (b : Big) : (record s x b).priv = s.priv := by
  obtain ⟨l, e⟩ := record_eq s x b; rw [e]
theorem record_opened (x : Call K) (b : Big) : (record s x b).opened = s.opened := by
  obtain ⟨l, e⟩ := record_eq s x b; rw [e]
theorem own_record (x : Call K) (b : Big) : own (record s x b) = own s := by
  obtain ⟨l, e⟩ := record_eq s x b; rw [e]; exact own_upd ..
theorem need_record (x : Call K) (b : Big) (q : BQ K) : need (record s x b) q = need s q := by
  obtain ⟨l, e⟩ := record_eq s x b; rw [e]; exact need_upd ..
theorem unread_record (x : Call K) (b : Big) (z : Call K) : Unread (record s x b) z ↔ Unread s z := by
  unfold Unread; rw [own_record, record_priv]
theorem look_more {X Z : Type} [DecidableEq X] {t : Table X Z} {y : X} (h : look t y ≠ none) (x : X) (b : Z) : look ((x, b) :: t) y ≠ none := by
  rw [SB.look_cons]; split
  · exact Option.some_ne_none _
  · exact h
theorem not_unread {x : Call K} (ho : own s x = none) : ¬ Unread s x := fun ⟨_, h, _⟩ => by rw [ho] at h; cases h
theorem done_record {x : Call K} (ho : own s x = none) (b : Big) : Done (record s x b) x :=
  ⟨fun _ => by rw [record_ro, look_self]; exact Option.some_ne_none _, fun u => not_unread ho ((unread_record x b x).1 u)⟩
theorem Done.record {z : Call K} (h : Done s z) (x : Call K) (b : Big) : Done (record s x b) z :=
  ⟨fun o => by rw [own_record] at o; rw [record_ro]; exact look_more (h.1 o) x b, fun u => h.2 ((unread_record x b z).1 u)⟩
theorem valPt_len (n : KN K) (c : KCall K) : (valPt n c).length ≤ 1 := by
  cases n <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
theorem need_len (s : ISt K) (q : BQ K) : (need s q).length ≤ q.isCall := by
  cases q with
  | ro c => exact Nat.le_refl 1
  | derive h c => exact valPt_len _ _
  | check h c n t => exact valPt_len _ _
  | pair a b i j cx lo hi =>
    have h1 := valPt_len (s.name a) (.pair i j cx lo hi); have h2 := valPt_len (s.name b) (.pair j i cx lo hi)
    simp only [need, BQ.isCall, List.length_append]; omega
  | eval h c =>
    simp only [need, BQ.isCall]
    (repeat' split) <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
  | vkey th i w l =>
    simp only [need, BQ.isCall]
    induction l with
    | nil => exact Nat.zero_le _
    | cons x l ih =>
      have := valPt_len (s.name x.2) (.vtag x.1 i th w)
      rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
  | «seal» sk th i w m hs =>
    simp only [need, BQ.isCall]
    split
    · rw [List.length_singleton]; omega
    · exact Nat.zero_le _
  | _ => exact Nat.zero_le _
theorem lazy_more {X Z : Type} [DecidableEq X] {u : List Z} {τ : Table X Z} {x : X} {r : Z × Table X Z} (h : (lazy u τ x).Supp r) :
    look r.2 x ≠ none ∧ ∀ y, look τ y ≠ none → look r.2 y ≠ none := by
  unfold lazy at h; split at h
  · rename_i e; rw [supp_pure h]; exact ⟨by rw [e]; exact Option.some_ne_none _, fun _ a => a⟩
  · obtain ⟨y, _, e⟩ := supp_map h; rw [e]
    exact ⟨by rw [look_self]; exact Option.some_ne_none _, fun _ a => look_more a _ _⟩
theorem fill_some {c : Call K} {y} (e : own s c = some y) (l : List (Call K)) :
    fillL (c :: l) s = (lazy (univ Big) s.priv y).bind fun r => fillL l { s with priv := r.2 } := by rw [fillL, e]
theorem fill_none {c : Call K} (e : own s c = none) (l : List (Call K)) : fillL (c :: l) s = fillL l s := by rw [fillL, e]
theorem fill_eq {l : List (Call K)} (h : (fillL l s).Supp s') : ∃ p, s' = { s with priv := p } ∧ ∀ y, look s.priv y ≠ none → look p y ≠ none := by
  induction l generalizing s with
  | nil => exact ⟨s.priv, supp_pure h, fun _ a => a⟩
  | cons c l ih =>
    cases e : own s c with
    | none => rw [fill_none e] at h; exact ih h
    | some y =>
      rw [fill_some e] at h
      obtain ⟨r, hr, h⟩ := supp_bind h
      obtain ⟨p, e1, e2⟩ := ih h
      exact ⟨p, e1, fun z a => e2 z ((lazy_more hr).2 z a)⟩
theorem fill_own {l : List (Call K)} (h : (fillL l s).Supp s') : own s' = own s := by
  obtain ⟨p, e, _⟩ := fill_eq h; rw [e]; exact own_upd s s.ro s.seen p
theorem fill_unread {l : List (Call K)} (h : (fillL l s).Supp s') {z : Call K} (u : Unread s' z) : Unread s z := by
  obtain ⟨y, a, b⟩ := u
  obtain ⟨p, e, m⟩ := fill_eq h
  refine ⟨y, fill_own h ▸ a, Classical.byContradiction fun c => m y c ?_⟩
  rw [e] at b; exact b
theorem fill_read {l : List (Call K)} (h : (fillL l s).Supp s') : ∀ x ∈ l, ¬ Unread s' x := by
  induction l generalizing s with
  | nil => exact fun _ m => nomatch m
  | cons c l ih =>
    intro x hx
    have o := fill_own h
    cases e : own s c with
    | none =>
      rw [fill_none e] at h
      rcases List.mem_cons.1 hx with rfl | m
      · exact not_unread (o ▸ e)
      · exact ih h x m
    | some y =>
      rw [fill_some e] at h
      obtain ⟨r, hr, h⟩ := supp_bind h
      rcases List.mem_cons.1 hx with rfl | m
      · intro u
        obtain ⟨y', a, b⟩ := fill_unread h u
        have a' : own s x = some y' := own_upd s s.ro s.seen r.2 ▸ a
        rw [e] at a'; cases a'
        exact (lazy_more hr).1 b
      · exact ih h x m
theorem fill_need {l : List (Call K)} (h : (fillL l s).Supp s') (q : BQ K) : need s' q = need s q := by
  obtain ⟨p, e, _⟩ := fill_eq h; rw [e]; exact need_upd s s.ro s.seen p q
theorem fill_ro {l : List (Call K)} (h : (fillL l s).Supp s') : s'.ro = s.ro := by obtain ⟨p, e, _⟩ := fill_eq h; rw [e]
theorem fill_opened {l : List (Call K)} (h : (fillL l s).Supp s') : s'.opened = s.opened := by obtain ⟨p, e, _⟩ := fill_eq h; rw [e]
theorem Done.fill {l : List (Call K)} {z : Call K} (h : Done s z) (hs : (fillL l s).Supp s') : Done s' z :=
  ⟨fun o => by rw [fill_ro hs]; exact h.1 (fill_own hs ▸ o), fun u => h.2 (fill_unread hs u)⟩
theorem fill_mass (l : List (Call K)) (s : ISt K) : (fillL l s).mass = 1 := by
  show (fillL l s).E (fun _ => 1) = 1
  induction l generalizing s with
  | nil => exact E_pure _ _
  | cons c l ih =>
    cases e : own s c with
    | none => rw [fill_none e]; exact ih s
    | some y =>
      rw [fill_some e, E_bind, E_congr _ (g := fun _ => 1) fun r => ih _]
      cases a : look s.priv y with
      | some b => rw [E_lazy_some a]
      | none => rw [E_lazy_none a]; exact mass_unif PF.univ_ne

theorem ite_nn (p : Prop) [Decidable p] : (0 : Rat) ≤ if p then 1 else 0 := by split <;> decide
theorem haz_nn (M : Nat) (s : ISt K) (x : Call K) :
    0 ≤ ((M - s.opened.length : Nat) : Rat) * w384 * (if look s.ro x = none then 1 else 0) :=
  Rat.mul_nonneg (cast_nn _ w384_nn) (ite_nn _)
theorem wgt_nn (M : Nat) (s : ISt K) (x : Call K) : 0 ≤ wgt M s x := Rat.add_nonneg (ite_nn _) (haz_nn M s x)
theorem wgt_le {x : Call K} (h : ¬ Unread s x) : wgt M s x ≤ M * w384 := by
  have a := cast_le (Nat.sub_le M s.opened.length) w384_nn
  have b := cast_nn M w384_nn
  unfold wgt
  rw [if_neg fun c => h c.1, Rat.zero_add]
  split
  · rw [Rat.mul_one]; exact a
  · rw [Rat.mul_zero]; exact b
theorem Pt_nonneg (M : Nat) (s : ISt K) (Ψ : Fam R) : 0 ≤ Pt zs M s Ψ :=
  Skel.lsum_nonneg fun x _ => Rat.mul_nonneg (wgt_nn M s x) (Dx_nonneg x Ψ)
theorem Pt_const (v : R.V) : Pt zs M s (fun _ => v) = 0 := by
  unfold Pt
  rw [Skel.lsum_congr (g := fun _ => 0) fun x _ => by rw [Dx_const, Rat.mul_zero], Skel.lsum_zero]
theorem Pt_meas {β : Type} (I : Ins R β) : Skel.lsum I.l (fun o => Pt zs M s fun g => R.app (I.M o) (Ψ g)) ≤ Pt zs M s Ψ := by
  unfold Pt
  rw [Skel.lsum_comm]
  refine lsum_le fun x _ => ?_
  rw [Skel.lsum_mul_left]
  exact Rat.mul_le_mul_of_nonneg_left (Dx_meas I x) (wgt_nn M s x)
theorem Pt_record {x : Call K} (ho : own s x = none) :
    Skel.lsum (univ Big) (fun b => Pt zs M (record s x b) (cut (fun g => g x) b Ψ)) ≤ Pt zs M s Ψ := by
  unfold Pt
  rw [Skel.lsum_comm]
  refine lsum_le fun z _ => ?_
  by_cases e : z = x
  · subst e
    have z0 : ∀ b, wgt M (record s z b) z = 0 := fun b => by
      unfold wgt
      rw [if_neg fun c => (done_record ho b).2 c.1, if_neg ((done_record ho b).1 ((congrFun (own_record z b) z).trans ho)), Rat.mul_zero, Rat.add_zero]
    rw [Skel.lsum_congr (g := fun _ => 0) fun b _ => by rw [z0 b, Rat.zero_mul], Skel.lsum_zero]
    exact Rat.mul_nonneg (wgt_nn M s z) (Dx_nonneg z Ψ)
  · have z1 : ∀ b, wgt M (record s x b) z = wgt M s z := fun b => by
      unfold wgt
      rw [record_opened, record_ro, look_ne (Ne.symm e), propext (unread_record x b z)]
    rw [Skel.lsum_congr (g := fun b => wgt M s z * Dx (univ Big) zs z (cut (fun g => g x) b Ψ)) fun b _ => by rw [z1 b],
      Skel.lsum_mul_left]
    exact Rat.mul_le_mul_of_nonneg_left (Dx_cut_ne e) (wgt_nn M s z)
theorem ar_w {w W d d' n : Rat} (h : d' ≤ d + n) (hw : 0 ≤ w) (hW : w * n ≤ W) : w * d' ≤ w * d + W := by
  have := Rat.mul_le_mul_of_nonneg_left h hw; grind
theorem Pt_read (hn : zs.Nodup) {x : Call K} (ho : own s x = none) :
    Skel.lsum (univ Big) (fun b => Pt zs M s (cut (fun g => g x) b Ψ)) ≤ Pt zs M s Ψ + M * w384 * (4 * Nf (univ Big) zs Ψ) := by
  have n0 : 0 ≤ 4 * Nf (univ Big) zs Ψ := Rat.mul_nonneg (by decide) (Nf_nonneg Ψ)
  have c0 : 0 ≤ M * w384 * (4 * Nf (univ Big) zs Ψ) := Rat.mul_nonneg (cast_nn M w384_nn) n0
  unfold Pt
  rw [Skel.lsum_comm]
  refine Rat.le_trans (lsum_le (g := fun z => wgt M s z * Dx (univ Big) zs z Ψ +
    if x = z then M * w384 * (4 * Nf (univ Big) zs Ψ) else 0) fun z hz => ?_) ?_
  · rw [Skel.lsum_mul_left]
    by_cases e : x = z
    · subst e
      rw [if_pos rfl]
      exact ar_w (Dx_cut_self hn hz) (wgt_nn M s x) (Rat.mul_le_mul_of_nonneg_right (wgt_le (not_unread ho)) n0)
    · rw [if_neg e, Rat.add_zero]
      exact Rat.mul_le_mul_of_nonneg_left (Dx_cut_ne (Ne.symm e)) (wgt_nn M s z)
  · rw [Skel.lsum_add]
    exact Rat.add_le_add_left.2 (fam_ite_le hn x c0)
theorem Pt_qry (hn : zs.Nodup) (u t : Tab K) (h : ∀ x ∈ R.pts, ¬ Unread s x) :
    Pt zs M s (fun g => R.orc (Q.over u (Q.over t g)) (Ψ g)) ≤ Pt zs M s Ψ + M * w384 * (4 * Nf (univ Big) zs Ψ) := by
  unfold Pt
  refine Rat.le_trans (lsum_le (g := fun z => wgt M s z * Dx (univ Big) zs z Ψ +
    M * w384 * (4 * (tabs (univ Big) R.y0 zs).E fun g => R.nrm (msk z (Ψ g)))) fun z hz => ?_) ?_
  · refine ar_w (Dx_qry hn u t hz) (wgt_nn M s z) ?_
    by_cases e : z ∈ R.pts
    · exact Rat.mul_le_mul_of_nonneg_right (wgt_le (h z e)) (Rat.mul_nonneg (by decide) (E_nonneg _ fun _ => R.nrm_nonneg _))
    · rw [E_congr _ (g := fun _ => 0) fun g => msk_out e (Ψ g), E_zero, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero]
      exact Rat.le_refl
  · rw [Skel.lsum_add, Skel.lsum_mul_left, Skel.lsum_mul_left, ← E_lsum]
    exact Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left (E_mono _ fun g => sum_msk hn (Ψ g)) (by decide)) (cast_nn M w384_nn))
theorem Pt_fill {l : List (Call K)} (hM : s.opened.length ≤ M) (h : (fillL l s).Supp s') :
    Pt zs M s' Ψ + Skel.lsum zs (fun x => if x ∈ l ∧ Unread s x then Dx (univ Big) zs x Ψ else 0) ≤ Pt zs M s Ψ := by
  unfold Pt
  rw [← Skel.lsum_add]
  refine lsum_le fun z _ => ?_
  have d0 : 0 ≤ Dx (univ Big) zs z Ψ := Dx_nonneg z Ψ
  unfold wgt
  rw [fill_ro h, fill_opened h]
  generalize ((M - s.opened.length : Nat) : Rat) * w384 * (if look s.ro z = none then 1 else 0) = B
  generalize Dx (univ Big) zs z Ψ = d at d0 ⊢
  by_cases c : z ∈ l ∧ Unread s z
  · rw [if_pos c, if_neg fun a => fill_read h z c.1 a.1, if_pos ⟨c.2, hM⟩]; grind
  · rw [if_neg c]
    by_cases a : Unread s' z
    · rw [if_pos ⟨a, hM⟩, if_pos ⟨fill_unread h a, hM⟩]; grind
    · rw [if_neg fun b => a b.1]
      split <;> grind
theorem Pt_step (hl : ∀ e ∈ s.link, e.2.2.length = 64) (k : SB.KS K) (q : BQ K) :
    (istep cd nk cm (s, k) q).E (fun y => Pt zs M y.2.1 Ψ) ≤ Pt zs M s Ψ := by
  unfold Pt
  rw [E_lsum _ zs fun x (y : BA K × RS K) => wgt M y.2.1 x * Dx (univ Big) zs x Ψ]
  refine lsum_le fun x _ => ?_
  rw [E_mul_right _ (Dx (univ Big) zs x Ψ) fun y : BA K × RS K => wgt M y.2.1 x]
  exact Rat.mul_le_mul_of_nonneg_right (wgt_step M hl k q x) (Dx_nonneg x Ψ)

end E2E.S2.Bx
