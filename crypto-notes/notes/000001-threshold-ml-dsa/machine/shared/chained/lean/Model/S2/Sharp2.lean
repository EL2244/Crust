import Model.S2.Sharp1
namespace E2E.S2.Sx
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
open E2E.S2.Bx hiding rest rest_add rest_mono rest_nn rest_record rest_read rest_meas rest_qry rest_fill rest_step held noted hdw lin hdw_nn lin_nn hdw_add lin_qry lin_add run_le
set_option linter.unusedSectionVars false
variable {K : Kem1} {R : OReg K} {zs : List (Call K)} {cd : Codec} {nk cm : Nat}

noncomputable def hidP (s : ISt K) : BQ K → List (Nat × KCall K)
  | .pair a b i j cx lo hi => [(a, KCall.pair i j cx lo hi), (b, KCall.pair j i cx lo hi)].filter fun y => isBase (s.name y.1)
  | _ => []
theorem rows_nn (t : Tab K) (Ψ : Fam R) (L : List (Nat × KCall K)) : 0 ≤ rows zs t Ψ L :=
  lsum_nonneg fun y _ => lsum_nonneg fun x _ => row_nn t Ψ y.2 x
theorem pair_of {q : BQ K} (ip : S2.isPair q = 1) : ∃ a b i j cx lo hi, q = .pair a b i j cx lo hi := by
  cases q <;> first | exact ⟨_, _, _, _, _, _, _, rfl⟩ | exact (Nat.zero_ne_one ip).elim
section
variable {q : BQ K} {h : BH K} {s : ISt K} {g : Gh K} {k : SB.KS K} {c o : Nat}
theorem pair_facts (H : SB.Full cd h s g k c o) {a b i j cx lo hi} (hf : Fair cd h (.pair a b i j cx lo hi)) :
    ∀ y ∈ [(a, KCall.pair i j cx lo hi), (b, KCall.pair j i cx lo hi)], y.1 < s.names.length ∧ (isVal (s.name y.1) ∨ isBase (s.name y.1)) ∧
      (isBase (s.name y.1) → Owns s (s.name y.1) y.2) := by
  obtain ⟨hij, fa, fb, ca, cb⟩ := hf
  intro y m
  rcases List.mem_cons.1 m with rfl | m
  · exact ⟨H.lt fa, H.shape a _ fa, owns_ct (H.card a _ (.inl ca)).2 rfl⟩
  · cases List.mem_singleton.1 m
    exact ⟨H.lt fb, H.shape b _ fb, owns_ct (H.card b _ (.inr cb)).2 (congrArg some (by
      have : i.val ≠ j.val := fun x => hij (Fin.ext x)
      by_cases l : i < j
      · rw [if_pos l, if_neg (Fin.lt_asymm l)]
      · rw [if_neg l, if_pos (by simp only [Fin.lt_def] at l ⊢; omega)]))⟩
theorem owns_base {n : KN K} {cc : KCall K} (b : isBase n) (o : Owns s n cc) : ∃ e ∈ s.made, e.2.2 = n ∧ ctOf cc = some e.2.1 := by
  cases n <;> first | exact o | exact b.elim
theorem hid_nodup {a b i j cx lo hi} (hf : Fair cd h (.pair a b i j cx lo hi)) : ((hidP s (.pair a b i j cx lo hi)).map (·.2)).Nodup := by
  refine (List.Sublist.map _ List.filter_sublist).nodup (List.nodup_cons.2 ⟨fun m => ?_, List.nodup_cons.2 ⟨nofun, List.nodup_nil⟩⟩)
  have := List.mem_singleton.1 m
  injection this with e1
  exact hf.1 e1
theorem after_pair (H : SB.Full cd h s g k c o) (hf : Fair cd h q) (ip : S2.isPair q = 1) {y : BA K × RS K}
    (hy : (istep cd nk cm (s, k) q).Supp y) : ∀ z ∈ hidP s q, Cons y.2.1 z.2 := by
  intro z hz
  obtain ⟨a, b, i, j, cx, lo, hi, rfl⟩ := pair_of ip
  obtain ⟨m, e⟩ := List.mem_filter.1 hz
  have bz : isBase (s.name z.1) := of_decide_eq_true e
  obtain ⟨u, hu, e3, e4⟩ := owns_base bz ((pair_facts H hf z m).2.2 bz)
  refine ⟨u, (istep_gr hy).2 u hu, e4, e3 ▸ ?_⟩
  obtain ⟨w, hw, rfl⟩ := supp_map hy
  have a₀ := all_supp (boxI_half (cd := cd) s ..) hw
  rcases List.mem_cons.1 m with n | n
  · subst n; exact a₀.1 bz
  · cases List.mem_singleton.1 n; exact a₀.2 bz
theorem cons_held (H : SB.Full cd h s g k c o) {G : Gv K} {r : RS K} (hr : Rel s g k G r) {a : Nat} {cc : KCall K} (ha : a < s.names.length)
    (b : isBase (s.name a)) (ow : Owns s (s.name a) cc) (hc : Cons s cc) : look r.1.ro (.key (jval r.1 a) cc) ≠ none := by
  obtain ⟨u, hu, e3, e4⟩ := owns_base b ow
  obtain ⟨u', hu', e5, w, i, j, cx, lo, hi, d⟩ := hc
  rw [H.inv.uniq u' hu' u hu (Option.some.inj (e5.symm.trans e4)), e3] at d
  have hf : ∀ x, Half g (s.name a) x → (s.name a, x) ∈ g.hid := fun x z => by
    cases e : s.name a <;> rw [e] at z b <;> first | exact z | exact b.elim
  have hin : (s.name a, cc) ∈ g.hid := by
    rcases d with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [y]
    · exact hf _ (H.inv.wf _ x).2.1
    · exact hf _ (H.inv.wf _ x).2.2.1
  obtain ⟨z, hz⟩ := ent_some (s := s) (G := G) hin
  rw [hr.at ha (sec_base b) _ ow, hz]; exact nofun
theorem U_half (H : SB.Full cd h s g k c o) {y : Nat × KCall K} (ha : y.1 < s.names.length) (hs : isVal (s.name y.1) ∨ isBase (s.name y.1))
    (ow : isBase (s.name y.1) → Owns s (s.name y.1) y.2) (hd : ∀ x ∈ valPt (s.name y.1) y.2, Done s x) (Ψ : Fam R) :
    U s g k (fun r => if look r.1.ro (.key (jval r.1 y.1) y.2) = none ∧ Call.key (jval r.1 y.1) y.2 ∈ zs then
      Dx (univ Big) zs (.key (jval r.1 y.1) y.2) Ψ else 0) ≤
      if isBase (s.name y.1) then w256 * Skel.lsum zs (row zs (blk zs R.y0 s) Ψ y.2) else 0 := by
  by_cases b : isBase (s.name y.1)
  · rw [if_pos b]
    have one := U_one (zs := zs) (k := k) H w256_nn (kind_half H.inv ha hs ow hd) (row_nn (zs := zs) (blk zs R.y0 s) Ψ y.2)
    refine Rat.le_trans (U_mono fun G hg r hr => ?_) (Rat.le_trans one (Rat.mul_le_mul_of_nonneg_left (lsum_le fun x _ => ?_) w256_nn))
    · split
      · rename_i m
        have nw : look s.ro (.key (jval r.1 y.1) y.2) = none := by
          rw [hr.val_at (base_not_tree b)]; exact hg.ks _ (name_mem ha) ⟨sec_base b, H.inv.closed (.inl b)⟩ _ (ow b)
        have nb : look (blk zs R.y0 s) (.key (jval r.1 y.1) y.2) = none := blk_none.2 ⟨nw, fun ⟨_, c', e1, e2⟩ => by
          cases Option.some.inj e1
          exact cons_held H hr ha b (ow b) e2 m.1⟩
        unfold row cel
        rw [if_pos (show callOf _ = some y.2 from rfl), if_pos nb]; exact Rat.le_refl
      · exact Rat.le_refl
    · split
      · exact Rat.le_refl
      · exact row_nn ..
  · rw [if_neg b]
    obtain ⟨v, e⟩ := val_cases (hs.resolve_right b)
    refine U_zero fun G hg r hr => if_neg fun z => ?_
    rw [val_at_val hr H.inv e] at z
    exact done_held H.inv hg hr (hd _ (valPt_self e _)) z.1
theorem U_pair (H : SB.Full cd h s g k c o) (hf : Fair cd h q) (ip : S2.isPair q = 1) (hd : ∀ x ∈ need s q, Done s x) (Ψ : Fam R) :
    U s g k (fun r => Skel.lsum (rds r.1 q) fun x => if look r.1.ro x = none ∧ x ∈ zs then Dx (univ Big) zs x Ψ else 0) ≤
      w256 * rows zs (blk zs R.y0 s) Ψ (hidP s q) := by
  obtain ⟨a, b, i, j, cx, lo, hi, rfl⟩ := pair_of ip
  have fa := pair_facts H hf _ List.mem_cons_self
  have fb := pair_facts H hf _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have x := U_half (zs := zs) H fa.1 fa.2.1 fa.2.2 (fun x hx => hd x (List.mem_append_left _ hx)) Ψ
  have y := U_half (zs := zs) H fb.1 fb.2.1 fb.2.2 (fun x hx => hd x (List.mem_append_right _ hx)) Ψ
  simp only [rds, Skel.lsum_cons, Skel.lsum_nil, Rat.add_zero]
  rw [U_add]
  refine Rat.le_trans (add_le' x y) (le_of_eq' ?_)
  unfold rows hidP
  by_cases p : isBase (s.name a) <;> by_cases p' : isBase (s.name b) <;>
    simp only [List.filter, p, p', decide_true, decide_false, if_true, if_false, Skel.lsum_cons, Skel.lsum_nil] <;> grind
end

class Kap where
  κ : Rat
  nn : 0 ≤ κ
variable [Kap]
noncomputable def rest (zs : List (Call K)) (M : Nat) (p l w : Rat) (s : ISt K) (Ψ : Fam R) : Rat :=
  Bx.rest zs M p l w s Ψ + Kap.κ * Dn (univ Big) zs (blk zs R.y0 s) Ψ
section
variable {M : Nat} {p l w : Rat} (p0 : 0 ≤ p) (l0 : 0 ≤ l) (w0 : 0 ≤ w) {s s' : ISt K} {Ψ : Fam R}
theorem rest_add (κ θ : Rat) : rest zs M p l w s Ψ + (κ * Nf (univ Big) zs Ψ + θ * Dn (univ Big) zs s.ro Ψ) = rest zs M p (l + κ) (w + θ) s Ψ := by
  unfold rest; rw [← Bx.rest_add]; grind
theorem rest_mono {l' w' : Rat} (h : l ≤ l') (h' : w ≤ w') : rest zs M p l w s Ψ ≤ rest zs M p l' w' s Ψ :=
  Rat.add_le_add_right.2 (Bx.rest_mono h h')
theorem more {a b d d' n x : Rat} (h : a ≤ b) (hd : d' ≤ d + 4 * n) (e : b + Kap.κ * 4 * n = x) : a + Kap.κ * d' ≤ x + Kap.κ * d := by
  have := Rat.mul_le_mul_of_nonneg_left hd Kap.nn; grind
theorem rest_four (x : Rat) : Bx.rest zs M p (l + x * 4) w s Ψ + Kap.κ * 4 * Nf (univ Big) zs Ψ = Bx.rest zs M p (l + (x + Kap.κ) * 4) w s Ψ := by
  unfold Bx.rest; grind
include p0 l0 w0
theorem rest_nn (s : ISt K) (Ψ : Fam R) : 0 ≤ rest zs M p l w s Ψ := Rat.add_nonneg (Bx.rest_nn p0 l0 w0 s Ψ) (mnn Kap.nn (Dn_nonneg _ _))
theorem rest_record (hn : zs.Nodup) {x : Call K} (ho : own s x = none) :
    Skel.lsum (univ Big) (fun b => rest zs M p l w (record s x b) (cut (fun g => g x) b Ψ)) ≤ rest zs M p l w s Ψ := by
  unfold rest
  simp only [blk_record]
  rw [Skel.lsum_add, Skel.lsum_mul_left]
  exact add_le' (Bx.rest_record p0 l0 w0 hn ho) (Rat.mul_le_mul_of_nonneg_left (Dn_cut full_big hn _ x Ψ) Kap.nn)
theorem rest_read (hn : zs.Nodup) {x : Call K} (ho : own s x = none) : Skel.lsum (univ Big) (fun b => rest zs M p l w s (cut (fun g => g x) b Ψ)) ≤
    rest zs M p (l + (w + p * (M * w384) + Kap.κ) * 4) w s Ψ := by
  unfold rest
  rw [Skel.lsum_add, Skel.lsum_mul_left]
  exact more (Bx.rest_read p0 l0 w0 hn ho) (Dn_read hn _ x) (rest_four _)
theorem rest_meas {β : Type} (I : Ins R β) :
    Skel.lsum I.l (fun o => rest zs M p l w s fun g => R.app (I.M o) (Ψ g)) ≤ rest zs M p l w s Ψ := by
  unfold rest
  rw [Skel.lsum_add, Skel.lsum_mul_left]
  exact add_le' (Bx.rest_meas p0 l0 w0 I) (Rat.mul_le_mul_of_nonneg_left (Dn_meas I _ Ψ) Kap.nn)
theorem rest_qry (hn : zs.Nodup) (u t : Tab K) (h : ∀ x ∈ R.pts, ¬ Unread s x) :
    rest zs M p l w s (fun g => R.orc (Q.over u (Q.over t g)) (Ψ g)) ≤ rest zs M p (l + (w + p * (M * w384) + Kap.κ) * 4) w s Ψ :=
  more (Bx.rest_qry p0 l0 w0 hn u t h) (Dn_qry' hn u _ t) (rest_four _)
theorem rest_fill {L : List (Call K)} (hM : s.opened.length ≤ M) (h : (fillL L s).Supp s') : rest zs M p l w s' Ψ +
    p * Skel.lsum zs (fun x => if x ∈ L ∧ Unread s x then Dx (univ Big) zs x Ψ else 0) ≤ rest zs M p l w s Ψ := by
  have a := Bx.rest_fill (zs := zs) (Ψ := Ψ) p0 l0 w0 hM h
  obtain ⟨t, e, _⟩ := fill_eq h
  have b : blk zs R.y0 s' = blk zs R.y0 s := by rw [e]; rfl
  unfold rest; rw [b]; grind
theorem rest_step (hl : ∀ e ∈ s.link, e.2.2.length = 64) (k : SB.KS K) (q : BQ K) :
    (istep cd nk cm (s, k) q).E (fun y => rest zs M p l w y.2.1 Ψ) ≤ rest zs M p l w s Ψ := by
  unfold rest
  rw [E_add]
  exact add_le' (Bx.rest_step p0 l0 w0 hl k q) (E_le_const _ (mnn Kap.nn (Dn_nonneg _ _)) fun y hy =>
    Rat.mul_le_mul_of_nonneg_left (Dn_mono (blk_dom hy) Ψ) Kap.nn)
theorem rest_pair {g : Gh K} {k : SB.KS K} {h : BH K} {c o : Nat} {q : BQ K} (H : SB.Full cd h s g k c o) (hf : Fair cd h q)
    (ip : S2.isPair q = 1) : (istep cd nk cm (s, k) q).E (fun y => rest zs M p l w y.2.1 Ψ) ≤
      rest zs M p l w s Ψ - Kap.κ * rows zs (blk zs R.y0 s) Ψ (hidP s q) ∧
      0 ≤ rest zs M p l w s Ψ - Kap.κ * rows zs (blk zs R.y0 s) Ψ (hidP s q) := by
  have nd : ((hidP s q).map (·.2)).Nodup := by obtain ⟨a, b, i, j, cx, lo, hi, rfl⟩ := pair_of ip; exact hid_nodup hf
  have a := Bx.rest_step (cd := cd) (nk := nk) (cm := cm) (zs := zs) (M := M) (Ψ := Ψ) p0 l0 w0 (fun e m => (H.inv.link e m).2.2.2.2.1.1) k q
  have b := Rat.mul_le_mul_of_nonneg_left (rows_le (zs := zs) (blk zs R.y0 s) Ψ nd) Kap.nn
  have d := E_le_const (istep cd nk cm (s, k) q) (f := fun y => Kap.κ * Dn (univ Big) zs (blk zs R.y0 y.2.1) Ψ)
    (c := Kap.κ * Dn (univ Big) zs (blk zs R.y0 s) Ψ - Kap.κ * rows zs (blk zs R.y0 s) Ψ (hidP s q)) (by grind) fun y hy => by
      have := Rat.mul_le_mul_of_nonneg_left (part_le (zs := zs) (t := blk zs R.y0 s) (t' := blk zs R.y0 y.2.1) Ψ nd (fun x _ => blk_dom hy x) fun _ hx z hz e w =>
        (blk_none.1 w).2 ⟨hx, z.2, e, after_pair H hf ip hy z hz⟩) Kap.nn
      grind
  have z := Bx.rest_nn (zs := zs) (M := M) p0 l0 w0 s Ψ
  unfold rest
  rw [E_add]
  exact ⟨by grind, by grind⟩
end

section
variable {δ γ e₁ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (h₁ : 0 < e₁) (hn : zs.Nodup) {N M : Nat} {q : BQ K} {f : BA K → TT R}
  {h : BH K} {f' l' w' : Rat} (hf' : 1 ≤ f') (l0 : 0 ≤ l') (w0 : 0 ≤ w') {c₀ o₀ : Nat}
  (IH : ∀ a s g k c o Ψ, SB.Full cd ((q, a) :: h) s g k c o → c ≤ c₀ → o ≤ o₀ → U s g k (FR zs cd nk cm (f a) ((q, a) :: h) Ψ) ≤
    f' * (XI zs cd nk cm (f a) ((q, a) :: h) Ψ (s, k) + rest zs M (1 + e₁⁻¹) l' w' s Ψ)) (hN : c₀ ≤ N) (hM : o₀ ≤ M) (hf : Fair cd h q)
include hK hγ h₁ hn hf' l0 w0 IH hN hM hf
theorem held {e : Rat} (he : 0 < e) {s : ISt K} {g : Gh K} {k : SB.KS K} {c o : Nat} (H : SB.Full cd h s g k c o) (hc : c + q.isCall ≤ c₀)
    (ho : o + q.isOwn ≤ o₀) (hd : ∀ x ∈ need s q, Done s x) (Ψ : Fam R) : U s g k (FR zs cd nk cm (.ask q f) h Ψ) ≤
      (1 + e) ^ (if S2.isPair q = 1 then 2 else q.isCall) * f' * (XL zs cd nk cm q f h Ψ [] s k + rest zs M (1 + e₁⁻¹) (l' + SB.cost γ N M q)
        (w' + (1 + e⁻¹) * (if S2.isPair q = 1 then 2 * w256 else q.isCall * w384)) s Ψ) := by
  have g1 := one_add he
  have p0 := ge0 (one_pw g1 (if S2.isPair q = 1 then 2 else q.isCall))
  have f0 := ge0 hf'
  have a : U s g k (FR zs cd nk cm (.ask q f) h Ψ) ≤ U s g k fun r => (1 + e) ^ (if S2.isPair q = 1 then 2 else q.isCall) *
      (stepF zs cd nk cm q f h Ψ r + (1 + e⁻¹) *
        Skel.lsum (rds r.1 q) fun x => if look r.1.ro x = none ∧ x ∈ zs then Dx (univ Big) zs x Ψ else 0) := U_mono fun G hg r hr =>
    Rat.le_trans (FR_fill hn he) (Rat.mul_le_mul_of_nonneg_right (pw_le g1 (rds_len r.1 q)) (Rat.add_nonneg
      (E_nonneg _ fun _ => (FR_fn _ _ _).nn _) (mnn (cinv he) (lsum_nn _ _ fun x => Dx_nonneg x Ψ))))
  rw [U_smul, U_add, U_smul] at a
  have b := Rat.mul_le_mul_of_nonneg_left (U_hid (zs := zs) H hf hd fun x => Dx_nonneg (uY := univ Big) (zs := zs) x Ψ) (cinv he)
  have st := step_N (nk := nk) (cm := cm) (N := N) (M := M) hK hγ H (F := fun x => FR zs cd nk cm (f x) ((q, x) :: h) Ψ)
    (fun x => FR_fn _ _ _) (X := fun y => f' * (XI zs cd nk cm (f y.1) ((q, y.1) :: h) Ψ y.2 + rest zs M (1 + e₁⁻¹) l' w' y.2.1 Ψ))
    (by omega) (by omega) hf (fun x s' g' k' H' => IH x s' g' k' _ _ Ψ H' hc ho)
    fun y => mnn f0 (Rat.add_nonneg (XI_nonneg ..) (rest_nn (cinv h₁) l0 w0 _ _))
  rw [E_mul_left, E_add, ← XL_nil] at st
  have rs := Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left (c := XL zs cd nk cm q f h Ψ [] s k).2
    (rest_step (cd := cd) (nk := nk) (cm := cm) (zs := zs) (M := M) (Ψ := Ψ) (cinv h₁) l0 w0 (fun e m => (H.inv.link e m).2.2.2.2.1.1) k q)) f0
  have κ0 : 0 ≤ SB.cost γ N M q := Rat.add_nonneg (Rat.add_nonneg (cast_nn _ cA_nn) (cast_nn _ (Rat.add_nonneg cB_nn
    (mnn (by decide) (mnn (cast_nn N hγ) w256_nn))))) (cast_nn _ w256_nn)
  have θ0 : 0 ≤ (1 + e⁻¹) * (if S2.isPair q = 1 then 2 * w256 else q.isCall * w384) := mnn (cinv he) (by
    split
    · exact mnn (by decide) w256_nn
    · exact cast_nn _ w384_nn)
  rw [← Rat.mul_assoc] at b
  refine ar_up (A := SB.cost γ N M q * Nf (univ Big) zs Ψ +
      (1 + e⁻¹) * (if S2.isPair q = 1 then 2 * w256 else q.isCall * w384) * Dn (univ Big) zs s.ro Ψ)
    (Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left ?_ p0)) p0 hf' Rat.le_refl (le_of_eq' (rest_add _ _)) (XL_nonneg _)
    (rest_nn (cinv h₁) l0 w0 _ _) (Rat.add_nonneg (mnn κ0 (Nf_nonneg _)) (mnn θ0 (Dn_nonneg _ _)))
  rw [← Rat.add_assoc]
  exact add_le' (Rat.le_trans st (Rat.add_le_add_right.2 rs)) b
theorem heldP {e : Rat} (he : 0 < e) (hκ : Kap.κ = (1 + e⁻¹) * w256) (ip : S2.isPair q = 1) {s : ISt K} {g : Gh K} {k : SB.KS K} {c o : Nat} (H : SB.Full cd h s g k c o) (hc : c + q.isCall ≤ c₀)
    (ho : o + q.isOwn ≤ o₀) (hd : ∀ x ∈ need s q, Done s x) (Ψ : Fam R) : U s g k (FR zs cd nk cm (.ask q f) h Ψ) ≤
      (1 + e) ^ (if S2.isPair q = 1 then 2 else q.isCall) * f' * (XL zs cd nk cm q f h Ψ [] s k + rest zs M (1 + e₁⁻¹) (l' + SB.cost γ N M q) w' s Ψ) := by
  have g1 := one_add he
  have p0 := ge0 (one_pw g1 (if S2.isPair q = 1 then 2 else q.isCall))
  have f0 := ge0 hf'
  have a : U s g k (FR zs cd nk cm (.ask q f) h Ψ) ≤ U s g k fun r => (1 + e) ^ (if S2.isPair q = 1 then 2 else q.isCall) *
      (stepF zs cd nk cm q f h Ψ r + (1 + e⁻¹) *
        Skel.lsum (rds r.1 q) fun x => if look r.1.ro x = none ∧ x ∈ zs then Dx (univ Big) zs x Ψ else 0) := U_mono fun G hg r hr =>
    Rat.le_trans (FR_fill hn he) (Rat.mul_le_mul_of_nonneg_right (pw_le g1 (rds_len r.1 q)) (Rat.add_nonneg
      (E_nonneg _ fun _ => (FR_fn _ _ _).nn _) (mnn (cinv he) (lsum_nn _ _ fun x => Dx_nonneg x Ψ))))
  rw [U_smul, U_add, U_smul] at a
  have b := Rat.mul_le_mul_of_nonneg_left (U_pair (zs := zs) H hf ip hd Ψ) (cinv he)
  have st := step_N (nk := nk) (cm := cm) (N := N) (M := M) hK hγ H (F := fun x => FR zs cd nk cm (f x) ((q, x) :: h) Ψ)
    (fun x => FR_fn _ _ _) (X := fun y => f' * (XI zs cd nk cm (f y.1) ((q, y.1) :: h) Ψ y.2 + rest zs M (1 + e₁⁻¹) l' w' y.2.1 Ψ))
    (by omega) (by omega) hf (fun x s' g' k' H' => IH x s' g' k' _ _ Ψ H' hc ho)
    fun y => mnn f0 (Rat.add_nonneg (XI_nonneg ..) (rest_nn (cinv h₁) l0 w0 _ _))
  rw [E_mul_left, E_add, ← XL_nil] at st
  have rs := Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left (c := XL zs cd nk cm q f h Ψ [] s k).2
    (rest_pair (nk := nk) (cm := cm) (zs := zs) (M := M) (Ψ := Ψ) (cinv h₁) l0 w0 H hf ip).1) f0
  have κ0 : 0 ≤ SB.cost γ N M q := Rat.add_nonneg (Rat.add_nonneg (cast_nn _ cA_nn) (cast_nn _ (Rat.add_nonneg cB_nn
    (mnn (by decide) (mnn (cast_nn N hγ) w256_nn))))) (cast_nn _ w256_nn)
  have r0 := (rest_pair (nk := nk) (cm := cm) (zs := zs) (M := M) (Ψ := Ψ) (cinv h₁) l0 w0 H hf ip).2
  rw [← Rat.mul_assoc, ← hκ] at b
  have w1 := mnn Kap.nn (rows_nn (zs := zs) (blk zs R.y0 s) Ψ (hidP s q))
  refine ar_up (A := SB.cost γ N M q * Nf (univ Big) zs Ψ + Kap.κ * rows zs (blk zs R.y0 s) Ψ (hidP s q))
    (Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left ?_ p0)) p0 hf' Rat.le_refl ?_ (XL_nonneg _) r0 (Rat.add_nonneg (mnn κ0 (Nf_nonneg _)) w1)
  · rw [← Rat.add_assoc]
    exact add_le' (Rat.le_trans st (Rat.add_le_add_right.2 rs)) b
  · have := rest_add (zs := zs) (M := M) (p := 1 + e₁⁻¹) (l := l') (w := w') (s := s) (Ψ := Ψ) (SB.cost γ N M q) 0
    rw [Rat.add_zero] at this
    grind
end

section
variable {e₁ : Rat} (h₁ : 0 < e₁) (hn : zs.Nodup) {N M : Nat} {q : BQ K} {f : BA K → TT R} {h : BH K} {F L W : Rat} (hF : 1 ≤ F)
  (l0 : 0 ≤ L) (w0 : 0 ≤ W) {c₁ o : Nat} (ho : o ≤ M) (hf : Fair cd h q)
  (HH : ∀ s g k c Ψ, SB.Full cd h s g k c o → c ≤ c₁ → (∀ x ∈ need s q, Done s x) →
    U s g k (FR zs cd nk cm (.ask q f) h Ψ) ≤ F * (XL zs cd nk cm q f h Ψ [] s k + rest zs M (1 + e₁⁻¹) L W s Ψ))
include h₁ hn hF l0 w0 ho hf HH
theorem noted (l : List (Call K)) : ∀ s g k c (Ψ : Fam R), SB.Full cd h s g k c o → c + l.length ≤ c₁ → (∀ x ∈ l, x ∈ need s q) →
    (∀ x ∈ need s q, x ∈ l ∨ Done s x) → U s g k (FR zs cd nk cm (.ask q f) h Ψ) ≤
      (1 + e₁) ^ l.length * F * (XL zs cd nk cm q f h Ψ l s k + rest zs M (1 + e₁⁻¹) (L + l.length * cA N M) W s Ψ) := by
  have g1 := one_add h₁
  have p0 := cinv h₁
  induction l with
  | nil =>
    intro s g k c Ψ H hc _ hd
    have := HH s g k c Ψ H hc fun x hx => (hd x hx).resolve_left (by simp)
    simpa using this
  | cons x l ih =>
    intro s g k c Ψ H hc hs hd
    rw [List.length_cons] at hc ⊢
    have F1 := one_mul2 (one_pw g1 l.length) hF
    have L0 : 0 ≤ L + l.length * cA N M := Rat.add_nonneg l0 (cast_nn _ cA_nn)
    have A0 : (0 : Rat) ≤ cA N M := cA_nn
    have e1 : (1 + e₁) ^ (l.length + 1) * F = (1 + e₁) * ((1 + e₁) ^ l.length * F) := by rw [Rat.pow_succ]; grind
    have e2 : L + ((l.length + 1 : Nat) : Rat) * cA N M = L + l.length * cA N M + cA N M := by
      rw [Rat.natCast_add]; have : ((1 : Nat) : Rat) = 1 := rfl
      rw [this]; grind
    have up : rest zs M (1 + e₁⁻¹) (L + l.length * cA N M) W s Ψ ≤ rest zs M (1 + e₁⁻¹) (L + l.length * cA N M + cA N M) W s Ψ :=
      rest_mono (by grind) Rat.le_refl
    have r0 := rest_nn (zs := zs) (M := M) p0 L0 w0 s Ψ
    have one : 1 * ((1 + e₁) ^ l.length * F) ≤ (1 + e₁) * ((1 + e₁) ^ l.length * F) := Rat.mul_le_mul_of_nonneg_right g1 (ge0 F1)
    rw [e1, e2]
    by_cases z : x ∈ zs
    case neg =>
      exact Rat.le_trans (U_zero fun G _ r hr => FR_out (need_sub H hf hr x (hs x List.mem_cons_self)) z)
        (mnn (mnn (ge0 g1) (ge0 F1)) (Rat.add_nonneg (XL_nonneg _) (Rat.le_trans r0 up)))
    cases ow : own s x with
    | some y =>
      have a := fill_le (nk := nk) (cm := cm) hn H h₁ (.ask q f) h Ψ [x] fun u hu => List.mem_singleton.1 hu ▸ z
      have b : (fillL [x] s).E (fun s' => U s' g k (FR zs cd nk cm (.ask q f) h Ψ)) ≤ (fillL [x] s).E fun s' =>
          (1 + e₁) ^ l.length * F * (XL zs cd nk cm q f h Ψ l s' k + rest zs M (1 + e₁⁻¹) (L + l.length * cA N M) W s' Ψ) :=
        E_mono_supp fun s' hs' => ih s' g k c Ψ (Full_fill H hs') (by omega)
          (fun u hu => by rw [fill_need hs']; exact hs u (List.mem_cons_of_mem _ hu)) fun u hu => by
            rw [fill_need hs'] at hu
            rcases hd u hu with m | m
            · rcases List.mem_cons.1 m with m | m
              · subst m
                refine .inr ⟨fun e => ?_, fill_read hs' _ List.mem_cons_self⟩
                obtain ⟨t, e', _⟩ := fill_eq hs'
                have : own s' u = own s u := by rw [e']; cases u <;> rfl
                rw [this, ow] at e; cases e
              · exact .inl m
            · exact .inr (m.fill hs')
      rw [E_mul_left] at b
      have d := E_fill (fill_mass [x] s) (fun s' => XL zs cd nk cm q f h Ψ l s' k)
        (fun s' => rest zs M (1 + e₁⁻¹) (L + l.length * cA N M) W s' Ψ) r0 fun s' hs' => rest_fill p0 L0 w0 (op_le H ho) hs'
      rw [XL_own l (by rw [ow]; rfl)]
      have S0 := mnn p0 (lsum_nn zs (fun u => u ∈ [x] ∧ Unread s u) fun u => Dx_nonneg (uY := univ Big) (zs := zs) u Ψ)
      have b' := Rat.mul_le_mul_of_nonneg_left b (ge0 g1)
      have t := one_mul2 g1 F1
      have d' := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans d (Rat.add_le_add_left.2 up)) (ge0 t)
      have s1 := Rat.mul_le_mul_of_nonneg_right t S0
      clear ih HH hd hs e1 e2 one up r0 b d
      grind
    | none =>
      by_cases hx : look s.ro x = none
      case neg =>
        rw [XL_held l ow hx]
        have := ih s g k c Ψ H (by omega) (fun u hu => hs u (List.mem_cons_of_mem _ hu)) fun u hu => (hd u hu).elim
          (fun m => (List.mem_cons.1 m).elim (fun e => .inr (e ▸ ⟨fun _ => hx, fun ⟨y, hy, _⟩ => by rw [ow] at hy; cases hy⟩)) .inl) .inr
        exact ar_up (g := 1) (A := 0) (by rw [Rat.one_mul, Rat.add_zero]; exact this) zero_le_one' F1 one
          (by rw [Rat.add_zero]; exact up) (XL_nonneg _) r0 Rat.le_refl
      have a := U_record (k := k) H (FR_fn (zs := zs) (nk := nk) (cm := cm) (.ask q f) h Ψ)
        (F' := fun b => FR zs cd nk cm (.ask q f) h (cut (fun g => g x) b Ψ)) (fun b => FR_fn _ _ _) ow hx fun r hr => le_of_eq' (FR_cut _ hr)
      have b : (Skel.lsum (univ Big) fun b => U (record s x b) g k (FR zs cd nk cm (.ask q f) h (cut (fun g => g x) b Ψ))) ≤
          Skel.lsum (univ Big) fun b => (1 + e₁) ^ l.length * F * (XL zs cd nk cm q f h (cut (fun g => g x) b Ψ) l (record s x b) k +
            rest zs M (1 + e₁⁻¹) (L + l.length * cA N M) W (record s x b) (cut (fun g => g x) b Ψ)) :=
        lsum_le fun b _ => ih _ g k (c + 1) _ (Full_record H hx b) (by omega)
          (fun u hu => by rw [need_record]; exact hs u (List.mem_cons_of_mem _ hu)) fun u hu => by
            rw [need_record] at hu
            exact (hd u hu).elim (fun m => (List.mem_cons.1 m).elim (fun e => .inr (e ▸ done_record ow b)) .inl) fun m => .inr (m.record x b)
      rw [Skel.lsum_mul_left, Skel.lsum_add, ← XL_new l ow hx] at b
      have d := Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left (c := XL zs cd nk cm q f h Ψ (x :: l) s k).2
        (rest_record (M := M) (Ψ := Ψ) p0 L0 w0 hn ow)) (ge0 F1)
      have n0 : 0 ≤ Nf (univ Big) zs Ψ := Nf_nonneg _
      have pr := Rat.mul_le_mul_of_nonneg_right (probe_cA (N := N) H ho) n0
      refine ar_up (g := 1) (A := cA N M * Nf (univ Big) zs Ψ + 0 * Dn (univ Big) zs s.ro Ψ) ?_ zero_le_one' F1 one
        (by rw [rest_add, Rat.add_zero]; exact Rat.le_refl) (XL_nonneg _) r0 (by rw [Rat.zero_mul, Rat.add_zero]; exact mnn A0 n0)
      rw [Rat.one_mul, Rat.zero_mul, Rat.add_zero]
      exact Rat.le_trans a (add_le' (Rat.le_trans b d) pr)
end

end E2E.S2.Sx
