import Model.AS.PShift
/-! After the first pass of the target. -/
namespace E2E.AS
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog E2E.AD E2E.AD.UB E2E.AL E2E.AB
open E2E.PC (OnSd Pd TieBad sdOf ε η bnd pot E_le bnd_nn pot_nn)
open E2E.PB (Tb lz ex ex_map ex_ret passOf supp_pmap supp_ofD supp_ret)
attribute [local instance] Semiring.natCast
attribute [local irreducible] unifT tab TieBad secOf ε η
variable {E : Env} {nC : Nat} {cap : Caps} {j n f : Nat} {α : Type} {O Δ : Id → Sec} {L : List Id} {h : VHA} {g : S1} {q : VQA} {τ : Tb}

noncomputable def Wx (E : Env) (nC : Nat) (cap : Caps) (j : Nat) (T : Prog XQ XA α) (s : XS) : Rat :=
  (T.run (xstep E nC cap) s).E fun r => ind (decide (BadX j r.2))
theorem W_ret (x : α) (s) : Wx E nC cap j (.ret x) s = ind (decide (BadX j s)) := E_pure _ _
theorem W_coin {β : Type} (d : Dist β) (k : β → Prog XQ XA α) (s) : Wx E nC cap j (.coin d k) s = d.E fun b => Wx E nC cap j (k b) s :=
  E_bind _ _ _
theorem W_v (q : VQA) (k : XA → Prog XQ XA α) (s : XS) : Wx E nC cap j (.ask (.v q) k) s = if ∃ n, Seed q n ∧ s.fr n = none then 0 else
    ex (gv E nC cap (s.h, s.g) q) s.τ fun r τ' => Wx E nC cap j (k (.v r.1)) { s with h := r.2.1, g := r.2.2, τ := τ' } := by
  refine (E_bind _ _ _).trans ?_
  unfold xstep; dsimp only
  split
  · exact E_zero_dist _
  · exact E_map _ _ _
theorem W_tie (c) (k : XA → Prog XQ XA α) (s : XS) : Wx E nC cap j (.ask (.tie c) k) s =
    (lazy (univ VB) s.tab c).E fun r => Wx E nC cap j (k (.vb r.1)) { s with tab := r.2 } := (E_bind _ _ _).trans (E_map _ _ _)
theorem W_fix (n r d) (k : XA → Prog XQ XA α) (s : XS) : Wx E nC cap j (.ask (.fix n r d) k) s = if ∃ i cs, (flat s.h).Passed n i cs then
    Wx E nC cap j (k (.v (.a (.bit true)))) { s with fr := fixed s.fr n r d } else 0 := by
  refine (E_bind _ _ _).trans ?_
  unfold xstep; dsimp only
  split
  · exact E_pure _ _
  · exact E_zero_dist _

def Has (n : Nat) (O : Id → Sec) (g : S1) : Prop := ∃ r, g.runs[n]? = some r ∧ Key' r ∧ r.2.O = O
theorem has_act {m x y} (a : Has n O g) (s : (act1 none 0 g m x).Supp y) : Has n O y.2 := by
  obtain ⟨r, a, k, rfl⟩ := a
  unfold act1 at s; split at s
  · exact (PB.supp_zero s).elim
  rename_i r' e
  obtain ⟨z, c, rfl⟩ := supp_map s
  by_cases d : m = n
  · subst d; rw [a] at e; cases e
    exact ⟨z.2, List.getElem?_set_self (List.getElem?_eq_some_iff.1 a).1, (act_keep k c).1, (act_keep k c).2.1⟩
  · exact ⟨r, (List.getElem?_set_ne d).trans a, k, rfl⟩
theorem has_step {y} (a : Has n O g) (s : ((AB.core1 theX .one E none 0 g q).run lz τ).Supp y) : Has n O y.1.2 := by
  cases q with
  | corruption pl ps =>
    rw [supp_ret s]
    obtain ⟨r, a, k, rfl⟩ := a
    obtain ⟨l, b⟩ := moves_get (X := theX) trueT pl g.runs
    have e := List.getElem?_eq_getElem (l ▸ (List.getElem?_eq_some_iff.1 a).1)
    obtain ⟨r', c, d1, d2, d3, -⟩ := b n _ e
    rw [a] at c; cases c
    exact ⟨_, e, ⟨by rw [d2]; exact k.1, d3 ▸ k.2⟩, by rw [d1]⟩
  | q x N =>
    obtain ⟨u, s', e⟩ := supp_pmap s
    clear s; subst e; have s := s'
    cases x with
    | new R =>
      obtain ⟨z, -, e⟩ := supp_map (supp_ofD s).1
      obtain ⟨r, a, k⟩ := a
      exact ⟨r, by rw [e]; exact PA.prefix_get (List.prefix_append _ _) a, k⟩
    | join m i l kn src => exact has_act (g := g.join m i src) a (supp_ofD s).1
    | reply => exact has_act a (supp_ofD s).1
    | fin => exact has_act a (supp_ofD s).1
    | peek => exact has_act a (supp_ofD s).1
    | hash => obtain ⟨_, -, rfl⟩ := supp_pmap s; exact a
    | encResp => obtain ⟨_, -, rfl⟩ := supp_pmap s; exact a
    | forge => obtain ⟨_, -, rfl⟩ := supp_pmap s; exact a
    | _ => rw [supp_ret s]; exact a
theorem firsts_step (l : AllLegal .one E nC cap h) (x) : (flat (x :: h)).firsts .keygen = (flat h).firsts .keygen ∨ ∃ n y N a, x = (.q y N, .a a) ∧
    passOf (y, a) = some n ∧ ((flat h).pars[n]?).map (·.kind) = some .keygen ∧ n ∉ (flat h).firsts .keygen ∧
      (flat (x :: h)).firsts .keygen = (flat h).firsts .keygen ++ [n] := by
  obtain ⟨⟨y, N⟩ | ⟨pl, ps⟩, a | _⟩ := x
  · by_cases c : ∃ n, passOf (y, a) = some n ∧ ((flat h).pars[n]?).map (·.kind) = some .keygen ∧ n ∉ (flat h).firsts .keygen
    · exact let ⟨n, c1, c2, c3⟩ := c; .inr ⟨n, y, N, a, rfl, c1, c2, c3, l.hs.firsts_new c1 c2 c3⟩
    · exact .inl (l.hs.firsts_same fun n c1 c2 => byContradiction fun c3 => c ⟨n, c1, c2, c3⟩)
  · exact .inl rfl
  all_goals exact .inl (remark_firsts _)
structure Tg (E : Env) (nC : Nat) (cap : Caps) (j n : Nat) (O : Id → Sec) (h : VHA) (g : S1) : Prop where
  legal : AllLegal .one E nC cap h
  first : ((flat h).firsts .keygen)[j]? = some n
  has : Has n O g
theorem Tg.step (t : Tg E nC cap j n O h g) {y} (s : ((gv E nC cap (h, g) q).run lz τ).Supp y) :
    Tg E nC cap j n O y.1.2.1 y.1.2.2 ∧ y.1.2.1 = (q, y.1.1) :: h := by
  obtain ⟨lg, z, s', rfl⟩ := supp_guarded s
  refine ⟨⟨⟨lg, t.legal⟩, ?_, has_step t.has s'⟩, rfl⟩
  dsimp only
  rcases firsts_step t.legal (q, z.1.1) with e | ⟨_, _, _, _, -, -, -, -, e⟩ <;> rw [e]
  · exact t.first
  · exact PA.prefix_get (List.prefix_append _ _) t.first
theorem Tg.add (t : Tg E nC cap j n O h g) (P) : Tg E nC cap j n (fun i => (O i).add (Δ i)) h (φ n Δ P g) :=
  ⟨t.legal, t.first, let ⟨_, a, k, e⟩ := t.has; ⟨_, runs_eq a, k, e ▸ rfl⟩⟩

theorem late {r d} (T : Prog XQ XA α) (s : XS) (t : Tg E nC cap j n O s.h s.g) (hz : s.fr n = some (r, d)) :
    Wx E nC cap j T s ≤ pot (r, sdOf (secOf olds O)) (secOf olds O) d s.tab := by
  induction T generalizing s with
  | ret x =>
    rw [W_ret]
    by_cases c : BadX j s
    · obtain ⟨n', r', d', a', V, e1, e2, e5, e3, e4⟩ := c
      rw [t.first] at e1; cases e1; rw [hz] at e2; cases e2
      obtain ⟨r0, a, k, rfl⟩ := t.has
      rw [sec_key a k] at e5; cases e5
      unfold pot; rw [e3]; dsimp only; rw [decide_eq_true e4]; exact ind_le_one _
    · rw [decide_eq_false c]; exact pot_nn _ _ _ _
  | coin D k ih => rw [W_coin]; exact E_le (pot_nn _ _ _ _) fun b _ => ih b s t hz
  | ask q k ih =>
    cases q with
    | v q =>
      rw [W_v]; split
      · exact pot_nn _ _ _ _
      · exact E_le (pot_nn _ _ _ _) fun y hy => ih _ { s with h := y.1.2.1, g := y.1.2.2, τ := y.2 } (t.step hy).1 hz
    | tie c =>
      rw [W_tie]
      refine Rat.le_trans (E_mono _ fun y => ih _ { s with tab := y.2 } t hz) ?_
      cases e : look s.tab c with
      | some V => rw [E_lazy_some e]; exact Rat.le_refl
      | none =>
        rw [E_lazy_none e]
        by_cases c' : c = (r, sdOf (secOf olds O))
        · subst c'
          simp only [pot, look, if_true, e]
          exact PC.tie_ε _ d
        · exact E_le (pot_nn _ _ _ _) fun V _ => by simp only [pot, look, if_neg c']; exact Rat.le_refl
    | fix n' r' d' =>
      rw [W_fix]; split
      · refine ih _ { s with fr := _ } t ?_
        by_cases e : n = n'
        · subst e; show (ite _ _ _ : Nat → _) n = _; rw [if_neg (by rw [hz]; exact nofun)]; exact hz
        · exact (PC.fix_ne _ _ e).trans hz
      · exact pot_nn _ _ _ _

/-- L lists corrupt places of run n. -/
def Cut (f : Nat) (L : List Id) (n : Nat) (h : VH) : Prop := ∃ R, h.pars[n]? = some R ∧ R.f = f ∧ L.Nodup ∧ L ⊆ R.cOld
theorem cOld_iff {R : Par} {i : Id} : i ∈ R.cOld ↔ i.val < 128 ∧ R.C i = true := by simp [Par.cOld, Par.cor, and_comm]
theorem cOld_nodup (R : Par) : R.cOld.Nodup := ((List.nodup_finRange 256).sublist List.filter_sublist).sublist List.filter_sublist
theorem Cut.len (l : AllLegal .one E nC cap h) (c : Cut f L n (flat h)) : L.length ≤ f ∧ f ≤ 63 := by
  obtain ⟨R, a, rfl, b, c⟩ := c
  exact ⟨Nat.le_trans (b.length_le_of_subset c) (l.hs.ok n R a).S_cor, (l.hs.ok n R a).f_le⟩
theorem Cut.step (c : Cut f L n (flat h)) (lg : LegalA .one E nC cap h q) : ∃ D, (∀ a, Cut f (D ++ L) n (flat ((q, a) :: h))) ∧
    ∀ pl ps, q = .corruption pl ps → ∀ i, (n, i) ∈ pl → i.val < 128 → i ∈ D ++ L := by
  obtain ⟨R, a, b, c, d⟩ := c
  cases q with
  | q x N => exact ⟨[], fun y => ⟨R, by cases y; exact PA.prefix_get PA.pars_prefix a; exact a, b, c, d⟩, nofun⟩
  | corruption pl ps =>
    refine ⟨(more pl n R).cOld.filter (!R.C ·), fun y => ⟨more pl n R, by rw [flat, remark_par, a]; rfl, b,
      List.nodup_append.2 ⟨(cOld_nodup _).sublist List.filter_sublist, c, fun u m v m' e => ?_⟩, fun u m => ?_⟩, fun _ _ e i m lt => ?_⟩
    · have := (List.mem_filter.1 m).2
      rw [e, (cOld_iff.1 (d m')).2] at this; cases this
    · refine (List.mem_append.1 m).elim (fun m => (List.mem_filter.1 m).1) fun m => cOld_iff.2 ⟨(cOld_iff.1 (d m)).1, ?_⟩
      simp [more, (cOld_iff.1 (d m)).2]
    · cases e
      obtain ⟨R', _, e, -, z, -⟩ := lg.can _ m
      rw [a] at e; cases e
      exact List.mem_append_left _ (List.mem_filter.2 ⟨cOld_iff.2 ⟨lt, by simp [more, m]⟩, by simpa using z⟩)
theorem gv_comm (t : Tg E nC cap j n O h g) (hΔ : ∀ i, OnSd (Δ i)) (ns : ¬ Seed q n)
    (z : ∀ pl ps, q = .corruption pl ps → ∀ i, (n, i) ∈ pl → i.val < 128 → ∀ o : Sec, o.add (Δ i) = o) (G : VAA × VHA × S1 → Tb → Rat) :
    ex (gv E nC cap (h, φ n Δ (Pd (flat h) n) g) q) τ G =
      ex (gv E nC cap (h, g) q) τ fun y τ' => G (y.1, y.2.1, φ n Δ (Pd (flat y.2.1) n) y.2.2) τ' := by
  unfold gv; rw [ex_guarded, ex_guarded]; dsimp only
  split
  case isFalse => rfl
  rename_i lg
  obtain ⟨r, a, k, -⟩ := t.has
  cases q with
  | q x N =>
    obtain ⟨R, p, c⟩ := Option.map_eq_some_iff.1 (PB.mem_firsts.1 (List.mem_of_getElem? t.first)).2
    simp only [AB.core1, ex_map]
    exact core_comm t.legal.hs hΔ a k p c lg.1 (fun i e => ns ⟨i, N, by rw [e]⟩) _ _
  | corruption pl ps =>
    have e : Pd (remark pl (flat h)) n = Pd (flat h) n := funext fun _ => propext (exists_congr fun _ => remark_passed)
    simp only [AB.core1, ex_ret, flat, e, φ]
    rw [moves_comm _ _ _ (z pl ps rfl) fun r' e' => by rw [a] at e'; cases e'; exact k.1]

theorem mid (T : Prog XQ XA α) (b : Nat) (hq : Budget XQ.isTie T b) (s : XS) (t : Tg E nC cap j n O s.h s.g) (c : Cut f L n (flat s.h))
    (hz : s.fr n = none) : Av f L (fun Δ => Wx E nC cap j T { s with g := φ n Δ (Pd (flat s.h) n) s.g }) ≤ bnd s.tab b := by
  induction T generalizing s b L O with
  | ret x =>
    refine av_le (bnd_nn _ _) fun Δ => ?_
    rw [W_ret, decide_eq_false fun ⟨_, _, _, _, _, e1, e2, _⟩ => by
      rw [show (VH.firsts (flat s.h) .keygen)[j]? = _ from t.first] at e1; cases e1; rw [show s.fr _ = _ from hz] at e2; cases e2]
    exact bnd_nn _ _
  | coin D k ih => simp only [W_coin]; rw [av_comm]; exact E_le (bnd_nn _ _) fun x hx => ih x b (hq x hx) s t c hz
  | ask x k ih =>
    cases x with
    | v x =>
      simp only [W_v]
      split
      · exact av_le (bnd_nn _ _) fun _ => bnd_nn _ _
      rename_i ns
      by_cases lg : LegalA .one E nC cap s.h x
      case neg => exact av_le (bnd_nn _ _) fun Δ => by unfold gv; rw [ex_guarded, if_neg lg]; exact bnd_nn _ _
      obtain ⟨D, c', z⟩ := c.step lg
      have l := Cut.len (h := (x, .opened [] []) :: s.h) ⟨lg, t.legal⟩ (c' _)
      rw [av_rebase l.1 l.2]
      refine E_le (bnd_nn _ _) fun u _ => ?_
      have t' := t.add (Δ := dl f L (fun _ => 0) u) (Pd (flat s.h) n)
      simp only [φ_add]
      rw [av_congr (F' := fun Δ => ex (gv E nC cap (s.h, _) x) s.τ fun y τ' => Wx E nC cap j (k (.v y.1))
        { s with h := y.2.1, g := φ n Δ (Pd (flat y.2.1) n) y.2.2, τ := τ' }) fun sd u' => gv_comm t' (dl_on sd u') (fun y => ns ⟨n, y, hz⟩)
          (fun pl ps e i m lt o => add_dl o sd u' (z pl ps e i m lt)) _]
      unfold ex
      rw [av_comm]
      refine E_le (bnd_nn _ _) fun y hy => ?_
      exact ih _ _ (hq.2 _) { s with h := y.1.2.1, g := y.1.2.2, τ := y.2 } (t'.step hy).1 ((t'.step hy).2 ▸ c' _) hz
    | tie x =>
      simp only [W_tie]
      rw [av_comm]
      refine E_le (bnd_nn _ _) fun y hy => Rat.le_trans (ih _ _ (hq.2 _) { s with tab := y.2 } t c hz) (PC.bnd_mono ?_)
      have a := PC.lazy_len hy
      have b' : 1 ≤ b := hq.1
      show y.2.length + (b - 1) ≤ _
      omega
    | fix n' r d =>
      simp only [W_fix]
      split
      case isFalse => exact av_le (bnd_nn _ _) fun _ => bnd_nn _ _
      by_cases e : n' = n
      case neg => exact ih _ _ (hq.2 _) { s with fr := fixed s.fr n' r d } t c ((PC.fix_ne _ _ (Ne.symm e)).trans hz)
      subst e
      have l := c.len t.legal
      have en := PC.ε_nn
      refine Rat.le_trans (E_mono (g := fun sd => ε + ind (decide
        (look s.tab (r, tab 12 fun m => (secOf olds O).p (5506 + m) + (sd m : FP)) ≠ none))) _ fun sd =>
          E_le (Rat.add_nonneg en (ind_nonneg _)) fun u _ => ?_) ?_
      · refine Rat.le_trans (late (r := r) (d := d) _ _ (t.add _) ?_) ?_
        · show (ite _ _ _ : Nat → _) n' = _
          rw [if_pos hz, PA.upd_self]
        · rw [sd_dl l.1 l.2]
          unfold pot
          split
          · rename_i V e; rw [show look s.tab _ = _ from e, decide_eq_true (show some V ≠ none from nofun), ind_true]
            exact Rat.le_trans (ind_le_one _) (by grind)
          · rename_i e; rw [show look s.tab _ = _ from e]; simp
      · rw [E_add, PF.E_one PC.sd_mass]
        unfold bnd; rw [Rat.natCast_add]
        exact PC.ar2 (PC.tab_hit r _ s.tab) (Rat.mul_nonneg Rat.natCast_nonneg PC.η_nn)

end E2E.AS
