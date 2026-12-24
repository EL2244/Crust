import Model.PC.PTie
import Model.PC.PShift
import Model.PB.BaseKeep
import Model.PB.TrTrue
namespace E2E.PC
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog E2E.PB
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab Par.step Par.stepR Par.outAt unifT unifNat draws keyLaw wideL TieBad secOf FitS leadK

def ε : Rat := 1 / 2 ^ 147
def η : Rat := 1 / 2 ^ 407
theorem ε_nn : 0 ≤ ε := by decide +kernel
theorem η_nn : 0 ≤ η := by decide +kernel
abbrev sdLaw : Dist (Nat → Nat) := draws (unifNat 16291530649) 0 12
theorem sd_mass : sdLaw.mass = 1 := PF.draws_mass (PF.unifNat_mass (by omega)) _ _
theorem tie_ε (a d) : (unif (univ VB)).E (fun V => ind (decide (TieBad a d V))) ≤ ε := by
  have := tieBad_rare a d
  unfold unifT at this
  exact this
theorem sd_η (c : Nat → FP) (L : List FP) : sdLaw.E (fun sd => ind (decide ((tab 12 fun n => c n + (sd n : FP)) = L))) ≤ η := sd_rare c L
def bnd (tab : TieTab) (q : Nat) : Rat := ε + ((tab.length + q : Nat) : Rat) * η
attribute [local irreducible] ε η
theorem bnd_mono {tab tab' : TieTab} {q q' : Nat} (h : tab.length + q ≤ tab'.length + q') : bnd tab q ≤ bnd tab' q' := by
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) η_nn
  unfold bnd; grind
theorem bnd_nn (tab q) : 0 ≤ bnd tab q := Rat.add_nonneg ε_nn (Rat.mul_nonneg Rat.natCast_nonneg η_nn)
theorem ar1 {a b e : Rat} {l : Nat} (ha : a ≤ e) (hb : b ≤ l * e) : a + b ≤ ((l + 1 : Nat) : Rat) * e := by
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind
theorem ar2 {x y e l q : Rat} (h : x ≤ l * e) (h' : 0 ≤ q * e) : y + x ≤ y + (l + q) * e := by grind
theorem E_le {α : Type} {d : Dist α} {g : α → Rat} {c : Rat} (hc : 0 ≤ c) (h : ∀ x, d.Supp x → g x ≤ c) : d.E g ≤ c := by
  refine Rat.le_trans (E_mono_supp h) ?_
  rw [E_const]
  have := Rat.mul_le_mul_of_nonneg_right d.mass_le_one hc
  grind
theorem lazy_len {tab : TieTab} {c r} (h : (lazy (univ VB) tab c).Supp r) : r.2.length ≤ tab.length + 1 := by
  unfold lazy at h
  split at h
  · rw [supp_pure h]; exact Nat.le_succ _
  · obtain ⟨_, _, rfl⟩ := supp_map h; exact Nat.le_refl _

variable {E : Env} {cap : Caps} {j : Nat} {α : Type}
noncomputable def W (E : Env) (cap : Caps) (j : Nat) (T : Prog XQ XA α) (s : XS) : Rat :=
  (T.run (xstep E cap) s).E fun r => ind (decide (BadX j r.2))
theorem W_ret (x : α) (s) : W E cap j (.ret x) s = ind (decide (BadX j s)) := E_pure _ _
theorem W_coin {β : Type} (d : Dist β) (k : β → Prog XQ XA α) (s) : W E cap j (.coin d k) s = d.E fun b => W E cap j (k b) s :=
  E_bind _ _ _
theorem W_v (q : VQ) (k : XA → Prog XQ XA α) (s : XS) : W E cap j (.ask (.v q) k) s = if ∃ n, Seed q n ∧ s.frz n = none then 0 else
    ex (gv E cap (s.h, s.g) q) s.τ fun r τ' => W E cap j (k (.v r.1)) { s with h := r.2.1, g := r.2.2, τ := τ' } := by
  refine (E_bind _ _ _).trans ?_
  unfold xstep; dsimp only
  split
  · exact E_zero_dist _
  · exact E_map _ _ _
theorem W_tie (c) (k : XA → Prog XQ XA α) (s : XS) : W E cap j (.ask (.tie c) k) s =
    (lazy (univ VB) s.tab c).E fun r => W E cap j (k (.vb r.1)) { s with tab := r.2 } := (E_bind _ _ _).trans (E_map _ _ _)
theorem W_fix (n r d) (k : XA → Prog XQ XA α) (s : XS) : W E cap j (.ask (.fix n r d) k) s = W E cap j (k (.v (.bit true)))
    { s with frz := if s.frz n = none then E2E.upd s.frz n ((secAt s.g n).map fun a => (r, d, a)) else s.frz } :=
  (E_bind _ _ _).trans (E_pure _ _)
theorem fix_ne {β : Type} (f : Nat → Option β) {n m : Nat} (v) (e : m ≠ n) : (if f n = none then E2E.upd f n v else f) m = f m := by
  split
  · exact upd_ne _ _ e
  · rfl
theorem next_facts {h g q τ r} (hl : AllLegal E cap h) (hr : ((gv E cap (h, g) q).run lz τ).Supp r) :
    AllLegal E cap r.1.2.1 ∧ Legal E h cap q ∧ r.1.2.1 = (q, r.1.1) :: h := by
  obtain ⟨lg, y, _, rfl⟩ := supp_guarded hr
  exact ⟨⟨lg, hl⟩, lg, rfl⟩

noncomputable def pot (c : TK) (a : Sec) (d : Vec) (tab : TieTab) : Rat :=
  match look tab c with | some V => ind (decide (TieBad a d V)) | none => ε
theorem pot_nn (c a d tab) : 0 ≤ pot c a d tab := by unfold pot; split; exact ind_nonneg _; exact ε_nn
theorem late {n r d a} (T : Prog XQ XA α) (s : XS) (hl : AllLegal E cap s.h) (hj : (s.h.firsts .keygen)[j]? = some n)
    (hz : s.frz n = some (r, d, a)) : W E cap j T s ≤ pot (r, sdOf a) a d s.tab := by
  induction T generalizing s with
  | ret x =>
    rw [W_ret]
    by_cases c : BadX j s
    · obtain ⟨n', r', d', a', V, e1, e2, e3, e4⟩ := c
      rw [hj] at e1; cases e1; rw [hz] at e2; cases e2
      unfold pot; rw [e3]; dsimp only; rw [decide_eq_true e4]; exact ind_le_one _
    · rw [decide_eq_false c]; exact pot_nn _ _ _ _
  | coin D k ih => rw [W_coin]; exact E_le (pot_nn _ _ _ _) fun b _ => ih b s hl hj hz
  | ask q k ih =>
    cases q with
    | v q =>
      rw [W_v]; split
      · exact pot_nn _ _ _ _
      · refine E_le (pot_nn _ _ _ _) fun y hy => ?_
        obtain ⟨a1, _, a3⟩ := next_facts hl hy
        exact ih _ { s with h := y.1.2.1, g := y.1.2.2, τ := y.2 } a1 (by
          show (VH.firsts y.1.2.1 _)[j]? = _
          rw [a3]; exact prefix_get (firsts_prefix hl _ _) hj) hz
    | tie c =>
      rw [W_tie]
      refine Rat.le_trans (E_mono _ fun y => ih _ { s with tab := y.2 } hl hj hz) ?_
      cases e : look s.tab c with
      | some V => rw [E_lazy_some e]; exact Rat.le_refl
      | none =>
        rw [E_lazy_none e]
        by_cases c' : c = (r, sdOf a)
        · subst c'
          simp only [pot, look, if_true, e]
          exact tie_ε a d
        · exact E_le (pot_nn _ _ _ _) fun V _ => by simp only [pot, look, if_neg c']; exact Rat.le_refl
    | fix n' r' d' =>
      rw [W_fix]
      refine ih _ { s with frz := _ } hl hj ?_
      by_cases e : n = n'
      · subst e; show (ite _ _ _ : Nat → _) n = _; rw [if_neg (by rw [hz]; exact nofun)]; exact hz
      · exact (fix_ne _ _ e).trans hz

def dv (c : Nat → FP) (sd : Nat → Nat) : Sec :=
  ⟨fun m => if 4482 ≤ m ∧ m < 4494 then (sd (m - 4482) : FP) - c (m - 4482) else 0, fun _ => 0⟩
theorem dv_on (c sd) : OnSd (dv c sd) := ⟨fun n h => if_neg (by omega), fun _ => rfl⟩
theorem tab_hit (r : Rid) (c : Nat → FP) (tb : TieTab) :
    sdLaw.E (fun sd => ind (decide (look tb (r, tab 12 fun n => c n + (sd n : FP)) ≠ none))) ≤ (tb.length : Nat) * η := by
  induction tb with
  | nil => exact E_le (Rat.mul_nonneg Rat.natCast_nonneg η_nn) fun _ _ => by simp [look]
  | cons e tb ih =>
    have := sd_η c e.1.2
    refine Rat.le_trans (E_mono (g := fun sd => ind (decide ((tab 12 fun n => c n + (sd n : FP)) = e.1.2)) +
      ind (decide (look tb (r, tab 12 fun n => c n + (sd n : FP)) ≠ none))) _ fun sd => ?_) ?_
    · by_cases x : e.1 = (r, tab 12 fun n => c n + (sd n : FP))
      · rw [decide_eq_true (congrArg Prod.snd x).symm]
        have a := ind_le_one (decide (look (e :: tb) (r, tab 12 fun n => c n + (sd n : FP)) ≠ none))
        have b := ind_nonneg (decide (look tb (r, tab 12 fun n => c n + (sd n : FP)) ≠ none))
        rw [ind_true]; grind
      · have b := ind_nonneg (decide ((tab 12 fun n => c n + (sd n : FP)) = e.1.2))
        rw [show look (e :: tb) _ = look tb _ from if_neg x]; grind
    · rw [E_add, List.length_cons]; exact ar1 this ih

abbrev BaseX (E : Env) (cap : Caps) (h : VH) (g : G2) : Prop := Base E cap k0 (cap.kg + 1) h g
theorem clean {h g q} (B : BaseX E cap h g) (lg : Legal E h cap q) : g.s.lin = [] ∧ g.s.disks = [] ∧ g.s.nk ≠ cap.kg + 1 := by
  have le := lg.2.2.1
  have l : g.s.lin = [] := List.eq_nil_iff_forall_not_mem.2 fun n hn => by
    obtain ⟨_, e, _⟩ := (B.lin n).1 hn
    have := (List.getElem?_eq_some_iff.1 e).1; omega
  refine ⟨l, List.eq_nil_iff_forall_not_mem.2 fun p hp => ?_, by rw [B.nk]; omega⟩
  obtain ⟨_, _, _, _, _, e⟩ := (B.disks p).1 hp
  rw [l] at e; cases e
theorem target {h g n R} (B : BaseX E cap h g) (hj : (h.firsts .keygen)[j]? = some n) (hp : h.pars[n]? = some R) :
    R.kind = .keygen ∧ ∃ ω t z, g.s.runs[n]? = some (R, ω, t, some z) := by
  obtain ⟨ps, k⟩ := mem_firsts.1 (List.mem_of_getElem? hj)
  rw [hp] at k
  have k : R.kind = .keygen := Option.some.inj k
  obtain ⟨ω, t, fx, r⟩ := Tr.run_of_par B hp
  obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 (((B.fix n R ω t fx r).2.1 (by rw [k]; exact nofun)).2 ps)
  exact ⟨k, ω, t, z, r⟩

theorem mid {n R} (c : Nat → FP) (T : Prog XQ XA α) (q : Nat) (hq : Budget XQ.isTie T q) (s : XS) (B : BaseX E cap s.h s.g)
    (hj : (s.h.firsts .keygen)[j]? = some n) (hp : s.h.pars[n]? = some R) (hz : s.frz n = none) :
    sdLaw.E (fun sd => W E cap j T { s with g := φ n R.cOld (dv c sd) (Pd s.h n) s.g }) ≤ bnd s.tab q := by
  obtain ⟨hk, ω, t, z, hr⟩ := target B hj hp
  clear hk hr ω t z
  induction T generalizing s q with
  | ret x =>
    refine E_le (bnd_nn _ _) fun sd _ => ?_
    rw [W_ret, decide_eq_false fun ⟨_, _, _, _, _, e1, e2, _⟩ => by
      rw [show (s.h.firsts .keygen)[j]? = _ from hj] at e1; cases e1; rw [show s.frz _ = _ from hz] at e2; cases e2]
    exact bnd_nn _ _
  | coin D k ih =>
    simp only [W_coin]
    rw [E_comm]
    exact E_le (bnd_nn _ _) fun b hb => ih b q (hq b hb) s B hj hp hz
  | ask x k ih =>
    obtain ⟨hk, ω, t, z, hr⟩ := target B hj hp
    cases x with
    | v x =>
      simp only [W_v]
      split
      · exact E_le (bnd_nn _ _) fun _ _ => bnd_nn _ _
      rename_i ns
      by_cases lg : Legal E s.h cap x
      · obtain ⟨c1, c2, c3⟩ := clean B lg
        have e : ∀ sd, ex (gv E cap (s.h, φ n R.cOld (dv c sd) (Pd s.h n) s.g) x) s.τ (fun r τ' => W E cap j (k (.v r.1))
            { s with h := r.2.1, g := r.2.2, τ := τ' }) = ex (gv E cap (s.h, s.g) x) s.τ fun r τ' => W E cap j (k (.v r.1))
            { s with h := r.2.1, g := φ n R.cOld (dv c sd) (Pd r.2.1 n) r.2.2, τ := τ' } := fun sd => by
          unfold gv
          rw [ex_guarded, ex_guarded, if_pos lg, if_pos lg]
          exact core_comm B.legal (dv_on c sd) c1 c2 c3 hr hp hk lg (fun y => ns ⟨n, y, hz⟩) _ _
        simp only [e]
        unfold ex
        rw [E_comm]
        refine E_le (bnd_nn _ _) fun y hy => ?_
        obtain ⟨_, _, a3⟩ := next_facts B.legal hy
        exact ih _ _ (hq.2 _) { s with h := y.1.2.1, g := y.1.2.2, τ := y.2 } (base_keeps E cap _ _ _ _ _ _ B hy)
          (by show (VH.firsts y.1.2.1 _)[j]? = _; rw [a3]; exact prefix_get (firsts_prefix B.legal _ _) hj)
          (by show (VH.pars y.1.2.1)[n]? = _; rw [a3]; exact prefix_get (pars_prefix _ _) hp) hz
      · refine E_le (bnd_nn _ _) fun sd _ => ?_
        unfold gv; rw [ex_guarded, if_neg lg]; exact bnd_nn _ _
    | tie x =>
      simp only [W_tie]
      rw [E_comm]
      refine E_le (bnd_nn _ _) fun y hy => Rat.le_trans (ih _ _ (hq.2 _) { s with tab := y.2 } B hj hp hz) (bnd_mono ?_)
      have a := lazy_len hy
      have b : 1 ≤ q := hq.1
      show y.2.length + (q - 1) ≤ _
      omega
    | fix n' r d =>
      simp only [W_fix]
      by_cases e : n' = n
      · subst e
        obtain ⟨a, ha⟩ : ∃ a, secAt s.g n' = some a := ⟨_, by unfold secAt; rw [hr]⟩
        refine Rat.le_trans (E_mono (g := fun sd => ε + ind (decide
          (look s.tab (r, tab 12 fun m => (a.p (4482 + m) - c m) + (sd m : FP)) ≠ none))) _ fun sd => ?_) ?_
        · refine Rat.le_trans (late (n := n') (r := r) (d := d) (a := a.add (dv c sd)) _ _ B.legal hj ?_) ?_
          · show (ite _ _ _ : Nat → _) n' = _
            rw [if_pos hz, upd_self, secAt_eq ha]; rfl
          · have : sdOf (a.add (dv c sd)) = tab 12 fun m => (a.p (4482 + m) - c m) + (sd m : FP) := Alg.tab_congr fun m hm => by
              simp only [Sec.add, dv, if_pos (show 4482 ≤ 4482 + m ∧ 4482 + m < 4494 by omega), Nat.add_sub_cancel_left]; grind
            rw [this]
            have := ε_nn
            unfold pot
            split
            · rename_i V e; rw [show look s.tab _ = _ from e, decide_eq_true (show some V ≠ none from nofun), ind_true]
              have := ind_le_one (decide (TieBad (a.add (dv c sd)) d V)); grind
            · rename_i e; rw [show look s.tab _ = _ from e]; simp
        · have a1 := tab_hit r (fun m => a.p (4482 + m) - c m) s.tab
          have a2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := q)) η_nn
          rw [E_add, PF.E_one sd_mass]
          unfold bnd; rw [Rat.natCast_add]; exact ar2 a1 a2
      · simp only [secAt_ne e]
        exact ih (.v (.bit true)) _ (hq.2 _) { s with
          frz := if s.frz n' = none then E2E.upd s.frz n' ((secAt s.g n').map fun a => (r, d, a)) else s.frz } B hj hp
          ((fix_ne _ _ (Ne.symm e)).trans hz)

end E2E.PC
