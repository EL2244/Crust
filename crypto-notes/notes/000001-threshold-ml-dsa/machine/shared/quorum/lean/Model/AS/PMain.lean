import Model.AS.PMid
import Model.AB.Base
/-! The tie fails with chance 2^-258, unless the seed was guessed. -/
namespace E2E.AS
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog E2E.AD E2E.AD.UB E2E.AL E2E.AB
open E2E.PC (Pd pd_pass bnd E_le bnd_nn)
open E2E.PB (Tb lz ex ex_map ex_ofD IsPass supp_pmap supp_ofD)
attribute [local irreducible] unifT tab secOf LR.go FitS keyLaw wideL draws firstOf extS zeroS
variable {E : Env} {nC : Nat} {cap : Caps} {j : Nat} {α : Type}

noncomputable def mask (u : Raw) (m r : Nat) : FP := if Sd m then (rawOf u r).p m else 0
noncomputable def fixD (s : VS) (cs : List Common) (d : KeyDraw) : Raw → VS :=
  AB.fixed s cs (newK (s.1.a0 cs) s.1.w0 d, leadK (s.1.a0 cs) s.1.w0 d, fun _ => 0)
theorem fixD_add {s : VS} (k : s.1.R.kind = .keygen) (hf : s.1.R.f ≤ 63) (cs) (d : KeyDraw) (u u') :
    fixD s cs d (addU (mask u') u) = addO (dl s.1.R.f s.1.R.cOld d.sd u') (fixD s cs { d with sd := fun _ => 0 } u) := by
  unfold fixD AB.fixed addO LR.vis; dsimp only
  congr 2; funext i
  exact first_dl k hf ..
theorem pass_first {s : VS} (k : s.1.R.kind = .keygen) (c : s.1.cs = none) (hf : s.1.R.f ≤ 63) (i o cs f) {G : RunOut × VS → Rat} {x : Rat}
    (h0 : 0 ≤ x) (H : ∀ (r : VS) o, r.1.R = s.1.R → r.1.cs.isSome →
      Av s.1.R.f s.1.R.cOld (fun Δ => G (.pass (Sec.add o (Δ i)) cs (r.1.F i), addO Δ r)) ≤ x) : (passV lawV s i o cs f).E G ≤ x := by
  unfold passV; simp only [k, c, reduceCtorEq, if_false]
  split
  · rw [E_zero_dist]; exact h0
  rw [E_map]; split
  case isFalse => rw [E_zero_dist]; exact h0
  generalize cs.take (s.1.R.k + 6) = c0
  have e : lawV s.1 c0 = keyDraw.map fun d => (newK (s.1.a0 c0) s.1.w0 d, leadK (s.1.a0 c0) s.1.w0 d, fun _ => 0) := if_pos k
  rw [E_bind, e, E_map]; unfold keyDraw
  simp only [E_bind, E_map]
  refine E_le h0 fun y _ => ?_
  rw [E_comm]
  refine E_le h0 fun w _ => ?_
  rw [E_congr _ fun sd => redo mask _, E_comm]
  refine E_le h0 fun u _ => Rat.le_trans (le_of_eq' (E_congr _ fun sd => E_congr _ fun u' => ?_))
    (H (fixD s c0 ⟨y, fun _ => 0, w⟩ u) (((fixD s c0 ⟨y, fun _ => 0, w⟩ u).2.O i).add ((fixD s c0 ⟨y, fun _ => 0, w⟩ u).2.W i)) rfl rfl)
  have a := fixD_add k hf c0 ⟨y, sd, w⟩ u u'
  rw [show AB.fixed s c0 _ (addU (mask u') u) = _ from a]
  generalize fixD s c0 _ u = r
  refine congrArg (fun o => G (.pass o _ _, _)) (PB.Tr.Sec.ext' (fun _ => ?_) fun _ => ?_) <;> simp only [addO, Sec.add] <;> grind
theorem pass_go {r : VS} {x y} (k : r.1.R.kind = .keygen) (s : (actV lawV r x).Supp y) (p : IsPass y.1) :
    IsPass (r.1.go (keys (load r x)) x).1 := by
  rw [act_kg k] at s
  cases e : (r.1.go (keys (load r x)) x).1 <;> rw [e] at s
  case pass => exact ⟨_, _, _, rfl⟩
  all_goals rw [supp_pure s] at p; exact p

theorem early (T : Prog XQ XA α) (b : Nat) (hq : Budget XQ.isTie T b) (s : XS) (B : Base .one E nC cap s.h s.g)
    (hj : ((flat s.h).firsts .keygen).length ≤ j) (hz : ∀ n, s.fr n ≠ none → ∃ i, Pd (flat s.h) n i) : Wx E nC cap j T s ≤ bnd s.tab b := by
  induction T generalizing s b with
  | ret x =>
    rw [W_ret, decide_eq_false fun ⟨_, _, _, _, _, e, _⟩ => by have := (List.getElem?_eq_some_iff.1 e).1; omega]
    exact bnd_nn _ _
  | coin D k ih => rw [W_coin]; exact E_le (bnd_nn _ _) fun x hx => ih x b (hq x hx) s B hj hz
  | ask x k ih =>
    have par : ∀ n : Nat, (flat s.h).pars[n]? = (s.g.runs[n]?).map (·.1.R) := fun n => by rw [← B.pars, List.getElem?_map]
    cases x with
    | v x =>
      rw [W_v]
      split
      · exact bnd_nn _ _
      by_cases tg : ∃ n i y N r, x = .q (.reply n i y) N ∧ s.g.runs[n]? = some r ∧ r.1.R.kind = .keygen ∧
          n ∉ (flat s.h).firsts .keygen ∧ IsPass (r.1.go (keys r) (.reply i y)).1 ∧ ((flat s.h).firsts .keygen).length = j
      · obtain ⟨n, i, y, N, r, rfl, hr, hk, nf, ⟨o, cs, f, hs⟩, hl⟩ := tg
        have hp : (flat s.h).pars[n]? = some r.1.R := by rw [par, hr]; rfl
        have kp : ((flat s.h).pars[n]?).map (·.kind) = some .keygen := by rw [hp]; exact congrArg some hk
        have np : ∀ i, ¬ Pd (flat s.h) n i := fun i p => nf (PB.mem_firsts.2 ⟨⟨i, p⟩, kp⟩)
        have nc : r.1.cs = none := Option.not_isSome_iff_eq_none.1 fun c => let ⟨i, p⟩ := (B.run n r hr).cs c; np i p
        have lt := (List.getElem?_eq_some_iff.1 hr).1
        unfold gv; rw [ex_guarded]; dsimp only
        split
        case isFalse => exact bnd_nn _ _
        rename_i lg
        simp only [AB.core1, coreQ, ex_map, ex_ofD]
        rw [act1_E hr, act_kg hk, show load r (.reply i y) = r from rfl, hs]; dsimp only
        have eR : (r.1.go (keys r) (.reply i y)).2.R = r.1.R := by rw [go_eq]
        refine pass_first (eR ▸ hk) (by rw [go_eq]; exact nc) (eR ▸ (B.legal.hs.ok n _ hp).f_le) _ _ _ _ (bnd_nn _ _) fun r' o' e c => ?_
        dsimp only at e ⊢; rw [eR] at e ⊢
        refine Rat.le_trans (le_of_eq' (congrArg _ (funext fun Δ => ?_))) (mid (j := j) (n := n) (O := r'.2.O) (k (.v (.a (.out (.pass Vec.nil.sec cs (r'.1.F i)))))) b
          (hq.2 _) { s with h := (.q (.reply n i y) N, .a (.out (.pass Vec.nil.sec cs (r'.1.F i)))) :: s.h
                            g := ⟨{ s.g.v with out := upd2 s.g.v.out n i o' }, s.g.runs.set n r',
                              if First r.1 (.reply i y) then s.g.nk + 1 else s.g.nk⟩ }
          ⟨⟨lg, B.legal⟩, ?_, r', List.getElem?_set_self lt, ⟨e ▸ hk, c⟩, rfl⟩
          ⟨_, PA.prefix_get PA.pars_prefix hp, rfl, cOld_nodup _, fun _ m => m⟩ (byContradiction fun c => let ⟨i, p⟩ := hz n c; np i p))
        · simp only [PB.kept, Par.actor, flat, pd_pass, φ]
          rw [← out_pass, show (s.g.runs.set n r').modify n (addO Δ) = s.g.runs.set n (addO Δ r') from List.ext_getElem? fun u => by
            simp only [List.getElem?_set, List.getElem?_modify]; by_cases c : n = u <;> simp [c]]
          simp only [np, and_false, if_false]
        · rw [flat, B.legal.hs.firsts_new rfl kp nf, ← hl]; exact List.getElem?_concat_length
      · refine E_le (bnd_nn _ _) fun y hy => ?_
        have B' := base_keeps theX .one E nC cap none 0 _ _ _ _ B hy
        obtain ⟨lg, z, sz, rfl⟩ := supp_guarded hy
        refine ih _ _ (hq.2 _) { s with h := (x, z.1.1) :: s.h, g := z.1.2, τ := z.2 } B' ?_ fun n c => ?_
        · rcases firsts_step B.legal (x, z.1.1) with e | ⟨n, q, N, a, e1, p, kp, nf, e⟩ <;> rw [e]
          · exact hj
          obtain ⟨rfl, e1⟩ := Prod.mk.inj e1
          obtain ⟨i, y, o, cs, f, e2⟩ := PB.passOf_some.1 p
          cases e2
          rw [par, Option.map_map] at kp
          obtain ⟨r, hr, hk⟩ := Option.map_eq_some_iff.1 kp
          obtain ⟨u, su, rfl⟩ := supp_pmap sz
          have su := (supp_ofD su).1
          unfold act1 at su; rw [show (s.h, s.g).2.runs[n]? = _ from hr] at su
          obtain ⟨w, sw, e3⟩ := supp_map su
          have ps : IsPass w.1 := by
            rw [e3] at e1
            cases c : w.1 <;> rw [c] at e1 <;> first | exact ⟨_, _, _, rfl⟩ | cases e1
          have : ((flat s.h).firsts .keygen).length ≠ j := fun l => tg ⟨n, i, y, N, r, rfl, hr, hk, nf, pass_go hk sw ps, l⟩
          rw [List.length_append, List.length_singleton]; omega
        · obtain ⟨i, cs, p⟩ := hz n c
          refine ⟨i, cs, ?_⟩
          show (flat ((x, z.1.1) :: s.h)).Passed n i cs
          generalize z.1.1 = a
          obtain ⟨y, N⟩ | ⟨pl, ps⟩ := x <;> cases a <;> first | exact p | exact PB.passed_cons.2 (.inr p) | exact remark_passed.2 p
    | tie x =>
      rw [W_tie]
      refine E_le (bnd_nn _ _) fun y hy => Rat.le_trans (ih _ _ (hq.2 _) { s with tab := y.2 } B hj hz) (PC.bnd_mono ?_)
      have a := PC.lazy_len hy
      have b' : 1 ≤ b := hq.1
      show y.2.length + (b - 1) ≤ _
      omega
    | fix n r d =>
      rw [W_fix]; split
      case isFalse => exact bnd_nn _ _
      rename_i p
      refine ih _ _ (hq.2 _) { s with fr := fixed s.fr n r d } B hj fun m c => ?_
      by_cases e : m = n
      · exact e ▸ p
      · exact hz m fun z => c ((PC.fix_ne _ _ e).trans z)

theorem partP : StP := fun E nC cap j _ T q hq => by
  have := early (E := E) (nC := nC) (cap := cap) (j := j) T q hq {} (base_init ..) (Nat.zero_le _) fun _ c => absurd rfl c
  unfold bnd PC.ε PC.η at this
  refine Rat.le_trans this (le_of_eq' ?_)
  rw [show (([] : TieTab).length + q : Nat) = q from Nat.zero_add q, Rat.div_def (q : Rat), Rat.div_def 1 (2 ^ 407), Rat.one_mul]

end E2E.AS
