import Model.TR.EnA
import Model.TR.IdC
namespace E2E.TR.En
set_option linter.unusedSectionVars false
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.PL
attribute [local irreducible] unifT
variable {K : Kem1} [Tb K] {α : Type}

theorem no_open {c : Cx} {s : RWorld K} {x : SB K} {P m ρ} : ¬ Open c s x {} P m ρ := fun h => nomatch h.2
theorem sound0 : Sound (K := K) ({}, {}) := by
  constructor <;> first | rfl | (intros; rename_i h; cases h; done) | (intros; simp_all [look]; done)
theorem no_two {Q : RProc K} {rid : Y} : ¬ Two ({} : Sh K) Q rid := fun h => nomatch h.1
theorem rinv0 (c : Cx) : RInv (K := K) c {} ({}, {}) {} (z0 c.cap) := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ h => nomatch h⟩, rfl, fun _ h => (nomatch h), Nat.zero_le _⟩ <;> constructor
  case same => exact ⟨rfl, rfl, rfl, rfl, fun n k _ => by cases n <;> rfl, fun _ _ h => nomatch h⟩
  case sound => exact sound0
  case line => exact fun _ _ _ => ⟨fun h => (nomatch h), fun ⟨_, _, _, h, _⟩ => absurd h no_open⟩
  case waits => exact fun _ _ _ _ _ h => nomatch h.entry
  case unused => exact fun _ _ h => by simp [z0, iw0, h]
  case bats => exact ⟨List.nodup_nil, List.nodup_nil, Nat.zero_le _, fun _ h => (nomatch h), fun _ => 0, rfl, rfl,
    fun _ _ h => absurd h no_two, fun _ h => nomatch h⟩
  case alts => exact ⟨Nat.le_refl _, fun _ h => (nomatch h), fun _ _ h => absurd h no_two⟩
  case ps => exact ⟨fun _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ _ _ _ h => nomatch h⟩
  case said => exact ⟨rfl, fun _ h => (nomatch h), fun _ _ _ _ _ h => nomatch h⟩
  case taught => exact ⟨fun _ h => (nomatch h), fun _ _ _ _ _ h => nomatch h⟩
  all_goals first
    | (simp [z0, iw0, look, VSt.init, LinkSrc]; done)
    | (intros; exact absurd ‹Open _ _ _ _ _ _ _› no_open)
    | (intros; exact absurd (And.left ‹Top _ _ _ _ _ _ _›) no_open)
    | (intros; exact absurd ‹Two _ _ _› no_two)
    | (intro _ h; cases h; done)
    | (intro _ _ h; cases h; done)
    | (intro _ _ _ h; cases h; done)

theorem liftB_run (cd : Codec) (nk cm : Nat) (P : Prog Bytes Y α) (x : SB K) (G : α → Rat) :
    ((liftB P).run (kse K cd nk cm) x).E (fun r => G r.1) = (P.run (lazy (univ Y)) x.1.τ).E fun r => G r.1 := by
  induction P generalizing x with
  | ret a => simp [liftB, run]
  | coin d k ih => simp only [liftB, run, E_bind]; exact E_congr _ fun b => ih b x
  | ask b k ih =>
    have st : ∀ F : BA K × SB K → Rat, (kse K cd nk cm x (.hash b)).E F =
        (lazy (univ Y) x.1.τ b).E fun r => F (.y r.1, ({ x.1 with τ := r.2 }, x.2)) := fun F => by
      show ((Prog.wrap (boxG cd true) (kemSys K.toKem nk cm false).step) x (.hash b)).E F = _
      exact (E_map _ _ _).trans ((E_bind _ _ _).trans (E_congr _ fun r => E_pure _ _))
    simp only [liftB, getY, Prog.bind, run, E_bind, st]
    exact E_congr _ fun r => ih r.1 _
theorem guess_step (E : Env) (S : Sys EngQ RunOut) (N : Nat) (v : VSt) (τ : Table Bytes Y) (es : List S.σ) (n : Nat) (p : Party)
    (g : Gs) (G : VA × VSt × Table Bytes Y × List S.σ → Rat) :
    (vStep E S N (v, (τ, es)) (.guess n p g)).E G = G (.bit (decide (g.Ok E v.disk p)), (v, (τ, es))) := by
  simp only [vStep_eq, Prog.wrap, vault, E_map, run, E_pure]

variable {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K}
theorem born_of (H : RInv c s x σ z) {k : Key} (h : RBorn s k) : ∃ n, n < z.w.1.runs.length ∧ Born z.w.1 n k := by
  obtain ⟨hd, p, h1, h2⟩ := h
  obtain ⟨n, r, p', g1, g2, g3⟩ := H.inv.wrote hd p k h1
  exact ⟨n, (List.getElem?_eq_some_iff.1 g1).1, ⟨p', g3⟩, r, g1, g2.trans h2⟩
theorem signed_of (H : RInv c s x σ z) {k : Key} {m : Bytes} (h : Signed c.W z.w.1 k m) : RSigned c.U s k m := by
  obtain ⟨n, r, k', j, I, v, h1, -, h3, h4, h5⟩ := h
  have I0 := H.inv.toInv0
  unfold World.Said at h5; rw [I0.said.same] at h5
  obtain ⟨⟨rid, e⟩, he, q⟩ := List.mem_map.1 h5
  injection q with q1 q2; dsimp only at q1 q2; subst q1 q2
  obtain ⟨κ, ⟨P, th, th', u, L, ps, w, all⟩, rfl, rfl, rfl⟩ := I0.said.psi _ _ _ _ _ he
  obtain ⟨Q, tw⟩ := I0.ridok _ (I0.said.rids _ he)
  have er : r = σ.rid c.cap Q.hd Q.name κ.1 := Option.some.inj (h1.symm.trans (I0.eng Q _ tw).1.2.1)
  obtain ⟨R, _, ρ, co, -, e1, e2⟩ := I0.two_core tw
  have same : ∀ {A t t' a}, PSent c s x σ A κ t t' a → A.hd = R.hd := fun g => by
    obtain ⟨_, _, _, _, a, -, b, -⟩ := g.rdy
    obtain ⟨_, c0⟩ := a.core'
    exact (c0.same_rid I0.sound co (b.trans e1.symm)).1
  obtain ⟨_, _, _, _, a, -, -, ⟨kb, rd, -⟩, -⟩ := ps.rdy
  obtain ⟨_, c0⟩ := a.core'
  have me : P.i ∈ (c.U.par P.hd).S := c0.holder kb fun q => by have := c0.pre_ba kb q; omega
  refine ⟨P.hd, κ.1, k', κ.2.1, κ.2.2.1, κ.2.2.2.take 32, (c.U.par P.hd).S.filter fun j => j = P.i ∨ j ∈ L, kb,
    by rw [same ps, ← h3, er, e2]; rfl, h4, ps.ok.2.1.1, (nodup_of_ltL c0.static.ok.S_sorted).filter _, List.filter_sublist.subset, w.1, w.2,
    List.ne_nil_of_mem (tw_mem_hon.2 ⟨List.mem_filter.2 ⟨me, by simp⟩, c0.static.hon⟩), fun i hi => ?_⟩
  obtain ⟨a1, a2⟩ := tw_mem_hon.1 hi
  obtain ⟨a1, a3⟩ := List.mem_filter.1 a1
  rw [List.take_append_drop]
  rcases of_decide_eq_true a3 with rfl | a3
  · exact ps.log.1
  · obtain ⟨A, _, _, _, g, rfl⟩ := all i (tw_mem_hon.2 ⟨a1, a2⟩) a3
    rw [same ps, ← same g]; exact g.log.1

theorem E_false {Q A τ : Type} (st : Step τ Q A) (t : τ) : ((Prog.ret false : Prog Q A Bool).run st t).E (fun z => ind z.1) = 0 := by
  simp [run]
theorem end_forged (H : RInv c s x σ z) (o : Key × Bytes × Bytes) :
    ((rforged (RSigned c.U) c.E o s).run (kse K c.cd c.nk c.cm) x).E (fun u => ind u.1)
      ≤ ((forged (Signed c.W) o z.w.1).run (vst c.E c.cap (unifT Om)) z.w.2).Pr (·.1) := by
  unfold rforged Dist.Pr
  split
  case isFalse => rw [E_false]; exact E_nonneg _ fun _ => ind_nonneg _
  rename_i h
  obtain ⟨n, hn, hb⟩ := born_of H h.1
  unfold forged
  split
  · rename_i m _
    rw [if_neg fun g => h.2 (signed_of H g), liftB_run c.cd c.nk c.cm _ x ind, H.inv.same.tau]
    generalize z.w = w
    obtain ⟨W, v, τ, L⟩ := w
    refine Rat.le_trans ?_ (le_of_eq' ((E_bind _ _ _).trans (forge_step c.E engL c.cap.run v τ L m o.1 o.2.1 o.2.2 _)).symm)
    exact E_mono _ fun r => le_of_eq' (E_pure (r.1, v, r.2, L) fun z => ind z.1).symm
  · rename_i e
    exact absurd (decide_eq_true hb) (List.find?_eq_none.1 e n (List.mem_range.2 hn))
theorem end_guessed (H : RInv c s x σ z) (o : (Party × Nat) × Vec) :
    ((rguessed c.E o s).run (kse K c.cd c.nk c.cm) x).E (fun u => ind u.1)
      ≤ ((guessed (place c.cap σ o) z.w.1).run (vst c.E c.cap (unifT Om)) z.w.2).Pr (·.1) := by
  unfold rguessed Dist.Pr
  by_cases h : ∃ d, (s.disk o.1.1)[o.1.2]? = some d ∧ Hit d.share o.2
  case neg => rw [decide_eq_false h, E_false]; exact E_nonneg _ fun _ => ind_nonneg _
  obtain ⟨d, hd, hit⟩ := h
  exact hit.elim
theorem end_keyed (H : RInv c s x σ z) (o : Key × (Nat → Int)) :
    ((rkeyed c.E o s).run (kse K c.cd c.nk c.cm) x).E (fun u => ind u.1) ≤
      ((Prog.ret (decide ((∃ n, Born z.w.1 n o.1) ∧ Short o.2 ∧ tOf (c.E.xa o.1.ρ) o.2 = o.1.t)) : Prog VQ VA Bool).run
        (vst c.E c.cap (unifT Om)) z.w.2).Pr (·.1) := by
  unfold rkeyed Dist.Pr
  simp only [run, E_pure]
  by_cases h : RBorn s o.1 ∧ Short o.2 ∧ tOf (c.E.xa o.1.ρ) o.2 = o.1.t
  · obtain ⟨n, _, hb⟩ := born_of H h.1
    rw [decide_eq_true h, decide_eq_true (p := (∃ n, Born z.w.1 n o.1) ∧ _) ⟨⟨n, hb⟩, h.2⟩]
    exact Rat.le_refl
  · rw [decide_eq_false h]; exact ind_nonneg _

end E2E.TR.En
