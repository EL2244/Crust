import Model.PH.Fit
import Model.PB.Truth
namespace E2E.PB.Tr
open Lean.Grind MM Fields Classical Skel E2E.PB
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] pickPts selOf bShare vShare

def Func (h : VH) : Prop := ∀ x y, (.hash x, .y y) ∈ h → look h.tbl x = some y
def HFit (h : VH) (n : Nat) : Prop := ∀ R p a, h.pars[n]? = some R →
  OnLine R fun j l => ∃ w v, h.Formed n j w v ∧ w.share v = some (p, a, l)
theorem onLine_none {R : Par} {F : Id → List FP → Prop} (h : ∀ j l, ¬ F j l) : OnLine R F :=
  ⟨0, fun _ _ => 0, fun _ => 0, fun _ => Fit.const _ _ _ _, fun j l c => absurd c (h j l)⟩
attribute [local irreducible] phNo in
theorem share_cases {w : What} {v : Vec} {p a l} (h : w.share v = some (p, a, l)) :
    (∃ st I L, w = .v st I L ∧ phNo I = p ∧ a = 1 ∧ l = v.p) ∨ ∃ G I L, w = .row G I L ∧ phNo I = p ∧ a = 2 ∧ l = v.p.take 1 := by
  cases w with
  | v st I L => cases h; exact .inl ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  | row G I L => cases h; exact .inr ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  | _ => cases h
theorem last_mem {I : List Nat} (s : Shape I) : 1024 + phNo I ∈ I := by
  have e : 1024 + phNo I = I.getLastD 0 := by have := s.2.2.2.1; unfold phNo; omega
  rw [e]
  cases I with
  | nil => exact absurd s.2.1 (by decide)
  | cons a l => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
theorem reads_one {τ τ' : Tb} (c : ∀ b y y', look τ b = some y → look τ' b = some y' → y = y') : ∀ (l : List Bytes) (ys ys' : List Y),
    l.map (look τ) = ys.map some → l.map (look τ') = ys'.map some → ys = ys'
  | [], [], [], _, _ => rfl
  | b :: l, y :: ys, y' :: ys', u, v => by
    simp only [List.map_cons, List.cons.injEq] at u v
    rw [c b y y' u.1 v.1, reads_one c l ys ys' u.2 v.2]
  | [], _ :: _, _, u, _ | _ :: _, [], _, u, _ | [], [], _ :: _, _, u | _ :: _, _ :: _, [], _, u => by cases u
theorem seed_one {E : Env} {τ τ' : Tb} {A μ ψ ws o o'} (c : ∀ b y y', look τ b = some y → look τ' b = some y' → y = y')
    (a : SeedT E τ A μ ψ ws o) (b : SeedT E τ' A μ ψ ws o') : o = o' :=
  List.ext_getElem (a.1.trans b.1.symm) fun u h1 h2 => by
    have hw := List.getElem?_eq_getElem (a.1 ▸ h1)
    obtain ⟨d, ys, a1, a2, a3⟩ := a.2 u _ _ hw (List.getElem?_eq_getElem h1)
    obtain ⟨d', ys', b1, b2, b3⟩ := b.2 u _ _ hw (List.getElem?_eq_getElem h2)
    obtain rfl := c _ _ _ a1 b1
    obtain rfl := reads_one c _ _ _ a2 b2
    exact a3.symm.trans b3

attribute [local irreducible] phNo
variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} (hI : Inv E cap k j (h, g)) (fn : Func h)
variable {n : Nat} {R : Par} {x : Fix} (hb : IsBat g n R x)
include hI fn hb
/-- One phase number has one form v. -/
theorem one_v {i st I L v i' st' I' L' v'} (a : h.Formed n i (.v st I L) v) (b : h.Formed n i' (.v st' I' L') v') (e : phNo I = phNo I') :
    st' = st ∧ I' = I ∧ L' = L := by
  obtain ⟨s1, i1, M, u, tr, μ, k1, o, τ, ⟨n1, l1, _, _, d1, _, t1, rfl⟩, f1, m1, a1, a2, a3, a4⟩ := Tr.v' hI hb (.inr ⟨_, a⟩)
  obtain ⟨s2, i2, M', u', tr', μ', k2, o', τ', ⟨n2, l2, _, _, d2, _, t2, rfl⟩, f2, m2, b1, b2, b3, b4⟩ := Tr.v' hI hb (.inr ⟨_, b⟩)
  obtain ⟨sh, -, fr, -⟩ := psi' hI hb (.inr ⟨_, f1⟩)
  have lm := last_mem (psi' hI hb (.inr ⟨_, f2⟩)).1
  rw [← e] at lm
  obtain ⟨rfl, rfl⟩ := (fr _ _ _ _ f2).resolve_right fun c => c _ (last_mem sh) lm
  obtain rfl := (tz' hI l1 (.inr ⟨_, t1⟩)).2 _ l2 _ _ _ _ t2
  have c : ∀ b y y', look τ b = some y → look τ' b = some y' → y = y' := fun b y y' p q =>
    Option.some.inj ((fn _ _ (m1 _ _ p)).symm.trans (fn _ _ (m2 _ _ q)))
  obtain rfl := c _ _ _ a1 b1
  obtain rfl := c _ _ _ a2 b2
  have := (List.map_inj_right fun _ _ => Option.some.inj).1 (seed_one c a3 b3)
  exact ⟨s2.trans s1.symm, rfl, by rw [b4, a4, this]⟩
theorem fit_v {i st I L v} (a : h.Formed n i (.v st I L) v) :
    OnLine R fun j l => ∃ w v, h.Formed n j w v ∧ w.share v = some (phNo I, 1, l) := by
  obtain ⟨hn, -, ω, t, r⟩ := id hb
  obtain ⟨b, ka, -, -, -, ft⟩ := entries_on hI hn r
  have f := fun u => (ft ((R.hon R.S).filter fun i => ∃ v, h.Formed n i (.v st I L) v) (.v st I L) (fun i => g.entry E k n i (.v st I L))
    List.filter_sublist.subset (fun i m => by
      obtain ⟨v, c⟩ := decide_eq_true_iff.1 (List.mem_filter.1 m).2
      exact hI.1.form _ _ _ _ c ▸ c) rfl u).1
  obtain ⟨q, hq⟩ := axiomOfChoice f
  refine ⟨L.length, fun u i => q u (ptP i), _, fun u => ⟨q u, (hq u).1, fun _ _ => rfl, (hq u).2.2⟩, ?_⟩
  rintro i' l ⟨w, v', c, s⟩
  obtain ⟨st', I', L', rfl, e, -, rfl⟩ | ⟨_, _, _, -, -, z, -⟩ := share_cases s
  · obtain ⟨rfl, rfl, rfl⟩ := one_v hI fn hb a c e.symm
    have m := (ready' hI hb (.inr ⟨_, c⟩) rfl).1
    have ev := hI.1.form _ _ _ _ c
    have ln : v'.p.length = L'.length := by rw [ev]; exact (form_len E _ _ (.v st' I' L') nofun).1
    refine ⟨m, ext_getD 0 (by rw [ln, tab_len]) fun u hu => ?_⟩
    rw [tab_getD, if_pos (ln ▸ hu), ev]
    exact (hq u).2.1 i' (List.mem_filter.2 ⟨m, decide_eq_true_iff.2 ⟨_, c⟩⟩)
  · cases z
theorem fit_row {i G I L v} (a : h.Formed n i (.row G I L) v) :
    OnLine R fun j l => ∃ w v, h.Formed n j w v ∧ w.share v = some (phNo I, 2, l) := by
  obtain ⟨ω, t, h', cs, r, hR, -, -, c, -, vs, -, -, eL⟩ := run_bat hI hb (.inr ⟨_, a⟩)
  obtain ⟨o1, -, b, fa, -⟩ := hI.2.kb n hb.1 R ω t x r
  have fs := FitS.add fa (fitS_at hR.S_cor (R.hon R.S) (g.hid k n))
  have one : ∀ u, Fit ptP R.f (R.hon R.S) (fun i => (L.map (bShare ((famKB R ω t x i).add ((g.hid k n).at R.cOld i)))).getD u 0)
      ((L.map (bShare (b.add (g.hid k n)))).getD u 0) := fun u => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[u]? with
    | none => exact Fit.const _ _ _ _
    | some y => exact Alg.bShare_fit fs y
  obtain ⟨-, ⟨i0, st0, L0, v0, f0⟩, tr⟩ := row' hI hb (.inr ⟨_, a⟩)
  obtain ⟨-, -, -, -, -, -, -, o, -, -, -, -, -, -, -, e0⟩ := Tr.v' hI hb (.inr ⟨_, f0⟩)
  have all : ∀ j st L' v, h.Formed n j (.v st I L') v → L' = (viewsOf E g.s R x.cs n).rows I (flatP o) := fun _ _ _ _ f =>
    (one_v hI fn hb f0 f rfl).2.2.trans e0
  refine ⟨1, fun _ i => bOf (L.map (bShare ((famKB R ω t x i).add ((g.hid k n).at R.cOld i)))) 0, fun _ => _,
    fun _ => (one _).sub (one _), ?_⟩
  rintro i' l ⟨w, v', f, s⟩
  obtain ⟨_, _, _, -, -, z, -⟩ | ⟨G', I', L', rfl, e, -, rfl⟩ := share_cases s
  · cases z
  obtain ⟨-, ⟨i1, st1, L1, v1, f1⟩, tr'⟩ := row' hI hb (.inr ⟨_, f⟩)
  obtain rfl := (one_v hI fn hb f0 f1 e.symm).2.1
  obtain rfl : L' = L := (tr' _ all).trans (tr _ all).symm
  obtain ⟨m, ps⟩ := ready' hI hb (.inr ⟨_, f⟩) rfl
  obtain ⟨cs', p⟩ := ps i' m
  refine ⟨m, ?_⟩
  rw [hI.1.form _ _ _ _ f]
  show [bOf (L'.map (bShare (g.tout k n i'))) 0] = [_]
  refine congrArg (fun z => [bOf z 0]) (List.map_congr_left fun y hy => ?_)
  have lt : y.1 < 160 := by
    rw [eL] at hy
    obtain ⟨u, hu, m2⟩ := List.mem_flatMap.1 (List.of_mem_zip (a := y.1) (b := y.2) hy).1
    have := (mem_kits hu).1; have := (T_le hR c).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m2; omega
  rw [bShare_lc ((famKB R ω t x i').add ((g.hid k n).at R.cOld i')) _ b 0 (fun u hu => ?_) y lt]
  · grind
  unfold G2.tout
  simp only [r, hb.1, if_true]
  rw [o1 i' cs' p]
  simp only [Sec.add, (dpr_low R ω t (g.lt n) i').1 u hu, (priv_low R _ i').1 u hu]; grind
omit hb in
theorem hfit (hn : n ∈ g.s.lin) : HFit h n := fun R p a pr => by
  by_cases c : ∃ j l w v, h.Formed n j w v ∧ w.share v = some (p, a, l)
  case neg => exact onLine_none fun j l z => c ⟨j, l, z⟩
  obtain ⟨i, l, w, v, f, s⟩ := c
  obtain ⟨R', ω, t, x, h', cs, r, -, -, -, -, lf⟩ := run' hI (.inr ⟨_, f⟩)
  obtain rfl := Option.some.inj (pr.symm.trans (par_of_run hI.1 r))
  obtain ⟨st, I, L, rfl, rfl, rfl, -⟩ | ⟨G, I, L, rfl, rfl, rfl, -⟩ := share_cases s
  · exact fit_v hI fn ⟨hn, lf.1, ω, t, r⟩ f
  · exact fit_row hI fn ⟨hn, lf.1, ω, t, r⟩ f

end E2E.PB.Tr
