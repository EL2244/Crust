import Frm.AdPlainInv
import Frm.AdField
namespace Frm.Ad.Eng
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Comp.Ad (Common Both recouple')
open Comp.Ls (simSys drawStep before_draw)
set_option linter.unusedSectionVars false
section
variable {K Pt Pb L X O A C α : Type} [CommRing K] [Mod K X] [Mod K O] {S : Sch K Pt X O} {B : BoxPar Pt X O} {D : Dist (Hid Pt X)}
  (R : Src Pt Pb X A C) {val : R.σ → Nat → X}

noncomputable def sysP (S : Sch K Pt X O) (B : BoxPar Pt X O) (v : Nat → X)
    (mv : Hid Pt X → Hid Pt X × Aux Pt L X O → List Pt → Hid Pt X) :
    Step (XS Pt Pb L X O R.σ) (QQ Pt L X O A) (AA Pt Pb L X O C) := fun x q => match q with
  | .inl (.inr i) => if S.fit (i :: x.2.2.1) then .pure (.inl (.inr ()), (x.1,
      (shift (K := K) (dm S x.2.2.1 (i :: x.2.2.1) v) x.2.1, (i :: x.2.2.1, x.2.2.2)))) else .zero
  | q => sysB R S B mv x q
noncomputable def realP (S : Sch K Pt X O) (B : BoxPar Pt X O) :
    Step (List Pt × (PZ Pt Pb L X O × R.σ)) (QQ Pt L X O A) (AA Pt Pb L X O C) := (plain S B .zero R fun _ _ => 0).sys.step
theorem realP_hon (c z s q) (G) : (realP (L := L) R S B (c, (z, s)) (.inl (.inl q))).E G =
    ((plainH B c z q).run R.hon s).E fun r => G (.inl (.inl r.1.1), (c, (r.1.2, r.2))) := by
  show (((((plainH B c z q).run R.hon s).map fun r => (r.1.1, (r.1.2, r.2))).map
    fun r => ((.inl r.1 : BB Pb O ⊕ Unit), (c, r.2))).map fun r => ((.inl r.1 : AA Pt Pb L X O C), r.2)).E G = _
  simp only [E_map]
theorem realP_fall (c x i) : realP (L := L) R S B (c, x) (.inl (.inr i)) =
    (if S.fit (i :: c) then Dist.pure (.inr (), (i :: c, x)) else .zero).map fun r => (.inl r.1, r.2) := rfl
theorem realP_net (c z s q) (G) : (realP (L := L) R S B (c, (z, s)) (.inr (.inl (.inl q)))).E G =
    G (.inr (.inl (.inl (ans S c z.sh z.tags z.got q).1)), (c, ({ z with got := (ans S c z.sh z.tags z.got q).2 }, s))) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (E_pure _ _))))
theorem realP_src (c z s a) (G) : (realP (L := L) R S B (c, (z, s)) (.inr (.inl (.inr a)))).E G =
    (R.adv s a).E fun r => G (.inr (.inl (.inr r.1)), (c, (z, r.2))) := by
  show ((((R.adv s a).map fun r => ((.inr r.1 : ED Pt L X O ⊕ C), (z, r.2))).map
    fun r => ((.inl r.1 : (ED Pt L X O ⊕ C) ⊕ List Pt), (c, r.2))).map fun r => ((.inr r.1 : AA Pt Pb L X O C), r.2)).E G = _
  simp only [E_map]
theorem realP_who (x) (G) : (realP (L := L) R S B x (.inr (.inr ()))).E G = G (.inr (.inr x.1), x) := (E_map _ _ _).trans (E_pure _ _)

def RelP (S : Sch K Pt X O) (B : BoxPar Pt X O) (val : R.σ → Nat → X) (v : Nat → X) (x : List Pt × (PZ Pt Pb L X O × R.σ))
    (y : XS Pt Pb L X O R.σ) : Prop :=
  val x.2.2 = v ∧ x.2.2 = y.2.2.2.2 ∧ x.1 = y.2.2.1 ∧ x.2.1.got = y.1.2.2.2 ∧
    InvP S B v x.2.1 (shift (K := K) y.2.1 y.1.1) y.2.2.2.1 x.1
theorem real_stepP (hS : S.Ok B) (hR : Fixed R val) (v x y) (q) (h : RelP R S B val v x y) (f f' : _ → Rat)
    (hf : ∀ a t t', RelP R S B val v t t' → f (a, t) ≤ f' (a, t')) :
    (realP (L := L) R S B x q).E f ≤ (sysP R S B v (fun d t _ => shift (K := K) d t.1) y q).E f' := by
  obtain ⟨c, z, t⟩ := x
  obtain ⟨⟨u, c0, L0, gots⟩, d, c', b, t'⟩ := y
  obtain ⟨hv, e, e', e'', h⟩ := h
  simp only at hv e e' e'' h
  subst e e' e'' hv
  have hc := h.cache
  have ag : Agree (val t) z.c := hc ▸ h.agree
  rcases q with (q | i) | q
  · rw [realP_hon]; simp only [sysP, sysB, E_map]
    cases q with
    | info i g =>
      rw [bH_info, plainH, E_run_map, hc]
      exact read1_le hR ag fun r e _ v a => hf _ _ _ ⟨v, rfl, rfl, rfl, h.ext hS e a⟩
    | get i r => rw [bH_get, plainH, ← h.got]; simp only [Prog.run, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, h⟩
    | opn i r =>
      rw [bH_opn, plainH]
      split
      · rename_i ok
        rw [E_run_map, hc]
        refine readAll_le hR _ _ _ _ ag fun x e s v a => hf _ _ _ ⟨v, rfl, rfl, rfl, ?_⟩
        cases hx : x.1.1 with
        | false => exact h.ext hS e a
        | true => exact (h.ext hS e a).opn ok.2.2.1 ok.2.2.2 (s hx)
      · simp only [Prog.run, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, h⟩
  · rw [realP_fall]; simp only [sysP, E_map]
    split
    · rename_i hi
      rw [E_pure, E_pure]
      have := h.fall hS hi
      rw [mv_eq, shift_shift] at this
      exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, this⟩
    · rw [E_zero_dist, E_zero_dist]; exact Rat.le_refl
  · simp only [sysP, sysB, E_map, E_step, h.entries hS]
    have n := shift_nil (K := K) (shift (K := K) d u)
    rcases q with ((⟨i, r, e⟩ | ⟨g, j⟩ | _ | i) | a) | _
    · rw [realP_net]; simp only [out, ans, E_pure]
      by_cases p : Passes S c z.tags i r e
      · obtain ⟨p1, p2⟩ := h.passes hS p
        simp only [p, if_true, allow, eq_true p1, p2]
        exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, by rw [n]; exact h.take p1.1⟩
      · simp only [p, if_false]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, by rw [n]; exact h⟩
    · rw [realP_net]; simp only [out, ans, E_pure]
      by_cases hj : j ∈ c
      · simp only [hj, if_true, h.peek hS hj]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, by rw [n]; exact h⟩
      · simp only [hj, if_false]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, by rw [n]; exact h⟩
    · rw [realP_net]; simp only [out, ans, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, by rw [n]; exact h⟩
    · rw [realP_net]; simp only [out, ans, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, by rw [n]; exact h⟩
    · rw [realP_src]; simp only [out, E_map]
      exact E_mono_supp fun _ hr => hf _ _ _ ⟨hR.adv _ _ _ hr, rfl, rfl, rfl, by rw [n]; exact h⟩
    · rw [realP_who]; simp only [out, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, by rw [n]; exact h⟩

theorem supp_bHP (hR : Fixed R val) {c : List Pt} {b : BSt Pt Pb L X O} {s q r} (a : Agree (val s) b.c)
    (hr : (bH R B c (b, s) q).Supp r) : val r.2.2 = val s ∧ Agree (val s) r.2.1.c := by
  refine supp_of_mono (P := fun r : BB Pb O × (BSt Pt Pb L X O × R.σ) => val r.2.2 = val s ∧ Agree (val s) r.2.1.c) (fun G G' h => ?_) hr
  cases q with
  | info i g => rw [bH_info, bH_info]; exact read1_le hR a fun r _ _ v a => h _ ⟨v, a⟩
  | get i r => rw [bH_get, bH_get]; exact h _ ⟨rfl, a⟩
  | opn i r =>
    rw [bH_opn, bH_opn]
    split
    · exact readAll_le hR _ _ _ _ a fun x _ _ v a => h _ ⟨v, a⟩
    · exact h _ ⟨rfl, a⟩
theorem supp_outP (hR : Fixed R val) {u : Hid Pt X} {c T gots} {b : BSt Pt Pb L X O} {s q r} (h : (out R S u c T gots b s q).Supp r) :
    val r.2.2.2 = val s := by
  rcases q with ((⟨i, r, e⟩ | ⟨g, j⟩ | _ | i) | a) | _
  · cases supp_pure h; rfl
  · cases supp_pure h; rfl
  · cases supp_pure h; rfl
  · cases supp_pure h; rfl
  · obtain ⟨_, hy, rfl⟩ := supp_map h; exact hR.adv _ _ _ hy
  · cases supp_pure h; rfl
def GoodP (S : Sch K Pt X O) (B : BoxPar Pt X O) (D : Dist (Hid Pt X)) (val : R.σ → Nat → X) (v : Nat → X)
    (p : PX Pt Pb L X O R.σ) : Prop := Good S B D p ∧ val p.2.2.2.2 = v ∧ Agree v p.2.2.2.1.c
theorem stepsP {solve} (hS : S.Ok B) (hD : S.Fair D) (hs : Solves B solve) (hR : Fixed R val) (v) (p : PX Pt Pb L X O R.σ) (q)
    (h : GoodP R S B D val v p) :
    Common (GoodP R S B D val v) (fun p => Kp K p.1.1 p.1.2.1) mk (sysP R S B v fun d t _ => shift (K := K) d t.1)
      (sysP R S B v fun _ => catchUp S solve) p q ∨
    Both D (GoodP R S B D val v) (fun p => Kp K p.1.1 p.1.2.1) mk (sysP R S B v fun d t _ => shift (K := K) d t.1)
      (sysP R S B v fun _ => catchUp S solve) p q := by
  obtain ⟨⟨c0, l0, gots⟩, d, c, b, t⟩ := p
  obtain ⟨⟨h0, h1, h2, h3, h4, h5⟩, hv, ag⟩ := h
  simp only at h0 h1 h2 h3 h4 h5 hv ag
  subst hv
  rcases q with (q | i) | q
  · refine .inl ⟨fun _ => (bH R B c (b, t) q).map fun r => (.inl (.inl r.1), ((c0, l0, gots), (d, (c, r.2)))),
      fun u G => ?_, fun u G => ?_, fun _ _ _ => rfl, fun u r hr => ?_⟩
    · simp only [sysP, sysB, mk, E_map]
    · simp only [sysP, sysB, mk, E_map]
    · obtain ⟨y, hy, rfl⟩ := supp_map hr
      have a := supp_bH R hS h4 hy
      exact ⟨⟨⟨h0, h1, h2, fun _ x => a.2 (h3 x), a.1, h5⟩, supp_bHP R hR ag hy⟩, fun _ h => h⟩
  · refine .inl ⟨fun _ => if S.fit (i :: c) then .pure (.inl (.inr ()), ((c0, l0, gots),
      (shift (K := K) (dm S c (i :: c) (val t)) d, (i :: c, (b, t))))) else .zero, fun u G => ?_, fun u G => ?_,
      fun _ _ _ => rfl, fun u r hr => ?_⟩
    · by_cases hf : S.fit (i :: c) <;> simp only [sysP, mk, hf, if_true, if_false, E_zero_dist, E_pure]
    · by_cases hf : S.fit (i :: c) <;> simp only [sysP, mk, hf, if_true, if_false, E_zero_dist, E_pure]
    · by_cases hf : S.fit (i :: c)
      · rw [if_pos hf] at hr; cases supp_pure hr
        exact ⟨⟨⟨h0, hf, fun _ x => List.mem_cons_of_mem _ (h2 x), h3, h4, h5.fallP hS hD h1 hf h2 h3 h4 ag⟩, rfl, ag⟩, fun _ h => h⟩
      · rw [if_neg hf] at hr; obtain ⟨_, hw, _⟩ := hr; cases hw
  · have sp : ∀ x ∈ l0, x.2.1.fn (solve (eqs l0)) = x.2.2 := fun x hx =>
      hs (eqs l0) (fun p hp => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp; exact ⟨_, (h4 x (h3 hx)).2.1⟩)
        ⟨b.c.val B.x0, fun p hp => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp; exact (h4 x (h3 hx)).2.2.2.symm⟩
        (x.2.1.fn, x.2.2) (List.mem_map.2 ⟨x, hx, rfl⟩)
    have e : ∀ u, S.mv c0 c (solve (eqs l0)) (back S c0 c (solve (eqs l0)) d u) = shift (K := K) d u := fun u => by
      rw [back, ← shift_shift, ← mv_eq, mv_back]
    refine .inr ⟨back S c0 c (solve (eqs l0)) d, S.mv c0 c (solve (eqs l0)), S.mv c c0 (solve (eqs l0)),
      fun u => (out R S u c (b.log.map (S.entry c u)) gots b t q).map fun r => (.inr r.1, ((c, b.log, r.2.1), (nil0 (K := K), (c, r.2.2)))),
      (h5 _ sp).2, (h5 _ sp).1, hD.move _ _ h0 h1 _, mv_back _ _ _, fun u G => ?_, fun u G => ?_, fun u r hr => ?_⟩
    · simp only [sysP, sysB, mk, E_map, E_step, e]
    · simp only [sysP, sysB, mk, E_map, E_step, catchUp_eq]
    · obtain ⟨y, hy, rfl⟩ := supp_map hr
      have a := supp_out R hy
      refine ⟨⟨⟨h1, h1, fun _ h => h, fun x hx => a.1 ▸ hx, fun x hx => ?_, gap_nil _ _⟩, supp_outP R hR hy, a.2 ▸ ag⟩,
        fun s hs => ⟨hs.mono h2 h3, fun u => ?_, fun u => ?_⟩⟩
      · have := h4 x (a.1 ▸ hx); simp only [a.2]; exact this
      · have hs : Kp K c b.log s := hs
        dsimp only
        rw [hs.entries]
        rcases q with ((_ | ⟨g, j⟩ | _ | _) | _) | _ <;> try rfl
        by_cases hj : j ∈ c
        · simp only [out, ans, hj, if_true, hs.2.2 j hj]
        · simp only [out, ans, hj, if_false]
      · obtain ⟨d', rfl⟩ := hs.1
        funext g k; exact swap K _ _ _
theorem drop_stepP {solve} (v) (x : XS Pt Pb L X O R.σ) (y) (q) (h : y = (x.1, x.2.2)) (f f' : _ → Rat)
    (hf : ∀ a (t : XS Pt Pb L X O R.σ) t', t' = (t.1, t.2.2) → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (sysP R S B v (fun _ => catchUp S solve) x q).E f ≤ (simSys (step S A C (catchUp S solve)) (dH R S B) (dA R S B) y q).E f' := by
  rcases q with (q | i) | q
  · exact drop_step R x y _ h f f' hf h0
  · subst h
    obtain ⟨t, d, c, x⟩ := x
    simp only [sysP, simSys, Few.two, dH_inr, E_map]
    split
    · rw [E_pure, E_pure]; exact hf _ _ _ rfl
    · rw [E_zero_dist, E_zero_dist]; exact Rat.le_refl
  · subst h
    obtain ⟨t, d, c, x⟩ := x
    simp only [sysP, sysB, simSys, Few.two, E_map]; exact E_mono _ fun _ => hf _ _ _ rfl

theorem wholeP {solve} (hS : S.Ok B) (hD : S.Fair D) (hs : Solves B solve) (hR : Fixed R val)
    (T : Prog (QQ Pt L X O A) (AA Pt Pb L X O C) α) (g : α → Rat) (hg : ∀ x, 0 ≤ g x) :
    ((((D.bind fun u => R.init.map fun s => (({ sh := S.deal (val s) u } : PZ Pt Pb L X O), s)).map
      fun s => (([] : List Pt), s)).bind (T.run (realP R S B))).map Prod.fst).E g ≤
    (((((R.init.map fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt Pb L X O), s)).map fun s => (([] : List Pt), s)).map
      fun s => ((none : Option (Hid Pt X × Aux Pt L X O)), s)).bind
      (T.run (simSys (drawStep (step S A C (catchUp S solve)) (D.map fun u => (u, ([], [], fun _ => [])))) (dH R S B)
        (dA R S B)))).map Prod.fst).E g := by
  simp only [E_map, E_bind]
  rw [E_comm]
  refine E_mono _ fun s => Rat.le_trans ?_ (before_draw _ _ _ _ T _ g hg)
  let p0 : PX Pt Pb L X O R.σ := (([], [], fun _ => []), (nil0 (K := K), ([], (⟨fun _ => none, [], []⟩, s))))
  have one : ∀ u, D.Supp u → (T.run (realP R S B) ([], ({ sh := S.deal (val s) u }, s))).E (fun r => g r.1) ≤
      (T.run (sysP R S B (val s) fun d t _ => shift (K := K) d t.1) (mk u p0)).E fun r => g r.1 := fun u hu =>
    run_sim (RelP R S B val (val s)) (fun x y q h f f' hf _ => real_stepP R hS hR _ x y q h f f' hf) T _ _
      ⟨rfl, rfl, rfl, rfl, by rw [show shift (K := K) (mk u p0).2.1 (mk u p0).1.1 = u from shift_nil u]; exact InvP.start hS (hD.zero u hu)⟩
      _ _ (fun _ _ _ _ => Rat.le_refl) fun _ => hg _
  have two := recouple' D (GoodP R S B D val (val s)) (fun p => Kp K p.1.1 p.1.2.1) mk _ _ (fun p q => stepsP R hS hD hs hR _ p q) g T p0
    (fun _ => 1) ⟨⟨hS.start, hS.start, fun _ h => h, fun _ h => h, fun _ h => (by cases h), gap_nil _ _⟩, rfl, fun _ _ h => by cases h⟩
    fun _ _ _ => rfl
  simp only [Rat.one_mul] at two
  refine Rat.le_trans (E_mono_supp one) ?_
  rw [two, E_map]
  exact E_mono _ fun u => run_sim (fun x y => y = (x.1, x.2.2)) (drop_stepP R _) T _ _ rfl _ _ (fun _ _ _ _ => Rat.le_refl) fun _ => hg _

/-- **An ordinary dealer, tags and one-round openings realize F_open with adaptive corruptions**, on any source whose values are fixed
at the start, with no error, if the simulator can solve the opened linear equations. -/
theorem plain_realizes (S : Sch K Pt X O) (B : BoxPar Pt X O) (hS : S.Ok B) {D : Dist (Hid Pt X)} (hD : S.Fair D)
    {solve : List (((Nat → X) → O) × O) → Nat → X} (hs : Solves B solve) {R : Src Pt Pb X A C} {val} (hR : Fixed R val) :
    Realizes 0 (plain (L := L) S B D R val) (sim S solve D A C) (boxA S.fit B R) := by
  intro α T g hg
  rw [Rat.add_zero, Prog.out, Prog.out, ideal_eq]
  exact wholeP R hS hD hs hR T g fun x => (hg x).1

/-- **Shamir sharing of degree d by an ordinary dealer, tags and one-round openings among 2d + 1 parties realize F_open with up to d
adaptive corruptions**, if the simulator can solve the opened equations. -/
theorem plain_shamir {pt inv : Pt → K} {d m : Nat} (hu : ∀ i, inv i * pt i = 1) (hd : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1)
    {B : BoxPar Pt X O} (ha : ∀ G φ, B.adm G φ → Lin K G φ ∧ ∀ g ∈ G, g < m) (hq : ∀ W, B.Q W → W.Nodup ∧ 2 * d + 1 ≤ W.length)
    {xs : List X} (hn : xs.Nodup) (hx : ∀ x, x ∈ xs) {solve} (hs : Solves B solve) {R : Src Pt Pb X A C} {val} (hR : Fixed R val) :
    Realizes 0 (plain (L := L) (shamir X O pt inv d m) B (uniform xs pt d m) R val)
      (sim (shamir X O pt inv d m) solve (uniform xs pt d m) A C) (boxA (·.length ≤ d) B R) :=
  plain_realizes _ B (shamir_ok hu hd ha hq) (uniform_fair hn hx) hs hR
end

/-- **Openings in the field on an ordinary dealer**, with Gaussian elimination as the solver. -/
theorem plain_field {K Pt Pb L X O A C : Type} [Field K] [DecidableEq K] [Mod K X] [Mod K O] {m : Nat} {bs xs : List X}
    {pt inv : Pt → K} (h : Setup K pt inv xs bs) (d : Nat) {co : List (O → K)}
    (cl : ∀ c ∈ co, ∀ a b (r : K), c (a + r ⋆ b) = c a + r * c b) {V : O → Prop}
    (ci : ∀ a b, V a → V b → (∀ c ∈ co, c a = c b) → a = b) (x0 : X) {R : Src Pt Pb X A C} {val} (hR : Fixed R val) :
    Realizes 0 (plain (L := L) (shamir X O pt inv d m) (fieldBox K d m V x0) (uniform xs pt d m) R val)
      (sim (shamir X O pt inv d m) (solveK bs co m) (uniform xs pt d m) A C) (boxA (·.length ≤ d) (fieldBox K d m V x0) R) :=
  plain_shamir (B := fieldBox K d m V x0) h.hu h.hd (fun _ _ a => a.1) (fun _ q => q) h.hn h.hx
    (solveK_solves' (B := fieldBox K d m V x0) h.hb cl (fun _ _ a u v k => ci _ _ (a.2 u) (a.2 v) k) fun _ _ a => a.1) hR

end Frm.Ad.Eng
