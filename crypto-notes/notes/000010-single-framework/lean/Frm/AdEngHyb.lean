import Frm.AdEngInv
namespace Frm.Ad.Eng
open Skel Skel.Prog Skel.Dist Classical Lean.Grind
set_option linter.unusedSectionVars false
variable {K Pt Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {S : Sch K Pt X O} {B : BoxPar Pt X O} (R : Src Pt Pb X A C)

abbrev BX (Pt Pb L X O σ : Type) := List Pt × (BSt Pt Pb L X O × σ)
abbrev QQ (Pt L X O A : Type) := (BH Pt L X O ⊕ Pt) ⊕ ((EN Pt L X O ⊕ A) ⊕ Unit)
abbrev AA (Pt Pb L X O C : Type) := (BB Pb O ⊕ Unit) ⊕ ((ED Pt L X O ⊕ C) ⊕ List Pt)
noncomputable def bH (B : BoxPar Pt X O) (c : List Pt) : Step (BSt Pt Pb L X O × R.σ) (BH Pt L X O) (BB Pb O) :=
  ((box (par B c)).on R).hon
noncomputable def dA (S : Sch K Pt X O) (B : BoxPar Pt X O) :
    Step (BX Pt Pb L X O R.σ) ((BN Pt L X O ⊕ A) ⊕ Unit) ((BD Pt L X O ⊕ C) ⊕ List Pt) := (boxA S.fit B R).adv
theorem dA_who (x) : dA (L := L) R S B x (.inr ()) = .pure (.inr x.1, x) := rfl
theorem dA_log (c b s) (G) : (dA (L := L) R S B (c, (b, s)) (.inl (.inl .log))).E G = G (.inl (.inl (.log b.log)), (c, (b, s))) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (E_pure _ _)))
theorem dA_src (c b s a) (G) : (dA (L := L) R S B (c, (b, s)) (.inl (.inr a))).E G =
    (R.adv s a).E fun r => G (.inl (.inr r.1), (c, (b, r.2))) := by
  show (((R.adv s a).map fun r => ((.inr r.1 : BD Pt L X O ⊕ C), (b, r.2))).map fun r => (.inl r.1, (c, r.2))).E G = _
  simp only [E_map]
noncomputable def allow (c : List Pt) (b : BSt Pt Pb L X O) (i : Pt) (r : Req Pt L X O) : BSt Pt Pb L X O :=
  if b.Asked i r ∧ ∀ j ∈ r.W, mem c j = false → b.Asked j r then { b with allowed := (i, r) :: b.allowed } else b
theorem dA_allow (c b s i r) (G : BX Pt Pb L X O R.σ → Rat) :
    (dA (L := L) R S B (c, (b, s)) (.inl (.inl (.allow i r)))).E (fun x => G x.2) = G (c, (allow c b i r, s)) := by
  show ((((Prog.run R.hon (if b.Asked i r ∧ ∀ j ∈ r.W, mem c j = false → b.Asked j r then
    Prog.ret ((.bit true : BD Pt L X O), { b with allowed := (i, r) :: b.allowed }) else .ret (.bit false, b)) s).map
    fun r => (r.1.1, (r.1.2, r.2))).map fun r => ((.inl r.1 : BD Pt L X O ⊕ C), r.2)).map
    fun r => ((.inl r.1 : (BD Pt L X O ⊕ C) ⊕ List Pt), (c, r.2))).E (fun x => G x.2) = _
  unfold allow
  by_cases h : b.Asked i r ∧ ∀ j ∈ r.W, mem c j = false → b.Asked j r
  · simp only [eq_true h, if_true, Prog.run, E_map, E_pure]
  · simp only [eq_false h, if_false, Prog.run, E_map, E_pure]
noncomputable def out (S : Sch K Pt X O) (u : Hid Pt X) (c : List Pt) (T : List (Ent Pt L X O)) (got : Got Pt L X O)
    (b : BSt Pt Pb L X O) (s : R.σ) :
    (EN Pt L X O ⊕ A) ⊕ Unit → Dist (((ED Pt L X O ⊕ C) ⊕ List Pt) × Got Pt L X O × (BSt Pt Pb L X O × R.σ))
  | .inl (.inl (.take i r e)) => .pure (.inl (.inl (ans S c u T got (.take i r e)).1), (ans S c u T got (.take i r e)).2,
      (if Passes S c T i r e then allow c b i r else b, s))
  | .inl (.inl q) => .pure (.inl (.inl (ans S c u T got q).1), got, (b, s))
  | .inl (.inr a) => (R.adv s a).map fun r => (.inl (.inr r.1), got, (b, r.2))
  | .inr _ => .pure (.inr c, got, (b, s))
theorem E_step (mv) (t : Hid Pt X × Aux Pt L X O) (c b s q) (G) :
    (wrap (step S A C mv) (dA R S B) (t, (c, (b, s))) q).E G =
      (out R S (mv t c) c (b.log.map (S.entry c (mv t c))) t.2.2.2 b s q).E fun r =>
        G (r.1, ((mv t c, (c, b.log, r.2.1)), (c, r.2.2))) := by
  simp only [wrap, step, Prog.run, dA_who, E_map, E_bind, E_pure, dA_log, E_run_map]
  rcases q with ((⟨i, r, e⟩ | ⟨g, j⟩ | _ | i) | a) | _
  · simp only [act, out, E_pure, ans]
    split
    · simp only [Prog.run, E_bind, E_pure]; exact dA_allow (S := S) (B := B) R c b s i r fun y => G (.inl (.inl (.bit true)),
        ((mv t c, (c, b.log, put t.2.2.2 i ((r, S.value r.W e) :: t.2.2.2 i))), y))
    · simp only [Prog.run, E_pure]
  all_goals simp only [act, out, Prog.run, E_pure, E_bind, dA_src, E_map]

def shift (d u : Hid Pt X) : Hid Pt X := fun g i => u g i + d g i
def dm (S : Sch K Pt X O) (c c' : List Pt) (y : Nat → X) : Hid Pt X := fun g i => (S.ell c i - S.ell c' i) ⋆ S.cut y g
theorem mv_eq (c c' : List Pt) (y : Nat → X) : S.mv c c' y = shift (K := K) (dm S c c' y) := rfl
def nil0 : Hid Pt X := fun _ _ => 0
theorem shift_nil (u : Hid Pt X) : shift (K := K) (nil0 (K := K)) u = u := by funext g i; exact Key.add_zero K _
theorem shift_shift (a b u : Hid Pt X) : shift (K := K) a (shift (K := K) b u) = shift (K := K) (shift (K := K) a b) u := by
  funext g i; exact Mod.add_assoc (K := K) _ _ _
abbrev XS (Pt Pb L X O σ : Type) := (Hid Pt X × Aux Pt L X O) × (Hid Pt X × BX Pt Pb L X O σ)
noncomputable def sysB (S : Sch K Pt X O) (B : BoxPar Pt X O) (mv : Hid Pt X → Hid Pt X × Aux Pt L X O → List Pt → Hid Pt X) :
    Step (XS Pt Pb L X O R.σ) (QQ Pt L X O A) (AA Pt Pb L X O C) := fun x q => match q with
  | .inl (.inl q) => (bH R B x.2.2.1 x.2.2.2 q).map fun r => (.inl (.inl r.1), (x.1, (x.2.1, (x.2.2.1, r.2))))
  | .inl (.inr i) => if S.fit (i :: x.2.2.1) then .pure (.inl (.inr ()), (x.1,
      (shift (K := K) (dm S x.2.2.1 (i :: x.2.2.1) (x.2.2.2.1.c.val 0)) x.2.1, (i :: x.2.2.1, x.2.2.2)))) else .zero
  | .inr q => (wrap (step S A C (mv x.2.1)) (dA R S B) (x.1, x.2.2) q).map fun r => (.inr r.1, (r.2.1, (nil0 (K := K), r.2.2)))

theorem bH_info (c b s i g) (G) : (bH (L := L) R B c (b, s) (.info i g)).E G =
    ((read1 b.c i g).run R.hon s).E fun r => G (.pub r.1.1, ({ b with c := r.1.2 }, r.2)) := (E_map _ _ _).trans (E_run_map _ _ _ _ _)
theorem bH_get (c b s i r) (G) : (bH (L := L) R B c (b, s) (.get i r)).E G =
    G (.val (if (i, r) ∈ b.allowed then some (r.fn (b.c.val B.x0)) else none), (b, s)) := (E_map _ _ _).trans (E_pure _ _)
theorem bH_opn (c b s i r) (G) : (bH (L := L) R B c (b, s) (.opn i r)).E G =
    if mem c i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then ((readAll i r.G b.c).run R.hon s).E fun x =>
      G (.bit x.1.1, ({ b with c := x.1.2, log := if x.1.1 then (i, r, r.fn (x.1.2.val B.x0)) :: b.log else b.log }, x.2))
    else G (.bit false, (b, s)) := by
  show ((Prog.run R.hon (if mem c i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then (readAll i r.G b.c).map fun x =>
    ((.bit x.1 : BB Pb O), ({ b with c := x.2, log := if x.1 then (i, r, r.fn (x.2.val B.x0)) :: b.log else b.log } : BSt Pt Pb L X O))
    else .ret (.bit false, b)) s).map fun r => (r.1.1, (r.1.2, r.2))).E G = _
  by_cases h : mem c i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn
  · simp only [eq_true h, if_true, E_map, E_run_map]
  · simp only [eq_false h, if_false, Prog.run, E_map, E_pure]

noncomputable def realS (S : Sch K Pt X O) (B : BoxPar Pt X O) :
    Step (List Pt × (Z Pt Pb L X O × R.σ)) (QQ Pt L X O A) (AA Pt Pb L X O C) := (engine S B .zero R).sys.step
theorem realS_hon (c z s q) (G) : (realS (L := L) R S B (c, (z, s)) (.inl (.inl q))).E G =
    ((engH S B c z q).run R.hon s).E fun r => G (.inl (.inl r.1.1), (c, (r.1.2, r.2))) := by
  show (((((engH S B c z q).run R.hon s).map fun r => (r.1.1, (r.1.2, r.2))).map
    fun r => ((.inl r.1 : BB Pb O ⊕ Unit), (c, r.2))).map fun r => ((.inl r.1 : AA Pt Pb L X O C), r.2)).E G = _
  simp only [E_map]
theorem realS_fall (c x i) : realS (L := L) R S B (c, x) (.inl (.inr i)) =
    (if S.fit (i :: c) then Dist.pure (.inr (), (i :: c, x)) else .zero).map fun r => (.inl r.1, r.2) := rfl
theorem realS_net (c z s q) (G) : (realS (L := L) R S B (c, (z, s)) (.inr (.inl (.inl q)))).E G =
    G (.inr (.inl (.inl (ans S c (S.share z) z.tags z.got q).1)), (c, ({ z with got := (ans S c (S.share z) z.tags z.got q).2 }, s))) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (E_pure _ _))))
theorem realS_src (c z s a) (G) : (realS (L := L) R S B (c, (z, s)) (.inr (.inl (.inr a)))).E G =
    (R.adv s a).E fun r => G (.inr (.inl (.inr r.1)), (c, (z, r.2))) := by
  show ((((R.adv s a).map fun r => ((.inr r.1 : ED Pt L X O ⊕ C), (z, r.2))).map
    fun r => ((.inl r.1 : (ED Pt L X O ⊕ C) ⊕ List Pt), (c, r.2))).map fun r => ((.inr r.1 : AA Pt Pb L X O C), r.2)).E G = _
  simp only [E_map]
theorem realS_who (x) (G) : (realS (L := L) R S B x (.inr (.inr ()))).E G = G (.inr (.inr x.1), x) := (E_map _ _ _).trans (E_pure _ _)

def Rel (S : Sch K Pt X O) (B : BoxPar Pt X O) (x : List Pt × (Z Pt Pb L X O × R.σ)) (y : XS Pt Pb L X O R.σ) : Prop :=
  x.2.2 = y.2.2.2.2 ∧ x.1 = y.2.2.1 ∧ x.2.1.got = y.1.2.2.2 ∧ Inv S B x.2.1 (shift (K := K) y.2.1 y.1.1) y.2.2.2.1 x.1
theorem real_step (hS : S.Ok B) (x y) (q) (h : Rel R S B x y) (f f' : _ → Rat) (hf : ∀ a t t', Rel R S B t t' → f (a, t) ≤ f' (a, t')) :
    (realS (L := L) R S B x q).E f ≤ (sysB R S B (fun d t _ => shift (K := K) d t.1) y q).E f' := by
  obtain ⟨c, z, t⟩ := x
  obtain ⟨⟨u, c0, L0, gots⟩, d, c', b, t'⟩ := y
  obtain ⟨e, e', e'', h⟩ := h
  simp only at e e' e'' h
  subst e e' e''
  have hc := h.cache
  rcases q with (q | i) | q
  · rw [realS_hon]; simp only [sysB, E_map]
    cases q with
    | info i g =>
      rw [bH_info, engH, E_run_map, hc]
      exact read1_mono _ _ _ _ _ fun r e _ => hf _ _ _ ⟨rfl, rfl, rfl, h.fix hS e⟩
    | get i r => rw [bH_get, engH, ← h.got]; simp only [Prog.run, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
    | opn i r =>
      rw [bH_opn, engH]
      split
      · rename_i ok
        rw [E_run_map, hc]
        refine readAll_mono _ _ _ _ _ fun x e s => hf _ _ _ ⟨rfl, rfl, rfl, ?_⟩
        cases hx : x.1.1 with
        | false => exact h.fix hS e
        | true => exact (h.fix hS e).opn hS ok.2.2.1 ok.2.2.2 (s hx)
      · simp only [Prog.run, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  · rw [realS_fall]; simp only [sysB, E_map]
    split
    · rename_i hi
      rw [E_pure, E_pure]
      have := h.fall hS hi
      rw [mv_eq, shift_shift, ← hc] at this
      exact hf _ _ _ ⟨rfl, rfl, rfl, this⟩
    · rw [E_zero_dist, E_zero_dist]; exact Rat.le_refl
  · simp only [sysB, E_map, E_step, h.entries hS]
    have n := shift_nil (K := K) (shift (K := K) d u)
    rcases q with ((⟨i, r, e⟩ | ⟨g, j⟩ | _ | i) | a) | _
    · rw [realS_net]; simp only [out, ans, E_pure]
      by_cases p : Passes S c z.tags i r e
      · obtain ⟨p1, p2⟩ := h.passes hS p
        simp only [p, if_true, allow, eq_true p1, p2]
        exact hf _ _ _ ⟨rfl, rfl, rfl, by rw [n]; exact h.take p1.1⟩
      · simp only [p, if_false]; exact hf _ _ _ ⟨rfl, rfl, rfl, by rw [n]; exact h⟩
    · rw [realS_net]; simp only [out, ans, E_pure]
      by_cases hj : j ∈ c
      · simp only [hj, if_true, h.peek hS hj]; exact hf _ _ _ ⟨rfl, rfl, rfl, by rw [n]; exact h⟩
      · simp only [hj, if_false]; exact hf _ _ _ ⟨rfl, rfl, rfl, by rw [n]; exact h⟩
    · rw [realS_net]; simp only [out, ans, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, by rw [n]; exact h⟩
    · rw [realS_net]; simp only [out, ans, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, by rw [n]; exact h⟩
    · rw [realS_src]; simp only [out, E_map]; exact E_mono _ fun _ => hf _ _ _ ⟨rfl, rfl, rfl, by rw [n]; exact h⟩
    · rw [realS_who]; simp only [out, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, by rw [n]; exact h⟩

end Frm.Ad.Eng
