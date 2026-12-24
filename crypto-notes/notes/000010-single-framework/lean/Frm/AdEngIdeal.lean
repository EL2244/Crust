import Frm.AdEngHyb
namespace Frm.Ad.Eng
open Skel Skel.Dist Classical Lean.Grind
open Comp.Ad (Pres Common Both)
set_option linter.unusedSectionVars false
variable {K Pt Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {S : Sch K Pt X O} {B : BoxPar Pt X O} {D : Dist (Hid Pt X)}
  (R : Src Pt Pb X A C)

abbrev PX (Pt Pb L X O σ : Type) := Aux Pt L X O × (Hid Pt X × BX Pt Pb L X O σ)
def mk {σ : Type} (u : Hid Pt X) (p : PX Pt Pb L X O σ) : XS Pt Pb L X O σ := ((u, p.1), p.2)
def Kp (K : Type) [CommRing K] [Mod K X] (c : List Pt) (l : List (Ent Pt L X O)) (s : Hid Pt X → Hid Pt X) : Prop :=
  (∃ d, s = shift (K := K) d) ∧ (∀ x ∈ l, ∀ u, x.2.1.fn (s u · x.1) = x.2.1.fn (u · x.1)) ∧ ∀ j ∈ c, ∀ u g, s u g j = u g j
theorem Kp.mono {c c' : List Pt} {l l' : List (Ent Pt L X O)} {s} (h : Kp K c' l' s) (hc : c ⊆ c') (hl : l ⊆ l') : Kp K c l s :=
  ⟨h.1, fun x hx => h.2.1 x (hl hx), fun j hj => h.2.2 j (hc hj)⟩
theorem Kp.entries {c : List Pt} {l : List (Ent Pt L X O)} {s} (h : Kp K c l s) (c' : List Pt) (u : Hid Pt X) :
    l.map (S.entry c' (s u)) = l.map (S.entry c' u) := List.map_congr_left fun x hx => by simp only [Sch.entry, h.2.1 x hx]
def back (S : Sch K Pt X O) (c0 c : List Pt) (y : Nat → X) (d : Hid Pt X) : Hid Pt X → Hid Pt X :=
  shift (K := K) (shift (K := K) (dm S c c0 y) d)
def Gap (S : Sch K Pt X O) (_B : BoxPar Pt X O) (D : Dist (Hid Pt X)) (c0 : List Pt) (l0 : List (Ent Pt L X O)) (d : Hid Pt X)
    (c : List Pt) : Prop := ∀ y, (∀ x ∈ l0, x.2.1.fn y = x.2.2) → Pres D (back S c0 c y d) ∧ Kp K c0 l0 (back S c0 c y d)
def Good (S : Sch K Pt X O) (B : BoxPar Pt X O) (D : Dist (Hid Pt X)) {σ : Type} (p : PX Pt Pb L X O σ) : Prop :=
  S.fit p.1.1 ∧ S.fit p.2.2.1 ∧ p.1.1 ⊆ p.2.2.1 ∧ p.1.2.1 ⊆ p.2.2.2.1.log ∧ Logged B p.2.2.2.1 ∧ Gap S B D p.1.1 p.1.2.1 p.2.1 p.2.2.1
theorem gap_nil (c : List Pt) (l : List (Ent Pt L X O)) : Gap S B D c l (nil0 (K := K)) c := fun y _ => by
  have e : back S c c y (nil0 (K := K)) = id := by
    funext u g k
    simp only [back, shift, dm, nil0, id, show S.ell c k - S.ell c k = 0 by grind, add_zs, Key.add_zero K]
  exact ⟨by rw [e]; exact fun _ => rfl, ⟨_, rfl⟩, by rw [e]; exact fun _ _ _ => rfl, by rw [e]; exact fun _ _ _ _ => rfl⟩
theorem cut_fn (hS : S.Ok B) {G φ} (a : B.adm G φ) (y : Nat → X) : φ (S.cut y) = φ y :=
  (hS.adm _ _ a).1.reads _ _ fun g hg => if_pos ((hS.adm _ _ a).2 g hg)
theorem Gap.fall (hS : S.Ok B) (hD : S.Fair D) {c0 c : List Pt} {l0 : List (Ent Pt L X O)} {d : Hid Pt X} {b : BSt Pt Pb L X O} {i : Pt}
    (h : Gap S B D c0 l0 d c) (h1 : S.fit c) (hf : S.fit (i :: c)) (hc : c0 ⊆ c) (hl : l0 ⊆ b.log) (lg : Logged B b) :
    Gap S B D c0 l0 (shift (K := K) (dm S c (i :: c) (b.c.val 0)) d) (i :: c) := fun y hy => by
  obtain ⟨p, _, k2, k3⟩ := h y hy
  have e : back S c0 (i :: c) y (shift (K := K) (dm S c (i :: c) (b.c.val 0)) d) =
      fun u => S.mv (i :: c) c y (S.mv c (i :: c) (b.c.val 0) (back S c0 c y d u)) := by
    funext u g k
    simp only [back, shift, dm, Sch.mv, ← Mod.add_assoc (K := K)]
    rw [swap K _ ((S.ell c k - S.ell c0 k) ⋆ S.cut y g), comb,
      show S.ell c k - S.ell c0 k + (S.ell (i :: c) k - S.ell c k) = S.ell (i :: c) k - S.ell c0 k by grind]
  refine ⟨by
      rw [e]
      exact fun G => (p fun u => G (S.mv (i :: c) c y (S.mv c (i :: c) (b.c.val 0) u))).trans
        ((hD.move _ _ h1 hf _ fun u => G (S.mv (i :: c) c y u)).trans (hD.move _ _ hf h1 _ G)),
    ⟨_, rfl⟩, fun x hx u => ?_, fun j hj u g => ?_⟩
  · have a := (lg x (hl hx)).2.1
    rw [e, ← k2 x hx u]
    simp only [Sch.mv]
    rw [(hS.adm _ _ a).1.lin, (hS.adm _ _ a).1.lin, lg.cut hS (hl hx), cut_fn hS a, hy x hx, comb,
      show S.ell c x.1 - S.ell (i :: c) x.1 + (S.ell (i :: c) x.1 - S.ell c x.1) = 0 by grind, add_zs]
  · rw [e, ← k3 j hj u g]
    simp only [Sch.mv, hS.hid _ h1 j (hc hj), hS.hid _ hf j (List.mem_cons_of_mem _ (hc hj)), show (0 : K) - 0 = 0 by grind, add_zs]

theorem supp_bH (hS : S.Ok B) {c : List Pt} {b : BSt Pt Pb L X O} (lg : Logged B b) {s q r} (hr : (bH R B c (b, s) q).Supp r) :
    Logged B r.2.1 ∧ b.log ⊆ r.2.1.log := by
  refine supp_of_mono (P := fun r : BB Pb O × (BSt Pt Pb L X O × R.σ) => Logged B r.2.1 ∧ b.log ⊆ r.2.1.log) (fun G G' h => ?_) hr
  cases q with
  | info i g => rw [bH_info, bH_info]; exact read1_mono _ _ _ _ _ fun r e _ => h _ ⟨lg.ext hS e, fun _ x => x⟩
  | get i r => rw [bH_get, bH_get]; exact h _ ⟨lg, fun _ x => x⟩
  | opn i r =>
    rw [bH_opn, bH_opn]
    split
    · rename_i ok
      refine readAll_mono _ _ _ _ _ fun x e s => h _ ?_
      cases hx : x.1.1 with
      | false => exact ⟨lg.ext hS e, fun _ x => x⟩
      | true =>
        refine ⟨fun y hy => ?_, fun _ x => List.mem_cons_of_mem _ x⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨ok.2.2.1, ok.2.2.2, s hx, rfl⟩
        · exact lg.ext hS e y hy
    · exact h _ ⟨lg, fun _ x => x⟩
theorem supp_out {u : Hid Pt X} {c T gots} {b : BSt Pt Pb L X O} {s q r} (h : (out R S u c T gots b s q).Supp r) :
    r.2.2.1.log = b.log ∧ r.2.2.1.c = b.c := by
  rcases q with ((⟨i, r, e⟩ | ⟨g, j⟩ | _ | i) | a) | _
  · cases supp_pure h; dsimp only; split
    · unfold allow; split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · cases supp_pure h; exact ⟨rfl, rfl⟩
  · cases supp_pure h; exact ⟨rfl, rfl⟩
  · cases supp_pure h; exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := supp_map h; exact ⟨rfl, rfl⟩
  · cases supp_pure h; exact ⟨rfl, rfl⟩
theorem mv_back (c c' : List Pt) (y : Nat → X) (u : Hid Pt X) : S.mv c' c y (S.mv c c' y u) = u := by
  funext g k; simp only [Sch.mv, comb, show S.ell c k - S.ell c' k + (S.ell c' k - S.ell c k) = 0 by grind, add_zs]
theorem catchUp_eq (solve) (t : Hid Pt X × Aux Pt L X O) (f : List Pt) :
    catchUp S solve t f = S.mv t.2.1 f (solve (eqs t.2.2.1)) t.1 := by
  unfold catchUp; split
  · next h => funext g k; simp only [Sch.mv, h, show S.ell t.2.1 k - S.ell t.2.1 k = 0 by grind, add_zs]
  · rfl

theorem steps {solve} (hS : S.Ok B) (hD : S.Fair D) (hs : Solves B solve) (p : PX Pt Pb L X O R.σ) (q) (h : Good S B D p) :
    Common (Good S B D) (fun p => Kp K p.1.1 p.1.2.1) mk (sysB R S B fun d t _ => shift (K := K) d t.1)
      (sysB R S B fun _ => catchUp S solve) p q ∨
    Both D (Good S B D) (fun p => Kp K p.1.1 p.1.2.1) mk (sysB R S B fun d t _ => shift (K := K) d t.1)
      (sysB R S B fun _ => catchUp S solve) p q := by
  obtain ⟨⟨c0, l0, gots⟩, d, c, b, t⟩ := p
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  simp only at h0 h1 h2 h3 h4 h5
  rcases q with (q | i) | q
  · refine .inl ⟨fun _ => (bH R B c (b, t) q).map fun r => (.inl (.inl r.1), ((c0, l0, gots), (d, (c, r.2)))),
      fun u G => ?_, fun u G => ?_, fun _ _ _ => rfl, fun u r hr => ?_⟩
    · simp only [sysB, mk, E_map]
    · simp only [sysB, mk, E_map]
    · obtain ⟨y, hy, rfl⟩ := supp_map hr
      have a := supp_bH R hS h4 hy
      exact ⟨⟨h0, h1, h2, fun _ x => a.2 (h3 x), a.1, h5⟩, fun _ h => h⟩
  · refine .inl ⟨fun _ => if S.fit (i :: c) then .pure (.inl (.inr ()), ((c0, l0, gots),
      (shift (K := K) (dm S c (i :: c) (b.c.val 0)) d, (i :: c, (b, t))))) else .zero, fun u G => ?_, fun u G => ?_,
      fun _ _ _ => rfl, fun u r hr => ?_⟩
    · by_cases hf : S.fit (i :: c) <;> simp only [sysB, mk, hf, if_true, if_false, E_zero_dist, E_pure]
    · by_cases hf : S.fit (i :: c) <;> simp only [sysB, mk, hf, if_true, if_false, E_zero_dist, E_pure]
    · by_cases hf : S.fit (i :: c)
      · rw [if_pos hf] at hr; cases supp_pure hr
        exact ⟨⟨h0, hf, fun _ x => List.mem_cons_of_mem _ (h2 x), h3, h4, h5.fall hS hD h1 hf h2 h3 h4⟩, fun _ h => h⟩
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
    · simp only [sysB, mk, E_map, E_step, e]
    · simp only [sysB, mk, E_map, E_step, catchUp_eq]
    · obtain ⟨y, hy, rfl⟩ := supp_map hr
      have a := supp_out R hy
      refine ⟨⟨h1, h1, fun _ h => h, fun x hx => a.1 ▸ hx, fun x hx => ?_, gap_nil _ _⟩,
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

end Frm.Ad.Eng
