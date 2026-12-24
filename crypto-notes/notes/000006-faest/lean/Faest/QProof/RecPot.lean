import Faest.QProof.RecLocal
/-! The potential and its evolution. -/
namespace Faest
namespace Rc
open Prog
variable {m d : Nat} {J : Type}

noncomputable def Pot (L LT : List Query) (ω : List Query → Fn m → Rat) (g : PState m d) : Rat :=
  sp LT (fun S => Wt L (ω S)) g
noncomputable def NL (L : List Query) (g : PState m d) : Rat := Wt L (fun _ => 1) g

def recd (H : Fn m) (S : List Query) : Cache m := S.map fun x => (x, H x)
noncomputable def om (P : Fn m → Cache m → Prop) (ign S : List Query) (H : Fn m) : Rat :=
  ind (P H (recd H (S.filter (· ∉ ign))))
noncomputable def dg (t : Nat) (S : List Query) (_ : Fn m) : Rat := ind (t < S.length)

variable {L LT : List Query}
theorem NL_nonneg (g : PState m d) : 0 ≤ NL L g := Wt_nonneg (fun _ => by decide) g
theorem Pot_nonneg {ω} (h : ∀ S H, 0 ≤ ω S H) (g : PState m d) : 0 ≤ Pot L LT ω g :=
  sp_nonneg (fun S g => Wt_nonneg (h S) g) g
theorem Pot_mono {ω ω'} (h : ∀ S H, ω S H ≤ ω' S H) (g : PState m d) : Pot L LT ω g ≤ Pot L LT ω' g :=
  sp_mono (fun S _ g => Wt_mono (h S) g) g

theorem sp_fam {ws} {l : List J} {U : J → PState m d → PState m d} (h : ∀ j, Comm ws (U j)) (G : Form m d) (g) :
    lsum l (fun j => sp ws G (U j g)) = sp ws (fun S g => lsum l fun j => G S (U j g)) g := by
  rw [sp_lsum]; exact lsum_congr fun j _ => sp_op (h j) G g

theorem Pot_fam_eq {l : List J} {U : J → PState m d → PState m d} (h : ∀ j, Comm LT (U j))
    (e : ∀ ω g, lsum l (fun j => Wt L ω (U j g)) = Wt L ω g) (ω g) :
    lsum l (fun j => Pot L LT ω (U j g)) = Pot L LT ω g := by
  unfold Pot; rw [sp_fam h]; simp only [e]

theorem Pot_op_le {U : PState m d → PState m d} (h : Comm LT U) {ω}
    (e : ∀ S g, Wt L (ω S) (U g) ≤ Wt L (ω S) g) (g) : Pot L LT ω (U g) ≤ Pot L LT ω g := by
  unfold Pot; rw [sp_op h]; exact sp_mono (fun S _ g => e S g) g

theorem Pot_front {x} (hx : x ∈ LT) {ω : List Query → Fn m → Rat} (h : ∀ S S', S.Perm S' → ω S = ω S')
    (g : PState m d) : Pot L LT ω g = sp (LT.erase x) (tr x fun S => Wt L (ω S)) g :=
  sp_perm (List.perm_cons_erase hx) (fun S S' p g => by simp only [h S S' p]) g

theorem dg_perm (t) (S S' : List Query) (p : S.Perm S') : (dg t S : Fn m → Rat) = dg t S' := by
  funext H; simp only [dg, p.length_eq]

variable {l : List J} {v : J → BitVec m → QState d → QState d}

theorem Wt_ind (p : Prop) (g : PState m d) : Wt L (fun _ => ind p) g = ind p * NL L g := by
  unfold NL Wt E0; rw [← Es_mul_left]; simp

theorem tr_dg_ge {x} (hx : x ∈ L) (t S) (g : PState m d) :
    ind (t < S.length) * NL L g ≤ tr x (fun S => Wt L (dg t S)) S g := by
  have := Wt_PA_PB_le hx g
  have := NL_nonneg (L := L) (PB x g)
  have := NL_nonneg (L := L) (PA x g)
  simp only [tr]
  rw [show (dg t S : Fn m → Rat) = fun _ => ind (t < S.length) from rfl,
    show (dg t (x :: S) : Fn m → Rat) = fun _ => ind (t < S.length + 1) from rfl, Wt_ind, Wt_ind]
  unfold NL at *
  by_cases e : t < S.length
  · rw [ind_true e, ind_true (by omega)]; grind
  · have := Rat.mul_nonneg (ind_nonneg (t < S.length + 1)) ‹0 ≤ Wt L (fun _ => 1) (PB x g)›
    rw [ind_false e]; grind

theorem tr_app_le (h : Iso l v) {x} (hx : x ∈ L) {ω : List Query → Fn m → Rat} {c : Rat} {S}
    (h1 : ∀ H, ω S H ≤ c) (h2 : ∀ H, ω (x :: S) H ≤ c) (g : PState m d) :
    lsum l (fun j => tr x (fun S => Wt L (ω S)) S (app v x j g)) ≤ c * NL L g := by
  have e : ∀ g : PState m d, Wt L (fun _ => c) g = c * NL L g := fun g => by
    unfold NL Wt E0; rw [← Es_mul_left]; simp
  rw [← e, ← h.wt L _ x]
  refine lsum_mono fun j _ => ?_
  rw [← Wt_pyth hx (fun _ _ => rfl)]
  have := Wt_mono (L := L) h1 (PA x (app v x j g))
  have := Wt_mono (L := L) h2 (PB x (app v x j g))
  simp only [tr]; grind

theorem deg_in (h : Iso l v) (hn : LT.Nodup) {x} (hx : x ∈ LT) (hL : x ∈ L) (t) (g : PState m d) :
    lsum l (fun j => Pot L LT (dg (t + 1)) (app v x j g)) ≤ Pot L LT (dg t) g := by
  simp only [Pot_front hx (dg_perm _)]
  rw [sp_fam fun j => h.comm hn.not_mem_erase j]
  refine sp_mono (fun S _ g => Rat.le_trans (tr_app_le h hL ?_ ?_ g) (tr_dg_ge hL t S g)) g
  · exact fun _ => ind_mono (by omega)
  · exact fun _ => ind_mono (by simp)

theorem pot_out (h : Iso l v) {x} (hx : x ∉ LT) (ω) (g : PState m d) :
    lsum l (fun j => Pot L LT ω (app v x j g)) = Pot L LT ω g :=
  Pot_fam_eq (fun j => h.comm hx j) (fun ω g => h.wt L ω x g) ω g

theorem deg_any (h : Iso l v) (hn : LT.Nodup) {x} (hL : x ∈ L) (t) (g : PState m d) :
    lsum l (fun j => Pot L LT (dg (t + 1)) (app v x j g)) ≤ Pot L LT (dg t) g := by
  by_cases hx : x ∈ LT
  · exact deg_in h hn hx hL t g
  · rw [pot_out h hx]; exact Pot_mono (fun _ _ => ind_mono (by omega)) g

variable {tags : List Tag} {P : Fn m → Cache m → Prop} {n : Nat} {δ : Tag → Rat}

theorem mem_recd {H : Fn m} {S e} : e ∈ recd H S ↔ e.1 ∈ S ∧ e.2 = H e.1 := by
  simp only [recd, List.mem_map]
  exact ⟨fun ⟨x, a, b⟩ => b ▸ ⟨a, rfl⟩, fun ⟨a, b⟩ => ⟨e.1, a, by rw [← b]⟩⟩
theorem om_le (hP : RecP tags P n δ) {ign ign' S S'} (h : ∀ x ∈ S, x ∉ ign → x ∈ S' ∧ x ∉ ign') (H : Fn m) :
    om P ign S H ≤ om P ign' S' H :=
  ind_mono (hP.mono H _ _ fun e he _ => by
    simp only [mem_recd, List.mem_filter, decide_eq_true_eq] at he ⊢
    exact ⟨h _ he.1.1 he.1.2, he.2⟩)
theorem om_perm (hP : RecP tags P n δ) (ign) (S S' : List Query) (p : S.Perm S') : om P ign S = om P ign S' :=
  funext fun H => Rat.le_antisymm (om_le hP (fun _ a b => ⟨p.mem_iff.1 a, b⟩) H)
    (om_le hP (fun _ a b => ⟨p.mem_iff.2 a, b⟩) H)
theorem P_upd (hP : RecP tags P n δ) {x : Query} (ht : x.tag ∈ tags) (H a c) : P (upd H x a) c ↔ P H c :=
  have k : ∀ q : Query, q.tag ∉ tags → upd H x a q = H q := fun _ hq => upd_ne _ _ fun e => hq (e ▸ ht)
  ⟨hP.off _ _ c k, hP.off _ _ c fun q hq => (k q hq).symm⟩
theorem recd_upd {x S} (hx : x ∉ S) (H : Fn m) (a) : recd (upd H x a) S = recd H S :=
  List.map_congr_left fun y hy => by rw [upd_ne _ _ fun (e : y = x) => hx (e ▸ hy)]

theorem pot_ign (hP : RecP tags P n δ) (h : Iso l v) (hn : LT.Nodup) {x ign} (hx : x ∈ LT) (hL : x ∈ L)
    (ht : x.tag ∈ tags) (hi : x ∈ ign) (g : PState m d) :
    lsum l (fun j => Pot L LT (om P ign) (app v x j g)) ≤ Pot L LT (om P ign) g := by
  simp only [Pot_front hx (om_perm hP _)]
  rw [sp_fam fun j => h.comm hn.not_mem_erase j]
  refine sp_mono (fun S hs g => ?_) g
  have nx : x ∉ S := fun e => hn.not_mem_erase (hs.subset e)
  have e : om P ign (x :: S) = om P ign S := by funext H; simp [om, hi]
  have f : ∀ g : PState m d, tr x (fun S => Wt L (om P ign S)) S g = Wt L (om P ign S) g := fun g => by
    simp only [tr, e]
    exact Wt_pyth hL (fun H a => by
      simp only [om, P_upd hP ht, recd_upd fun k => nx (List.mem_filter.1 k).1]) g
  simp only [f, h.wt]; exact Rat.le_refl

theorem NL_sp {ws} (h : ∀ y ∈ ws, y ∈ L) (g : PState m d) : sp ws (fun _ => NL L) g = NL L g :=
  sp_const (fun y hy g => Wt_PA_PB_le (h y hy) g) g

theorem pot_tri (hP : RecP tags P n δ) (h : Iso l v) (hn : LT.Nodup) (hT : ∀ y ∈ LT, y ∈ L ∧ y.tag ∈ tags)
    {x ign} (hx : x ∈ LT) (hi : x ∉ ign) {r : Rat} (hr : 5 * δ x.tag ≤ r * r) {t} (htn : t ≤ n)
    {g : PState m d} (hd : Pot L LT (dg t) g ≤ 0) :
    Tri (lsum l fun j => Pot L LT (om P ign) (app v x j g)) (Pot L LT (om P ign) g) r (NL L g) := by
  intro s hs
  have ⟨hL, ht⟩ := hT x hx
  rw [Pot_front hx (dg_perm _)] at hd
  simp only [Pot_front hx (om_perm hP _)]
  rw [sp_fam fun j => h.comm hn.not_mem_erase j,
    ← NL_sp (ws := LT.erase x) (fun y hy => (hT y (List.mem_of_mem_erase hy)).1), ← sp_mul, ← sp_mul,
    ← sp_mul, ← sp_add]
  refine Rat.le_trans ?_ ((fun (a : Rat) {b : Rat} (k : b ≤ 0) => (show a + b ≤ a by grind)) _ hd)
  rw [← sp_add]
  refine sp_mono (fun S hS g => ?_) g
  have nx : x ∉ S := fun e => hn.not_mem_erase (hS.subset e)
  have nx' : x ∉ S.filter (· ∉ ign) := fun k => nx (List.mem_filter.1 k).1
  have b := tr_dg_ge hL t S g
  have N0 := NL_nonneg (L := L) g
  by_cases e : t < S.length
  · have a := tr_app_le h hL (ω := om P ign) (S := S) (fun _ => ind_le_one _) (fun _ => ind_le_one _) g
    rw [ind_true e] at b
    have c1 : 0 ≤ tr x (fun S => Wt L (om P ign S)) S g :=
      Rat.add_nonneg (Wt_nonneg (fun _ => ind_nonneg _) _) (Wt_nonneg (fun _ => ind_nonneg _) _)
    have c2 := Rat.mul_nonneg (show 0 ≤ 1 + s by grind) c1
    have c3 := Rat.mul_nonneg (show 0 ≤ 1 + 1 / s by have := one_div_pos hs; grind) (Rat.mul_nonneg (sq_pos r) N0)
    grind
  · rw [ind_false e] at b
    have k := Wt_tri h hL (ω := om P ign (x :: S)) (fun _ => ind_nonneg _) hr
      (fun H => P H (recd H (S.filter (· ∉ ign)))) (fun H a => by rw [P_upd hP ht, recd_upd nx'])
      (fun H p => Rat.le_antisymm (ind_le_one _) (by
        have := om_le hP (ign := ign) (S := S) (S' := x :: S) (fun _ a b => ⟨List.mem_cons_of_mem _ a, b⟩) H
        rwa [om, ind_true p] at this))
      (fun H p => by
        have sub := (List.filter_sublist (p := (· ∉ ign)) (l := S)).trans (hS.trans List.erase_sublist)
        have keys : (recd H (S.filter (· ∉ ign))).map (·.1) = S.filter (· ∉ ign) := by simp [recd, Function.comp_def]
        refine Rat.le_trans (avg_mono fun a => ?_) (hP.step H _ x ht (by rw [keys]; exact hn.sublist sub)
          (fun e he => (hT _ (sub.subset (mem_recd.1 he).1)).2)
          (by have := List.length_filter_le (· ∉ ign) S; simp only [recd, List.length_map]; omega)
          (by rw [keys]; exact nx') p)
        have : (x :: S).filter (· ∉ ign) = x :: S.filter (· ∉ ign) := by simp [hi]
        rw [om, this, P_upd hP ht]
        have := recd_upd nx' H a
        simp only [recd, List.map_cons, upd_same] at this ⊢
        rw [this]; exact Rat.le_refl) g s hs
    have k' : lsum l (fun j => tr x (fun S => Wt L (om P ign S)) S (app v x j g)) ≤
      (1 + s) * tr x (fun S => Wt L (om P ign S)) S g + (1 + 1 / s) * (r * r * NL L g) := k
    grind

end Rc
end Faest
