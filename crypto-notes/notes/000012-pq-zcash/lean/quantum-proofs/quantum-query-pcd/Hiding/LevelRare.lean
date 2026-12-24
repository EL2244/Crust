import Hiding.LevelSums
/-! One level: steps (1) and (2) for one round or one height. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
namespace Lv
variable {M : Type} [Fintype M] {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) (r : X × Θ)
def Pr (t : ℕ) (k : Fin m) : Prop := t < S.l ∧ ¬ S.L.cell k ∧ (S.st k).1 ≤ t
def Tm (t : ℕ) (i : Fin (S.l + 1)) : Prop := i.1 ≤ t
def Nw (t : ℕ) (g : S.Rec) (k : Fin m) : Prop := S.lv (t + 1) g.2.2.2.1 k ∧ ¬ S.lv t g.2.2.2.1 k
abbrev pn (g : S.Rec) (k : Fin m) : W := S.L.pnt k (S.dat r g k) (S.L.τ ∘ g.2.2.2.1) g.1
lemma lv_mono {t v k} (h : S.lv t v k) : S.lv (t + 1) v k := h.imp (fun a => ⟨a.1, by omega⟩) fun a => ⟨a.1, by omega⟩
lemma pr_not {t s v k} (h : Pr S t k) (l : s ≤ t + 1) : ¬ S.lv s v k := fun a => a.elim (fun a => h.2.1 a.1) fun a => by have := h.1; omega
lemma pre_eq {t s n n' a b b' v v' h h'} (l : t ≤ s) (eb : t < S.l → b = b') (e : ∀ j, S.L.cell j → (S.st j).1 < s → S.L.rho v j = S.L.rho v' j)
    (ev : ∀ k, Pr S t k → v k = v' k) (eh : ∀ i, Tm S s i → h i = h' i) :
    pre S r s (Pr S t) (Tm S s) (n, a, b, v, h) = pre S r s (Pr S t) (Tm S s) (n', a, b', v', h') := by
  funext f
  refine propext (and_congr (forall₂_congr fun i x => ?_) (forall_congr' fun k => ?_))
  · simp only; rw [S.J_early r i _ (S.L.rho v') a fun j c y => e j c (lt_of_lt_of_le y x), eh i x]
  · simp only; rw [lv_eq S e]
    refine imp_congr_right fun ⟨p, _⟩ => ?_
    obtain rfl := eb p.1
    have := pt_eq S (n := n) (n' := n') k (dat_eq S r (n := n) (n' := n') (a := a) (b := b) k
      (fun j c y => e j c (by have := p.2.2; have : (S.st j).1 < S.st k := y; omega)) (eh _ (p.2.2.trans l)))
      (fun j c => congrArg _ (ev j ⟨p.1, S.L.tree_ch _ _ p.2.1 c, le_trans (S.st_ch k j c).1 p.2.2⟩)) fun c => absurd c p.2.1
    simp only [Zk.pt, Zk.raw, this, ev k p]
lemma pn_eq {t} {g g' : S.Rec} (e1 : g.1 = g'.1) (e2 : g.2.1 = g'.2.1) (e3 : g.2.2.1 = g'.2.2.1)
    (ev : ∀ k, S.lv t g.2.2.2.1 k ∨ Pr S t k → g.2.2.2.1 k = g'.2.2.2.1 k) (eh : ∀ i, Tm S t i → g.2.2.2.2 i = g'.2.2.2.2 i) (k)
    (hk : (t < S.l ∧ S.lv (t + 1) g.2.2.2.1 k) ∨ (S.l ≤ t ∧ Nw S t g k)) : pn S r g k = pn S r g' k := by
  obtain ⟨n, a, b, v, h⟩ := g
  obtain ⟨n', a', b', v', h'⟩ := g'
  obtain rfl : n = n' := e1
  obtain rfl : a = a' := e2
  obtain rfl : b = b' := e3
  rcases hk with ⟨l, c | c⟩ | ⟨l, c | c, d⟩
  · refine pt_eq S k (dat_eq S r k (fun j x y => rho_eq S (ev j (.inl (.inl ⟨x, by have : (S.st j).1 < S.st k := y; omega⟩))))
      (eh _ (by unfold Tm; omega))) (fun j x => congrArg _ (ev j ?_)) fun _ => rfl
    have := S.st_ch k j x
    by_cases y : S.L.cell j
    · exact .inl (.inl ⟨y, by have : (S.st j).1 < S.st k := this.2 y; omega⟩)
    · exact .inr ⟨l, y, by have : (S.st j).1 ≤ S.st k := this.1; omega⟩
  · omega
  · exact absurd (.inl ⟨c.1, (S.st_cell k c.1).trans_le l⟩) d
  · refine pt_eq S k (dat_eq S r k (fun j x y => rho_eq S (ev j (.inl (.inl ⟨x, (S.st_cell j x).trans_le l⟩))))
      (eh _ (by have := (S.st k).2; unfold Tm; omega))) (fun j x => congrArg _ (ev j (.inl (.inr ⟨(S.L.hid_ch _ _ _ c.1 x).1, ?_⟩)))) fun _ => rfl
    have := S.ht_ch k j (S.L.hid_tree _ _ c.1) x; omega
lemma cells_eq {g g' : S.Rec} {P : Fin m → Prop} (e : ∀ k, P k → pn S r g k = pn S r g' k) :
    S.cells (S.dat r g) g.2.2.2.1 g.1 P = S.cells (S.dat r g') g'.2.2.2.1 g'.1 P :=
  image_congr fun k hk => congrArg (fun x => some (S.bits x)) (e k (mem_filter.1 hk).2)
lemma spare_eq {g g' : S.Rec} {P : Fin m → Prop} (e : ∀ k, P k → pn S r g k = pn S r g' k) (ev : ∀ k, P k → g.2.2.2.1 k = g'.2.2.2.1 k) :
    S.spare (S.dat r g) g.2.2.2.1 g.1 P = S.spare (S.dat r g') g'.2.2.2.1 g'.1 P := by
  unfold Zk.spare; congr 1; funext z
  exact propext (forall₂_congr fun k p => by simp only [Zk.pt, Zk.raw, e k p, ev k p])
variable {j n : ℕ} {u : Zk.St C Cu Y M}
lemma sm_pre (hu : Sm S.π none j u) (room : j + S.w ≤ S.π.n0) (s Pre T g) :
    Sm S.π none (j + (S.π.iota * S.q + m)) (S.calls (pre S r s Pre T g) u) := by
  refine hu.dg (J := S.J r (Fin.last _) (S.L.rho g.2.2.2.1) g.2.1) (S := univ.image (S.pt (S.dat r g) g.2.2.2.1 g.1))
    (fun f f' a b c => ⟨fun i x => ?_, fun k x => ?_⟩) (add_le_add (Nat.mul_le_mul_left _ (S.J_card ..))
      ((card_le_card sdiff_subset).trans (card_image_le.trans (card_image_le.trans (by simp))))) (by unfold Zk.w at room; omega)
  · rw [← c.1 i x]; funext z; simp only [Zk.tb]; split_ifs with y
    · rw [LinearMap.add_apply, (S.van_iff _ _).1 a z (S.J_mono r _ _ _ _ (Fin.le_last _) y), add_zero]
    · rfl
  · rw [map_add, Pi.add_apply, b _ (mem_image_of_mem _ (mem_univ k)), add_zero, c.2 k x]
lemma cw_eq {s t T} {n n' a b b' v h} : cw S s (Pr S t) T (n, a, b, v, h) = cw S s (Pr S t) T (n', a, b', v, h) := by
  simp only [cw, canon_fix, wt]
lemma cw_upd {s t T n a b v h j y} (l : S.lv s v j) (e : S.L.rho (Function.update v j y) = S.L.rho v) :
    cw S s (Pr S t) T (n, a, b, Function.update v j y, h) = cw S s (Pr S t) T (n, a, b, v, h) := by
  have : S.lv s (Function.update v j y) = S.lv s v := lv_eq S fun _ _ _ => by rw [e]
  simp only [cw, canon_fix, wt, this]
  congr 1
  exact propext (and_congr_left fun _ => forall₂_congr fun k x => by rw [Function.update_of_ne fun e : k = j => x (.inl (e ▸ l))])
lemma hid_cells {Kk : Type} (η0 : 0 ≤ η) {t s} (l : t < S.l) (ts : t ≤ s) (N : S.Rec → Fin m → Prop) (N0 : Fin m → Prop) (hN : ∀ g k, N g k ↔ N0 k)
    (hc : ∀ k, N0 k → S.L.cell k ∧ (S.st k).1 ≤ s) (κ : (Fin m → Co) → Ω1 → ((Φ →ₗ[K] Y) → Prop) → Kk) :
    Hid (cw S s (Pr S t) (Tm S s)) (fun g => κ (S.L.rho g.2.2.2.1) g.2.1 (pre S r s (Pr S t) (Tm S s) g))
      (fun g => S.cells (S.dat r g) g.2.2.2.1 g.1 (N g)) η := by
  refine hid_of S r _ (cw0 S _ _ _) η0 _ N fun k p φ φ0 => ?_
  simp only [hN]
  by_cases x : N0 k
  swap; · simp [x]
  simp only [x, if_true]
  refine rare_c S r (hc k x).1 _ (fun g => mul_nonneg (cw0 ..) (φ0 _)) (fun n n' ⟨a, b, v, h⟩ => ?_) (fun n a b v h j y c d e => ?_) p
  · rw [cw_eq, pre_eq S r ts (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl]
  · have e := S.rho_update e
    have lt : (S.st j).1 < s := lt_of_lt_of_le ((S.st_ch k j d).2 c) (hc k x).2
    rw [cw_upd S (.inl ⟨c, lt⟩) e, pre_eq S r (n' := n) (v' := v) ts (fun _ => rfl) (fun _ _ _ => by rw [e])
      (fun i q => Function.update_of_ne (fun z : i = j => q.2.1 (z ▸ c)) _ _) fun _ _ => rfl]
    simp only [e]
lemma hid_new {Kk : Type} (η0 : 0 ≤ η) (t) (κ : ((Φ →ₗ[K] Y) → Prop) → Kk) :
    Hid (cw S t (Pr S t) (Tm S t)) (fun g => κ (pre S r t (Pr S t) (Tm S t) g)) (fun g => S.cells (S.dat r g) g.2.2.2.1 g.1 (Nw S t g)) η := by
  by_cases l : t < S.l
  · refine hid_cells S r η0 l le_rfl _ (fun k => S.L.cell k ∧ (S.st k).1 = t) (fun g k => ?_) (fun k x => ⟨x.1, x.2.le⟩) fun _ _ => κ
    simp only [Nw, Zk.lv, show ¬ S.l + S.ht k < t + 1 by omega, show ¬ S.l + S.ht k < t by omega, and_false, or_false, not_and]
    exact ⟨fun x => ⟨x.1.1, by have := x.2 x.1.1; omega⟩, fun x => ⟨⟨x.1, by omega⟩, fun _ => by omega⟩⟩
  refine hid_of S r _ (cw0 S _ _ _) η0 _ _ fun k p φ φ0 => ?_
  have hd : ∀ g, Nw S t g k → S.L.hid (S.L.rho g.2.2.2.1) k ∧ S.l + S.ht k < t + 1 := fun g x =>
    x.1.resolve_left fun c => x.2 (.inl ⟨c.1, by have := S.st_cell k c.1; omega⟩)
  by_cases c : S.L.cell k
  · have : ∀ g, ¬ Nw S t g k := fun g x => S.L.hid_tree _ _ (hd g x).1 c
    simp [this]
  refine rare_h S r k c _ (fun g => by split_ifs; exacts [mul_nonneg (cw0 ..) (φ0 _), le_rfl]) (fun g x => (hd g (by_contra fun y => x (if_neg y))).1)
    (fun n a b b' ⟨v, h⟩ => ?_) (fun n a b v h j y d => ?_) p
  · rw [cw_eq, pre_eq S r le_rfl (fun x => absurd x l) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl]; rfl
  · have e : S.L.rho (Function.update v j y) = S.L.rho v := funext fun i => by
      unfold Lay.rho; split_ifs with z
      · rw [Function.update_of_ne fun q : i = j => S.L.tree_ch _ _ c d (q ▸ z)]
      · rfl
    have nw : Nw S t (n, a, b, Function.update v j y, h) k ↔ Nw S t (n, a, b, v, h) k := by simp only [Nw, Zk.lv, e]
    simp only [nw]
    split_ifs with x
    · have := S.ht_ch k j c d
      rw [cw_upd S (.inr ⟨(S.L.hid_ch _ _ _ (hd _ x).1 d).1, by have := (hd _ x).2; omega⟩) e,
        pre_eq S r (n' := n) (v' := v) le_rfl (fun _ => rfl) (fun _ _ _ => by rw [e]) (fun i q => absurd q.1 l) fun _ _ => rfl]
    · rfl
end Lv
end QueryPcd
