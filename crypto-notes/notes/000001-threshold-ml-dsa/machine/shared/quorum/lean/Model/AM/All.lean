import Model.AM.Moves
import Model.AM.KMain
import Model.AM.Main
namespace E2E.AD
open Lean.Grind MM Fields Classical
open MM.Packed (spread)

section
variable {F : Type} [Field F] {pt : Id → F} {H : List Id}
theorem lagC_spec (i : Id) (l : List Id) : (lagC pt i l).length = l.length + 1 ∧
    ∀ x, peval (lagC pt i l) x = lprod l fun j => (x - pt j) * (pt i - pt j)⁻¹ := by
  induction l with
  | nil => exact ⟨rfl, fun x => by simp only [lagC, peval_cons, peval_nil, lprod]; grind⟩
  | cons j l ih =>
    exact ⟨by simp only [lagC, length_padd, List.length_map, List.length_cons, ih.1]; omega,
      fun x => by simp only [lagC, peval_padd, peval_cons, peval_smul, ih.2, lprod_cons]; grind⟩
theorem vC_eq (hH : Distinct pt H) {u : Id → F} {k : Nat} (hk : k < H.length)
    (hu : ∀ e, e < H.length → lsum H (fun i => pt i ^ e * u i) = if e = k then 1 else 0) {i : Id} (hi : i ∈ H) : vC pt H k i = u i := by
  have c := lagC_spec (pt := pt) i (H.filter (· ≠ i))
  rw [length_filter_ne hH.nodup hi] at c
  have h1 : lsum H (fun j => lag pt H i (pt j) * u j) = u i := by
    rw [lsum_single hH.nodup hi fun j hj ne => by rw [lag_other hj ne]; grind, lag_self hH hi]; grind
  rw [← h1, lsum_congr (g := fun j => lsum (List.range H.length) fun e => vC pt H e i * (pt j ^ e * u j)) fun j _ => by
      rw [lag, ← c.2, peval_eq_lsum, c.1, ← lsum_mul_right]; exact lsum_congr fun _ _ => by unfold vC; grind,
    lsum_comm, lsum_single List.nodup_range (List.mem_range.2 hk) fun e he ne => by
      rw [lsum_mul_left, hu e (List.mem_range.1 he), if_neg ne]; grind, lsum_mul_left, hu k hk, if_pos rfl]
  grind
theorem spread_vC (hH : Distinct pt H) {u : Nat → Id → F}
    (hu : ∀ k e, e < H.length → lsum H (fun i => pt i ^ e * u k i) = if e = k then 1 else 0) (g i) : spread H (vC pt H) g i = spread H u g i :=
  ite_congr rfl (fun hi => lsum_congr fun k hk => by rw [vC_eq hH (List.mem_range.1 hk) (hu k) hi]) fun _ => rfl
end
variable {R : Par} (h : R.Ok)
include h
theorem dealE_eq {p : Nat} [FermatPrime p] (hp : 256 < p) (δ : Val → Zp p → Zp p) : dealE R δ = PE.dealD R δ := by
  have hd : Distinct (placePt : Id → Zp p) (PE.HW R) := PE.distinct_sub h hp
    (((PE.D_nodup h).filter _).sublist (List.take_sublist _ _)) fun i hi => PE.D_sub h (PE.HW_mem hi).1
  have hl : (PE.HW R).length = R.wd := by
    have := PE.hon_len h (PE.D_nodup h) (PE.D_sub h)
    simp only [PE.HW, List.length_take, Par.wd]; omega
  have e := spread_vC hd (u := PE.vinv R p) fun k e he => by
    have x := vandermonde_surj hd fun e => if e = k then 1 else 0
    unfold PE.vinv; rw [dif_pos x]; exact choose_spec x e he
  funext l i j ι
  simp only [dealE, e]
  simp only [spread, hl]
  rfl
theorem moveKE_eq (t x i a ω) : moveKE R t x i (x.mv.add a) ω = MK.XK R t x i a ω := by
  simp only [moveKE, dealE_eq h (lt_P_q (Nat.le_refl 256)).1, dealE_eq h (lt_P_q (Nat.le_refl 256)).2]
  rfl
theorem movePE_eq (k : R.pk) (t x i a ω) : movePE R t x.cs i (x.mv.add a) ω = MP.moveP R t x i a ω := by
  have f := PP.HW_facts h k
  have e : ∀ {F : Type} [Field F] {pt : Id → F}, Distinct pt R.places → ∀ δ a b n, PP.dAmt pt R.S (PP.HW R) (vC pt (PP.HW R)) R.task.wd δ a b n =
      PP.dAmt pt R.S (PP.HW R) (PP.vin R pt) R.task.wd δ a b n := fun d δ a b n => by
    unfold PP.dAmt; rw [spread_vC (d.subset f.1 fun _ z => PP.hon_sub (f.2.1 z)) fun c e he => PP.vin_spec h k d e he c]
  have z : ∀ G u (δ : Nat → FP → FP) a b n, (∀ m y, δ m y = 0) → PP.dAmt ptP G (PP.HW R) u R.task.wd δ a b n = 0 := fun G u δ a b n c => by
    simp only [PP.dAmt, spread, c]; rw [lsum_eq_zero fun _ _ => Semiring.mul_zero _]; simp only [ite_self]
  unfold movePE MP.moveP MP.mv MP.amt
  dsimp only
  congr 2
  · funext l u v n
    unfold PP.amtP
    rcases l with ⟨_ | _, _ | _⟩ | y <;> simp only [pointE, e (PP.sepP h k).party]
    · rw [if_neg (fun c => nomatch c.2), z _ _ _ _ _ _ fun _ _ => rfl, ite_self]
    · exact ite_congr (propext ⟨And.left, fun c => ⟨c, rfl⟩⟩) (fun _ => rfl) fun _ => rfl
    · rw [if_neg (fun c => nomatch c.2), z _ _ _ _ _ _ fun _ y => ?_, ite_self]
      exact lsum_eq_zero fun _ _ => by simp only [ite_self]; exact Semiring.mul_zero _
    · rw [if_neg (fun c => nomatch c.2), ite_self]
  · simp only [pointE, e (PP.distQ h k)]; rfl
theorem amtZ_eq (k : R.kind = .reshare) {F E : Type} [Field F] [Field E] {pt : Id → F} (hp : PR.Pts R pt) (X : Ext F E) (n d κ γ mO mN) :
    amtZ R pt X n d κ γ mO mN = MR.amtM R pt X n d κ γ mO mN := by
  have hl : (PR.dealers R).length = R.wd := by
    have := (PR.wd_facts h k).2; simp only [PR.dealers, List.length_take]; omega
  have e : mvE R pt X n d κ γ mO mN = PR.mvU R pt (MR.muM X n d κ γ mO mN) := by
    funext b ι i x
    rw [mvE, spread_vC (H := PR.dealers R) ((hp.S.filter _).take _) (u := PR.vinv R pt) fun c e he => PR.vinv_spec h k hp c e (hl ▸ he), spread, hl]; rfl
  funext ⟨_, l, a, b, m⟩
  rcases l with ⟨_ | _, _⟩ | y <;> simp only [amtZ, e] <;> rfl
theorem moves_eq (k : R.kind ≠ .reshare) (t x i a ω) :
    moves R t (some x) i a ω = if R.kind = .keygen then MK.XK R t x i a ω else MP.moveP R t x i a ω :=
  ite_congr rfl (fun _ => moveKE_eq h _ _ _ _ _) fun c =>
    have e : R.kind = .batch := by cases e : R.kind <;> simp_all
    movePE_eq h ⟨e, (h.K_ok e).2⟩ _ _ _ _ _
omit h in
theorem spec : Spec moves := fun R i t x h ω' a b c nk s g u => by
  simp only [moves_eq a nk]
  by_cases k : R.kind = .keygen
  · simp only [if_pos k]; exact MK.specK R i t x h ω' a b c k s g u
  · have e : R.kind = .batch := by cases e : R.kind <;> simp_all
    simp only [if_neg k]; exact MP.specP R i t x h ω' a b c ⟨e, (a.K_ok e).2⟩ s g u

end E2E.AD
