import Honest.PRet
import Honest.KBase
/-! The check accepts true relations. -/
namespace E2E.Hon.P
open Lean.Grind MM Fields Classical E2E.PP
open MM.Index (rank cdiv)
open MM.Packed (outPoly Layout Prog Aff Fold)
open MM.Packed.Lay
open Par (upE)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Par.task Par.lay Index.Task.M1 Index.Task.M2 Index.Task.M Par.opening Par.onS Par.onW Par.onQ Par.sendP

section Gen
variable {F E : Type} [Field F] [Field E] (X : Ext F E) {pt : Id → F} {d : Nat} {G : List Id}
theorem elt_back (hG : Distinct pt G) (hl : d + 1 ≤ G.length) {e : Id → List F} {o : Nat} {g : E → E} (p : IsPoly (d + 1) g)
    (h : ∀ j ∈ G, eltAt X ((e j).getD · 0) o = g (X.emb (pt j))) :
    (∀ n, o ≤ n → n < o + X.dim → Cons pt d G fun j => (e j).getD n 0) ∧
      ∀ x, eltAt X (fun n => interp pt G (fun i => (e i).getD n 0) x) o = g (X.emb x) := by
  refine ⟨fun n h1 h2 => ?_, fun x => ?_⟩
  · have := Packed.elt_cons X (v := fun k j => (e j).getD (o + k) 0) ⟨g, p, h⟩ (k := n - o) (by omega)
    rwa [show o + (n - o) = n by omega] at this
  · rw [← interp_poly (X.hom.distinct hG) p hl (X.emb x), interp_congr fun j hj => (h j hj).symm]
    exact (X.interp_ofCoords pt G (fun k j => (e j).getD (o + k) 0) x).symm
theorem cons_add {s s' : Id → E} {pt : Id → E} (a : Cons pt d G s) (b : Cons pt d G s') : Cons pt d G fun j => s j + s' j :=
  let ⟨_, p, e⟩ := a; let ⟨_, p', e'⟩ := b; ⟨_, p.add p', fun i hi => by dsimp only; rw [e i hi, e' i hi]⟩
theorem cons_sum {pt : Id → E} (l : List Nat) (c : Nat → E) {s : Nat → Id → E} (h : ∀ k ∈ l, Cons pt d G (s k)) :
    Cons pt d G fun j => lsum l fun k => c k * s k j := by
  induction l with
  | nil => exact ⟨_, IsPoly.zero _, fun _ _ => lsum_nil _⟩
  | cons k l ih =>
    obtain ⟨g, p, e⟩ := h k List.mem_cons_self
    exact (cons_add (s := fun j => c k * s k j) ⟨_, p.smul (c k), fun i hi => by dsimp only; rw [e i hi]⟩
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))).congr fun _ _ => lsum_cons ..
theorem cons_emb {s : Id → F} (h : Cons pt d G s) : Cons (fun j => X.emb (pt j)) d G fun j => X.emb (s j) := by
  obtain ⟨g, p, e⟩ := h
  obtain ⟨u, p', e'⟩ := X.hom.isPoly p
  exact ⟨u, p', fun i hi => by dsimp only; rw [e i hi, e']⟩
theorem cmb_cons {N : Nat} (γ : E) {s : Id → Nat → F} (h : ∀ n, n < N + X.dim → Cons pt d G (s · n)) :
    Cons (fun j => X.emb (pt j)) d G fun j => cmb X N γ (s j) := by
  refine cons_add ?_ (cons_sum _ _ fun k hk => cons_emb X (h k (by have := List.mem_range.1 hk; omega)))
  refine (cons_sum (List.range X.dim) (fun k => X.Z ^ k) fun k hk =>
    cons_emb X (h (N + k) (by have := List.mem_range.1 hk; omega))).congr fun j _ => ?_
  exact lsum_congr fun k _ => by grind
theorem flat_at {α : Type} (a : α) (U : α → E) {k : Nat} (hk : k < X.dim) : ∀ (J : List α) (m : Nat), m < J.length →
    (J.flatMap fun j => coords X (U j)).getD (X.dim * m + k) 0 = X.coord (U (J.getD m a)) k
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | j :: J, 0, _ => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, Snd.getD_left _ _ _ (by simp [coords, tab]; exact hk)]
    exact Snd.tab_getD _ _ hk
  | j :: J, m + 1, h => by
    rw [List.flatMap_cons, show X.dim * (m + 1) + k = X.dim + (X.dim * m + k) by rw [Nat.mul_succ]; omega,
      Snd.getD_right _ _ _ (by simp [coords, tab])]
    exact flat_at a U hk J m (by simpa using h)
theorem flat_elt {α : Type} (a : α) (H : List Id) (U : Id → α → E) (J : List α) {m : Nat} (hm : m < J.length) {v : Nat → F}
    (hv : ∀ k, k < X.dim → v (X.dim * m + k) = lsum H fun i => (J.flatMap fun j => coords X (U i j)).getD (X.dim * m + k) 0) :
    eltAt X v (X.dim * m) = lsum H fun i => U i (J.getD m a) := by
  unfold eltAt
  rw [X.ofCoords_congr (c' := fun k => lsum H fun i => X.coord (U i (J.getD m a)) k) fun k hk => by
    rw [hv k hk]; exact lsum_congr fun i _ => flat_at X a (U i) hk J m hm, X.ofCoords_lsum]
  exact lsum_congr fun i _ => X.ofCoords_coord _
theorem addPad_at (s : Lab → Id → Id → Nat → F) (l : Lab) (G : List Id) (i : Id) (v : List F) {n : Nat} (hn : n < v.length) :
    (addPad s l G i v).getD n 0 = v.getD n 0 + padAt s l G i n := by
  simp [addPad, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hn]
theorem folds_true {P : Prog E} {Φ : Fold E} (o : P.Ok Φ) {pt : Id → E} {S D : List Id} (hS : Distinct pt S) (hD : D.Nodup) (hDS : D ⊆ S)
    {fb f : Nat} (lS : 2 * fb + 1 ≤ S.length) (lD : 2 * f + 1 ≤ D.length) (hk : P.κ ≤ fb + 1) {U V : Nat → E → E}
    (pA : ∀ k, k < P.nS → IsPoly (fb + 1) (U k)) (pB : ∀ k, k < P.nW → IsPoly (f + 1) (V k))
    (t1 : ∀ k, k < P.n1 → ∀ g, g < P.κ → (P.log U V).err k g = 0) (t2 : ∀ t, t < P.n2 → (P.log U V).err' t = 0)
    {ς γ γ1 : E} (hς : ς ≠ 0) (γ2 : E) {s1 s2 : Nat → E}
    (f1 : ∀ j, 1 ≤ j → j < 2 * Φ.M1 - 1 → s1 j = lsum S (term1 P Φ pt S D ς γ U V j))
    (f2 : ∀ j, j ≠ 1 → j < 2 * Φ.M2 + 1 → s2 j = lsum S (term2 P Φ pt S D ς γ γ1 U V j)) :
    lsum (List.range P.κ) (fun g => ς ^ (g + 1) * (P.lx Φ U V ς γ γ1 γ2 (P.sl g) * P.ly Φ U V ς γ γ1 γ2 (P.sl g)))
      + P.lx' Φ U V γ γ1 γ2 0 * P.ly' Φ U V γ γ1 γ2 0 = P.lz Φ U V ς γ γ1 γ2 s1 s2 0 := by
  have q1 := Prog.first_isPoly o hk V pA γ ς
  have q2 := Prog.second_isPoly o U pB γ
  have fs : ∀ {Q1 Q2 hh : E → E}, IsPoly (fb + fb + 1) Q1 → IsPoly (f + f + 1) Q2 → IsPoly (f + 1) hh →
      hh 0 + lsum S (fun i => P.Lsig pt S ς i * Q1 (pt i) + if i ∈ D then lag pt D i 0 * (Q2 (pt i) - hh (pt i)) else 0) =
      lsum (List.range P.κ) (fun g => ς ^ (g + 1) * Q1 (P.sl g)) + Q2 0 := fun a b d => by
    rw [← Prog.foldSum_eq (P := P) hS hD hDS ς a (by omega) b (d.mono (by omega)) (by omega) (pad := fun _ => 0)
      (lsum_eq_zero fun _ _ => rfl)]
    congr 1; exact lsum_congr fun i _ => by grind
  refine Prog.lz_true o U V hς γ γ1 γ2 t1 t2 (fun j a b => ?_) fun j a b => ?_
  · rw [f1 j a b]
    exact fs (Prog.in1_isPoly q1 _) (Prog.in1_isPoly q2 _) (Aff.isPoly (o.ru j).2.1 pB)
  · rw [f2 j a b]
    exact fs (Prog.in2_isPoly q1 (Aff.isPoly o.r0.1 pA) (Aff.isPoly o.r0.2 pA) _ _)
      (Prog.in2_isPoly q2 (Aff.isPoly o.r0'.1 pB) (Aff.isPoly o.r0'.2 pB) _ _) (Aff.isPoly (o.ru j).2.2 pB)
end Gen

variable {R : Par} {A : Mat} {ω : Om} {key : Id → Vec} {sd : Side} (H : Hyp R sd)
include H
theorem send_at {r : Nat} (h9 : 9 ≤ r) (hr : r < 17) {j : Id} (hj : j ∈ R.places) : ∃ t : List Reply, t.length = r ∧
    t.map (·.com) = (cs R A ω key sd).take r ∧ R.onS (vw ω j) j t = atS R ω (st R A ω key sd) j ∧ R.onW (vw ω j) j t = atW R ω (st R A ω key sd) j ∧
    R.onQ (vw ω j) j t = atQ R ω (st R A ω key sd) j ∧ (hs R A ω key sd).getD r .nil j = R.sendP (vw ω j) j t := by
  have l := (lens R A ω key sd).2.2 j
  refine ⟨(tr R A ω key sd j).take r, by rw [List.length_take, l.1]; omega, by rw [List.map_take, l.2], ?_, ?_, ?_, ?_⟩
  · rw [atS_eq H, onS_take R _ j _ h9]
  · rw [atW_eq H, onW_take R _ j _ (by omega)]
  · rw [atQ_eq H, onQ_take R _ j _ (by omega)]
  · rw [msg_at H hr, if_pos hj]
theorem ent_eq {r : Nat} (h9 : 9 ≤ r) (hr : r < 17) {L : Lst} (e : R.lstP r = some L) {j : Id} (hj : j ∈ L.snd) :
    ((cs R A ω key sd).getD r .nil).ents j =
      entOf R ((cs R A ω key sd).take r) r j (atS R ω (st R A ω key sd) j) (atW R ω (st R A ω key sd) j) (atQ R ω (st R A ω key sd) j) := by
  rw [← lst_eq H.pk] at e
  obtain ⟨t, a1, a2, a3, a4, a5, a6⟩ := send_at (A := A) (ω := ω) (key := key) H h9 hr (lst_snd H.pk e hj)
  have l := last_take R A ω key sd hr
  rw [com_at R A ω key sd hr]
  simp only [com, l.1, l.2, e, if_pos hj]
  rw [a6, send_ent, a1, a2, a3, a4, a5]
theorem sum_eq {r : Nat} (hr : r = 11 ∨ r = 13) {n : Nat} (hn : n < (R.sumLen r).1) : ((cs R A ω key sd).getD r .nil).sum.p.getD n 0 =
    lsum R.places fun i => (terms R (cs R A ω key sd) r i (atS R ω (st R A ω key sd) i) (atW R ω (st R A ω key sd) i)).getD n 0 := by
  have h17 : r < 17 := by omega
  have l := last_take R A ω key sd h17
  have M := M_facts H.ok H.pk
  have g : grp R r = R.places := if_neg (by omega)
  rw [com_at R A ω key sd h17]
  simp only [com, l.1, l.2, sumV]
  rw [Snd.tab_getD _ _ hn, lsum_congr (g := fun i => (terms R (cs R A ω key sd) r i (atS R ω (st R A ω key sd) i) (atW R ω (st R A ω key sd) i)).getD n 0 +
    pad Fin.val R.places (fun a b => stP ω (.show (r + 2)) a b n) i) fun i hi => ?_, lsum_add, pad_sum]
  · grind
  obtain ⟨t, a1, a2, a3, a4, -, a6⟩ := send_at (A := A) (ω := ω) (key := key) H (r := r) (by omega) h17 hi
  rw [a6, send_sum, a1, if_pos (.inr hr), a2, a3, a4, terms_take, g]
  dsimp only
  rw [addPad_at _ _ _ _ _ ?_, (reads_p ω i).padAt]
  rw [terms_len]
  simp only [Par.sumLen, not_reshare H.pk, H.pk, if_true, if_false] at hn
  rcases hr with rfl | rfl
  · simpa using hn
  · simp at hn ⊢; omega

theorem coin_fit {e x : Nat} (he : e < 4) (hx : x < 12) : Cons ptP R.f R.D fun j => atW R ω (st R A ω key sd) j (Layout.iel R.task e x) := by
  have b := Layout.baseW_eq (T := R.task)
  exact ((consW H (by unfold Layout.iel; omega)).cons).subset (D_subS H.pk)
theorem test_coins (nr : ¬ RareP R A ω key sd) {r : Nat} (hr : r = 10 ∨ r = 12 ∨ r = 14) : R.testP ((cs R A ω key sd).take r) ((cs R A ω key sd).getD r .nil) := by
  have n := not_rare nr
  have l : ((cs R A ω key sd).take r).length = r := by rw [List.length_take, (lens R A ω key sd).1]; omega
  unfold Par.testP
  simp only [l]
  refine ⟨fun e => by omega, fun e => ?_, fun e => ?_, fun e => ?_, fun e => by omega⟩
  · subst e
    have en : ∀ j ∈ R.D, ((cs R A ω key sd).getD 10 .nil).ents j = ⟨(tab 12 fun t => atW R ω (st R A ω key sd) j (Layout.iel R.task 0 t)) ++
        tab 12 fun t => atW R ω (st R A ω key sd) j (Layout.iel R.task 1 t), tab 32 fun t => atQ R ω (st R A ω key sd) j (3840 * R.task.Kc + 32 + t)⟩ :=
      fun j hj => by rw [ent_eq H (by omega) (by omega) rfl hj]; simp [entOf, hj]
    refine ⟨fun m _ hm => ?_, fun m _ hm => ?_, n.2.1⟩
    · by_cases c : m < 12
      · exact (coin_fit (A := A) (ω := ω) (key := key) H (e := 0) (by omega) c).congr fun j hj => by
          dsimp only
          rw [en j hj, Snd.getD_left _ _ _ (by simp [tab]; omega), Snd.tab_getD _ _ c]
      · obtain ⟨y, rfl⟩ : ∃ y, m = 12 + y := ⟨m - 12, by omega⟩
        exact (coin_fit (A := A) (ω := ω) (key := key) H (e := 1) (x := y) (by omega) (by omega)).congr fun j hj => by
          dsimp only
          rw [en j hj, Snd.getD_right _ _ _ (by simp [tab]), Snd.tab_getD _ _ (by omega)]
    · refine (((consQ (A := A) (ω := ω) (key := key) H (n := 3840 * R.task.Kc + 32 + m) (by unfold Index.Task.n2; omega)).cons).subset (D_subS H.pk)).congr fun j hj => ?_
      dsimp only
      rw [en j hj, Snd.tab_getD _ _ hm]
  · subst e
    exact fun m _ hm => (coin_fit (A := A) (ω := ω) (key := key) H (e := 2) (by omega) hm).congr fun j hj => by
      dsimp only
      rw [ent_eq H (by omega) (by omega) rfl hj]; simp only [entOf, hj]; simp; exact Snd.tab_getD _ _ hm
  · subst e
    refine ⟨fun m _ hm => (coin_fit (A := A) (ω := ω) (key := key) H (e := 3) (by omega) hm).congr fun j hj => ?_, fun j a b => ?_⟩
    · dsimp only
      rw [ent_eq H (by omega) (by omega) rfl hj]; simp only [entOf, hj]; simp; exact Snd.tab_getD _ _ hm
    · rw [(lay_part R _ (by omega)).2.1]; exact n.2.2 j a b

/-- The sums of the two folds are those of the true polynomials. -/
theorem folds {U V : Nat → EP → EP} (c : List Common) (hc : c = cs R A ω key sd)
    (eA : ∀ j ∈ R.places, ∀ n, n < nS R.task → upE (atS R ω (st R A ω key sd) j) n (ptE j) = U n (ptE j))
    (eB : ∀ j ∈ R.S, ∀ n, n < nW R.task → upE (atW R ω (st R A ω key sd) j) n (ptE j) = V n (ptE j)) :
    (∀ j, 1 ≤ j → j < 2 * R.task.M1 - 1 → (R.lay c).s1 j =
      lsum R.places (term1 (R.lay c).P (R.lay c).Φ ptE R.places R.D (R.lay c).ς (R.lay c).γ U V j)) ∧
    ∀ j, j ≠ 1 → j < 2 * R.task.M2 + 1 → (R.lay c).s2 j =
      lsum R.places (term2 (R.lay c).P (R.lay c).Φ ptE R.places R.D (R.lay c).ς (R.lay c).γ (R.lay c).γ1 U V j) := by
  have o := P_ok H.ok H.pk c
  have M := M_facts H.ok H.pk
  have dim : XP.dim = 12 := Setting.dimP
  have tc := fun i (hi : i ∈ R.places) => term_congr (S := R.places) (D := R.D) (ς := (R.lay c).ς) (γ := (R.lay c).γ)
    (γ1 := (R.lay c).γ1) (pt := ptE) (i := i) o (eA i hi) fun hd => eB i (D_subS H.pk hd)
  have sl : (R.sumLen 11).1 = 12 * (2 * R.task.M1 - 2) ∧ (R.sumLen 13).1 = 24 * R.task.M2 := by
    simp [Par.sumLen, not_reshare H.pk, H.pk]
  refine ⟨fun j h1 h2 => ?_, fun j h1 h2 => ?_⟩
  · rw [Snd.lay_s1]; dsimp only
    rw [← dim, flat_elt XP 0 R.places (fun i j => term1 (R.lay c).P (R.lay c).Φ ptE R.places R.D (R.lay c).ς (R.lay c).γ
      (upE (atS R ω (st R A ω key sd) i)) (upE (atW R ω (st R A ω key sd) i)) j i) (tab (2 * R.task.M1 - 2) (· + 1)) (by simp [tab]; omega) fun k hk => ?_,
      Snd.tab_getD _ _ (by omega), show j - 1 + 1 = j by omega]
    · exact lsum_congr fun i hi => (tc i hi j).1
    · rw [hc, sum_eq H (.inl rfl) (by rw [sl.1, dim] at *; omega)]
      exact lsum_congr fun i _ => by rw [(terms_fold _ i _ _).1]
  · rw [Snd.lay_s2]; dsimp only
    have gj : (0 :: tab (2 * R.task.M2 - 1) (· + 2)).getD (j - 1) 0 = j := by
      by_cases z : j = 0
      · subst z; rfl
      · obtain ⟨y, rfl⟩ : ∃ y, j = y + 2 := ⟨j - 2, by omega⟩
        exact Snd.tab_getD (n := 2 * R.task.M2 - 1) (k := y) (· + 2) 0 (by omega)
    rw [← dim, flat_elt XP 0 R.places (fun i j => term2 (R.lay c).P (R.lay c).Φ ptE R.places R.D (R.lay c).ς (R.lay c).γ (R.lay c).γ1
      (upE (atS R ω (st R A ω key sd) i)) (upE (atW R ω (st R A ω key sd) i)) j i) (0 :: tab (2 * R.task.M2 - 1) (· + 2)) (by simp [tab]; omega) fun k hk => ?_, gj]
    · exact lsum_congr fun i hi => (tc i hi j).2
    · rw [hc, sum_eq H (.inr rfl) (by rw [sl.2, dim] at *; omega)]
      exact lsum_congr fun i _ => by rw [(terms_fold _ i _ _).2]

theorem test15 (nr : ¬ RareP R A ω key sd) (g : Good R ω (st R A ω key sd) (cs R A ω key sd)) : R.testP ((cs R A ω key sd).take 15) ((cs R A ω key sd).getD 15 .nil) := by
  have n := not_rare nr
  have l : ((cs R A ω key sd).take 15).length = 15 := by rw [List.length_take, (lens R A ω key sd).1]; omega
  have en : ∀ j ∈ R.places, ((cs R A ω key sd).getD 15 .nil).ents j =
      R.gateP j (cs R A ω key sd) (atS R ω (st R A ω key sd) j) (atW R ω (st R A ω key sd) j) (atQ R ω (st R A ω key sd) j) := fun j hj => by
    rw [ent_eq H (by omega) (by omega) rfl hj]; unfold entOf; dsimp only
    rw [if_pos rfl]; unfold Par.gateP
    rw [lay_take R _ (Nat.le_refl _), pCoinQ_take R _ (by omega)]
  have fo := fun U V => folds (A := A) (ω := ω) (key := key) (U := U) (V := V) H _ rfl
  have hς : (R.lay (cs R A ω key sd)).ς ≠ 0 := by unfold Par.lay; exact n.2.1
  unfold Par.testP
  simp only [l]
  refine ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun _ => ?_⟩
  rw [lay_take R _ (Nat.le_refl _)]
  generalize (cs R A ω key sd).getD 15 .nil = z at en ⊢
  generalize cs R A ω key sd = c at en fo hς g ⊢
  obtain ⟨U, V, U', V', lf, -, -, eA, eB⟩ := exists_lift H.ok H.pk g (fun _ _ => 0) fun _ => 0
  simp only [H.hon_eq] at eA eB
  obtain ⟨f1, f2⟩ := fo U V (fun j hj n hn => (eA j hj n hn).1) fun j hj n hn => (eB j hj n hn).1
  have o := P_ok H.ok H.pk c
  have Φe := Φ_eq H.ok H.pk c
  have fb := fb_eq H.ok H.pk
  have κ := κ_eq H.ok H.pk c
  have dP := Snd.dist H.ok H.pk (p := P) (by decide) (pl_nodup H.ok H.pk) fun _ x => x
  have dS := Snd.dist H.ok H.pk (p := P) (by decide) (PE.S_nodup H.ok) S_sub
  have dS' := Snd.dist H.ok H.pk (p := q) (by decide) (PE.S_nodup H.ok) S_sub
  have ln := Snd.lens H.ok H.pk
  have lS : R.f + 1 ≤ R.S.length := by have := H.ok.S_len; omega
  have lD : 2 * R.f + 1 ≤ R.D.length := by rw [D_eq H.ok H.pk, List.length_take]; have := H.ok.S_len; omega
  have dim : XP.dim = 12 := Setting.dimP; have dim' : XQ.dim = 32 := Setting.dimQ
  have hk : (R.lay c).P.κ ≤ R.task.fb + 1 := by rw [κ]; omega
  have pA : ∀ n, n < (R.lay c).P.nS → IsPoly (R.task.fb + 1) (U n) := lf.pA
  have pB : ∀ n, n < (R.lay c).P.nW → IsPoly (R.f + 1) (V n) := lf.pB
  have q1 := Prog.first_isPoly o hk V pA (R.lay c).γ (R.lay c).ς
  have q2 := Prog.second_isPoly o U pB (R.lay c).γ
  have ag := lf.agree H.ok H.pk (c0 := c)
  have tc := g.rel.trueC H.ok H.pk
  have ec := Snd.err_congr o (p := (· < (R.lay c).P.nW)) o.rp' o.rn (fun k => (o.ru k).1) (a := U) (b := V)
    (a' := thru R (secS R ω (st R A ω key sd))) (b' := upE (secW R ω (st R A ω key sd))) (fun n hn g hg => ag.s g hg n hn) ag.w
  have main := folds_true o (XP.hom.distinct dP) (PE.D_nodup H.ok) (fun _ x => S_sub (D_subS H.pk x)) fb.2.2.2.2 lD hk pA pB
    (fun k hk g hg => (ec.1 k g hg).trans (tc.1 k hk g hg)) (fun t ht => (ec.2 t).trans (tc.2 t ht)) hς (R.lay c).γ2
    (fun j a b => f1 j a (Φe.1 ▸ b)) fun j a b => f2 j a (Φe.2 ▸ b)
  have sk := fun y l o => Snd.elt_skip XP dim y l o
  have cx := fun j (hj : j ∈ R.places) => Prog.lxy_congr o (a := upE (atS R ω (st R A ω key sd) j)) (a' := U) (upE (atW R ω (st R A ω key sd) j)) V
    (x := ptE j) (fun n hn => (eA j hj n hn).1) (R.lay c).ς (R.lay c).γ (R.lay c).γ1 (R.lay c).γ2
  have cw := fun j (hj : j ∈ R.S) => Prog.lw_congr o (upE (atS R ω (st R A ω key sd) j)) U (b := upE (atW R ω (st R A ω key sd) j)) (b' := V)
    (x := ptE j) (fun n hn => (eB j hj n hn).1) (R.lay c).ς (R.lay c).γ (R.lay c).γ1 (R.lay c).γ2 (R.lay c).s1 (R.lay c).s2
  obtain ⟨gS, pS, eS⟩ := cmb_cons XP (R.lay c).γ (N := nS R.task) (s := atS R ω (st R A ω key sd)) fun n hn => H.hon_eq _ ▸ g.consS n (dim ▸ hn)
  obtain ⟨gW, pW, eW⟩ := cmb_cons XP (R.lay c).γ (N := nW R.task) (s := atW R ω (st R A ω key sd)) fun n hn => H.hon_eq _ ▸ g.consW n (dim ▸ hn)
  obtain ⟨gQ, pQ, eQ⟩ := cmb_cons XQ (R.pCoinQ c) (N := 3840 * R.task.Kc) (s := atQ R ω (st R A ω key sd)) fun n hn =>
    H.hon_eq _ ▸ g.consQ n (dim' ▸ hn)
  have b0 := elt_back XP dP ln.2.2.2.2.1 (e := fun j => (z.ents j).p) (o := 0)
    (g := (R.lay c).P.lx (R.lay c).Φ U V (R.lay c).ς (R.lay c).γ (R.lay c).γ1 (R.lay c).γ2)
    (Fold.lst_isPoly (Φ := (R.lay c).Φ) (Aff.isPoly o.r0.1 pA) (fun t => (Packed.ent_isPoly q1 t).1) (R.lay c).γ1 (R.lay c).γ2) fun j hj => by
      rw [en j hj]; simp only [Par.gateP, List.append_assoc]; rw [Snd.elt_left]; exact (cx j hj).1
  have b8 := elt_back XP dP ln.2.2.2.2.1 (e := fun j => (z.ents j).p) (o := 12)
    (g := (R.lay c).P.ly (R.lay c).Φ U V (R.lay c).ς (R.lay c).γ (R.lay c).γ1 (R.lay c).γ2)
    (Fold.lst_isPoly (Φ := (R.lay c).Φ) (Aff.isPoly o.r0.2 pA) (fun t => (Packed.ent_isPoly q1 t).2) (R.lay c).γ1 (R.lay c).γ2) fun j hj => by
      rw [en j hj]; simp only [Par.gateP, List.append_assoc]; rw [show 12 = 12 + 0 from rfl, sk, Snd.elt_left]; exact (cx j hj).2
  have b16 := elt_back XP dP ln.2.2.2.2.1 (e := fun j => (z.ents j).p) (o := 24) pS fun j hj => by
      rw [en j hj]; simp only [Par.gateP, List.append_assoc]; rw [show 24 = 12 + (12 + 0) from rfl, sk, sk, Snd.elt_left]; exact eS j hj
  have b24 := elt_back XP dS lS (e := fun j => (z.ents j).p) (o := 36)
    (g := (R.lay c).P.lx' (R.lay c).Φ U V (R.lay c).γ (R.lay c).γ1 (R.lay c).γ2)
    (Fold.lst_isPoly (Φ := (R.lay c).Φ) (Aff.isPoly o.r0'.1 pB) (fun t => (Packed.ent_isPoly q2 t).1) (R.lay c).γ1 (R.lay c).γ2) fun j hj => by
      rw [en j (S_sub hj)]; simp only [Par.gateP, List.append_assoc, hj, if_true]
      rw [show 36 = 12 + (12 + (12 + 0)) from rfl, sk, sk, sk, Snd.elt_left]; exact (cw j hj).1
  have b32 := elt_back XP dS lS (e := fun j => (z.ents j).p) (o := 48)
    (g := (R.lay c).P.ly' (R.lay c).Φ U V (R.lay c).γ (R.lay c).γ1 (R.lay c).γ2)
    (Fold.lst_isPoly (Φ := (R.lay c).Φ) (Aff.isPoly o.r0'.2 pB) (fun t => (Packed.ent_isPoly q2 t).2) (R.lay c).γ1 (R.lay c).γ2) fun j hj => by
      rw [en j (S_sub hj)]; simp only [Par.gateP, List.append_assoc, hj, if_true]
      rw [show 48 = 12 + (12 + (12 + (12 + 0))) from rfl, sk, sk, sk, sk, Snd.elt_left]; exact (cw j hj).2.1
  have b40 := elt_back XP dS lS (e := fun j => (z.ents j).p) (o := 60)
    (g := (R.lay c).P.lz (R.lay c).Φ U V (R.lay c).ς (R.lay c).γ (R.lay c).γ1 (R.lay c).γ2 (R.lay c).s1 (R.lay c).s2)
    (Fold.z2_fam (Fold.z1_fam (Prog.target_isPoly o U pB _ _) (fun t => (Aff.isPoly (o.ru t).2.1 pB).add (IsPoly.const R.f _)) _)
      (fun t => (Aff.isPoly (o.ru t).2.2 pB).add (IsPoly.const R.f _)) _) fun j hj => by
      rw [en j (S_sub hj)]; simp only [Par.gateP, List.append_assoc, hj, if_true]
      rw [show 60 = 12 + (12 + (12 + (12 + (12 + 0)))) from rfl, sk, sk, sk, sk, sk, Snd.elt_left]; exact (cw j hj).2.2
  have b48 := elt_back XP dS lS (e := fun j => (z.ents j).p) (o := 72) pW fun j hj => by
      rw [en j (S_sub hj)]; simp only [Par.gateP, List.append_assoc, hj, if_true]
      rw [show 72 = 12 + (12 + (12 + (12 + (12 + (12 + 0))))) from rfl, sk, sk, sk, sk, sk, sk, Snd.elt_self]; exact eW j hj
  have bq := elt_back XQ dS' lS (e := fun j => (z.ents j).q) (o := 0) pQ fun j hj => by
      rw [en j (S_sub hj)]; simp only [Par.gateP, hj, if_true]; rw [Snd.elt_self]; exact eQ j hj
  rw [dim] at b0 b8 b16 b24 b32 b40 b48
  rw [dim'] at bq
  refine ⟨fun m _ hm => ?_, fun m h1 hm => ?_, fun m _ hm => bq.1 m (by omega) (by omega), ?_⟩
  · by_cases c1 : m < 12
    · exact b0.1 m (by omega) (by omega)
    by_cases c2 : m < 24
    · exact b8.1 m (by omega) (by omega)
    · exact b16.1 m (by omega) (by omega)
  · by_cases c1 : m < 48
    · exact b24.1 m (by omega) (by omega)
    by_cases c2 : m < 60
    · exact b32.1 m (by omega) (by omega)
    by_cases c3 : m < 72
    · exact b40.1 m (by omega) (by omega)
    · exact b48.1 m (by omega) (by omega)
  · have z4 := b24.2 0; have z5 := b32.2 0; have z6 := b40.2 0
    rw [XP.hom.zero] at z4 z5 z6
    unfold valAt
    rw [z4, z5, z6]
    simp only [b0.2, b8.2]
    rw [κ, P_sl] at main
    exact main
end E2E.Hon.P
