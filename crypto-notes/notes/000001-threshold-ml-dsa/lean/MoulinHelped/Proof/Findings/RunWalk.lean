import MoulinHelped.Proof.Check.All
import MoulinHelped.Proof.Findings.RunCheck
import MoulinHelped.Proof.Findings.RunCoin
import MoulinHelped.Proof.Findings.RunLast
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Find
open Classical Finset
open Moulin (Fp)
variable {G : Setup} {β γ : Type} {t : Task G} {o : Party G → PartyState G}

theorem trueFor_list' {q : Party G → PreCommit G β} {s : Party G → Outgoing G (PartyState G)} {k : Party G → Broadcast G → (Party G → Vals) → PreCommit G β}
    {r : Broadcast G} {L : List (Broadcast G)} (hq : ∀ j, q j = .send (s j) (k j)) (h : TrueFor t o q (r :: L)) :
    ∀ j ∈ t.parties, r.list j = ((s j).body (o j)).entry j := by
  have e : q = fun j => .send (s j) (k j) := funext hq
  subst e; exact (trueFor_head h).2

theorem walks_fitted {Q : γ → List (Broadcast G) → Prop} {s : Finset (Party G)} {f : ℕ} {l : Party G → Vals} {c : ℕ → Vals}
    (h : fit G.point s f l = some c) (K : (ℕ → Vals) → PreCommit G γ) (L : List (Broadcast G)) :
    Walks Q (fitted s f l >>= K) L ↔ Walks Q (K c) L := by
  unfold fitted; rw [h]; rfl

theorem require_bind_eq {P : Prop} (hP : P) (f : Unit → PreCommit G γ) : require P >>= f = f () := by
  unfold require; rw [if_pos hP]; rfl

theorem walks_require_bind {Q : γ → List (Broadcast G) → Prop} {P : Prop} (hP : P) (f : Unit → PreCommit G γ) (L : List (Broadcast G)) :
    Walks Q (require P >>= f) L ↔ Walks Q (f ()) L := by
  unfold require; rw [if_pos hP]; rfl

theorem coin_phase (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) {c : Bool → ℕ → Vals}
    (hc : ∀ b, ∀ j ∈ t.dealtTo b, t.plan.points t j (o j) b = curve t.f (c b) (G.point j)) {X : Party G → PartyState G → Vals} (S : ℕ)
    (w : Bool) (hX : ∀ j ow, X j ow = selCoin S w (t.plan.points t j ow false)) {F : Party G → Kp × Kq → PreCommit G γ}
    (Q : γ → List (Broadcast G) → Prop) (i : Party G) {r : Broadcast G} {L : List (Broadcast G)}
    (hT : TrueFor t o (fun j => openCoin t j (X j) >>= F j) (r :: L)) :
    (Walks Q (openCoin t i (X i) >>= F i) (r :: L) ↔ Walks Q (F i (wide (MoulinMajority.through G.point t.dealers.toFinset (fun j => X j (o j)) 0))) L) ∧
      TrueFor t o (fun j => F j (wide (MoulinMajority.through G.point t.dealers.toFinset (fun j => X j (o j)) 0))) L := by
  have hl := trueFor_list' (fun j => rfl) hT
  have hD : ∀ j ∈ t.dealers.toFinset, j ∈ t.parties := fun j hj => (seats_facts hG ht hn).2.2.2.1 j (List.mem_toFinset.1 hj)
  obtain ⟨cx, hcx⟩ := coin_fit hG ht hn hc S w
  have hfit : ∃ cx : ℕ → Vals, ∀ j ∈ t.dealers.toFinset, X j (o j) = curve t.f cx (G.point j) :=
    ⟨cx, fun j hj => by rw [hX]; exact hcx j hj⟩
  have hl' : ∀ j ∈ t.dealers.toFinset, r.list j = X j (o j) := fun j hj => by
    rw [hl j (hD j hj)]; simp [hj]
  have he := coin_ends (o := o) hG ht hn L hfit hl'
  exact ⟨walks_of_ends (he i), trueFor_drop he hT⟩

theorem summing_phase (n : ℕ) (R : Fold) {x : Party G → PartyState G → ℕ → Kp}
    {F : Party G → Sums → PreCommit G γ} (Q : γ → List (Broadcast G) → Prop) (i : Party G)
    {r : Broadcast G} {L : List (Broadcast G)} (hT : TrueFor t o (fun j => foldRound t j n R (x j) >>= F j) (r :: L)) :
    (Walks Q (foldRound t i n R (x i) >>= F i) (r :: L) ↔ Walks Q (F i fun m => (wide (skip (8 * m.val, 0) r.sum)).1) L) ∧
      TrueFor t o (fun j => F j fun m => (wide (skip (8 * m.val, 0) r.sum)).1) L ∧
      r.sum = ∑ j ∈ t.dealers.toFinset, (o j).padded t j n (16 * R.len - 16) (flatten (x j (o j))) := by
  have he := summing_ends (t := t) n R x r L
  exact ⟨walks_of_ends (he i), trueFor_drop he hT, trueFor_head' (fun j => rfl) hT⟩

theorem trueSums_of (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hA : Agree t o) {c : Bool → ℕ → Vals}
    (hc : ∀ b, ∀ j ∈ t.dealtTo b, t.plan.points t j (o j) b = curve t.f (c b) (G.point j)) (hsz : t.plan.k1 + t.plan.k2 ≤ 3183)
    (seen : List OpenedRelation) (n : ℕ) (R0 R1 : Kp × Kq) (r1 r3 : Broadcast G) (T2 T4 : Sums)
    (hs1 : r1.sum = ∑ j ∈ t.dealers.toFinset, (o j).padded t j (n + 1) (16 * t.plan.second.len - 16)
      (flatten (t.plan.second.masked (combined (t.plan.eval t j (o j)) R0.1 seen) fun m => t.plan.quad (t.plan.eval t j (o j)) (24 + 8 * m))))
    (hs3 : r3.sum = ∑ j ∈ t.dealers.toFinset, (o j).padded t j (n + 3) (16 * t.plan.fourth.len - 16)
      (flatten (t.plan.fourth.masked ((t.plan.second.folded (combined (t.plan.eval t j (o j)) R0.1 seen)
        (fun m => t.plan.quad (t.plan.eval t j (o j)) (24 + 8 * m)) T2 R1.1).cons (t.plan.quad (t.plan.eval t j (o j)) (16 * t.plan.k1 + 8))
        (t.plan.quad (t.plan.eval t j (o j)) (16 * t.plan.k1 + 16))) fun m => t.plan.quad (t.plan.eval t j (o j)) (16 * t.plan.k1 + 24 + 8 * m))))
    (hT2 : (fun m : Fin 6400 => (wide (skip (8 * m.val, 0) r1.sum)).1) = T2)
    (hT4 : (fun m : Fin 6400 => (wide (skip (8 * m.val, 0) r3.sum)).1) = T4) :
    Check.TrueSums t.plan (totals t o) seen R0.1 T2 R1.1 T4 := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rw [← hT2, nth_eq, dif_pos (by omega)]
    have hq : ∀ m, ∑ j ∈ t.dealers.toFinset, (weightIn t.dealers.toFinset j).1 • t.plan.second.masked
        (combined (t.plan.eval t j (o j)) R0.1 seen) (fun m => t.plan.quad (t.plan.eval t j (o j)) (24 + 8 * m)) m =
        t.plan.field2 (totals t o) seen R0.1 m :=
      masked_sum hG ht hn hc t.plan.second (claim1_affine seen R0.1) (t.plan.mask2_affine)
    exact summing_value (x := fun j ow => t.plan.second.masked (combined (t.plan.eval t j ow) R0.1 seen)
      (fun m => t.plan.quad (t.plan.eval t j ow) (24 + 8 * m))) (g₀ := fun m => t.plan.field2 (totals t o) seen R0.1 m)
      hA (n + 1) t.plan.second r1 hs1 hq m (by show 8 * m + 8 ≤ 16 * t.plan.k1 - 16; omega)
  · rw [← hT4, nth_eq, dif_pos (by omega)]
    have hq : ∀ m, ∑ j ∈ t.dealers.toFinset, (weightIn t.dealers.toFinset j).1 • t.plan.fourth.masked
        (t.plan.claim3 (fun b n => (t.plan.points t j (o j) b n).1) seen R0.1 T2 R1.1)
        (t.plan.mask4 (fun b n => (t.plan.points t j (o j) b n).1)) m = t.plan.field4 (totals t o) seen R0.1 T2 R1.1 m :=
      masked_sum hG ht hn hc t.plan.fourth (t.plan.claim3_affine seen R0.1 T2 R1.1) (t.plan.mask4_affine)
    exact summing_value (x := fun j ow => t.plan.fourth.masked (t.plan.claim3 (fun b n => (t.plan.points t j ow b n).1) seen
      R0.1 T2 R1.1) (t.plan.mask4 (fun b n => (t.plan.points t j ow b n).1))) (g₀ := fun m => t.plan.field4 (totals t o) seen R0.1 T2 R1.1 m)
      hA (n + 3) t.plan.fourth r3 hs3 hq m (by show 8 * m + 8 ≤ 16 * (t.plan.k2 + 1) - 16; omega)

theorem check_walks (planned : Planned) (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hk : t.slots = 0) (hA : Agree t o) (hb : ¬ Bad t (totals t o))
    (Q : γ → List (Broadcast G) → Prop) (i : Party G) (hi : i ∈ t.parties) (seen : List OpenedRelation) (n : ℕ)
    (hm : Met (totals t o) seen) (hp : products seen ≤ t.plan.products) (hl : seen.length ≤ 2 ^ 22)
    (L : List (Broadcast G)) (g : Party G → Unit → PreCommit G γ) (hT : TrueFor t o (fun j => t.plan.check t j seen n >>= g j) L)
    (hg : ∀ L', Walks Q (g i ()) L') :
    Walks Q (t.plan.check t i seen n >>= g i) L := by
  unfold Plan.check at hT ⊢
  simp only [flow_bind_assoc] at hT ⊢
  obtain ⟨c, hc⟩ := points_onCurve hG ht hn hA
  have hD : ∀ j ∈ t.dealers.toFinset, j ∈ t.parties := fun j hj => (seats_facts hG ht hn).2.2.2.1 j (List.mem_toFinset.1 hj)
  cases L with
  | nil => trivial
  | cons r0 L =>
  obtain ⟨w0, hT⟩ := coin_phase hG ht hn hc
    (X := fun j ow => narrow (t.plan.quad (t.plan.eval t j ow) 0, (wide (t.plan.points t j ow false)).2))
    (t.plan.signs + t.plan.masks + 0) true (fun j ow => coin_values_t j ow 0) Q i hT
  rw [w0]
  cases L with
  | nil => trivial
  | cons r1 L =>
  obtain ⟨w1, hT, hs1⟩ := summing_phase (n + 1) t.plan.second Q i hT
  rw [w1]
  cases L with
  | nil => trivial
  | cons r2 L =>
  obtain ⟨w2, hT⟩ := coin_phase hG ht hn hc (X := fun j ow => narrow (t.plan.quad (t.plan.eval t j ow) 8, 0))
    (t.plan.signs + t.plan.masks + 8) false (fun j ow => coin_values_f j ow 8) Q i hT
  rw [w2]
  cases L with
  | nil => trivial
  | cons r3 L =>
  obtain ⟨w3, hT, hs3⟩ := summing_phase (n + 3) t.plan.fourth Q i hT
  rw [w3]
  cases L with
  | nil => trivial
  | cons r4 L =>
  obtain ⟨w4, hT⟩ := coin_phase hG ht hn hc (X := fun j ow => narrow (t.plan.quad (t.plan.eval t j ow) 16, 0))
    (t.plan.signs + t.plan.masks + 16) false (fun j ow => coin_values_f j ow 16) Q i hT
  rw [w4]
  have hT22 : ∀ e ∈ Icc 1 t.plan.k2, (wide (MoulinMajority.through G.point t.dealers.toFinset
      (fun j => narrow (t.plan.quad (t.plan.eval t j (o j)) 16, 0)) 0)).1 ≠ ↑e := by
    rw [coin_value_fst hG ht hn hc _ false (fun j ow => coin_values_f j ow 16)]
    intro e he h
    exact hb (Or.inr ⟨e, he, h⟩)
  rw [walks_require_bind hT22]
  have hT := trueFor_congr (fun j => by exact require_bind_eq hT22 _) hT
  cases L with
  | nil => trivial
  | cons r5 L =>
  simp only [listing, flow_map_bind] at hT ⊢
  rw [walks_of_ends (ends_flight _ r5 L), List.drop_one, List.tail_cons]
  have hl5 := trueFor_list' (fun j => rfl) hT
  generalize wide (MoulinMajority.through G.point t.dealers.toFinset (fun j => narrow (t.plan.quad (t.plan.eval t j (o j)) 0,
    (wide (t.plan.points t j (o j) false)).2)) 0) = R0 at hT hs1 hs3 hl5 ⊢
  generalize hT2 : (fun m : Fin 6400 => (wide (skip (8 * m.val, 0) r1.sum)).1) = T2 at hT hs3 hl5 ⊢
  generalize wide (MoulinMajority.through G.point t.dealers.toFinset (fun j => narrow (t.plan.quad (t.plan.eval t j (o j)) 8, 0)) 0) = R1
    at hT hs3 hl5 ⊢
  generalize hT4 : (fun m : Fin 6400 => (wide (skip (8 * m.val, 0) r3.sum)).1) = T4 at hT hl5 ⊢
  generalize (wide (MoulinMajority.through G.point t.dealers.toFinset (fun j => narrow (t.plan.quad (t.plan.eval t j (o j)) 16, 0)) 0)).1 = R2
    at hT hl5 ⊢
  have hsz := (planned G hG t ht hk).sized.2.2.2
  have nodes := dealers_nodes hG ht hn
  have hDseat : ∀ b, ∀ j ∈ t.dealers.toFinset, j ∈ t.dealtTo b := fun b j hj =>
    (seats_facts hG ht hn).2.2.2.2 b |>.2.2.2.2 j (List.mem_toFinset.1 hj)
  have hdealt : ∀ j ∈ t.dealers.toFinset, (fun b n => (t.plan.points t j (o j) b n).1) = Quad.onCurve t.f c (G.point j) :=
    fun j hj => by funext b n; rw [hc b j (hDseat b j hj)]
  have hTS := trueSums_of hG ht hn hA hc hsz seen n R0 R1 r1 r3 T2 T4 hs1 hs3 hT2 hT4
  let φ : Fin 4 → Dealt → Kp := ![fun v => (t.plan.claim5 v seen R0.1 T2 R1.1 T4 R2).x 0,
    fun v => (t.plan.claim5 v seen R0.1 T2 R1.1 T4 R2).y 0, fun v => (t.plan.claim5 v seen R0.1 T2 R1.1 T4 R2).z,
    fun v => sumP ((t.plan.count t false).1 - 8) R0 (v false)]
  have hφ : ∀ k, Check.Affine (φ k) := by
    intro k
    fin_cases k
    · exact (t.plan.claim5_affine seen R0.1 T2 R1.1 T4 R2).1 0
    · exact (t.plan.claim5_affine seen R0.1 T2 R1.1 T4 R2).2.1 0
    · exact (t.plan.claim5_affine seen R0.1 T2 R1.1 T4 R2).2.2
    · exact sumP_affine _ R0 false
  have hB : ∀ j ∈ t.dealers.toFinset, skip (8, 16) (r5.list j) = fourOf φ (fun b n => (t.plan.points t j (o j) b n).1) := by
    intro j hj
    rw [hl5 j (hD j hj)]
    simp only [if_pos (hD j hj), skip_cat, if_pos hj, fourOf, plain_eq]
    refine congrArg (fun V : Fin 4 → Kp => cut (32, 0) (ofP (flatten (Moulin.Engine.nth V)))) ?_
    funext k
    fin_cases k <;> rfl
  obtain ⟨cv, hcv⟩ := fourOf_curve φ hφ t.f c
  have hex1 : ∃ c' : ℕ → Vals, ∀ j ∈ t.dealers.toFinset, skip (8, 16) (r5.list j) = curve t.f c' (G.point j) :=
    ⟨cv, fun j hj => by rw [hB j hj, hdealt j hj, hcv]⟩
  have hfit1 : fit G.point t.dealers.toFinset t.f (fun j => skip (8, 16) (r5.list j)) = some hex1.choose := dif_pos hex1
  rw [walks_fitted hfit1]
  have hv0 : hex1.choose 0 = fourOf φ (totals t o) := by
    have hf : t.f < #t.dealers.toFinset := by rw [dealers_card hG ht hn]; omega
    have e1 : MoulinMajority.through G.point t.dealers.toFinset (fun j => skip (8, 16) (r5.list j)) 0 = hex1.choose 0 := by
      rw [through_congr (v' := fun j => curve t.f hex1.choose (G.point j)) (fun j hj => hex1.choose_spec j hj) 0,
        through_curve nodes hf, curve_zero]
    have e2 : MoulinMajority.through G.point t.dealers.toFinset (fun j => skip (8, 16) (r5.list j)) 0 = cv 0 := by
      rw [through_congr (v' := fun j => curve t.f cv (G.point j)) (fun j hj => by rw [hB j hj, hdealt j hj, hcv]) 0,
        through_curve nodes hf, curve_zero]
    rw [← e1, e2, ← curve_zero t.f cv, ← hcv 0, Quad.onCurve_zero, ← totals_eq hG ht hn hc]
  have hprod : (wide (hex1.choose 0)).1 * (wide (skip (8, 0) (hex1.choose 0))).1 = (wide (skip (16, 0) (hex1.choose 0))).1 := by
    rw [hv0, fourOf_wide0, fourOf_wide4, fourOf_wide8]
    exact (Check.complete G t (totals t o) seen ht hp hl hm R0.1 T2 R1.1 T4 R2 hTS).1
  rw [walks_require_bind hprod]
  have hex2 : ∃ c' : ℕ → Vals, ∀ j ∈ t.parties, cut (8, 16) (r5.list j) = curve t.f c' (G.point j) :=
    ⟨fun k => fitCut (t.plan.kept, t.plan.keptModQ) R0 (c true k), fun j hj => by
      rw [hl5 j hj]
      simp only [if_pos hj, cut_cat]
      show fitCut (t.plan.kept, t.plan.keptModQ) R0 (t.plan.points t j (o j) true) = _
      rw [hc true j (by simp [Task.dealtTo, hn, hj]), curve_lin _ (fitCut_smul _ R0)]⟩
  rw [walks_fitted (dif_pos hex2)]
  exact hg _

end MoulinHelped.Find
