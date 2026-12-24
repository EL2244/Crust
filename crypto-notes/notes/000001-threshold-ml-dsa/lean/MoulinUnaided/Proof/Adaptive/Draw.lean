import MoulinUnaided.Proof.Adaptive.Split
/-! # The draws of a key session and of a batch, coupled -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open _root_.Adaptive.Lead (Match left)
variable {c : Committee τ} {l rem : List ℕ}

theorem sharing_add' {K V : Type} [_root_.Field K] [AddCommGroup V] [Module K V] (bad : ℕ → Prop) (k k' : V) (ψ ψ' : Fin 127 → V)
    (j : ℕ) : sharing K c bad (k + k') (ψ + ψ') j = sharing K c bad k ψ j + sharing K c bad k' ψ' j := by
  simp only [sharing, Pi.add_apply, smul_add, sum_add_distrib]; abel
/-- Coefficients that make the polynomial with the value `k` at 0 vanish at more parties. -/
theorem sharing_exact {K V : Type} [_root_.Field K] [AddCommGroup V] [Module K V] {bad bad' : ℕ → Prop}
    (hb : ∀ j ∈ c.parties, bad j → bad' j) (few : #(c.parties.filter bad') < c.T) (hT : c.T ≤ 128) (k : V) :
    ∃ ψ₀ : Fin 127 → V, ∀ j, sharing K c bad k ψ₀ j = vanish K c bad' j • k := by
  have fe : c.parties.filter (fun j => bad' j ∨ j ∉ c.parties) = c.parties.filter bad' := by
    ext i; simp only [mem_filter]; tauto
  obtain ⟨ψ₀, h⟩ := sharing_more (K := K) (c := c) (bad := bad) (bad' := fun j => bad' j ∨ j ∉ c.parties)
    (fun j hj => (Classical.em (j ∈ c.parties)).imp (fun m => hb j m hj) id) (by convert few using 2; convert fe) hT k
  refine ⟨ψ₀, fun j => ?_⟩
  have := h 0 j
  rw [add_zero] at this
  rw [this]
  have z : sharing K c bad (0 : V) 0 j = 0 := by simp [sharing]
  rw [z, zero_add]
  congr 1
  unfold vanish
  congr 1
  convert fe
theorem points_coupled (few : Few c l) (hT : c.T ≤ 128) {bad : ℕ → Prop} (hb : ∀ j, bad j → j ∈ l)
    {plan : Option (Weights × Finset ℕ)} (hp : Plan c l bad plan) (N : ℕ → Dealt) (M : Auth) (V w : Wide Fq) :
    Coupled (Dealts c l plan false M w) 1 0 (points c bad N (M, V + w)) (points c bad N (0, V)) := by
  obtain ⟨ψ₁, h₁⟩ := sharing_exact (K := Fp) (c := c) (bad := bad) (bad' := (· ∈ l)) (fun j _ => hb j) (by convert few.2) hT M
  obtain ⟨ψ₂, h₂⟩ : ∃ ψ₂ : Fin 127 → Wide Fq, ∀ j, sharing Fq c bad w ψ₂ j =
      (vanish Fq c (· ∈ l) j • w.1, listShift c l plan false w j) := by
    rcases plan with _ | ⟨g, C⟩
    · exact sharing_exact (K := Fq) (c := c) (bad := bad) (bad' := (· ∈ l)) (fun j _ => hb j) (by convert few.2) hT w
    · obtain ⟨s1, s2⟩ := hp _ rfl
      obtain ⟨a, ha⟩ := sharing_exact (K := Fq) (c := c) (bad := bad) (bad' := (· ∈ l)) (fun j _ => hb j) (by convert few.2) hT
        ((w.1, -listing g (w.1, 0)) : Wide Fq)
      obtain ⟨b, hb'⟩ := sharing_exact (K := Fq) (c := c) (bad := bad) (bad' := (· ∈ C))
        (fun j m hj => s1 (mem_filter.2 ⟨m, hj⟩))
        (lt_of_le_of_lt (card_le_card fun j hj => s2 (by simpa using (by simpa using hj : j ∈ c.parties ∧ j ∈ C).2)) few.2) hT ((0, listing g w) : Wide Fq)
      refine ⟨a + b, fun j => ?_⟩
      have e : w = (w.1, -listing g (w.1, 0)) + (0, listing g w) :=
        Prod.ext (add_zero _).symm (by rw [listing_split g w]; simp only [Prod.snd_add]; abel)
      conv_lhs => rw [e]
      rw [sharing_add', ha, hb']
      simp only [listShift, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_neg, Bool.false_eq_true, if_false]
      exact Prod.ext rfl (by simp only; abel)
  simp only [points, Ladder.pmf_map]
  conv => enter [4]; rw [← unif_map_add (ψ₁, ψ₂), PMF.map_comp]
  refine coupled_map_same _ fun ψ j => ?_
  by_cases m : j ∈ c.parties
  · have e1 : sharing Fp c bad M (ψ₁ + ψ.1) j = sharing Fp c bad 0 ψ.1 j + vanish Fp c (· ∈ l) j • M := by
      rw [← h₁, ← sharing_add', zero_add, add_comm]
    have e2 : sharing Fq c bad (V + w) (ψ₂ + ψ.2) j = sharing Fq c bad V ψ.2 j +
        (vanish Fq c (· ∈ l) j • w.1, listShift c l plan false w j) := by
      rw [← h₂, ← sharing_add', add_comm ψ₂]
    simp only [comp_apply, if_pos m, Prod.fst_add, Prod.snd_add, e1, e2, add_assoc, Prod.mk_add_mk]
  · simp only [comp_apply, if_neg m, add_zero]
/-- The wide masks of a key session are drawn apart from its other values. -/
theorem klaw_split (M : PMF Auth) : ∃ (B : Type) (base : PMF B) (mk : B → Wide ℤ → Keying),
    Keying.law M = base.bind (fun b => wides.map (mk b)) ∧ (∀ b w s, (mk b w).total s = (mk b 0).total s) ∧
      (∀ b w, (mk b w).M = (mk b 0).M) ∧ ∀ b w, (mk b w).wide = w := by
  refine ⟨((Fin 21 → Fp) × LateSeed × QuotientMask × KeyingKeys) × Auth, (unif _).bind fun v => M.map (v, ·),
    fun b w => ⟨b.2, b.1.1, b.1.2.1, b.1.2.2.1, b.1.2.2.2, w⟩, ?_, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  simp only [Keying.law, wides, Ladder.pmf_bind, Ladder.pmf_pure, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map,
    comp_def]
theorem keyed_coupled (t : Told) (few : Few t.c l) (hT : t.c.T ≤ 128) {bad : ℕ → Prop} (hb : ∀ j, bad j → j ∈ l)
    (hne : (left (t.S.filter (¬ bad ·)) rem).Nonempty) {plan : Option (Weights × Finset ℕ)} (hp : Plan t.c l bad plan)
    (M : PMF Auth) (s : Pair) (x : ℕ → KeyingShare) (shares : KeyingShare) (N : ℕ → Dealt) :
    Coupled (fun (z : Keyed) (r : Keyed × Keying) => z.old = t.old.map (·.1) ∧ z.S = t.S ∧ z.c = t.c ∧
        KLink z r.1 (t.S.filter (¬ bad ·)) rem (r.2.total s) r.2.wide ∧
        Dealts t.c l plan false r.2.M (Wide.cast r.2.wide) z.dealt r.1.dealt) 1 0
      ((Keying.law M).bind fun y => keyed t bad (t.S.filter (¬ bad ·)) x (y.total s - shares) y.M N)
      ((keyed t bad ((t.S.filter (¬ bad ·)).erase (lead (t.S.filter (¬ bad ·)))) x (-shares) 0 N).bind fun x' =>
        (Keying.law M).map (x', ·)) := by
  simp only [keyed]
  generalize t.S.filter (¬ bad ·) = H at hne ⊢
  have hh : lead (left H rem) ∈ H := _root_.Adaptive.Lead.left_subset _ _ (_root_.Adaptive.Lead.lead_mem hne)
  obtain ⟨π, fix, top, m⟩ := _root_.Adaptive.Lead.exists_perm rem H hne
  obtain ⟨B, base, mk, law, tot, hM, wd⟩ := klaw_split M
  set h := lead (left H rem)
  let U (u : ℕ → Wide ℤ) (e : Wide ℤ) (j : ℕ) := if j ∈ H then (if j = h then e else u (π j)) else u j
  have real : ((Keying.law M).bind fun y => (spread H wides).bind fun w =>
      (points t.c bad N (y.M, ∑ j ∈ H, Wide.cast (w j))).bind fun d =>
        PMF.pure (⟨t.old.map (·.1), t.S, t.c, x, w, d, y.total s - shares⟩ : Keyed)) =
      base.bind fun b => (spread H wides).bind fun u => wides.bind fun e =>
        (points t.c bad N ((mk b 0).M, ∑ j ∈ H, Wide.cast (U u e j))).map fun d =>
          (⟨t.old.map (·.1), t.S, t.c, x, U u e, d, (mk b 0).total s - shares⟩ : Keyed) := by
    rw [law, PMF.bind_bind]
    refine congrArg _ (funext fun b => ?_)
    simp only [PMF.bind_map, comp_def, tot, hM, PMF.bind_const]
    conv_lhs => rw [← spread_move hh fix wides, PMF.bind_bind]
    refine congrArg _ (funext fun u => ?_)
    rw [PMF.bind_map]
    rfl
  have shadow : (((spread H wides).bind fun w =>
      (points t.c bad N (0, ∑ j ∈ H.erase (lead H), Wide.cast (w j))).bind fun d =>
        PMF.pure (⟨t.old.map (·.1), t.S, t.c, x, w, d, -shares⟩ : Keyed)).bind fun x' => (Keying.law M).map (x', ·)) =
      base.bind fun b => (spread H wides).bind fun u => wides.bind fun e =>
        (points t.c bad N (0, ∑ j ∈ H.erase (lead H), Wide.cast (u j))).map fun d =>
          ((⟨t.old.map (·.1), t.S, t.c, x, u, d, -shares⟩ : Keyed), mk b e) := by
    simp only [law, PMF.map_bind, PMF.map_comp]
    rw [PMF.bind_comm]
    simp only [PMF.bind_bind, PMF.pure_bind, comp_def]
    refine congrArg _ (funext fun b => congrArg _ (funext fun u => ?_))
    exact PMF.bind_comm _ _ _
  refine (congrArg₂ (Coupled _ 1 0) real shadow).mpr ?_
  refine coupled_bind_same _ fun b => coupled_bind_same _ fun u => coupled_bind_same _ fun e => ?_
  have mt : Match rem H (U u e) u := (m _ u).congr hne fun j hj n => by
    show (if j ∈ H then (if j = h then e else u (π j)) else u j) = u (π j)
    rw [if_pos hj, if_neg (show ¬ j = h from n)]
  have tp : U u e h = e := by simp only [U, if_pos hh, if_true]
  have sm : ∑ j ∈ H, Wide.cast (U u e j) = ∑ j ∈ H.erase (lead H), Wide.cast (u j) + Wide.cast e := by
    have := mt.sum Wide.cast hne
    rw [← add_sum_erase _ _ hh, tp, add_comm]
    exact congrArg (· + Wide.cast e) this
  rw [sm]
  refine ((points_coupled few hT hb hp N (mk b 0).M _ (Wide.cast e)).mono (fun d d' E => ⟨rfl, rfl, rfl, ?_, ?_⟩) le_rfl le_rfl).map
  · rw [wd]
    exact ⟨rfl, rfl, rfl, fun j hj => rfl, by rw [tot b e]; exact sub_eq_neg_add .., mt, fun j hj => ⟨rfl, if_neg hj⟩, tp⟩
  · rw [hM, wd]; exact E
/-- The survivor's element: the core's nonces and dithers on top of the least honest party's padded shares `u`. -/
def topOf (y : Batch) (u : Pads) (w : Vec 5 Fq) : Elem :=
  ((fun a => modP (y.tries a).x - (-u.1) a, u.2 + w), fun b j => (y.tries (b, j)).e)
theorem nonce_add (x y : BatchShare) : nonce (x + y) = nonce x + nonce y := funext fun _ => rfl
theorem nonce_zero : nonce 0 = 0 := funext fun _ => rfl
theorem nonce_total (y : Batch) (ρ : Moulin.Row) (a : Slot) : nonce (y.total ρ) a = modP (y.tries a).x := rfl

section Layout
variable (c l) (S H : Finset ℕ) (h : ℕ) (π : Equiv.Perm ℕ) (K : Point) (pt' : ℕ → Point) (T : BatchShare) (x : ℕ → BatchShare)
/-- What a party adds to its pads, on the reduction's values. -/
def base (j : ℕ) : Pads := (nonce (x j), lagrange Fq c.parties S j • (pt' j).2)
/-- The move of that term. -/
def shift (j : ℕ) : Pads := (0, lagrange Fq c.parties S j • vanish Fq c (· ∈ l) j • K.2)
/-- The move of the pads. -/
def move (j : ℕ) : Pads :=
  base c S pt' x (π j) - base c S pt' x j + (if j = h then (nonce T, K.2) else 0) - shift c l S K j
/-- The real values for the reduction's shares `x`, pads `u` and dithers `d`, and the core's dithers `e`. -/
def layout (u : ℕ → Pads) (d : ℕ → Fin 8 → Fin 4 → Pair) (e : Fin 8 → Fin 4 → Pair) (j : ℕ) : Part :=
  ⟨x j, if j ∈ H then u (π j) + move c l S h π K pt' T x j else u j,
    if j ∈ H then (if j = h then e else d (π j)) else d j⟩
end Layout

theorem sum_move (few : Few c l) {S H : Finset ℕ} (s : Set' c l rem S H) {h : ℕ} (hh : h ∈ H) {π : Equiv.Perm ℕ}
    (fix : ∀ k, k ∉ H → π k = k) (K : Point) (pt' : ℕ → Point) (T : BatchShare) (x : ℕ → BatchShare) :
    ∑ j ∈ H, move c l S h π K pt' T x j = (nonce T, 0) := by
  have e : ∑ j ∈ H, shift c l S K j = (0, K.2) := by
    simp only [shift]
    rw [← prod_mk_sum, s.recover apart_Fq few, sum_const_zero]
  simp only [move, sum_sub_distrib, sum_add_distrib]
  rw [sum_perm fix (base c S pt' x), e, sum_ite_eq', if_pos hh, sub_self, zero_add]
  exact Prod.ext (sub_zero _) (sub_self _)
theorem parts_layout (few : Few c l) {S H : Finset ℕ} (s : Set' c l rem S H) {h : ℕ} (hh : h ∈ H) {π : Equiv.Perm ℕ}
    (fix : ∀ k, k ∉ H → π k = k) (K : Point) (pt' : ℕ → Point) (k : Size) (x : ℕ → BatchShare) (T shares : BatchShare) (pads : Pads) :
    parts H k x (T - shares) pads = (split H (pads + (nonce (-shares), 0))).bind fun u =>
      (spread H (dithers k)).bind fun d => (dithers k).map (layout c l S H h π K pt' T x u d) := by
  simp only [parts, Ladder.pmf_bind, Ladder.pmf_pure]
  have e2 := split_move ⟨h, hh⟩ fix (move c l S h π K pt' T x) (s := pads + (nonce (T - shares), 0)) (s' := pads + (nonce (-shares), 0))
    (by rw [sum_move few s hh fix, add_assoc, sub_eq_neg_add, nonce_add]; exact congrArg _ (Prod.ext rfl (add_zero _).symm))
  conv_lhs => rw [← e2, PMF.bind_map]
  refine congrArg _ (funext fun u => ?_)
  conv_lhs => rw [comp_apply, ← spread_move hh fix (dithers k), PMF.bind_bind]
  refine congrArg _ (funext fun d => ?_)
  rw [PMF.bind_map]
  rfl
theorem layout_link (few : Few c l) {S H : Finset ℕ} (s : Set' c l rem S H) {K : Point} {pt pt' : ℕ → Point}
    (P : Points c l K pt pt') {π : Equiv.Perm ℕ} (top : π (lead (left H rem)) = lead H)
    (m : ∀ (X : Type) (E' : ℕ → X), Match rem H (fun k => E' (π k)) E') (old : ℕ) (k : Size) (A : Mat) (pub : Slot → Digits) (y : Batch)
    (x : ℕ → BatchShare) (shares : BatchShare) (u : ℕ → Pads) (d : ℕ → Fin 8 → Fin 4 → Pair) :
    Link c.parties pt pt' ⟨old, S, k, A, pub, layout c l S H (lead (left H rem)) π K pt' (y.total k.row) x u d fun b j => (y.tries (b, j)).e,
        y.total k.row - shares⟩ ⟨old, S, k, A, pub, fun j => ⟨x j, u j, d j⟩, -shares⟩ H rem (y.total k.row)
      (topOf y (Session.padded ⟨old, S, k, A, pub, fun j => ⟨x j, u j, d j⟩, -shares⟩ c.parties (pt' (lead H)) (lead H)) K.2) := by
  have hne := s.nonempty few
  have hh : lead (left H rem) ∈ H := _root_.Adaptive.Lead.left_subset _ _ (_root_.Adaptive.Lead.lead_mem hne)
  generalize hT : y.total k.row = T
  generalize he : (fun b j => (y.tries (b, j)).e) = e
  set h := lead (left H rem)
  let X : Session := ⟨old, S, k, A, pub, layout c l S H h π K pt' T x u d e, T - shares⟩
  let X' : Session := ⟨old, S, k, A, pub, fun j => ⟨x j, u j, d j⟩, -shares⟩
  have pad (j : ℕ) (hj : j ∈ H) : X.padded c.parties (pt j) j =
      X'.padded c.parties (pt' (π j)) (π j) + if j = h then (nonce T, K.2) else 0 := by
    have a : ((nonce (x j), lagrange Fq c.parties S j • (pt j).2) : Pads) =
        base c S pt' x j + shift c l S K j := by
      rw [P j, if_pos (s.sub (s.inside hj)), Prod.snd_add, smul_add]; exact Prod.ext (add_zero _).symm rfl
    have b : X'.padded c.parties (pt' (π j)) (π j) = base c S pt' x (π j) + u (π j) := rfl
    rw [b]
    simp only [X, Session.padded, layout, if_pos hj]
    rw [a, move]; abel
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun j hj => rfl, sub_eq_neg_add .., ?_, fun j hj => ?_, ?_⟩
  · refine (m _ (X'.elem c.parties pt')).congr hne fun j hj n => Prod.ext ?_ ?_
    · show X.padded c.parties (pt j) j = X'.padded c.parties (pt' (π j)) (π j)
      rw [pad j hj, if_neg (show ¬ j = h from n), add_zero]
    · show (if j ∈ H then (if j = h then e else d (π j)) else d j) = d (π j)
      rw [if_pos hj, if_neg (show ¬ j = h from n)]
  · simp only [layout, if_neg hj]
  · refine Prod.ext ?_ ?_
    · show X.padded c.parties (pt h) h = _
      rw [pad h hh, if_pos rfl, top, ← hT]
      refine Prod.ext (funext fun a => ?_) rfl
      show _ + nonce (y.total k.row) a = modP (y.tries a).x - -_
      rw [nonce_total, sub_neg_eq_add, add_comm]
    · show (if h ∈ H then (if h = h then e else d (π h)) else d h) = _
      rw [if_pos hh, if_pos rfl, ← he]; rfl
theorem parts_coupled (few : Few c l) {S H : Finset ℕ} (s : Set' c l rem S H) {K : Point} {pt pt' : ℕ → Point}
    (P : Points c l K pt pt') (old : ℕ) (k : Size) (A : Mat) (pub : Slot → Digits) (x : ℕ → BatchShare) (shares : BatchShare)
    (pads : Pads) : Coupled (fun (f : (ℕ → Part) × BatchShare) (r : (ℕ → Part) × Batch) =>
        Link c.parties pt pt' ⟨old, S, k, A, pub, f.1, f.2⟩ ⟨old, S, k, A, pub, r.1, -shares⟩ H rem (r.2.total k.row)
          (topOf r.2 (Session.padded ⟨old, S, k, A, pub, r.1, -shares⟩ c.parties (pt' (lead H)) (lead H)) K.2)) 1 0
      ((Batch.law k).bind fun y => (parts H k x (y.total k.row - shares) pads).map (·, y.total k.row - shares))
      ((parts H k x (-shares) pads).bind fun f' => (Batch.law k).map (f', ·)) := by
  have hne := s.nonempty few
  have hh : lead (left H rem) ∈ H := _root_.Adaptive.Lead.left_subset _ _ (_root_.Adaptive.Lead.lead_mem hne)
  obtain ⟨π, fix, top, m⟩ := _root_.Adaptive.Lead.exists_perm rem H hne
  obtain ⟨B, base, mk, law, tot, dith⟩ := law_split k
  have real : ((Batch.law k).bind fun y => (parts H k x (y.total k.row - shares) pads).map (·, y.total k.row - shares)) =
      base.bind fun b => (parts H k x ((mk b 0).total k.row - shares) pads).map (·, (mk b 0).total k.row - shares) := by
    rw [law, PMF.bind_bind]
    refine congrArg _ (funext fun b => ?_)
    simp only [PMF.bind_map, comp_def, tot, PMF.bind_const]
  have shadow : ((parts H k x (-shares) pads).bind fun f' => (Batch.law k).map (f', ·)) =
      base.bind fun b => (split H (pads + (nonce (-shares), 0))).bind fun u => (spread H (dithers k)).bind fun d =>
        (dithers k).map fun e => ((fun j => (⟨x j, u j, d j⟩ : Part)), mk b e) := by
    simp only [law, PMF.map_bind, PMF.map_comp]
    rw [PMF.bind_comm]
    simp only [parts, Ladder.pmf_bind, Ladder.pmf_pure, PMF.bind_bind, PMF.pure_bind, comp_def]
  rw [real, shadow]
  refine coupled_bind_same _ fun b => ?_
  rw [parts_layout few s hh fix K pt']
  simp only [PMF.map_bind, PMF.map_comp]
  refine coupled_bind_same _ fun u => coupled_bind_same _ fun d => coupled_map_same _ fun e => ?_
  have := layout_link few s P top m old k A pub (mk b e) x shares u d
  simp only [dith] at this
  rw [← tot b e]
  exact this
end MoulinUnaided.Adaptive
