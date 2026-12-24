import RobustTables.Witness.Controls.Points

/-! # Control: the points of a response are no open elements -/
noncomputable section
namespace RobustTables.Witness.Controls.Bare
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Witness (Same Steady few one_ok)
open MoulinTables.Wire.Witness.Controls (release named shares_response drawn)

section General
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key)
/-- The sum under the weights `χ` of the points of responses in the bodies of `j` below the height `h`. -/
def responseSum (χ : Fin 16 → Vec 5 X.F) (W : Desk X.R) (V : Vault p) (o : Open p) (h : ℕ) (j : p.Party) : X.F :=
  ∑ i : Fin 16 with i.val < h, ∑ t, χ i t * X.emb ((W.setting o.chals).response C' o.view (values key V) i j t)
/-- The dispute, where the points of responses count as open elements: the answer also holds their sum under the weights `χ`. -/
def withResponse (χ : Fin 16 → Vec 5 X.F) (j : p.Party) (n h : ℕ) (dl : p.Party → X.Opens) (ch : Chain X.R) (s : X.Held × Vault p) :
    X.Rear (Option ((X.Opens × (p.Party → X.Both)) × X.F) × X.Held × Vault p) :=
  (fun y => (y.1.bind fun a => (s.1.seen j n).map fun o => (a, responseSum C' key χ s.1.desk s.2 o h j), y.2)) <$> step C C' Q key (.dispute j n h dl ch) s
/-- **But for this sum, it is the move of the game.** -/
theorem withResponse_true (χ : Fin 16 → Vec 5 X.F) (j : p.Party) (n h : ℕ) (dl : p.Party → X.Opens) (ch : Chain X.R) (s : X.Held × Vault p) :
    (fun y => (y.1.map Prod.fst, y.2)) <$> withResponse C C' Q key χ j n h dl ch s = step C C' Q key (.dispute j n h dl ch) s := by
  obtain ⟨W, V⟩ := s
  rw [withResponse, Functor.map_map]
  cases ho : W.seen j n with
  | none => simp only [step, ho]; rfl
  | some o =>
    simp only [Option.map_some]
    conv_rhs => rw [← id_map (step C C' Q key (.dispute j n h dl ch) (W, V))]
    congr 1
    funext ⟨a, y⟩
    cases a <;> rfl
variable {C'} in
theorem response_lane {ε : ℝ} (hR : X.R.Ok ε) (hf : #C' = p.f) (k m : Named X.R) (s₁ μ : Vec 5 Fq) (c : Chal) (t : Fin (5 * 256)) (s : Fin (p.T - p.f)) :
    X.R.ptsQ.Shares (X.R.lanes.x s) Set.univ (p.T - 1) (fun j => response C' k m s₁ μ c j t)
      (∑ x with x.val / (p.T - p.f) = t.val ∧ x.val % (p.T - p.f) = s.val, (μ + scale c s₁) x) := by
  have one (u : Fin (p.T - p.f)) (i : Fin (5 * 256)) : X.R.ptsQ.Shares (X.R.lanes.x u) Set.univ p.f (fun j => X.R.ptsQ.fill (X.R.lanes.x u) C' (μ i) (m.μ · i) j +
      scale c (fun l => X.R.ptsQ.fill (X.R.lanes.x u) C' (s₁ l) (k.s₁ u · l) j) i) ((μ + scale c s₁) i) := by
    have lin (y : Vec 5 Fq) : scale c y i = ∑ l, scale c (Pi.single l (1 : Fq)) i * y l := by
      conv_lhs => rw [show y = ∑ l, y l • Pi.single l (1 : Fq) from funext fun a => by simp [Finset.sum_apply, Pi.single_apply], scale_sum, Finset.sum_apply]
      exact sum_congr rfl fun l _ => by rw [scale_smul]; exact mul_comm _ _
    exact (((Points.shares_fill (hR.lanes u) _ _ _ _).add (Points.Shares.sum univ fun l _ =>
      (Points.shares_fill (hR.lanes u) _ C' (s₁ l) (k.s₁ u · l)).const_mul _)).congr (fun j _ => by rw [lin]) (by rw [Pi.add_apply, lin s₁])).mono hf.le
  have lane (u : Fin (p.T - p.f)) : X.R.ptsQ.Shares (X.R.lanes.x s) Set.univ (p.T - 1) (fun j => X.R.lanes.weight (X.R.ptsQ.x j) univ u *
      ∑ i with i.val / (p.T - p.f) = t.val ∧ i.val % (p.T - p.f) = u.val, (X.R.ptsQ.fill (X.R.lanes.x u) C' (μ i) (m.μ · i) j +
        scale c (fun l => X.R.ptsQ.fill (X.R.lanes.x u) C' (s₁ l) (k.s₁ u · l) j) i))
      (if u = s then ∑ x with x.val / (p.T - p.f) = t.val ∧ x.val % (p.T - p.f) = s.val, (μ + scale c s₁) x else 0) := by
    obtain ⟨G, hG, Gv, Gj⟩ := Points.Shares.sum (univ.filter fun i : Fin (5 * 256) => i.val / (p.T - p.f) = t.val ∧ i.val % (p.T - p.f) = u.val)
      fun i _ => one u i
    have d := Interp.natDegree_zeros X.R.lanes.x (X.R.lanes.x u) (univ.erase u)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at d
    have := u.2; have := hR.majority
    refine ⟨Interp.zeros X.R.lanes.x (X.R.lanes.x u) (univ.erase u) * G, Polynomial.natDegree_mul_le.trans (by omega), ?_, fun j hj => ?_⟩
    · have w : X.R.lanes.phi (X.R.lanes.x u) (univ.erase u) (X.R.lanes.x s) = if u = s then 1 else 0 := by
        convert X.R.lanes.weight_point (mem_univ u) (mem_univ s)
        rw [Points.weight_eq_phi]; congr!
      rw [Polynomial.eval_mul, ← Points.phi_eq_eval, w]
      split_ifs with e
      · subst e; rw [one_mul, Gv]
      · exact zero_mul _
    · rw [Polynomial.eval_mul, ← Points.phi_eq_eval, Gj j hj]
      simp only [Points.weight_eq_phi]; congr!
  exact (Points.Shares.sum univ fun u _ => lane u).congr (fun _ _ => rfl) (by simp)
variable {C'} in
/-- **On values: these sums of `T` signers give the sums of `μ + c s₁` under the same weights,** in each lane and over all positions below the height. -/
theorem responseSum_opens {ε : ℝ} (hR : X.R.Ok ε) (hf : #C' = p.f) (χ : Fin 16 → Vec 5 X.F) (W : Desk X.R) (V : Vault p) (o : Open p) (h : ℕ)
    {S : Finset p.Party} (hS : p.T ≤ #S) (s : Fin (p.T - p.f)) :
    ∑ j ∈ S, X.emb (X.R.ptsQ.weight (X.R.lanes.x s) S j) * responseSum C' key χ W V o h j =
      ∑ i : Fin 16 with i.val < h, laneSums (χ i) (answer key V (position o.view i).attempt (o.chals.getD i 0)) s := by
  simp only [responseSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine sum_comm.trans (Eq.trans (sum_congr rfl fun t _ => ?_)
    (sum_fiberwise _ (fun x : Fin (5 * 256) => (⟨x.val / (p.T - p.f), (Nat.div_le_self _ _).trans_lt x.2⟩ : Fin (5 * 256))) _))
  have e := (response_lane hR hf (W.setting o.chals).key ((W.setting o.chals).attempt o.view i) (modq key.2.1)
    (V.nonces (position o.view i).attempt).mask (o.chals.getD i 0) t s).interpolate (P := S) (Set.subset_univ _) (by have := hR.majority; omega)
  have e' := congrArg (χ i t * X.emb ·) e
  simp only [map_sum, map_mul, mul_sum] at e'
  refine (sum_congr rfl fun j _ => mul_left_comm ..).trans (e'.trans ?_)
  rw [filter_filter]
  refine sum_congr (filter_congr fun x _ => by rw [Fin.ext_iff, and_comm]) fun x hx => ?_
  rw [← (mem_filter.1 hx).2.2, answer, modq_scale]
/-- The vault with other masks `μ`. -/
def remask (V : Vault p) (μ : Name → Vec 5 Fq) : Vault p := { V with nonces := fun a => { V.nonces a with mask := μ a } }
theorem terms_remask (W : Desk X.R) (V : Vault p) (μ) (s : Secrets X.R) (v : View p) (chals : List Chal) (j : p.Party) :
    terms C' W (values key (remask V μ)) s v chals j = terms C' W (values key V) s v chals j :=
  congrArg List.sum (List.map_congr_left fun l _ => by cases l <;> rfl)
/-- **The true rule, on one move from any state.** The answer to a dispute and the record after it are the same for all masks `μ`, whatever the oracles answer. -/
theorem dispute_blind (j : p.Party) (n h : ℕ) (dl : p.Party → X.Opens) (ch : Chain X.R) (W : X.Held) (V : Vault p) (μ : Name → Vec 5 Fq) :
    (fun y => (y.1, y.2.1)) <$> step C C' Q key (.dispute j n h dl ch) (W, remask V μ) =
      (fun y => (y.1, y.2.1)) <$> step C C' Q key (.dispute j n h dl ch) (W, V) := by
  simp only [step, terms_remask]
  cases W.seen j n with
  | none => rfl
  | some o =>
    simp only [Option.elim_some]
    split_ifs
    · refine (_root_.map_bind ..).trans (Eq.trans (bind_congr fun s => ?_) (_root_.map_bind ..).symm)
      split_ifs
      · simp only [_root_.map_bind, map_pure]
      · rfl
    · rfl
theorem bodyView_release (l : Listing p) (t : Toss) {n i : ℕ} (D : List Fp) (hi : i < n) : bodyView (release l t n D 0) i = release l t n D 0 := by
  simp [bodyView, release, upTo, Wire.Released, sent, done, List.range'_succ, hi]
end General

variable {X : Firm (few 0)} {G : Fix X} {key : Key} {ε : ℝ} {msg : Bytes} {c : Chal}
/-- **Played, with one changed move at the end: a dispute with the response among the open elements.** One holder signs alone, and the message has the challenge
`c`. After each run of the true game up to the Release of one position, the changed dispute at the height 1, on the chain that the message names, shows the sum of
`μ + c s₁` under the weights. Some run has the test refused. -/
theorem response_played (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hk : KeyTest key.2) (hc : Steady G.H key msg c) (short : size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4)
    (χ : Fin 16 → Vec 5 X.F) (dl : (few 0).Party → X.Opens) :
    let run := (fixed G.all (played ∅ ∅ 1 key (released msg))).support
    (∀ y ∈ run, ∀ z ∈ (fixed G.rear (withResponse ∅ ∅ 1 key χ 0 0 1 dl (named {0} y.1.2.1 0) y.2.2)).support,
      z.1.map (·.2) = some (∑ t, χ 0 t * X.emb (answer key y.2.2.2 0 c t))) ∧ ∃ y ∈ run, ¬ y.2.2.2.Passes key ⟨0, 0, 0⟩ c := by
  rw [← runBy_all]
  refine ⟨fun y hy z hz => ?_, released_fails ok three hk hc short⟩
  obtain ⟨F, W, V, h, sv⟩ := released_ends ok three hk hc y hy
  obtain ⟨y, F', W', V'⟩ := y
  obtain ⟨D, hv⟩ := sv.view
  have sn : W'.seen 0 0 = some ⟨y.1, [c], 1⟩ := (congrFun sv.seen 0).trans (update_self ..)
  have nm : W'.desk.named = W.desk.named := sv.desk.1
  have ky : W'.desk.book.key = W.desk.book.key := sv.desk.2.1
  have ch := sv.chain one_ok ok.ok.rings rfl rfl rfl (by simp [sole, Listing.items]) (by simp [sole])
  have e := dispute_gives (r := {}) (G := G) (C := ∅) (C' := ∅) (Q := 1) (key := key) (V := V') (h := 1) (dl := dl) (ch := named {0} y.2.1 0) sn
    ⟨sv.holds ▸ Set.mem_insert .., by rw [show W'.answered = W.answered from sv.answered, h.quiet.2.2.2], le_rfl⟩ fun _ => .inr (ch.trans (by
      have b : bodyView y.1 0 = y.1 := by rw [hv]; exact bodyView_release _ _ _ one_pos
      simp only [Desk.setting, Desk.at', nm, ky, Nat.sub_self, b]; rfl))
  rw [stepBy_all] at e
  rw [withResponse, fixed_map, e, PMF.pure_map, PMF.mem_support_pure_iff] at hz
  subst hz
  simp only [sn, Option.bind_some, Option.map_some, responseSum]
  rw [sum_eq_single_of_mem 0 (by simp) fun i hi ne => absurd (Fin.ext (by simpa using hi)) ne]
  refine congrArg some (sum_congr rfl fun t _ => congrArg (χ 0 t * X.emb ·) ?_)
  have := (shares_response (C' := ∅) ok.ok.rings rfl (W'.desk.setting [c]).key ((W'.desk.setting [c]).attempt y.1 0) (modq key.2.1) (V'.nonces 0).mask c
    (x := t) (t := t) (s := ⟨0, one_pos⟩) (by simp) (by simp [Nat.mod_one])).interpolate (P := {0}) (Set.subset_univ _) (by simp)
  simp only [sum_singleton, Points.weight, erase_singleton, prod_empty, one_mul] at this
  rw [answer, modq_scale, ← this, hv]; rfl

end RobustTables.Witness.Controls.Bare
