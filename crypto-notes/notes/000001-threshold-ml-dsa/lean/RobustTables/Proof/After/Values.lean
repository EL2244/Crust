import RobustTables.Proof.After.Plan
import MoulinTables.Proof.Wire.Ends.Real.Tools
import SeedEngine.Proof.Pads

/-! # After the message: sums, and the points of parties in `C⁺` -/
noncomputable section
namespace RobustTables.After
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Wire.Ends (Names Steps)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {ε : ℝ} {ι : Type}

/-! ## Additive maps -/
theorem gather_add (j : p.Party) (l : Label p) (g g' : Finset p.Party → l.Msg X.R) :
    l.gather j (fun O => g O + g' O) = l.gather j g + l.gather j g' := by
  cases l with
  | commit a =>
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp only [Label.gather, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> simp
  | list l => rfl
  | step v => exact map_add (Sums.keep v) (g v.list.signers) (g' v.list.signers)
theorem spread_add (l : Label p) (m m' : l.Msg X.R) : spread l (m + m') = spread l m + spread l m' := by
  cases l with
  | commit a => exact (add_zero _).symm
  | list l => exact Prod.ext rfl (add_zero _).symm
  | step v =>
    refine Prod.ext (add_zero _).symm (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)))
    show (if i.val = sent v then m.2.2.1 + m'.2.2.1 else 0) = (if i.val = sent v then m.2.2.1 else 0) + if i.val = sent v then m'.2.2.1 else 0
    split_ifs
    exacts [rfl, (add_zero _).symm]
/-- The entries of a message at their places, as an additive map. -/
def spreadHom (l : Label p) : l.Msg X.R →+ X.Opens := .mk' (spread l) (spread_add l)
theorem spread_zero (l : Label p) : spread l (0 : l.Msg X.R) = 0 := map_zero (spreadHom l)
theorem below_add (h : ℕ) (x y : X.Opens) : below h (x + y) = below h x + below h y := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))))
  show (if i.val < h then x.2.2.2.2 i + y.2.2.2.2 i else 0) = (if i.val < h then x.2.2.2.2 i else 0) + if i.val < h then y.2.2.2.2 i else 0
  split_ifs
  exacts [rfl, (add_zero _).symm]
/-- The open elements, as an additive map. -/
def belowHom (h : ℕ) : X.Opens →+ X.Opens := .mk' (below h) (below_add h)
theorem map_signed {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (j l : p.Party) (x : A) : φ (signed j l x) = signed j l (φ x) := by
  unfold signed; split_ifs <;> simp
theorem below_zero (h : ℕ) : below h (0 : X.Opens) = 0 := map_zero (belowHom h)
theorem below_sub (h : ℕ) (x y : X.Opens) : below h (x - y) = below h x - below h y := map_sub (belowHom h) x y
theorem below_below (h : ℕ) (x : X.Opens) : below h (below h x) = below h x := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))))
  show (if i.val < h then (if i.val < h then x.2.2.2.2 i else 0) else 0) = if i.val < h then x.2.2.2.2 i else 0
  split_ifs <;> rfl
theorem below_sum (h : ℕ) (S : Finset ι) (x : ι → X.Opens) : below h (∑ i ∈ S, x i) = ∑ i ∈ S, below h (x i) := map_sum (belowHom h) x S
theorem below_signed (h : ℕ) (j l : p.Party) (x : X.Opens) : below h (signed j l x) = signed j l (below h x) := map_signed (belowHom h) j l x
theorem dot_add (ω : X.Weights) (x y : X.Opens) : dot ω (x + y) = dot ω x + dot ω y := by
  refine Prod.ext ?_ ?_ <;> simp only [dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, mul_add, sum_add_distrib] <;> ring
/-- The sums under the weights, as an additive map. -/
def dotHom (ω : X.Weights) : X.Opens →+ X.Both := .mk' (dot ω) (dot_add ω)
theorem dot_zero (ω : X.Weights) : dot ω (0 : X.Opens) = 0 := map_zero (dotHom ω)
theorem dot_sub (ω : X.Weights) (x y : X.Opens) : dot ω (x - y) = dot ω x - dot ω y := map_sub (dotHom ω) x y
theorem dot_sum (ω : X.Weights) (S : Finset ι) (x : ι → X.Opens) : dot ω (∑ i ∈ S, x i) = ∑ i ∈ S, dot ω (x i) := map_sum (dotHom ω) x S
theorem dot_signed (ω : X.Weights) (j l : p.Party) (x : X.Opens) : dot ω (signed j l x) = signed j l (dot ω x) := map_signed (dotHom ω) j l x

/-! ## Sums over the labels of a list -/
/-- A label of a list is that of List, or that of a later request on this list. -/
theorem trail_cases {v : View p} {l : Label p} (h : l ∈ trail v) : l = .list v.list ∨ ∃ u : View p, u.list = v.list ∧ l = .step u := by
  rcases List.mem_cons.1 h with h | h
  · exact .inl h
  · obtain ⟨n, -, rfl⟩ := List.mem_map.1 h
    exact .inr ⟨upTo v n, rfl, rfl⟩
/-- The entries that a signer sends under List or a later request. -/
def kept : (l : Label p) → l.Msg X.R →+ l.Msg X.R | .commit _ => 0 | .list _ => .id _ | .step v => Sums.keep v
theorem gather_trail {v : View p} {l : Label p} (h : l ∈ trail v) (j : p.Party) (g : Finset p.Party → l.Msg X.R) :
    l.gather j g = kept l (g v.list.signers) := by
  rcases trail_cases h with rfl | ⟨u, e, rfl⟩
  · rfl
  · rw [← e]; rfl
theorem list_sum_sum {A β : Type} [AddCommMonoid A] (L : List β) (S : Finset ι) (f : β → ι → A) :
    (L.map fun b => ∑ i ∈ S, f b i).sum = ∑ i ∈ S, (L.map fun b => f b i).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]
theorem signed_list_sum {A β : Type} [AddCommGroup A] (j l : p.Party) (L : List β) (f : β → A) :
    signed j l (L.map f).sum = (L.map fun b => signed j l (f b)).sum := by
  induction L with
  | nil => exact SeedEngine.Proof.Pad.signed_zero j l
  | cons b L ih => simp only [List.map_cons, List.sum_cons, SeedEngine.Proof.Pad.signed_add, ih]
section
variable (j : p.Party) (v : View p)
theorem gathered_add (g g' : (l : Label p) → Finset p.Party → l.Msg X.R) :
    gathered j v (fun l O => g l O + g' l O) = gathered j v g + gathered j v g' := by
  simp only [gathered, gather_add, spread_add, List.sum_map_add]
theorem gathered_eq (g : (l : Label p) → Finset p.Party → l.Msg X.R) :
    gathered j v g = ((trail v).map fun l => spread l (kept l (g l v.list.signers))).sum :=
  congrArg List.sum (List.map_congr_left fun l hl => by rw [gather_trail hl])
/-- The entries under List and later requests do not depend on the sender. -/
theorem gathered_party (j' : p.Party) (g : (l : Label p) → Finset p.Party → l.Msg X.R) : gathered j v g = gathered j' v g := by
  rw [gathered_eq, gathered_eq]
theorem gathered_congr {g g' : (l : Label p) → Finset p.Party → l.Msg X.R} (h : ∀ l ∈ trail v, l.gather j (g l) = l.gather j (g' l)) :
    gathered j v g = gathered j v g' := congrArg List.sum (List.map_congr_left fun l hl => by rw [h l hl])
theorem gathered_pads (π : (l : Label p) → Sym2 p.Party → l.Msg X.R) :
    gathered j v (fun l O => ∑ i ∈ O.erase j, signed j i (π l s(j, i))) =
      ∑ i ∈ v.list.signers.erase j, signed j i (gathered j v fun l _ => π l s(j, i)) := by
  simp only [gathered_eq, signed_list_sum]
  rw [← list_sum_sum]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  refine (map_sum ((spreadHom l).comp (kept l)) _ _).trans (sum_congr rfl fun i _ => ?_)
  exact map_signed ((spreadHom l).comp (kept l)) j i _
theorem padSum_eq (γ : Wires X) (α : Lates X) (i : p.Party) : padSum C γ α v s(j, i) = gathered j v fun l _ => pad C γ α l s(j, i) :=
  gathered_party _ v j _
end
/-- **The row of an honest party is zero.** -/
theorem row_zero (d : X.Dispute) (ω : X.Weights) (j : p.Party) (t : X.Opens) (π : p.Party → X.Opens) (r : Sym2 p.Party → X.Both) :
    rowSum d ω j t (below d.height (t + ∑ l ∈ d.view.list.signers.erase j, signed j l (π l)))
      (fun l => if l ∈ d.view.list.signers.erase j then sketch d ω (π l) (r s(j, l)) else 0) r = 0 := by
  rw [rowSum, sum_congr rfl (g := fun l => signed j l (dot ω (below d.height (π l)))) fun l hl => by rw [if_pos hl, sketch, sub_add_cancel],
    below_sub, below_below, below_add, dot_sub, dot_add, below_sum, dot_sum]
  simp only [below_signed, dot_signed]
  abel
/-- A row reads the masks of the pairs of its party alone. -/
theorem rowSum_congr (d : X.Dispute) (ω : X.Weights) (j : p.Party) (t mine : X.Opens) (ψ) {r r' : Sym2 p.Party → X.Both} (h : ∀ l, r s(j, l) = r' s(j, l)) :
    rowSum d ω j t mine ψ r = rowSum d ω j t mine ψ r' := by simp only [rowSum, h]

/-! ## Parties in `C⁺`, and parties outside -/
section
variable {j : p.Party}
theorem terms_mem (hR : X.R.Ok ε) (hj : j ∈ C') (W : Desk X.R) (o o' : Values X.R) (s s' : Secrets X.R) (v : View p) (chals : List Chal) :
    terms C' W o s v chals j = terms C' W o' s' v chals j :=
  congrArg (gathered j v) (funext fun l => funext fun O => Sums.term_mem hR hj _ o o' 0 s s' l O)
theorem places_mem (hR : X.R.Ok ε) (hj : j ∈ C') (k m : Named X.R) (s₁ μ s₁' μ' : Vec 5 Fq) (c : Chal) :
    places C' k m s₁ μ c j = places C' k m s₁' μ' c j := by
  funext i
  simp only [places, Points.fill_mem (hR.lanes _) _ _ hj]
theorem fill_value {K : Type} [CommRing K] (π : Points p.Party K) (a x : K) (y : p.Party → K) :
    π.fill a C' x y j = x * π.phi a C' (π.x j) + π.fill a C' 0 y j := by simp only [Points.fill, zero_mul, zero_add]
/-- The released value may stand in place of `μ`. -/
theorem places_released (k m : Named X.R) (s₁ : Vec 5 ℤ) (μ : Vec 5 Fq) (c : Chal) :
    places C' k m 0 (μ + modq (scale c s₁)) c j = places C' k m (modq s₁) μ c j := by
  funext i
  refine sum_congr rfl fun s _ => ?_
  have e : (fun l => X.R.ptsQ.fill (X.R.lanes.x s) C' (modq s₁ l) (k.s₁ s · l) j) =
      X.R.ptsQ.phi (X.R.lanes.x s) C' (X.R.ptsQ.x j) • modq s₁ + fun l => X.R.ptsQ.fill (X.R.lanes.x s) C' ((0 : Vec 5 Fq) l) (k.s₁ s · l) j :=
    funext fun l => by rw [fill_value, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  rw [e, scale_add, scale_smul, ← modq_scale, fill_value _ _ ((μ + modq (scale c s₁)) i), fill_value _ _ (μ i)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
theorem seeds_mem (hj : j ∈ C') (m : Named X.R) (s s' : KitKeys X.R) : m.seeds C' s j = m.seeds C' s' j := by simp only [Named.seeds, if_pos hj]
theorem accept_mem (hj : j ∈ C') (m : Named X.R) (s s' : KitKeys X.R) : m.accept C' s j = m.accept C' s' j := by
  simp only [Named.accept, Named.seeds, if_pos hj]
theorem chain_mem (hj : j ∈ C') (σ : Setting X.R) (v : View p) (s s' : Secrets X.R) (i : Fin 16) : σ.chain C' v s i j = σ.chain C' v s' i j := by
  simp only [Setting.chain, Named.gateKey, Named.guardKey, Named.seeds, if_pos hj]
theorem chain_out (hj : j ∉ C') (σ σ' : Setting X.R) (v : View p) (s : Secrets X.R) (i : Fin 16) : σ.chain C' v s i j = σ'.chain C' v s i j := by
  simp only [Setting.chain, Named.gateKey, Named.guardKey, Named.seeds, if_neg hj]
theorem right_out (hj : j ∉ C') (σ σ' : Setting X.R) (v : View p) (s : Secrets X.R) (i : Fin 16) (k : X.Keyed) :
    k.Right C' σ s v i j ↔ k.Right C' σ' s v i j := by
  cases k with
  | chain k => simp only [Keyed.Right, chain_out hj σ σ']
  | seed b k => simp only [Keyed.Right, Named.accept, Named.seeds, if_neg hj]
theorem chain_chals (W : Desk X.R) (chals chals' : List Chal) (v : View p) (s : Secrets X.R) (i : Fin 16) :
    (W.setting chals).chain C' v s i j = (W.setting chals').chain C' v s i j := rfl

/-! ## The moves of centres are not read -/
variable (W : X.Core)
theorem still_at (y : Option Item) : W.still.desk.at' y = { W.desk.at' y with move₁ := 0, move₂ := 0 } := by
  simp only [Core.still, Desk.at']
  cases W.desk.named y <;> rfl
theorem still_setting (chals : List Chal) : W.still.desk.setting chals = ⟨(W.desk.setting chals).A, { W.desk.at' none with move₁ := 0, move₂ := 0 },
    fun y => { W.desk.at' (some y) with move₁ := 0, move₂ := 0 }, chals⟩ := by
  simp only [Desk.setting, still_at]; rfl
theorem still_term (o : Values X.R) (y : Pair) (s : Secrets X.R) (chals : List Chal) (l : Label p) (O : Finset p.Party) :
    term C' (W.still.desk.setting chals) o y s j l O = term C' (W.desk.setting chals) o y s j l O := by
  rw [still_setting]; cases l <;> rfl
theorem still_terms (o : Values X.R) (s : Secrets X.R) (v : View p) (chals : List Chal) :
    terms C' W.still.desk o s v chals j = terms C' W.desk o s v chals j :=
  congrArg (gathered j v) (funext fun l => funext fun O => still_term W o 0 s chals l O)
theorem still_places (y y' : Option Item) (s₁ μ : Vec 5 Fq) (c : Chal) :
    places C' (W.still.desk.at' y) (W.still.desk.at' y') s₁ μ c j = places C' (W.desk.at' y) (W.desk.at' y') s₁ μ c j := by
  rw [still_at, still_at]; rfl
theorem still_accept (y : Option Item) (s : KitKeys X.R) : (W.still.desk.at' y).accept C' s j = (W.desk.at' y).accept C' s j := by
  rw [still_at]; rfl
theorem still_seeds (y : Option Item) (s : KitKeys X.R) : (W.still.desk.at' y).seeds C' s j = (W.desk.at' y).seeds C' s j := by
  rw [still_at]; rfl
theorem still_chain (chals : List Chal) (v : View p) (s : Secrets X.R) (i : Fin 16) :
    (W.still.desk.setting chals).chain C' v s i j = (W.desk.setting chals).chain C' v s i j := by
  rw [still_setting]; rfl
end

end RobustTables.After
