import MoulinTables.Proof.Wire.Sums
import SeedEngine.Proof.Pads
import Common.KeyOnly.Proof.Fixed

/-! # Messages whose chains lack a key, and what a coordinator opens

`sendBy cut` is the code of a later request, where the stream over a body reads `cut` of the chain. With `cut = id` it is `send`. Under fixed oracles its
result is `sentBy`. A coordinator that names the right argument of each stream opens the seeds of a position, and at a pass the response. -/
noncomputable section
namespace MoulinTables.Wire.Witness.Controls
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} (cut : Chain R → Chain R) (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (J : Job R) (v : View p)

abbrev Sent (R : Rings p) := Terms R × (Fin 16 → Vec 5 Fq)
/-- The entries of the streams `b` in a message. -/
def spread (j : p.Party) (b : Fin 16 → (p.Party → R.K) × Vec 5 Fq) : Sent R :=
  (Label.gather j (.step v) fun _ => (0, 0, 0, fun i => (b i).1), fun i => (b i).2)
/-- `send` on a later request, with the chains cut. -/
def sendBy (j : p.Party) : With R Bytes (fun _ => Out) (Sent R) := do
  let s ← secretsOf (.step v); let pads ← look (.pads (.step v))
  let m := Label.gather j (.step v) fun O => term C' J.setting J.values 0 s j (.step v) O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))
  pure ((m, ← locked C' J.setting J.values s j (.step v)) + (← spread v j <$> each 16 fun i =>
    if Released v i then look (.hash (.body v i j (cut (J.setting.chain C' v s i j)))) else pure 0))
/-- **With no cut this is the code of the game.** -/
theorem sendBy_id (j : p.Party) : sendBy id C C' J v j = send C C' J.setting J.values 0 j (.step v) := rfl

def drawn : Secrets R := (g (.coinKeys v.list.coin), fun i => g (.kitKeys (position v i).kit))
/-- The terms of `j` under its pads. -/
def inner (j : p.Party) : Terms R := Label.gather j (.step v) fun O =>
  term C' J.setting J.values 0 (drawn g v) j (.step v) O + ∑ i ∈ (O \ C).erase j, signed j i (g (.pads (.step v)) s(j, i))
def stream (i : Fin 16) (j : p.Party) (k : Chain R) : (p.Party → R.K) × Vec 5 Fq := g (.hash (.body v i j k))
def lock (i : Fin 16) (j : p.Party) (k : R.K) : Vec 5 Fq := g (.hash (.lock v i j k))
def sentBy (j : p.Party) : Sent R :=
  (inner g C C' J v j, fun i : Fin 16 => if Released v i then
    J.setting.response C' v J.values i j + lock g v i j ((J.setting.kit v i).accept C' ((drawn g v).2 i) j) else 0) +
  spread v j fun i => if Released v i then stream g v i j (cut (J.setting.chain C' v (drawn g v) i j)) else 0
/-- The functions `H` and `g` as oracles. -/
def oracles (H : Bytes → Out) : (z : Bytes ⊕ Table R) → Two (fun _ => Out) Table.Val z | .inl x => H x | .inr z => g z

theorem fixed_each {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V α} {a : Fin n → α}
    (h : ∀ i, fixed g (f i) = .pure (a i)) : fixed g (each n f) = .pure a := by
  induction n with
  | zero => rw [each_zero, Subsingleton.elim a Fin.elim0]; rfl
  | succ n ih =>
    rw [each_succ, fixed_bind, h 0, PMF.pure_bind, fixed_bind, ih (a := fun i => a i.succ) fun i => h i.succ, PMF.pure_bind,
      show Fin.cons (a 0) (fun i => a i.succ) = a from Fin.cons_self_tail a]
    rfl
/-- **These are the messages,** when the oracles are the functions `H` and `g`. -/
theorem fixed_sendBy (H : Bytes → Out) (j : p.Party) : fixed (oracles g H) (sendBy cut C C' J v j) = .pure (sentBy cut g C C' J v j) := by
  have s : fixed (oracles g H) (secretsOf (.step v)) = .pure (drawn g v) := by
    simp only [secretsOf, fixed_bind]
    rw [show fixed (oracles g H) (look (.coinKeys v.list.coin)) = .pure (g (.coinKeys v.list.coin)) from rfl, PMF.pure_bind,
      fixed_each (a := (drawn g v).2) _ fun i => rfl, PMF.pure_bind]
    rfl
  rw [sendBy, fixed_bind, s, PMF.pure_bind, fixed_bind, show fixed (oracles g H) (look (.pads (.step v))) = .pure (g (.pads (.step v))) from rfl,
    PMF.pure_bind, fixed_bind, locked, fixed_each (a := fun i : Fin 16 => if Released v i then J.setting.response C' v J.values i j +
      lock g v i j ((J.setting.kit v i).accept C' ((drawn g v).2 i) j) else 0) _ fun i => by split_ifs <;> rfl, PMF.pure_bind, fixed_bind, fixed_map,
    fixed_each (a := fun i : Fin 16 => if Released v i then stream g v i j (cut (J.setting.chain C' v (drawn g v) i j)) else 0) _
      fun i => by split_ifs <;> rfl, PMF.pure_map, PMF.pure_bind]
  rfl

/-! ## The coordinator -/
/-- What the corrupt signers add. It reads named points alone. -/
def known (σ : Setting R) : Terms R := ∑ i ∈ v.list.signers ∩ C, term C' σ {} 0 0 i (.step v) v.list.signers
section Opens
variable (σ : Setting R) (m : p.Party → Sent R) (ch : p.Party → Chain R) (i : Fin 16)
/-- The sums in the clear. -/
def clear : Terms R := ∑ j ∈ v.list.signers \ C, (m j).1 + Sums.keep v (known C C' v σ)
/-- The seeds that open if the streams are read at the chains `ch`. -/
def seedsAt (l : p.Party) : R.K := (clear C C' v σ m).2.2.2 i l - ∑ j ∈ v.list.signers \ C, (stream g v i j (ch j)).1 l
/-- The response at lane `s` of bundle `t`, with these seeds as keys of the locks. -/
def responseAt (s : Fin (p.T - p.f)) (t : Fin (5 * 256)) : Fq := ∑ j ∈ v.list.signers, R.ptsQ.weight (R.lanes.x s) v.list.signers j *
  (if j ∈ C then σ.response C' v {} i j else (m j).2 i - (stream g v i j (ch j)).2 - lock g v i j (seedsAt g C C' v σ m ch i j)) t
end Opens

variable {cut g C C' J v} {ε : ℝ}
/-- The premises of a view: a profile and rings in bounds, `C⁺` of `f` holders around the corrupt ones, and a job that fits the list. -/
structure Fits (C C' : Finset p.Party) (J : Job R) (v : View p) (ε : ℝ) : Prop where
  (profile : p.Ok) (rings : R.Ok ε) (within : C ⊆ C') (size : #C' = p.f) (ready : Sums.Ready J (.step v))

theorem sum_inner (h : Fits C C' J v ε) : ∑ j ∈ v.list.signers \ C, inner g C C' J v j + Sums.keep v (known C C' v J.setting) =
    Sums.keep v (J.total C C' (drawn g v) (.step v)) := by
  have e := Sums.sum_terms { J with noise := 0 } h.profile h.rings h.within h.size (drawn g v) (.step v) h.ready v.list.signers
  simp only [Sums.entry, if_pos] at e
  have k : known C C' v J.setting = ∑ i ∈ v.list.signers ∩ C, term C' J.setting {} 0 (drawn g v) i (.step v) v.list.signers :=
    sum_congr rfl fun i hi => Sums.term_mem h.rings (h.within (mem_inter.1 hi).2) _ _ _ _ _ _ _ _
  refine Eq.trans ?_ e
  rw [k, map_add]
  congr 1
  change ∑ j ∈ _, Sums.keep v _ = _
  rw [← map_sum, sum_add_distrib, SeedEngine.Proof.Pad.sum_signed, add_zero]
  rfl
/-- The clear sums, and the sums in bodies under their streams. -/
theorem clear_eq (h : Fits C C' J v ε) : clear C C' v J.setting (sentBy cut g C C' J v) = Sums.keep v (J.total C C' (drawn g v) (.step v)) +
    Sums.keep v (0, 0, 0, fun i => ∑ j ∈ v.list.signers \ C,
      (if Released v i then stream g v i j (cut (J.setting.chain C' v (drawn g v) i j)) else 0).1) := by
  rw [← sum_inner h, clear, add_right_comm]
  congr 1
  simp only [sentBy, Prod.fst_add, sum_add_distrib]
  congr 1
  change ∑ j ∈ _, Sums.keep v _ = _
  rw [← map_sum]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_))) <;> simp [Prod.fst_sum, Prod.snd_sum]
/-- **The seeds open** if the coordinator names the arguments of all streams. -/
theorem seeds_open (h : Fits C C' J v ε) {i : Fin 16} (hi : Released v i) {ch : p.Party → Chain R}
    (hc : ∀ j ∈ v.list.signers \ C, ch j = cut (J.setting.chain C' v (drawn g v) i j)) {l : p.Party} (hl : l ∈ v.list.signers) :
    seedsAt g C C' v J.setting (sentBy cut g C C' J v) ch i l = if J.Passes v i then (J.setting.kit v i).accept C' ((drawn g v).2 i) l
      else ((J.setting.kit v i).seeds C' ((drawn g v).2 i) l).1 := by
  rw [seedsAt, clear_eq h, sum_congr rfl fun j hj => by rw [hc j hj]]
  simp [Sums.keep, hi, hl, Job.total]

/-- The points of a response lie on a polynomial of degree under `T`, with the response at the lanes. -/
theorem shares_response (hR : R.Ok ε) (hf : #C' = p.f) (k m : Named R) (s₁ μ : Vec 5 Fq) (c) {x t : Fin (5 * 256)} {s : Fin (p.T - p.f)}
    (ht : x.val / (p.T - p.f) = t.val) (hs : x.val % (p.T - p.f) = s.val) :
    R.ptsQ.Shares (R.lanes.x s) Set.univ (p.T - 1) (fun j => response C' k m s₁ μ c j t) ((μ + scale c s₁) x) := by
  have one (u : Fin (p.T - p.f)) (i : Fin (5 * 256)) : R.ptsQ.Shares (R.lanes.x u) Set.univ p.f (fun j =>
      R.ptsQ.fill (R.lanes.x u) C' (μ i) (m.μ · i) j + scale c (fun l => R.ptsQ.fill (R.lanes.x u) C' (s₁ l) (k.s₁ u · l) j) i) ((μ + scale c s₁) i) := by
    have lin (y : Vec 5 Fq) : scale c y i = ∑ l, scale c (Pi.single l (1 : Fq)) i * y l := by
      conv_lhs => rw [show y = ∑ l, y l • Pi.single l (1 : Fq) from funext fun a => by simp [Finset.sum_apply, Pi.single_apply], scale_sum, Finset.sum_apply]
      exact sum_congr rfl fun l _ => by rw [scale_smul]; exact mul_comm _ _
    exact (((Points.shares_fill (hR.lanes u) _ _ _ _).add (Points.Shares.sum univ fun l _ =>
      (Points.shares_fill (hR.lanes u) _ C' (s₁ l) (k.s₁ u · l)).const_mul _)).congr (fun j _ => by rw [lin]) (by rw [Pi.add_apply, lin s₁])).mono hf.le
  have lane (u : Fin (p.T - p.f)) : R.ptsQ.Shares (R.lanes.x s) Set.univ (p.T - 1) (fun j => R.lanes.weight (R.ptsQ.x j) univ u *
      ∑ i with i.val / (p.T - p.f) = t.val ∧ i.val % (p.T - p.f) = u.val, (R.ptsQ.fill (R.lanes.x u) C' (μ i) (m.μ · i) j +
        scale c (fun l => R.ptsQ.fill (R.lanes.x u) C' (s₁ l) (k.s₁ u · l) j) i)) (if u = s then (μ + scale c s₁) x else 0) := by
    obtain ⟨G, hG, Gv, Gj⟩ := Points.Shares.sum (univ.filter fun i : Fin (5 * 256) => i.val / (p.T - p.f) = t.val ∧ i.val % (p.T - p.f) = u.val)
      fun i _ => one u i
    have d := Interp.natDegree_zeros R.lanes.x (R.lanes.x u) (univ.erase u)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at d
    have := u.2; have := hR.majority
    refine ⟨Interp.zeros R.lanes.x (R.lanes.x u) (univ.erase u) * G, Polynomial.natDegree_mul_le.trans (by omega), ?_, fun j hj => ?_⟩
    · have w : R.lanes.phi (R.lanes.x u) (univ.erase u) (R.lanes.x s) = if u = s then 1 else 0 := by
        convert R.lanes.weight_point (mem_univ u) (mem_univ s)
        rw [Points.weight_eq_phi]; congr!
      rw [Polynomial.eval_mul, ← Points.phi_eq_eval, w]
      split_ifs with e
      · subst e
        rw [one_mul, Gv, sum_eq_single_of_mem x (by simp [ht, hs]) fun i hi ne => absurd (Fin.ext ?_) ne]
        have := mem_filter.1 hi
        rw [← Nat.div_add_mod i (p.T - p.f), ← Nat.div_add_mod x (p.T - p.f), this.2.1, this.2.2, ht, hs]
      · exact zero_mul _
    · rw [Polynomial.eval_mul, ← Points.phi_eq_eval, Gj j hj]
      simp only [Points.weight_eq_phi]; congr!
  exact (Points.Shares.sum univ fun u _ => lane u).congr (fun _ _ => rfl) (by simp)
/-- **At a pass the response opens.** -/
theorem response_opens (h : Fits C C' J v ε) {i : Fin 16} (hi : Released v i) {ch : p.Party → Chain R}
    (hc : ∀ j ∈ v.list.signers \ C, ch j = cut (J.setting.chain C' v (drawn g v) i j)) (hb : J.Passes v i) {x t : Fin (5 * 256)}
    {s : Fin (p.T - p.f)} (ht : x.val / (p.T - p.f) = t.val) (hs : x.val % (p.T - p.f) = s.val) :
    responseAt g C C' v J.setting (sentBy cut g C C' J v) ch i s t =
      (J.values.μ (position v i).attempt + scale (J.setting.chals.getD i 0) J.values.s₁) x := by
  have := h.rings.majority; have := h.ready.1
  refine Eq.trans (sum_congr rfl fun j hj => ?_) ((shares_response h.rings h.size J.setting.key (J.setting.attempt v i) _ _ _ ht hs).interpolate
    (P := v.list.signers) (Set.subset_univ _) (by omega))
  congr 1
  split_ifs with e
  · exact congrFun (Sums.response_mem h.rings (h.within e) _ _ _ J.values _) t
  · rw [seeds_open h hi hc hj, if_pos hb, hc j (mem_sdiff.2 ⟨hj, e⟩)]
    simp [sentBy, spread, hi, Setting.response]

end MoulinTables.Wire.Witness.Controls
