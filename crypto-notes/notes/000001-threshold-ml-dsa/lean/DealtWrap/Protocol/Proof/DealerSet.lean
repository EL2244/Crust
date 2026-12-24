import DealtWrap.Protocol.Proof.DealerBase
/-! # The dealer starts a set -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open scoped ENNReal
set_option synthInstance.maxSize 4096
variable {S : Setting} {g : Ctx S} {N k : ℕ} {j : Ideal S} {n : SetNo S} {G : Group S}
attribute [local irreducible] check lock onVec onDig setValues

abbrev Ideal.withSet (j : Ideal S) (n : SetNo S) (G : Group S) : Ideal S := ({ j.1 with sets := update j.1.sets n (some G) }, j.2)
theorem Inv.unstored_set (i : Inv g N k j) (new : j.1.sets n = none) {a : Slot S} (h : a.1 = n) : j.1.stores a = none :=
  by_contra fun c => i.stores a c (h ▸ new)
theorem set_off (h : Hid S) (hs) {m} (e : m ≠ n) : (j.withSet n G).ring (h.putSet n hs) m = j.ring h m := by
  simp only [Ideal.ring, update_of_ne e, Hid.putSet]
theorem Inv.set_ring (i : Inv g N k j) (new : j.1.sets n = none) (h : Hid S) (hs) :
    (j.withSet n G).ring (h.putSet n hs) n = some ⟨G, fun _ => none, hs⟩ := by
  simp only [Ideal.ring, update_self, Option.map_some, Hid.putSet, i.vector_none new]
theorem Inv.set_spot (i : Inv g N k j) (new : j.1.sets n = none) (h : Hid S) (hs a) :
    (j.withSet n G).spot (h.putSet n hs) a = j.spot h a := by
  by_cases e : a.1 = n
  · simp only [Ideal.spot, i.unstored_set new e, Option.map_none, Option.bind_fun_none]
  · rw [Ideal.spot, Ideal.spot, set_off h hs e]; rfl
theorem Inv.set_real (i : Inv g N k j) (new : j.1.sets n = none) (h : Hid S) (hs : SetHid S) :
    (j.withSet n G).real g (h.putSet n hs) =
      ({ (j.real g h).1 with sets := update (j.real g h).1.sets n (some (Ring.real g ⟨G, fun _ => none, hs⟩)) },
        if G.holds then (j.real g h).2 else update (j.real g h).2 (.tag n hs.1.2.2.2.1) (some G.dg)) := by
  refine Prod.ext ?_ (funext fun z => ?_)
  · simp only [Ideal.real, i.set_spot new]
    congr 1
    funext m
    by_cases e : m = n
    · subst e; rw [i.set_ring new, update_self, Option.map_some]
    · rw [set_off h hs e, update_of_ne e]
  · have old : j.ring h n = none := by simp only [Ideal.ring, new, Option.map_none]
    have d : (j.withSet n G).dealt g (h.putSet n hs) z =
        if ¬ G.holds ∧ z = .tag n hs.1.2.2.2.1 then (j.withSet n G).dealt g (h.putSet n hs) z else j.dealt g h z := by
      split_ifs with c
      · rfl
      rcases z with _ | _ | _ | _ | _ | _ | ⟨m, κ⟩ <;> simp only [Ideal.dealt, i.set_spot new]
      by_cases e : m = n
      · subst e
        rw [i.set_ring new, old, Option.bind_some, Option.bind_none]
        exact if_neg fun c' => c ⟨c'.1, congrArg _ c'.2⟩
      · rw [set_off h hs e]
    show ((j.withSet n G).dealt g (h.putSet n hs) z).or (j.1.table z) =
      (if G.holds then (j.real g h).2 else update (j.real g h).2 (.tag n hs.1.2.2.2.1) (some G.dg)) z
    by_cases c : ¬ G.holds ∧ z = .tag n hs.1.2.2.2.1
    · obtain ⟨c, rfl⟩ := c
      rw [if_neg c, update_self]
      simp only [Ideal.dealt, i.set_ring new, Option.bind_some]
      rw [if_pos ⟨c, rfl⟩, Option.some_or]
    · rw [d, if_neg c]
      split_ifs with b
      · rfl
      · rw [update_of_ne fun e => c ⟨b, e⟩]; rfl
theorem Inv.withSet (i : Inv g N k j) (new : j.1.sets n = none) (v : SetInv g j.1 n G) : Inv g N k (j.withSet n G) := by
  have old {m G'} (h : G' ∈ j.1.sets m) : G' ∈ (j.withSet n G).1.sets m :=
    (update_of_ne (fun e : m = n => by cases (show j.1.sets m = some G' from h).symm.trans (e ▸ new)) ..).trans h
  have back {a : Slot S} (st : j.1.stores a ≠ none) {G'} (h : G' ∈ (j.withSet n G).1.sets a.1) : G' ∈ j.1.sets a.1 :=
    (update_of_ne (fun e => st (i.unstored_set new e)) ..).symm.trans h
  refine ⟨i.room, i.apart, fun m G' h => ?_, fun m l D h => ?_, fun m l h => ?_, fun a h => ?_, i.unstored, fun a l x h => ?_,
    fun a G' hG x hx => ?_, i.spoils, i.places, fun e he => ?_⟩
  · have w : SetInv g j.1 m G' := by
      by_cases e : m = n
      · subst e
        cases (show update j.1.sets m (some G) m = some G' from h).symm.trans (update_self ..)
        exact v
      · exact i.sets m G' ((update_of_ne e ..).symm.trans h)
    exact ⟨w.star, w.size, w.loads, w.sum, w.set, w.shut⟩
  · obtain ⟨a, G', hG, b⟩ := i.vectors m l D h
    exact ⟨a, G', old hG, b⟩
  · obtain ⟨G', hG, b⟩ := i.ready m l h
    exact ⟨G', old hG, b⟩
  · obtain ⟨G', hG⟩ := Option.ne_none_iff_exists'.1 (i.stores a h)
    exact Option.ne_none_iff_exists'.2 ⟨G', old hG⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := i.records a l x h
    exact ⟨a1, a2, a3, fun G' hG => a4 G' (back a1 hG), a5⟩
  · have t := i.tries a G' (back (Option.ne_none_iff_exists'.2 ⟨x, hx⟩) hG) x hx
    exact t.carry (fun _ _ => rfl) t.digV rfl rfl rfl rfl rfl rfl
  · obtain ⟨a, G', hG, r⟩ := i.log e he
    exact ⟨a, G', old hG, r⟩

/-! ## The shares of a set -/
variable (g) in
/-- The set that the simulator writes. -/
def Group.of (members : Finset (Party S)) (holds : Bool) (star : Party S) (known : SetShare) (cor : SetStored) (dg : Bits)
    (point : Party S → Vec 5 Fq) (key : Party S → Vec 5 (ZMod M)) : Group S :=
  ⟨members, holds, star, known + (0, cor), dg,
    4 + ∑ i ∈ honest members, point i + ∑ i ∈ members ∩ S.corrupt, weight members i • g.points i + known.1.2.2.1, point, 0, key⟩
/-- A share with other parts of `r` and of the key. -/
def SetShare.withParts (σ : SetShare) (r : Vec 5 Fq) (x : Vec 5 (ZMod M)) : SetShare :=
  ((σ.1.1, σ.1.2.1, r, σ.1.2.2.2), σ.2.1, x, σ.2.2.2)
theorem mean_setShares {members : Finset (Party S)} (holds : Bool) {star} (hs : star ∈ honest members) (known : SetShare) (dg : Bits)
    (φ : (Party S → SetShare) → ℝ≥0∞) : mean (unif (Party S → SetShare)) φ =
    mean (unif SetStored) fun cor => mean (unif (Party S → Vec 5 Fq)) fun point => mean (unif (Party S → Vec 5 (ZMod M))) fun key =>
      mean (unif (SetHid S)) fun hs => φ (Ring.share g ⟨.of g members holds star known cor dg point key, fun _ => none, hs⟩) := by
  let c (i : Party S) := weight members i • g.points i
  let raw (point : Party S → Vec 5 Fq) (key : Party S → Vec 5 (ZMod M)) (W : Party S → SetShare) (i : Party S) : SetShare :=
    (W i).withParts (point i - c i) (key i)
  let ψ (V : Party S → SetShare) (f : SetFree) (cor : SetStored) : ℝ≥0∞ :=
    φ (update V star ((f, setValues holds g.A g.s f) - (known + (0, cor) + ∑ l ∈ (honest members).erase star, V l)))
  rw [mean_star star (fun V (y : SetFree × SetStored) => (y.1, setValues holds g.A g.s y.1) -
    (known + (0, y.2) + ∑ l ∈ (honest members).erase star, V l)) (fun V => triangle (setValues holds g.A g.s) ..),
    mean_redraw (B := (Party S → Vec 5 Fq) × (Party S → Vec 5 (ZMod M))) (fun W => (fun i => (W i).1.2.2.1 + c i, fun i => (W i).2.2.1))
      (fun W b => raw b.1 b.2 W) (fun W b => funext fun i => by simp only [raw, SetShare.withParts, add_sub_cancel_right])
      (fun W b => by simp only [raw, SetShare.withParts, sub_add_cancel])]
  let Φ (point : Party S → Vec 5 Fq) (f : SetFree) : ℝ≥0∞ := mean (unif SetStored) fun cor =>
    mean (unif (Party S → Vec 5 (ZMod M))) fun key => mean (unif (Party S → SetShare)) fun W => ψ (raw point key W) f cor
  let d (point : Party S → Vec 5 Fq) : Vec 5 Fq :=
    4 + ∑ i ∈ honest members, point i + ∑ i ∈ members ∩ S.corrupt, c i + known.1.2.2.1 - 4 - modq g.s.1
  have swap := mean_swap (· star) (update · star) (fun _ _ => by simp) (fun _ _ => by simp) (fun f : SetFree => f.2.2.1)
    (fun f r => (f.1, f.2.1, r, f.2.2.2)) (fun _ _ => rfl) (fun _ _ => rfl) Φ (fun point b => funext fun f => ?_) d
    (fun point => d (update point star 0)) fun point b => ?_
  · calc _ = mean (unif (Party S → Vec 5 Fq)) fun point => mean (unif SetFree) fun f => Φ point f := by
          rw [mean_unif_prod]
          refine congrArg _ (funext fun point => ?_)
          simp only [mean_unif_prod (α := SetFree), Φ]
          calc _ = mean (unif _) fun key => mean (unif SetFree) fun f => mean (unif SetStored) fun cor => mean (unif _) fun W =>
                ψ (raw point key W) f cor :=
                congrArg _ (funext fun key => (mean_comm ..).trans (congrArg _ (funext fun f => mean_comm ..)))
            _ = _ := (mean_comm ..).trans (congrArg _ (funext fun f => mean_comm ..))
      _ = _ := swap
      _ = _ := by
        rw [mean_comm (unif SetStored)]
        refine congrArg _ (funext fun point => ?_)
        simp only [mean_unif_prod (α := SetFree), Φ]
        refine (mean_comm ..).trans (congrArg _ (funext fun cor => (mean_comm ..).trans (congrArg _ (funext fun key =>
          congrArg _ (funext fun f => congrArg _ (funext fun W => congrArg φ (funext fun l => ?_)))))))
        rw [update_apply]
        rfl
  · refine congrArg (mean (unif SetStored)) (funext fun cor => congrArg (mean (unif _)) (funext fun key =>
      congrArg (mean (unif _)) (funext fun W => congrArg φ ?_)))
    have e (l) (hl : l ≠ star) : raw (update point star b) key W l = raw point key W l := by simp only [raw, update_of_ne hl]
    rw [sum_congr rfl fun l hl => e l (ne_of_mem_erase hl)]
    funext l
    by_cases c : l = star
    · subst c; rw [update_self, update_self]
    · rw [update_of_ne c, update_of_ne c, e l c]
  · simp only [d, sum_update_of_mem hs]
    abel

/-! ## Points that were read before -/
theorem early_le (new : j.1.sets n = none) (l : S.loads) :
    Ψ (j.withSet n G) + (mean (unif Nine) (fun κ => ind (j.1.table (.tag n κ) ≠ none)) +
      mean (unif Bits) fun dg => ind (∃ κ, j.1.table (.tag n κ) = some dg)) ≤ Ψ j := by
  let T := j.1.table
  let E : Set (Oracle S) := {z | T z ≠ none ∧ ∃ κ, z = .tag n κ}
  let E' : Set (Oracle S) := {z | T z ≠ none ∧ (j.withSet n G).1.Early z}
  let f₁ : Oracle S → Nine := fun | .tag _ κ => κ | _ => 0
  let f₂ : Oracle S → Bits := fun | .tag m κ => (T (.tag m κ)).getD 0 | _ => 0
  have count : E'.encard + E.encard ≤ {z | T z ≠ none ∧ j.1.Early z}.encard := by
    rw [← Set.encard_union_eq]
    · refine Set.encard_le_encard ?_
      rintro z (⟨h, e⟩ | ⟨h, κ, rfl⟩) <;> refine ⟨h, ?_⟩
      · rcases z with _ | _ | _ | _ | _ | _ | ⟨m, κ⟩ <;> try exact e
        by_cases d : m = n
        · exact d ▸ new
        · exact (update_of_ne d ..).symm.trans e
      · exact new
    · rw [Set.disjoint_left]
      rintro z ⟨-, e⟩ ⟨-, κ, rfl⟩
      simp only [Sim.Early, update_self] at e
      cases e
  have one : mean (unif Nine) (fun κ => ind (T (.tag n κ) ≠ none)) ≤ E.encard * ((q : ℝ≥0∞) ^ 9)⁻¹ := by
    refine (mean_mono _ fun κ _ => ind_mono fun h => show κ ∈ f₁ '' E from ⟨_, ⟨h, κ, rfl⟩, rfl⟩).trans
      ((mean_in_set _).trans (mul_le_mul' (ENat.toENNReal_le.2 (Set.encard_image_le ..)) ?_))
    rw [card_Nine, Nat.cast_pow]
  have two : mean (unif Bits) (fun dg => ind (∃ κ, T (.tag n κ) = some dg)) ≤ E.encard * 2⁻¹ ^ 256 := by
    refine (mean_mono _ fun dg _ => ind_mono fun ⟨κ, h⟩ => show dg ∈ f₂ '' E from
      ⟨.tag n κ, ⟨by rw [h]; nofun, κ, rfl⟩, by simp only [f₂, h, Option.getD_some]⟩).trans
      ((mean_in_set _).trans (mul_le_mul' (ENat.toENNReal_le.2 (Set.encard_image_le ..)) ?_))
    rw [card_Bits, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  refine (add_le_add le_rfl (add_le_add one two)).trans ?_
  rw [← mul_add, add_comm (_ : ℝ≥0∞)⁻¹, show (2⁻¹ : ℝ≥0∞) ^ 256 + ((q : ℝ≥0∞) ^ 9)⁻¹ = guess S by rw [guess, if_pos l], Ψ, Ψ, ← add_mul,
    ← ENat.toENNReal_add]
  exact mul_le_mul' (ENat.toENNReal_le.2 count) le_rfl
theorem potential_set (new : j.1.sets n = none) : Ψ (j.withSet n G) ≤ Ψ j := by
  refine mul_le_mul' (ENat.toENNReal_le.2 (Set.encard_le_encard fun z ⟨h, e⟩ => ⟨h, ?_⟩)) le_rfl
  rcases z with _ | _ | _ | _ | _ | _ | ⟨m, κ⟩ <;> try exact e
  by_cases d : m = n
  · exact d ▸ new
  · exact (update_of_ne d ..).symm.trans e
theorem potential_same (G G' : Group S) : Ψ (j.withSet n G) = Ψ (j.withSet n G') := by
  refine congrArg (fun E : Set (Oracle S) => E.encard * guess S) (Set.ext fun z => and_congr_right fun _ => ?_)
  rcases z with _ | _ | _ | _ | _ | _ | ⟨m, κ⟩ <;> try rfl
  by_cases d : m = n
  · subst d; simp only [Sim.Early, update_self, reduceCtorEq]
  · simp only [Sim.Early, update_of_ne d]

theorem answers_set (n members holds known) : Answers (S := S) (.set n members holds known) := by
  intro g N good k j i F F' one H
  have sets (h) : (j.real g h).1.sets n = none ↔ j.1.sets n = none := by rw [sets_real, Option.map_eq_none_iff]
  by_cases ok : j.1.sets n = none ∧ #members = S.T ∧ (holds ∨ S.loads)
  swap
  · refine both_idle i H none (fun h => ?_) (by rw [simulate]; exact dif_neg fun c => ok c.1)
    rw [answer]
    exact if_neg fun c => ok ⟨(sets h).1 c.1, c.2⟩
  have ne : (honest members).Nonempty := by
    refine card_pos.1 (lt_of_lt_of_le ?_ (le_card_sdiff S.corrupt members))
    have := good.valid.2.2
    omega
  have new := ok.1
  let star := (honest members).min' ne
  have hs : star ∈ honest members := min'_mem ..
  let G (cor dg point key) : Group S := .of g members holds star known cor dg point key
  let ν : PMF Bits := if holds then .pure 0 else unif Bits
  let Hit (κ : Nine) : Prop := ¬ holds ∧ j.1.table (.tag n κ) ≠ none
  let Met (dg : Bits) : Prop := ¬ holds ∧ ∃ κ, j.1.table (.tag n κ) = some dg
  have right : mean (idealHost g (.set n members holds known) j) F' = mean ν fun dg => mean (unif SetStored) fun cor =>
      mean (unif _) fun point => mean (unif _) fun key => F' (some (cor, dg), j.withSet n (G cor dg point key)) := by
    rw [mean_idealHost, simulate, dif_pos ⟨ok, ne⟩, mean_comm]
    refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun cor => ?_))
    cases holds
    · simp only [ν, Bool.false_eq_true, if_false, mean_lawWith_sample_seq, mean_lawWith_pure]; rfl
    · simp only [ν, if_true, pure_bind, mean_lawWith_sample_seq, mean_lawWith_pure, mean_pure]; rfl
  have left (h) : mean (realHost g (.set n members holds known) (j.real g h)) F ≤ (mean ν fun dg => mean (unif SetStored) fun cor =>
      mean (unif _) fun point => mean (unif _) fun key => mean (unif (SetHid S)) fun hs =>
        F (some (cor, dg), (j.withSet n (G cor dg point key)).real g (h.putSet n hs))) + mean (unif Nine) fun κ => ind (Hit κ) := by
    let sum (sh : Party S → SetShare) := known + ∑ l ∈ honest members, sh l
    let φ (dg : Bits) (sh : Party S → SetShare) : ℝ≥0∞ := F (some (setValues holds g.A g.s (sum sh).1 - (sum sh).2, dg),
      { (j.real g h).1 with sets := update (j.real g h).1.sets n (some ⟨members, holds, (sum sh).1, dg, sh⟩) },
      if holds then (j.real g h).2 else update (j.real g h).2 (.tag n (sum sh).1.2.2.2.1) (some dg))
    have split : mean (realHost g (.set n members holds known) (j.real g h)) F ≤
        (mean (unif _) fun sh => mean ν fun dg => φ dg sh) + mean (unif _) fun sh => ind (Hit (sum sh).1.2.2.2.1) := by
      rw [mean_realHost, answer, if_pos ⟨(sets h).2 new, ok.2⟩, ← mean_add]
      refine (mean_lawWith_sample_seq ..).trans_le (mean_mono _ fun sh _ => ?_)
      by_cases c : Hit (sum sh).1.2.2.2.1
      · exact (mean_le_one _ fun _ => one _).trans ((ind_pos c).ge.trans le_add_self)
      refine le_add_right (le_of_eq ?_)
      cases holds
      · have t : (j.real g h).2 (.tag n (sum sh).1.2.2.2.1) = none := by
          simp only [Ideal.real, Ideal.dealt, Ideal.ring, new, Option.map_none, Option.bind_none, Option.none_or]
          exact not_not.1 fun e => c ⟨by simp, e⟩
        simp only [ν, Bool.false_eq_true, if_false]
        rw [mean_lawWith_call_seq, tab_none t, mean_map]
        exact congrArg _ (funext fun dg => mean_pure ..)
      · simp only [ν, if_true, mean_pure]
        exact mean_pure ..
    refine split.trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · rw [mean_comm]
      refine congrArg _ (funext fun dg => ?_)
      rw [mean_setShares (g := g) holds hs known dg]
      refine congrArg _ (funext fun cor => congrArg _ (funext fun point => congrArg _ (funext fun key =>
        congrArg _ (funext fun hid => ?_))))
      let p : Ring S := ⟨G cor dg point key, fun _ => none, hid⟩
      have total : sum (p.share g) = ((p.total g).1, (p.total g).2 - cor) := by
        refine Eq.trans ?_ (sum_star hs known (p.total g) cor (p.raw g))
        exact congrArg (known + ·) (sum_congr rfl fun l _ => (update_apply ..).symm)
      rw [i.set_real new]
      show φ dg (p.share g) = _
      simp only [φ, total]
      rw [show setValues holds g.A g.s (p.total g).1 = (p.total g).2 from rfl, sub_sub_cancel, total]
      rfl
    · rw [mean_free hs known fun f : SetFree => ind (Hit f.2.2.2.1)]
      simp only [mean_unif_prod, mean_const]
  have main : (mean (unif (Hid S)) fun h => mean ν fun dg => mean (unif SetStored) fun cor => mean (unif _) fun point =>
      mean (unif _) fun key => mean (unif (SetHid S)) fun hs =>
        F (some (cor, dg), (j.withSet n (G cor dg point key)).real g (h.putSet n hs))) ≤
      mean (idealHost g (.set n members holds known) j) F' + Ψ (j.withSet n (G 0 0 0 0)) + mean ν fun dg => ind (Met dg) := by
    rw [right, mean_comm, ← mean_add_const, ← mean_add]
    refine mean_mono _ fun dg _ => ?_
    by_cases c : Met dg
    · exact (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
        one _).trans ((ind_pos c).ge.trans le_add_self)
    refine le_add_right ?_
    rw [mean_comm, ← mean_add_const]
    refine mean_mono _ fun cor _ => ?_
    rw [mean_comm, ← mean_add_const]
    refine mean_mono _ fun point _ => ?_
    rw [mean_comm, ← mean_add_const]
    refine mean_mono _ fun key _ => ?_
    rw [mean_comm, ← mean_putSet n fun h => F (some (cor, dg), (j.withSet n (G cor dg point key)).real g h)]
    have un : ¬ Loaded j.1.log n (G cor dg point key) := fun l => by
      have := l star hs
      rw [i.vector_none new] at this
      cases this
    have := H (some (cor, dg)) _ ((i.mono _ _ _ (Nat.le_add_right ..)).withSet (G := G cor dg point key) new
      ⟨hs, ok.2.1, ok.2.2, congrArg (HAdd.hAdd _) (add_zero known.1.2.2.1).symm, fun _ l => (un l).elim, fun a _ κ e => c ⟨a, κ, e⟩⟩)
    rwa [mean_reals, potential_same _ (G 0 0 0 0)] at this
  rw [mean_reals]
  refine (mean_mono _ fun h _ => left h).trans ?_
  rw [mean_add_const]
  refine (add_le_add main le_rfl).trans (le_add_right ?_)
  rw [add_assoc, add_assoc]
  refine add_le_add le_rfl ?_
  cases holds
  · refine le_trans (add_le_add le_rfl ?_) (early_le new (ok.2.2.resolve_left (by simp)))
    rw [add_comm]
    exact add_le_add (mean_mono _ fun _ _ => ind_mono And.right) (mean_mono (unif Bits) fun _ _ => ind_mono And.right)
  · have a (κ) : ind (Hit κ) = 0 := ind_neg fun c => c.1 rfl
    have b (dg) : ind (Met dg) = 0 := ind_neg fun c => c.1 rfl
    simp only [a, b, mean_const, add_zero]
    exact potential_set new
end DealtWrap.Protocol
