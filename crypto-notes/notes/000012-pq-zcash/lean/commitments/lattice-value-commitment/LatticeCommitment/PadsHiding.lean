import LatticeCommitment.Pads
import LatticeCommitment.Hiding

/-! What the closer sees of one part under looped pads (the statistical step of Proposition 1(b)). -/
open Finset FiniteLaw PMF

namespace LatticeCommitment.Pads

/-- The contribution of the pads when n + 1 unopened leaves fill the loop. -/
def loop {n : ℕ} (s : Fin (n + 1) → ZM) (i : Fin (n + 1)) : ZM := s (i - 1) - s i

/-- The contribution of the n inner pads when n + 1 unopened leaves lie on an arc. -/
def arc {n : ℕ} (s : Fin n → ZM) (i : Fin (n + 1)) : ZM := Fin.cons (α := fun _ => ZM) 0 s i - Fin.snoc (α := fun _ => ZM) s 0 i

/-- d is additive and its image is the set of vectors with sum zero. -/
structure Cancels {j u : ℕ} (d : (Fin j → ZM) → Fin u → ZM) : Prop where
  add : ∀ a b, d (a + b) = d a + d b
  sum : ∀ s, ∑ i, d s i = 0
  onto : ∀ z, ∑ i, z i = 0 → ∃ s, d s = z

theorem arc_cancels (n : ℕ) : Cancels (arc (n := n)) := by
  refine ⟨fun a b => funext fun i => ?_, fun s => by simp [arc], fun z hz => ?_⟩
  · have e1 : ∀ i, Fin.cons (α := fun _ => ZM) 0 (a + b) i = Fin.cons (α := fun _ => ZM) 0 a i + Fin.cons (α := fun _ => ZM) 0 b i :=
      fun i => Fin.cases (by simp) (by simp) i
    have e2 : ∀ i, Fin.snoc (α := fun _ => ZM) (a + b) 0 i = Fin.snoc (α := fun _ => ZM) a 0 i + Fin.snoc (α := fun _ => ZM) b 0 i :=
      fun i => Fin.lastCases (by simp) (by simp) i
    simp only [arc, Pi.add_apply, e1, e2]; abel
  · refine ⟨fun j => -Fin.partialSum z j.succ.castSucc, funext fun i => ?_⟩
    have last : Fin.partialSum z (Fin.last _) = 0 := by
      rw [Fin.partialSum, List.take_of_length_le (by simp), List.sum_ofFn, hz]
    have e1 : Fin.cons (α := fun _ => ZM) 0 (fun j => -Fin.partialSum z j.succ.castSucc) i = -Fin.partialSum z i.castSucc :=
      Fin.cases (by simp) (by simp) i
    have e2 : Fin.snoc (α := fun _ => ZM) (fun j : Fin n => -Fin.partialSum z j.succ.castSucc) 0 i = -Fin.partialSum z i.succ :=
      Fin.lastCases (by simp [last]) (fun i => by rw [Fin.snoc_castSucc, Fin.succ_castSucc]) i
    rw [arc, e1, e2, Fin.partialSum_succ]; abel

theorem loop_cancels (n : ℕ) : Cancels (loop (n := n)) := by
  refine ⟨fun a b => funext fun i => by simp only [loop, Pi.add_apply]; abel, fun s => ?_, fun z hz => ?_⟩
  · rw [show ∑ i, loop s i = ∑ i, s (i - 1) - ∑ i, s i from sum_sub_distrib .., sub_eq_zero]
    exact Equiv.sum_comp (Equiv.subRight 1) s
  · obtain ⟨s, rfl⟩ := (arc_cancels n).onto z hz
    refine ⟨Fin.snoc s 0, funext fun i => ?_⟩
    rw [loop, arc]
    congr 1
    rw [Fin.snoc_eq_cons_rotate]; simp

theorem map_of_isUnif {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] {f : A → B} (h : IsUnif f) :
    (uniformOfFintype A).map f = uniformOfFintype B := by
  classical
  refine PMF.ext fun b => (ENNReal.toReal_eq_toReal_iff' (apply_ne_top _ _) (apply_ne_top _ _)).1 ?_
  rw [congrFun (toReal_map_uniform f) b, (isUnif_iff_law f).1 h]; simp [unif]

theorem mean_cons {C : Type*} [Fintype C] [Nonempty C] {n : ℕ} (g : (Fin (n + 1) → C) → ENNReal) :
    mean (uniformOfFintype _) g = mean (uniformOfFintype C) fun c => mean (uniformOfFintype _) fun t => g (Fin.cons c t) := by
  rw [← map_of_isUnif (IsUnif.of_bijective (Fin.consEquiv fun _ => C).bijective), mean_map, mean_uniform_prod]; rfl

theorem pi_near {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] {ε : ℝ} (h0 : 0 ≤ ε) {n : ℕ}
    {f : Fin n → A → B} (h : ∀ i, Near ε ((uniformOfFintype A).map (f i)) (uniformOfFintype B)) :
    Near (n * ε) ((uniformOfFintype (Fin n → A)).map fun a i => f i (a i)) (uniformOfFintype _) := by
  induction n with
  | zero =>
    rw [map_of_isUnif (IsUnif.of_bijective ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨default, Subsingleton.elim ..⟩⟩)]
    simpa using Near.refl _
  | succ n ih =>
    intro g hg
    have step := h 0 (fun b => mean (uniformOfFintype _) fun t => g (Fin.cons b t)) fun _ => mean_le_one _ fun _ => hg _
    rw [mean_map] at step
    rw [mean_map, mean_cons, mean_cons g, Nat.cast_succ, add_mul, one_mul, ENNReal.ofReal_add (by positivity) h0,
      add_comm (ENNReal.ofReal _), ← add_assoc]
    refine le_trans ?_ (add_le_add step le_rfl)
    rw [← mean_const (uniformOfFintype A) (.ofReal _), ← mean_add]
    refine mean_mono fun a _ => ?_
    have := ih (fun i => h i.succ) (fun t => g (Fin.cons (f 0 a) t)) fun _ => hg _
    rw [mean_map] at this
    convert this using 4 with t
    funext i; exact Fin.cases rfl (fun _ => rfl) i

variable {L C Z R M : Type*} [Fintype L] [Fintype C] [Fintype Z] [Fintype R] [Nonempty L] [Nonempty C] [Nonempty Z]
  [Nonempty R] (link : ZM → Z → L) (com : M → R → C) {j u : ℕ} (msg : (Fin u → ZM) × (Fin j → L) → Fin u → M)

/-- Given the padded values z and the inner links l, commit to the messages that they determine. The output is the
commitments with everything that opens them. -/
noncomputable def commitAll (t : (Fin u → ZM) × (Fin j → L)) :
    PMF ((Fin u → C) × ((Fin u → ZM) × (Fin j → L)) × (Fin u → R)) :=
  (uniformOfFintype _).map fun r => (fun i => com (msg t i) (r i), t, r)

/-- A part as committed. The vector c holds the values of the unopened leaves, with the pads that the attacker knows. -/
noncomputable def padLaw (d : (Fin j → ZM) → Fin u → ZM) (c : Fin u → ZM) :=
  (uniformOfFintype (Fin j → ZM)).bind fun s =>
    ((uniformOfFintype (Fin j → Z)).map fun ζ i => link (s i) (ζ i)).bind fun l => commitAll com msg (c + d s, l)

instance (v : ZM) : Nonempty {z : Fin (u + 1) → ZM // ∑ i, z i = v} := ⟨⟨Pi.single 0 v, by simp⟩⟩

/-- The distribution J: padded values uniform with sum v, and uniform inner links. -/
noncomputable def padNetLaw (msg : (Fin (u + 1) → ZM) × (Fin j → L) → Fin (u + 1) → M) (v : ZM) :=
  (uniformOfFintype {z : Fin (u + 1) → ZM // ∑ i, z i = v}).bind fun z =>
    (uniformOfFintype (Fin j → L)).bind fun l => commitAll com msg (z.1, l)

/-- **Proposition 1(b), one part.** With u + 1 unopened leaves and j inner links, the part is within j ε_c of J, which
depends on the values only through their sum, and within (j + u + 1) ε_c of the ideal law. -/
theorem pads_one_part {ε : ℝ} (h0 : 0 ≤ ε) (hl : ∀ s, Near ε ((uniformOfFintype Z).map (link s)) (uniformOfFintype L))
    (hc : ∀ m, Near ε ((uniformOfFintype R).map (com m)) (uniformOfFintype C))
    (msg : (Fin (u + 1) → ZM) × (Fin j → L) → Fin (u + 1) → M) {d : (Fin j → ZM) → Fin (u + 1) → ZM} (hd : Cancels d)
    (c : Fin (u + 1) → ZM) :
    Near (j * ε) (padLaw link com msg d c) (padNetLaw com msg (∑ i, c i)) ∧
    ∀ κ, IsConditional (padNetLaw com msg (∑ i, c i)) κ →
      Near ((j + (u + 1)) * ε) (padLaw link com msg d c) (attach (uniformOfFintype _) κ) := by
  have a : Near (j * ε) (padLaw link com msg d c) (padNetLaw com msg (∑ i, c i)) := by
    let σ : (Fin (u + 1) → ZM) →+ ZM := AddMonoidHom.mk' (fun z => ∑ i, z i) fun _ _ => sum_add_distrib
    have u1 := IsUnif.of_surjective_hom (((AddMonoidHom.mk' d hd.add).codRestrict σ.ker) hd.sum) fun z =>
      (hd.onto z.1 z.2).imp fun s h => Subtype.ext h
    have u2 := u1.comp (IsUnif.of_bijective (f := fun z : σ.ker =>
        (⟨c + z.1, by simp [sum_add_distrib, show ∑ i, z.1 i = 0 from z.2]⟩ : {z : Fin (u + 1) → ZM // ∑ i, z i = ∑ i, c i}))
      ⟨fun a b h => Subtype.ext (add_left_cancel (congrArg Subtype.val h)), fun z =>
        ⟨⟨z.1 - c, by show ∑ i, (z.1 - c) i = 0; simp [z.2]⟩, Subtype.ext (add_sub_cancel ..)⟩⟩)
    rw [padNetLaw, ← map_of_isUnif u2, bind_map]
    exact Near.bind_right _ fun s _ => (pi_near h0 fun i => hl (s i)).bind_left _
  refine ⟨a, fun κ hκ => (a.trans (ε' := (u + 1 : ℕ) * ε) ?_ (by positivity) (by positivity)).mono
    (le_of_eq (by push_cast; ring))⟩
  rw [← hκ]
  refine Near.bind_left ?_ _
  rw [padNetLaw, PMF.map_bind, ← bind_const (uniformOfFintype {z : Fin (u + 1) → ZM // ∑ i, z i = ∑ i, c i})
    (uniformOfFintype (Fin (u + 1) → C))]
  refine Near.bind_right _ fun z _ => ?_
  rw [PMF.map_bind, ← bind_const (uniformOfFintype (Fin j → L)) (uniformOfFintype (Fin (u + 1) → C))]
  refine Near.bind_right _ fun l _ => ?_
  rw [commitAll, map_comp]
  exact pi_near h0 fun i => hc _

omit [Fintype L] [Fintype C] [Nonempty L] [Nonempty C] in
/-- The closer sees the commitments together with the padded values, links and randomness that open them. -/
theorem mem_padLaw (d : (Fin j → ZM) → Fin u → ZM) (c : Fin u → ZM) (t) : t ∈ (padLaw link com msg d c).support ↔
    ∃ s, ∃ ζ : Fin j → Z, ∃ r, t = (fun i => com (msg (c + d s, fun i => link (s i) (ζ i)) i) (r i), (c + d s, fun i => link (s i) (ζ i)), r) := by
  simp [padLaw, commitAll, eq_comm]

/-- Links must hide. If a link is its pad, the closer tells any two lists of values apart. -/
theorem open_links_leak (msg : (Fin u → ZM) × (Fin j → ZM) → Fin u → M) (d : (Fin j → ZM) → Fin u → ZM) {c c' : Fin u → ZM}
    (hc : c ≠ c') {ε : ℝ} (h : Near ε (padLaw (fun s (_ : Z) => s) com msg d c) (padLaw (fun s (_ : Z) => s) com msg d c')) :
    1 ≤ ε := by
  have := h (fun t => if t.2.1.1 - d t.2.1.2 = c then 1 else 0) fun _ => by split_ifs <;> simp
  simpa [padLaw, commitAll, mean_bind, mean_map, mean_const, hc.symm] using this

/-- A commitment that adds a function of the message to a hash of random bits meets the hypothesis with ε_c = ε₁. -/
theorem shifted_hash_near {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] [AddCommGroup W]
    (f : (ι → Fin 2) → W) (w : W) : Near (eps1 f) ((uniformOfFintype _).map fun r => f r + w) (uniformOfFintype W) := by
  have : Near (eps1 f) ((uniformOfFintype _).map f) (uniformOfFintype W) := by
    rw [eps1, near_iff_SD _ _ (SD_nonneg ..), toReal_map_uniform]
    exact le_of_eq (by congr 1; funext z; simp [unif])
  have := this.map (· + w)
  rwa [map_comp, map_of_isUnif (IsUnif.of_bijective (f := (· + w)) (Equiv.addRight w).bijective)] at this

#print axioms mem_padLaw
#print axioms open_links_leak
#print axioms shifted_hash_near
#print axioms arc_cancels
#print axioms loop_cancels
#print axioms pads_one_part
end LatticeCommitment.Pads
