import RobustTables.Proof.Both.RowsMaps

/-! # The account of a run: the claims of the check on a hand are the images of those of the run -/
noncomputable section
namespace RobustTables.Rowing
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint Firm.Course
open RobustTools (Quad Claim Coeffs word wordPoint only holding)
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} (U : Sets p.Party p.f)
  (w : (J.R.words C).Table) (t : (J.R.tallying C).Table) (G : J.R.Ground) (b : Name) (j : p.Party)

/-- The hand holds the images of the points of the party in the run on this batch. -/
structure Reads (v : J.Held) : Prop where
  first : ∀ a ∈ X.attempts b, nonce₁ v a = fun i => J.ι (J.R.emb ((G.nonce U.1 j a).1 i))
  second : ∀ a ∈ X.attempts b, nonce₂ v a = fun i => J.ι (J.R.emb ((G.nonce U.1 j a).2 i))
  key₁ : ∀ s i, v (.inr (.key₁ s i)) = J.ι (J.R.emb ((G.key U.1 j s).1 i))
  key₂ : ∀ s i, v (.inr (.key₂ s i)) = J.ι (J.R.emb ((G.key U.1 j s).2 i))
  cover : ∀ a ∈ X.attempts b, ∀ c, v (.inr (.cover a c)) = J.ι (J.R.emb (G.cover U.1 j a c))
  mask : ∀ n m, v (.inr (.mask b n m)) = J.ι (G.mask U.1 j n m)
  last : ∀ s, v (.inr (.last b s)) = J.ι (J.R.pts.fill (J.R.slotsΛ.a s) U.1 (G.masks.2 s) (fun i => (G.offer.masks i).2 s) j)
  blind : ∀ g i s, v (.inr (.blind b g i s)) = J.ι (J.R.pts.point (J.R.slotsΛ.a s) (update (G.offer.blinds i) U (t.2 g () i)) j)
  packed : ∀ g x a, v (.inr (.word g (.inl x) a j)) =
    J.ι (J.R.emb (word J.R.slots₁ a.P a.σ (mixed (holding p.f C) (w g (.inl x)) (G.known.words g (.inl x))) j))
  loose : ∀ g x a, v (.inr (.word g (.inr x) a j)) = J.ι (word J.R.slotsΛ a.P a.σ (mixed (holding p.f C) (w g (.inr x)) (G.known.words g (.inr x))) j)
  entry : ∀ g P, v (.inr (.entry g P j)) = J.ι (word J.R.slotsΛ P {default} (mixed (holding p.f C) (t.1 g ()) (G.known.tally g)) j)

variable {U w t G b j}
theorem batch_of {ε : ℝ} (ok : X.Ok ε) {a : Name} (h : a ∈ X.attempts b) : X.batch (.attempt a) = b := by
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 h
  cases y <;> cases e
  exact ((ok.items b).2 _).1 hy
theorem nodup_attempts {ε : ℝ} (ok : X.Ok ε) : (X.attempts b).Nodup :=
  (ok.items b).1.filterMap fun y y' a h h' => by cases y <;> cases y' <;> simp_all
/-- The true hand reads the points of the run. -/
theorem reads_hand {ε : ℝ} (hX : X.Ok ε) (ok : J.Ok C) {W : J.World C} (under : W.2.under = G.under) (known : W.2.known = some G.known)
    (offers : W.2.offers b = some (G.offer, G.masks))
    (named : ∀ a ∈ X.attempts b, W.1.named (some (.attempt a)) = G.named a ∧ (G.named a).slot = J.R.slotOf a ∧ W.1.nonce a = G.under.x a) :
    Reads U W.2.words W.2.tally G b j (hand U W j .word) where
  first a ha := funext fun i => by
    simp only [nonce₁, hand, World.hand, (named a ha).1, (named a ha).2.1, (named a ha).2.2, ok.rings.1, Ground.nonce]
  second a ha := funext fun i => by
    simp only [nonce₂, hand, World.hand, (named a ha).1, (named a ha).2.1, (named a ha).2.2, ok.rings.1, ok.rings.2.1, Ground.nonce]
  key₁ s i := by simp only [hand, Stage.point, known, under, Option.elim_some, Ground.key]
  key₂ s i := by simp only [hand, Stage.point, known, under, Option.elim_some, Ground.key]
  cover a ha c := by simp only [hand, Stage.point, known, under, Option.elim_some, batch_of hX ha, offers, Ground.cover]
  mask n m := by simp only [hand, Stage.point, known, Option.elim_some, offers]; rfl
  last s := by simp only [hand, Stage.point, known, Option.elim_some, offers]
  blind g i s := by simp only [hand, Stage.point, known, Option.elim_some, offers]
  packed g x a := by
    simp only [hand, Stage.point, known, Option.elim_some, lifted, mixed_eq]
    exact congrArg J.ι (congrArg J.R.emb (wordPoint_self J.R.slots₁ a.P a.σ (mixed (holding p.f C) (W.2.words g (.inl x)) (G.known.words g (.inl x))) j))
  loose g x a := by
    simp only [hand, Stage.point, known, Option.elim_some, lifted, mixed_eq]
    exact congrArg J.ι (wordPoint_self J.R.slotsΛ a.P a.σ (mixed (holding p.f C) (W.2.words g (.inr x)) (G.known.words g (.inr x))) j)
  entry g P := by
    simp only [hand, Stage.point, known, Option.elim_some, mixed_eq]
    exact congrArg J.ι (wordPoint_self J.R.slotsΛ P {default} (mixed (holding p.f C) (W.2.tally.1 g ()) (G.known.tally g)) j)

theorem raised_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ} (c : Fin 256) (x : Vec n R) (i) :
    raised c (fun i => φ (x i)) i = φ (raised c x i) := by
  simp only [raised]; split_ifs <;> simp only [map_neg]
theorem blocks_le (ok : J.R.Ok) (n : ℕ) : ((J.R.blocks b).getD []).getD n 0 ≤ 8 := by
  have := ok.blocks b
  cases hl : J.R.blocks b with
  | none => simp
  | some l =>
    simp only [hl] at this
    rw [Option.getD_some, List.getD_eq_getElem?_getD]
    cases e : l[n]? with
    | none => simp
    | some k => exact (this.2.1 k (List.mem_of_getElem? e)).2
variable {v : J.Held} (h : Reads U w t G b j v) (ok : J.Ok C) (u : J.R.Sight)
include h ok
/-- The first claim on the hand is the image of the first claim of the run. -/
theorem Reads.start : startOn b u v = image J.ι (u.start U.1 G b j) := by
  have joined {n} {g : Name → Vec n J.Y.Λ} {g' : Name → Vec n X.R.R₁} (e : ∀ a ∈ X.attempts b, g a = fun i => J.ι (J.R.emb (g' a i))) (s) :
      (fun i => ∑ a ∈ (X.attempts b).toFinset with J.R.slotOf a = s, ∑ c, J.ι (u.weight a c) * raised c (g a) i) = J.ι ∘ u.joined b g' s := by
    funext i
    simp only [comp, Sight.joined, map_sum, map_mul]
    refine sum_congr rfl fun a ha => sum_congr rfl fun c _ => ?_
    rw [e a (List.mem_toFinset.1 (mem_filter.1 ha).1), raised_map J.ι, raised_map J.R.emb]
  refine triple_ext (fun s k => ?_) (fun s k => ?_) fun s => ?_ <;> simp only [startOn, Sight.start, image]
  · rw [joined h.first, joined h.second, ← getD_map, List.map_append, List.map_append, List.map_ofFn, List.map_ofFn, List.map_singleton, h.last,
      apply_ite J.ι, map_zero]
  · simp only [← getD_map, List.map_append, List.map_ofFn, h.key₁, h.key₂, comp_def]
  · simp only [map_sum, map_mul]
    refine sum_congr rfl fun a ha => sum_congr rfl fun c _ => ?_
    rw [h.cover a (List.mem_toFinset.1 (mem_filter.1 ha).1), ← ok.rings.1, map_add, map_add]
/-- The same after each level. -/
theorem Reads.folded {l : List ℕ} (hl : ∀ n, l.getD n 0 ≤ 8) (n : ℕ) : foldedOn b u v l n = image J.ι (u.folded U.1 G b j l n) := by
  induction n with
  | zero => exact h.start ok u
  | succ n ih =>
    rw [foldedOn, Sight.folded, ih, ← image_next J.ι ok.course.ring.2.1 (hl n)]
    simp only [h.mask, map_add]

end RobustTables.Rowing
