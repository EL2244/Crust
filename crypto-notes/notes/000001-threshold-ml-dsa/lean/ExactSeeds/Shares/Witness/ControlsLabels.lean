import ExactSeeds.Shares.Witness.ControlsBase
/-! # Control: the attempt in the labels of masks

The replies to Fetch are public, and a mask hides each of them. If the label of the masks names the batch only, two attempts of a
batch share their masks. Then two sums of messages differ by the difference of two forms, which the ideal engine never shows. On the
true wires this is a coefficient of `(c - c') s₂` modulo `p`. With the attempt in the label the two sums are uniform. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
open SeedEngine (Points Sets signed)
variable {Γ : Profile} {G : Engine Γ} {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u u' : G.Sight}
  {a a' : Fin G.most} {x : Seat Γ.σ} {h : Fin x.1.height}

/-- The streams if the labels of masks do not name the attempt. -/
def unlabelled (t : G.Streams) : G.Streams := { t with mask := fun x => t.mask (x.1, 0) }
/-- The form of Fetch on values. It reads no mask. -/
def Dealt.form (d : Dealt G) (s : G.Seen) (x : Seat Γ.σ) (h : ℕ) : Fp := s.inner ⟨d.at none, 0⟩ x h
/-- With folds, the round after Top holds Fetch on the low part of each attempt of the request. -/
theorem holds_fetch (f : Γ.fast = false) {w} (v : u.view = [.tops w]) (s : u.sub = 0) {a : ℕ} (l : a < u.req.attempts.length)
    (p : x.1 = .low) : u.Holds t₀ a (.plain .short (.fetch x h)) := by
  have e : u.step t₀ = .shift false := by rw [Sight.step, v]; rfl
  exact ⟨⟨l, by simp [v]⟩, by simp [e, f, s, OnSide, p]⟩
/-- The messages at Fetch sum to the form less the mask. -/
theorem heard_fetch (V : G.Valid) (q : u.Holds t₀ a (.plain .short (.fetch x h))) (l : 2 * Γ.f < #u.req.O) :
    heard A t₀ d t u a (.plain .short (.fetch x h)) =
      d.form (u.seen a) x h - ∑ U, t.mask (u.seen a).tag U (.plain .short (.fetch x h)) := by
  refine (heard_eq (n := 2 * Γ.f) ?_ (l.trans_eq (congrArg card (if_pos q).symm))).trans (congrArg₂ (· - ·) (add_zero (d.form (u.seen a) x h)) rfl)
  exact ((lies_inner V d t _ _ x h).add (.zero ..)).sub ((lies_mask V d t _ (.plain .short (.fetch x h))).mono (by omega))

section Two
variable (V : G.Valid) (q : u.Holds t₀ a (.plain .short (.fetch x h))) (q' : u'.Holds t₀ a' (.plain .short (.fetch x h)))
  (l : 2 * Γ.f < #u.req.O) (l' : 2 * Γ.f < #u'.req.O)
include V q q' l l'
/-- **Control.** Two attempts of one batch, on one view or on two, with no attempt in the labels: the masks cancel in the difference
of the two sums, whatever the streams are. -/
theorem labels_dropped (b : (u.seen a).tag.1 = (u'.seen a').tag.1) :
    heard A t₀ d (unlabelled t) u a (.plain .short (.fetch x h)) - heard A t₀ d (unlabelled t) u' a' (.plain .short (.fetch x h)) =
      d.form (u.seen a) x h - d.form (u'.seen a') x h := by
  rw [heard_fetch V q l, heard_fetch V q' l']
  simp only [unlabelled, b, sub_sub_sub_cancel_right]
/-- **Contrast.** Under two labels the two sums are uniform and independent, whatever the wires and the known streams are. -/
theorem labels_kept (b : (u.seen a).tag ≠ (u'.seen a').tag) (C : Finset G.H) (known : G.Streams) :
    (unif G.Streams).map (fun hid => (heard A t₀ d (hid.mix C known) u a (.plain .short (.fetch x h)),
      heard A t₀ d (hid.mix C known) u' a' (.plain .short (.fetch x h)))) = unif (Fp × Fp) := by
  let z : G.Spot := .plain .short (.fetch x h)
  let δ (y : Fp × Fp) : G.Streams := ⟨fun g _ => Pi.single z (if g = (u.seen a).tag then -y.1 else -y.2), 0, 0, 0, 0⟩
  refine unif_of_shift (Y := Fp × Fp) _ (fun y => shift (δ y)) fun y hid => ?_
  have e (g) : ∑ U, ((shift (δ y) hid).mix C known).mask g U z =
      ∑ U, (hid.mix C known).mask g U z + if g = (u.seen a).tag then -y.1 else -y.2 := by
    rw [← sum_erase_add _ _ (mem_univ G.plus), ← sum_erase_add _ _ (mem_univ G.plus), add_assoc]
    congr 1
    · exact sum_congr rfl fun U hU => by simp only [Streams.mix, if_neg (ne_of_mem_erase hU)]
    · simp [Streams.mix, shift, δ]
  simp only [heard_fetch V q l, heard_fetch V q' l', Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  rw [e, e, if_pos rfl, if_neg b.symm, ← sub_sub, ← sub_sub, sub_neg_eq_add, sub_neg_eq_add]
  exact ⟨rfl, rfl⟩
end Two

/-- On the true wires, a slot of the low part whose vector `b` has its 1 at `ι` fetches entry `(h, ι)` of `c s₂`. -/
theorem form_key {ρ : Rule} {key : Pair} {held : Held ρ} (named : G.H → G.Wires) (s : G.Seen) (j : Fin (Γ.σ.count .low)) (h : ℕ)
    {ι : ℕ} (i : ι < 64) (b : (held.slot s.name .low j).b = unit (some ι)) :
    Dealt.form ⟨Wire.value A key held, named⟩ s ⟨.low, j⟩ h = entry (scale s.c key.2) 64 h ι := by
  have e : Dealt.form ⟨Wire.value A key held, named⟩ s ⟨.low, j⟩ h =
      ∑ n ∈ range 64, (held.slot s.name .low j).b n * pick (scale s.c fun k => (key.2 k : Fp)) 64 h n := rfl
  rw [e, b, sum_eq_single_of_mem ι (mem_range.2 i) fun n _ ne => by simp [unit, ne.symm]]
  simp only [unit, if_true, one_mul, pick, entry, cast_scale]
/-- **The control on the key.** If the slot reads the same column `ι` in both attempts, the two sums differ by entry `(h, ι)` of
`(c - c') s₂` modulo `p`, where `c` and `c'` are the public challenges. -/
theorem labels_dropped_key {ρ : Rule} {key : Pair} {held : Held ρ} {named : G.H → G.Wires} {j : Fin (Γ.σ.count .low)} {h : Fin 24}
    (V : G.Valid) (q : u.Holds t₀ a (.plain .short (.fetch ⟨.low, j⟩ h))) (q' : u'.Holds t₀ a' (.plain .short (.fetch ⟨.low, j⟩ h)))
    (l : 2 * Γ.f < #u.req.O) (l' : 2 * Γ.f < #u'.req.O) (b : (u.seen a).tag.1 = (u'.seen a').tag.1) {ι : ℕ} (i : ι < 64)
    (o : (held.slot (u.seen a).name .low j).b = unit (some ι)) (o' : (held.slot (u'.seen a').name .low j).b = unit (some ι)) :
    let d : Dealt G := ⟨Wire.value A key held, named⟩
    heard A t₀ d (unlabelled t) u a (.plain .short (.fetch ⟨.low, j⟩ h)) -
      heard A t₀ d (unlabelled t) u' a' (.plain .short (.fetch ⟨.low, j⟩ h)) =
      entry (scale ((u.seen a).c - (u'.seen a').c) key.2) 64 h ι := by
  intro d
  rw [labels_dropped V q q' l l' b, form_key _ _ _ _ i o, form_key _ _ _ _ i o', sub_scale]
  unfold entry; split_ifs
  · rw [Pi.sub_apply, Int.cast_sub]
  · exact sub_zero _
end ExactSeeds.Shares.Witness
