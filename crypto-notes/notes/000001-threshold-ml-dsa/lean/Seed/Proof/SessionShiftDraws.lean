import Seed.Proof.SessionTrue
/-! # The shift of the draws: honest posts stay, and checks move with it -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

variable {δ δ' : w.Shift} {i j : F}

theorem truePairs_shift (j h : F) :
    truePairs (shiftZ z δ) r j h = truePairs z r j h + if j ∈ p.committee r.1 then (δ r j h).1 else 0 := by
  funext v
  show z.pad r v j h (trueKey z r v j h) +
    (if j ∈ p.committee r.1 ∧ trueKey z r v j h = trueKey z r v j h then (δ r j h).1 v else 0) = _
  by_cases hj : j ∈ p.committee r.1 <;> simp [hj, truePairs]

/-- The change of dealer i's point at x, with the blinds that keep the response. -/
def moved (z : w.Draws Y) (δ : w.Shift) (r : w.τ.Run) (i x : F) : Point p w.τ :=
  (δ r i x, - w.base.check (z.weigh r i (hparts z r i)) (δ r i x))

theorem stream_shift (κ : w.τ.Key) : (shiftZ z δ).stream r i j κ = z.stream r i j κ +
    if w.Live r i ∧ ∃ c, w.dealt r i j = some (c, κ) then moved z δ r i j else 0 := rfl

theorem Live.committee (hi : w.Live r i) : i ∈ p.committee r.1 := (mem_filter.1 hi.1).1

theorem nodes_member (hw : w.Ok N B ε η) (hi : w.Live r i) (hj : j ∈ w.nodesOf r i) (h0 : j ≠ 0) :
    j ∈ w.membersOf r := by
  have h1 : p.f r.1 < #(w.membersOf r) := lt_of_lt_of_le (by have := (hw.quorum r.1).1; omega) hi.2
  exact mem_of_mem_erase ((hw.streamed r.1 _ i hi.1 h1).1 ((mem_insert.1 hj).resolve_left h0))

theorem hstream_shift (hi : w.Live r i) (hj : j ∈ w.membersOf r) :
    hstream (shiftZ z δ) r i j = hstream z r i j + moved z δ r i j := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hj).2
  obtain ⟨c, hc⟩ : ∃ c, w.dealt r i j = some c := ⟨_, by rw [dealt, hx]; rfl⟩
  simp only [hstream, hc, Option.map_some, Option.getD_some, stream_shift]
  rw [if_pos ⟨hi, c.1, rfl⟩]

theorem poly_moved (hδ : Shape δ) : Poly (p.f r.1 + 1) (moved z δ r i) :=
  (hδ.deg r i).map (LinearMap.prod LinearMap.id (- w.base.check (z.weigh r i (hparts z r i))))

theorem hshare_shift (hw : w.Ok N B ε η) (hδ : Shape δ) (hi : w.Live r i) (x : F) :
    hshare (shiftZ z δ) r i x = hshare z r i x + moved z δ r i x := by
  rw [← through_poly (poly_moved (z := z) hδ) (card_nodes hw hi).ge x, hshare, hshare, ← through_add]
  refine through_congr (fun l hl => ?_) x
  by_cases h0 : l = 0
  · subst h0
    rw [if_pos rfl, if_pos rfl, truePairs_shift, if_pos hi.committee]
    show ((_, z.part r i + if w.Live r i then (δ r i 0).2 else 0), z.blind r i - if w.Live r i then _ else 0) = _
    rw [if_pos hi, if_pos hi, sub_eq_add_neg]
    rfl
  · rw [if_neg h0, if_neg h0, hstream_shift hi (nodes_member hw hi hl h0)]

theorem hparts_shift (hw : w.Ok N B ε η) (hδ : Shape δ) {i : F} (hi : w.Live r i) :
    hparts (shiftZ z δ) r i = hparts z r i := by
  funext j
  unfold hparts
  split_ifs with h1 h2
  · rfl
  · rw [hshare_shift hw hδ hi, hstream_shift hi (mem_of_mem_erase h1), add_sub_add_right_eq_sub]
  · rfl

theorem hdealing_shift (hw : w.Ok N B ε η) (hδ : Shape δ) (hi : w.Live r i) :
    hdealing (shiftZ z δ) r i = hdealing z r i := by
  unfold hdealing
  rw [hparts_shift hw hδ hi]
  refine Prod.ext rfl (funext fun x => ?_)
  show (if _ then _ else _) = (if _ then _ else _)
  split_ifs
  · rw [hshare_shift hw hδ hi]
    show _ + _ + w.base.check (z.weigh r i (hparts z r i)) (_ + _) = _
    rw [map_add]
    simp only [moved]
    abel
  · rfl

theorem shiftZ_zero : shiftZ z 0 = z := by
  cases z
  simp [shiftZ, Prod.mk_zero_zero]

theorem shiftZ_shiftZ (hw : w.Ok N B ε η) (hδ : Shape δ) : shiftZ (shiftZ z δ) δ' = shiftZ z (δ + δ') := by
  have hb : ∀ r i, w.Live r i → (shiftZ z δ).weigh r i (hparts (shiftZ z δ) r i) = z.weigh r i (hparts z r i) :=
    fun r i hi => by rw [hparts_shift hw hδ hi]; rfl
  have e1 : (shiftZ (shiftZ z δ) δ').part = (shiftZ z (δ + δ')).part := by
    funext r i
    show (z.part r i + if w.Live r i then (δ r i 0).2 else 0) + (if w.Live r i then (δ' r i 0).2 else 0) =
      z.part r i + if w.Live r i then ((δ + δ') r i 0).2 else 0
    split_ifs <;> simp [add_assoc]
  have e2 : (shiftZ (shiftZ z δ) δ').blind = (shiftZ z (δ + δ')).blind := by
    funext r i
    show (z.blind r i - if w.Live r i then w.base.check (z.weigh r i (hparts z r i)) (δ r i 0) else 0) -
      (if w.Live r i then w.base.check ((shiftZ z δ).weigh r i (hparts (shiftZ z δ) r i)) (δ' r i 0) else 0) =
      z.blind r i - if w.Live r i then w.base.check (z.weigh r i (hparts z r i)) ((δ + δ') r i 0) else 0
    split_ifs with hi
    · rw [hb r i hi, sub_sub, ← map_add]; rfl
    · simp
  have e3 : (shiftZ (shiftZ z δ) δ').stream = (shiftZ z (δ + δ')).stream := by
    funext r i j κ
    rw [stream_shift, stream_shift, stream_shift]
    split_ifs with hi
    · simp only [moved, hb r i hi.1, add_assoc, Prod.mk_add_mk, Pi.add_apply, map_add, neg_add]
    · simp
  have e4 : (shiftZ (shiftZ z δ) δ').pad = (shiftZ z (δ + δ')).pad := by
    funext r v j h κ
    show (z.pad r v j h κ + if j ∈ p.committee r.1 ∧ κ = trueKey z r v j h then (δ r j h).1 v else 0) +
      (if j ∈ p.committee r.1 ∧ κ = trueKey z r v j h then (δ' r j h).1 v else 0) =
      z.pad r v j h κ + if j ∈ p.committee r.1 ∧ κ = trueKey z r v j h then ((δ + δ') r j h).1 v else 0
    split_ifs <;> simp [add_assoc]
  show Draws.mk _ _ z.key _ _ z.weigh z.seed z.freshSeed z.freshTail =
    Draws.mk _ _ z.key _ _ z.weigh z.seed z.freshSeed z.freshTail
  congr 1

/-- A check on a part of an honest post, or of a dealer whom the shift spares, moves with the shift. -/
theorem hchecked_shift {d : Dealing (F := F) w.τ} {y : Part p w.τ} (hi : w.Live r i) {κ : K}
    (h : (∀ x, δ r i x = 0) ∨ d = hdealing z r i ∧ ∃ c, w.dealt r i j = some (c, κ)) :
    hchecked (shiftZ z δ) r i j d κ y.2 = (hchecked z r i j d κ y.2).map (· + δ r i j) := by
  have key : (shiftZ z δ).stream r i j κ =
      z.stream r i j κ + (δ r i j, - w.base.check (z.weigh r i d.1) (δ r i j)) := by
    rw [stream_shift]
    rcases h with h | ⟨rfl, h⟩
    · simp [moved, h, Prod.mk_zero_zero]
    · rw [if_pos ⟨hi, h⟩]
      rfl
  unfold hchecked
  simp only [key]
  have e : (z.stream r i j κ + (δ r i j, - w.base.check (z.weigh r i d.1) (δ r i j)) + y.2.getD 0).2 +
      w.base.check ((shiftZ z δ).weigh r i d.1)
        (z.stream r i j κ + (δ r i j, - w.base.check (z.weigh r i d.1) (δ r i j)) + y.2.getD 0).1 =
      (z.stream r i j κ + y.2.getD 0).2 +
        w.base.check (z.weigh r i d.1) (z.stream r i j κ + y.2.getD 0).1 := by
    show _ + w.base.check (z.weigh r i d.1) _ = _
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  rw [e]
  split_ifs
  · simp only [Option.map_some, Prod.fst_add]
    congr 1
    abel
  · rfl
end Seed.Session.Frame
