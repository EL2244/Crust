import Refine.LargeEngine.Witness.Start
/-! # A step that takes a reply and gives the next message -/
noncomputable section
namespace Refine.LargeEngine.Reached
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.keys (Keys)
open large_engine.program (Plan Step)
open seed_engine (Abort)
open Common (Bytes)
open Proof

/-! ## Readers on a text of zeros -/
/-- On zeros f takes at most N bits, whatever number of zeros follows. -/
def Eats {α : Type} (f : Bits → Except Abort (α × Bits)) (N : ℕ) : Prop :=
  ∃ n ≤ N, ∃ a, ∀ m, f (List.replicate (n + m) false) = .ok (a, List.replicate m false)
section
variable {α β ι : Type} {f : Bits → Except Abort (α × Bits)} {N M : ℕ}
theorem Eats.none (a : α) : Eats (fun l => pure (a, l)) N := ⟨0, Nat.zero_le _, a, fun _ => by simp [pure, Except.pure]⟩
theorem Eats.mono (h : Eats f N) (k : N ≤ M) : Eats f M := h.imp fun _ h => ⟨h.1.trans k, h.2⟩
theorem Eats.map (h : Eats f N) (g : α → β) : Eats (fun l => (fun y => (g y.1, y.2)) <$> f l) N := by
  obtain ⟨n, k, a, e⟩ := h
  exact ⟨n, k, g a, fun m => by simp only [e]; rfl⟩
theorem Eats.bind {g : α × Bits → Except Abort (β × Bits)} (h : Eats f N) (k : ∀ a, Eats (fun l => g (a, l)) M) :
    Eats (fun l => f l >>= g) (N + M) := by
  obtain ⟨n, hn, a, e⟩ := h
  obtain ⟨m, hm, b, e'⟩ := k a
  exact ⟨n + m, by omega, b, fun j => by simp only [Nat.add_assoc, e]; exact e' j⟩
theorem Eats.fold {g : α × Bits → ι → Except Abort (α × Bits)} (n : ι → ℕ) : ∀ (L : List ι), (∀ z, ∀ x ∈ L, Eats (fun l => g (z, l) x) (n x)) →
    ∀ z, Eats (fun l => L.foldlM g (z, l)) (L.map n).sum
  | [], _, z => .none z
  | x :: L, k, z => .bind (k z x (by simp)) (fold n L fun z y hy => k z y (by simp [hy]))
end
theorem eats_values (ρ : Ring) (bits count : ℕ) : Eats (takeValues ρ bits count) (count * bits) :=
  ⟨_, le_rfl, (List.range count).map fun _ => 0, fun m => by simp [takeValues, ofBits_zeros, q]⟩
theorem eats_grid (ρ : Ring) (bits planes count : ℕ) : Eats (takeGrid ρ bits planes count) (planes * (count * bits)) := by
  have := Eats.fold (g := fun (x : List (List ℕ) × Bits) (_ : ℕ) => (fun y => (x.1 ++ [y.1], y.2)) <$> takeValues ρ bits count x.2)
    (fun _ => count * bits) (List.range planes) (fun z _ _ => (eats_values ..).map fun y => z ++ [y]) []
  exact (this.map (Grid.ofLists count)).mono (by simp)
theorem eats_slices (t ρ me κ shift) (x : Grid) : Eats (takeSlices t ρ me κ shift x) (1024 * x.count) := by
  refine (Eats.fold (fun y : ℕ × ℕ × ℕ => 1024 * y.2.1) _ (fun z y _ => ?_) x).mono ?_
  · dsimp only
    refine ((eats_grid ..).map fun v => z.addAt y.1 (scatter _ _ v)).mono ((Nat.mul_le_mul_right _ (List.length_filter_le ..)).trans ?_)
    cases ρ <;> simp only [List.length_range, coords, bitsOf] <;> omega
  · rw [List.sum_map_mul_left]; exact Nat.mul_le_mul_left _ (Slices.pieces_sum ..)
theorem eats_points {s : Party} (h : s.Ready) (hp : ¬ s.Passed) (hr : s.round = 1) : Eats s.takePoints (2048 * mass s.plan) := by
  have a := Eats.fold (g := s.takePool) (fun k => 1024 * drawnLanes s.plan k) (List.range s.plan.pools.val.length) (fun z k _ => by
    simp only [Party.takePool, Party.sliced]
    split
    · exact .none z
    · exact ((eats_slices ..).map fun y => cutInto _ _ y _ z).mono (by rw [(gathered_shape ..).2])) s.points
  have b := Eats.fold (g := s.takeChosen) (fun x => 1024 * x.2.grid.count) ((chosenAt s.plan).zip (s.drafts.getD s.plan.pools.val.length []))
    fun z x _ => (eats_slices ..).map fun y => z.set x.1 (some (_, y))
  refine cast (congrArg (Eats · _) (funext fun l => by rw [Party.takePoints, if_pos hr])) ((a.bind b).mono ?_)
  have c : ∀ {l D}, List.Forall₂ (fun i v => let n := nodeAt s.plan i; Sized v n.ring (coords n.ring) n.count.val) l D →
      ((l.zip D).map fun x => x.2.grid.count).sum = (l.map fun i => (nodeAt s.plan i).count.val).sum := fun k => by
    induction k with
    | nil => rfl
    | cons k _ ih => simp [ih, k.grid.2.2]
  have d := nodes_sum s.plan (l := chosenAt s.plan) (List.nodup_range.filter _) fun _ k => List.mem_range.1 (List.mem_filter.1 k).1
  have e : ((List.range s.plan.pools.val.length).map (drawnLanes s.plan)).sum ≤ (s.plan.pools.val.map fun x => x.2.val + 1).sum :=
    List.Forall₂.sum_le_sum (List.forall₂_iff_get.2 ⟨by simp, fun i _ k => by
      have k : i < s.plan.pools.val.length := by simpa using k
      have := (h.plan.1.pools.2 i k).2.2.1
      rw [Build.poolAt_lt k] at this
      simpa using this.trans (Nat.le_succ _)⟩)
  rw [List.sum_map_mul_left, List.sum_map_mul_left, c (h.drafts hp).2.2]
  unfold mass at *
  omega

/-! ## Places on bits -/
theorem padded_some (s : Party) (bits x pads) : ∃ y, s.padded .Bit bits x pads = some y := by
  unfold Party.padded underPads
  generalize e : List.mapM (m := Option) _ _ = a
  obtain ⟨_, rfl⟩ := e ▸ map_some (fun y => by split <;> exact ⟨_, rfl⟩) _
  exact ⟨_, rfl⟩
theorem either_some (s : Party) (p bits x pads) : ∃ y, s.either p .Bit bits x pads = some y := by
  unfold Party.either
  split
  exacts [padded_some .., ⟨_, rfl⟩]
theorem place_some {s : Party} (hP : Formed s.plan) (h : OnBits s.plan) {i : ℕ} (hi : i < s.plan.steps.val.length) (pads) :
    ∃ y, s.place (stepAt s.plan i) pads = some y := by
  have ok := (hP.steps i hi).2.2.2.2
  have bit : ∀ {w ρ n a}, Has s.plan w ρ n a → ρ = .Bit := fun k => k.2.1 ▸ h.1 _ (Build.nodeAt_mem k.1)
  unfold Party.place
  cases e : (stepAt s.plan i).kind <;> simp only [e] at ok ⊢
  · rw [bit ok.2.2.1]; exact either_some ..
  · have := bit ok.2.2.2.2.1
    simp [this] at ok
  · have := bit ok.2.1
    rw [show (stepAt s.plan i).ring = .Bit by revert this; unfold heldIn; cases (stepAt s.plan i).ring <;> split <;> simp [wider]]
    exact padded_some ..
theorem zero_text (n : ℕ) : textOf (zeros ((n + 7) / 8)) = List.replicate (n + (8 * ((n + 7) / 8) - n)) false := by
  have := number_zeros [] ((n + 7) / 8)
  rw [List.nil_append] at this
  rw [textOf, zeros, this, show n + (8 * ((n + 7) / 8) - n) = 8 * ((n + 7) / 8) by omega]
  exact List.eq_replicate_iff.2 ⟨by simp, by simp [toBits, number]⟩
theorem macsFrom_length (k : Keys) (u : ℕ) (g : Bytes) : (macsFrom k u g).length = 32 :=
  List.foldlRecOn (motive := fun x : Bytes => x.length = 32) _ _ (by simp [zeros]) fun a ha b hb => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hb
    simp [xorBytes, ha, macOn, Pairs.short_length]

/-- After the start some reply passes all tests, and the party sends its second message. -/
theorem stepped [Fact Words64] {s : Party} {k : Keys} (hs : s.Ready) (hp : ¬ s.Passed) (bits : OnBits s.plan) (hr : s.round = 1)
    (keys : storedOf k = s.keys) (fresh : Bytes) (full : ¬ Unfilled fresh) : ∃ (b : Slice U8) (m : Bytes) (s' : Party), b.val.length < 2 ^ 56 ∧
      (s.step k (bytes b.val) fresh).run = some (.ok (some m, s')) := by
  have hP := hs.plan.1
  obtain ⟨n, hn, a, ea⟩ := eats_points hs hp hr
  have := hP.mass
  have := hP.last
  have len := macsFrom_length k 0 s.view
  obtain ⟨b, eb, lb⟩ : ∃ b : Slice U8, bytes b.val = macsFrom k 0 s.view ++ zeros ((n + 7) / 8) ∧ b.val.length < 2 ^ 56 := by
    have : (unbytes (macsFrom k 0 s.view ++ zeros ((n + 7) / 8))).length < 2 ^ 56 := by simp [len, zeros]; omega
    have v := Build.vec_val (this.trans (by norm_num))
    exact ⟨(LargeEngine.vec _).deref, by rw [deref_val, v, bytes_unbytes], by rwa [deref_val, v]⟩
  have took : s.take k (bytes b.val) = pure ({ s with points := derive s.plan a s.round }.moved []) := by
    unfold Party.take
    dsimp only
    rw [stage_deal.2 hr, if_pos (.inl (by omega)), eb, need, if_pos ⟨by simp [len], by omega⟩, need,
      if_pos (by rw [hr, List.take_left' len]; rfl), if_pos (by omega), List.drop_left' len, zero_text, ea]
    show need _ _ >>= _ = _
    rw [need, if_pos ⟨by simp; omega, fun _ c => (List.mem_replicate.1 c).2⟩]
    rfl
  obtain ⟨x, ex, e1, e2⟩ : ∃ x : Party, x = { ({ s with points := derive s.plan a s.round }.moved []) with round := s.round + 1 } ∧
    x.plan = s.plan ∧ x.round = 2 := by
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [hr]
  obtain ⟨l, el⟩ : ∃ l, x.places k = some l := by
    unfold Party.places
    generalize e : List.foldlM (m := Option) _ _ _ = a
    obtain ⟨_, rfl, -⟩ := e ▸ fold_some (fun _ => True) _ (fun z i hi _ => by
      obtain ⟨c, hc, hi⟩ := List.mem_flatMap.1 hi
      obtain ⟨y, e⟩ := place_some (s := x) (e1 ▸ hP) (e1 ▸ bits) ((class_ok hc).steps i hi).1 z.2
      exact ⟨_, by rw [e]; rfl, trivial⟩) _ trivial
    exact ⟨_, rfl⟩
  refine ⟨b, macsTo k 1 x.view ++ textBytes l, x, lb, ?_⟩
  rw [Party.step, Start.need_run, if_pos ⟨keys, full⟩, took, pure_bind]
  show (drawn (Party.send _ k _)).run = _
  rw [show Party.send _ k _ = x.send k fresh by rw [ex]; rfl, Party.send]
  simp only [e1, e2, show stage s.plan 2 = .Places by simp [stage, this], el]
  rfl

end Refine.LargeEngine.Reached
