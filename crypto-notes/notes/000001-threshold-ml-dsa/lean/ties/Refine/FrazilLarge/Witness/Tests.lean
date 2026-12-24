import Refine.FrazilLarge.Statement.Met
noncomputable section
namespace Refine.FrazilLarge.Witness
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open Common (Bytes)
open frazil_large.list (Signer)

theorem xor_len : ∀ (l : List Bytes) (a : Bytes), a.length = 32 → (∀ x ∈ l, x.length = 32) → (l.foldl xorBytes a).length = 32
  | [], _, h, _ => h
  | x :: l, a, h, hl => xor_len l _ (by simp [xorBytes, h, hl x (by simp)]) fun y hy => hl y (by simp [hy])
theorem agrees_met (s : Signer) (o : Opened) (pts : Bytes) (hp : pts.length = 64 * o.positions.length * s.share.group.profile.terms.f.val)
    (hk : o.rank ≤ s.share.group.profile.terms.f.val) :
    ∃ told b : Bytes, told.length = 8 * o.positions.length ∧ b.length = 64 * o.positions.length * s.share.group.profile.terms.f.val + 32 ∧
      b.take pts.length = pts ∧ o.Agrees s told b := by
  have key : ∀ m : Bytes, ∀ k < s.share.group.profile.terms.f.val,
      ((pts ++ m).drop (64 * o.positions.length * k)).take (64 * o.positions.length) = (pts.drop (64 * o.positions.length * k)).take (64 * o.positions.length) := by
    intro m k hk'
    have : 64 * o.positions.length * k + 64 * o.positions.length ≤ pts.length := by rw [hp]; nlinarith
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  have ol : ((givenTo s.share.group.profile o.rank).map (o.signers[·]!)).length = s.share.group.profile.terms.f.val := by
    rw [List.length_map, givenTo]
    have := List.length_eq_length_filter_add (l := List.range (s.share.group.profile.terms.f.val + 1)) (fun x => decide (x ≠ o.rank))
    have one : ((List.range (s.share.group.profile.terms.f.val + 1)).filter fun x => !decide (x ≠ o.rank)).length = 1 := by
      have : ((List.range (s.share.group.profile.terms.f.val + 1)).filter fun x => !decide (x ≠ o.rank)) =
          (List.range (s.share.group.profile.terms.f.val + 1)).filter (· == o.rank) := List.filter_congr fun x _ => by by_cases h : x = o.rank <;> simp [h]
      rw [this, ← List.count_eq_length_filter, List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 (by omega))]
    simp only [List.length_range] at this; omega
  unfold Opened.Agrees
  extract_lets p j f n others
  let given (k : ℕ) := (pts.drop (64 * n * k)).take (64 * n)
  let value (i : ℕ) := through ((j :: others).map (pointAt p.terms .Wide)) (pointNo o.points i :: (List.range f).map fun k => pointNo (given k) i)
  let rest (l : ℕ) := (List.range n).flatMap fun i => pointBytes (value i (pointAt p.terms .Wide l))
  let M := xorAll ((others.mapIdx fun k l => o.mac s l j (given k)) ++ (o.signers.drop (f + 1)).map fun l => o.mac s l j (rest l))
  have lM : M.length = 32 := xor_len _ _ (by simp [zeros]) fun x hx => by
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 h; simp [Opened.mac, short, Refine.Mldsa.read]
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h; simp [Opened.mac, short, Refine.Mldsa.read]
  refine ⟨(List.range n).flatMap fun i => le 8 (traceOf (value i (slotAt .Wide 0))), pts ++ M, ?_, by simp [hp, lM, n, f, p], by simp, ?_⟩
  · simp [List.length_flatMap, le, n, mul_comm]
  · have g1 : ((List.range f).map fun k => fun i => pointNo (((pts ++ M).drop (64 * n * k)).take (64 * n)) i) = (List.range f).map fun k => fun i => pointNo (given k) i :=
      List.map_congr_left fun k hk' => by rw [key M k (List.mem_range.1 hk')]
    have g2 (i : ℕ) : ((List.range f).map fun k => pointNo (((pts ++ M).drop (64 * n * k)).take (64 * n)) i) = (List.range f).map fun k => pointNo (given k) i :=
      List.map_congr_left fun k hk' => by rw [key M k (List.mem_range.1 hk')]
    have g3 : (others.mapIdx fun k l => o.mac s l j (((pts ++ M).drop (64 * n * k)).take (64 * n))) = others.mapIdx fun k l => o.mac s l j (given k) := by
      apply List.ext_getElem (by simp)
      intro k h1 h2
      simp only [List.getElem_mapIdx]
      rw [key M k (by simp only [List.length_mapIdx] at h1; exact ol ▸ h1)]
    simp only [g2, g3]
    exact ⟨by rw [List.drop_left' hp], rfl⟩

theorem meets_met (s : Signer) (o : Opened) (values : Bytes) : ∃ pts : Bytes, pts.length = 64 * o.positions.length ∧
    ({ o with points := pts } : Opened).Meets s o.wrap values :=
  let t := s.share.group.profile.terms
  let nodes := slotAt .Wide 0 :: (o.signers.take t.f.val).map (pointAt t .Wide)
  ⟨(List.range o.positions.length).flatMap fun i =>
    pointBytes (through nodes ((List.range nodes.length).map fun k => pointNo values (nodes.length * i + k)) (pointAt t .Wide s.share.me.val)),
    by simp [List.length_flatMap, pointBytes, le, mul_comm], rfl, rfl⟩
theorem tests : TestsMet := fun s o => ⟨agrees_met s o, meets_met s o⟩

end Refine.FrazilLarge.Witness
