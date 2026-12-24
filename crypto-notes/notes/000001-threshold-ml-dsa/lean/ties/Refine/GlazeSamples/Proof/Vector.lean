import Refine.GlazeSamples.Proof.Vector.Scan
import Refine.GlazeSamples.Proof.Vector.Block
import Refine.GlazeLasting.Proof.Matrix.Read
/-! # The public vectors -/
noncomputable section
namespace Refine.GlazeSamples.Vector.Drawn
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical
open Glaze (Flow Runs loop_div loop_turn)
open GlazeJoined (zeros)
open GlazeLasting (AtBlock IsPrefix Spells prefixOf turbo Sponges.Laws)
open GlazeLasting.Matrix (fold_all mapM_all)
open MoulinUnaided.Ring (big)
open moulin_mpc.ring.int192 (I192)

abbrev State := alloc.vec.Vec I192 × glaze_lasting.lanes.Sponges 4#usize × Std.Array U8 136#usize × Std.Array Usize 4#usize × Usize
def After (rank first : ℕ) (f : ℕ → Flow) (g₀ : List I192) (k : ℕ) (s : State) : Prop :=
  Filled rank first f g₀ (fun _ => 6 * k) s.1.val s.2.2.2.1 s.2.2.2.2 ∧ ∀ l < 4, AtBlock s.2.1 l (f l) k
def Full (rank first : ℕ) (f : ℕ → Flow) (g₀ g : List I192) : Prop := g.length = 256 * rank ∧ (∀ i < 1024 * first, g[i]! = g₀[i]!) ∧
  ∀ l < 4, 4 * first + l < rank → ∀ c < 256, big g[256 * (4 * first + l) + c]! = ((entry (f l)).getD [])[c]!
def Ends (rank first : ℕ) (f : ℕ → Flow) : Prop := ∀ l < 4, 4 * first + l < rank → (entry (f l)).isSome
theorem entry_shape {f y} (h : entry f = some y) : y.length = 256 ∧ ∀ v ∈ y, v < Q2 := by
  unfold entry at h
  split at h
  · next ex =>
    cases h
    refine ⟨by simpa using Nat.find_spec ex, fun v m => ?_⟩
    obtain ⟨t, -, e⟩ := List.mem_filterMap.1 (List.mem_of_mem_take m)
    rw [candidate] at e
    obtain ⟨c, z⟩ := Option.ite_none_right_eq_some.1 e
    rwa [Option.some.inj z] at c
  · cases h
theorem of_entry {f} (h : (entry f).isSome) : ∃ T, 256 ≤ (kept f T).length := by
  by_contra c; rw [entry, dif_neg c] at h; cases h
variable [S : Sponges.Laws] [W : Wide.Laws]
theorem turn {rank : ℕ} {first : Usize} (hr : rank ≤ 2 ^ 20) {f g₀ k} {s : State} (h : After rank first.val f g₀ k s) :
    inner.Label.vector_loop0_loop1.body first s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ⦃ y =>
      if ∀ l < 4, 4 * first.val + l < rank → 256 ≤ (kept (f l) (6 * k)).length then y = done (s.1, s.2.1, s.2.2.1)
      else ∃ s', y = cont s' ∧ After rank first.val f g₀ (k + 1) s' ⦄ := by
  obtain ⟨g, sp, b, dn, left⟩ := s
  obtain ⟨I, at'⟩ := h
  dsimp only at I at' ⊢
  have le (l : ℕ) (h : l < 4) : dn.val[l]!.val ≤ 256 := by rw [I.count l h]; split <;> omega
  have := le 0 (by omega); have := le 1 (by omega); have := le 2 (by omega); have := le 3 (by omega); have := I.left
  unfold inner.Label.vector_loop0_loop1.body
  split
  swap
  · next c =>
    have : left.val = 0 := by scalar_tac
    rw [spec_ok, if_pos fun l h on => ?_]
    have := I.count l h
    rw [if_pos on] at this
    obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    all_goals omega
  next c =>
  have c : 0 < left.val := c
  have no : ¬ ∀ l < 4, 4 * first.val + l < rank → 256 ≤ (kept (f l) (6 * k)).length := fun h => by
    have full (l : ℕ) (hl : l < 4) : dn.val[l]!.val = 256 := by
      rw [I.count l hl]; split
      · next on => have := h l hl on; omega
      · rfl
    have := full 0 (by omega); have := full 1 (by omega); have := full 2 (by omega); have := full 3 (by omega); omega
  simp only [if_neg no]
  step with lanes hr sp b at' I as ⟨g', s', b', d', l', es, I'⟩
  subst es
  exact spec_bind (S.next _) fun r hr => (spec_ok _).2 ⟨_, rfl, I', fun l hl => hr l (by simpa using hl) _ _ (at' l hl)⟩
theorem group {rank : ℕ} {first : Usize} (hr : rank ≤ 2 ^ 20) {f g₀} {s : State} (h : After rank first.val f g₀ 0 s) :
    Runs (inner.Label.vector_loop0_loop1 s.1 s.2.1 s.2.2.1 first s.2.2.2.1 s.2.2.2.2)
      (if Ends rank first.val f then some () else none) fun y _ => Full rank first.val f g₀ y.1.val := by
  unfold inner.Label.vector_loop0_loop1
  split
  · next all =>
    obtain ⟨K, hK⟩ : ∃ K, ∀ l < 4, 4 * first.val + l < rank → 256 ≤ (kept (f l) (6 * K)).length := by
      choose! T hT using fun l h on => of_entry (all l h on)
      refine ⟨T 0 + T 1 + T 2 + T 3, fun l h on => (hT l h on).trans (kept_prefix _ ?_).length_le⟩
      obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      all_goals omega
    have key : ∀ d k s, k + d = K → After rank first.val f g₀ k s → loop (fun (out1, sponges1, bytes1, done2, left1) =>
        inner.Label.vector_loop0_loop1.body first out1 sponges1 bytes1 done2 left1) s ⦃ y => Full rank first.val f g₀ y.1.val ⦄ := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro k s e a
        rw [loop_turn]
        refine spec_bind (turn hr a) fun y hy => ?_
        split at hy
        · next c =>
          subst hy
          refine (spec_ok _).2 ⟨a.1.len, a.1.rest, fun l h on x hx => ?_⟩
          have := c l h on
          rw [a.1.vals l h on x hx (by omega), entry_kept _ this, Option.getD_some, getElem!_pos _ x (by omega), getElem!_pos _ x (by simp; omega), List.getElem_take]
        · next c =>
          obtain ⟨s', rfl, a'⟩ := hy
          have : d ≠ 0 := fun z => c (by rw [show k = K by omega]; exact hK)
          exact ih (d - 1) (by omega) (k + 1) s' (by omega) a'
    exact key K 0 s (by omega) h
  · next some =>
    refine loop_div _ (fun s => ∃ k, After rank first.val f g₀ k s) ?_ s ⟨0, h⟩
    rintro s ⟨k, a⟩
    refine spec_mono (turn hr a) fun y hy => ?_
    rw [if_neg fun c => some fun l h on => by rw [entry_kept _ (c l h on)]; rfl] at hy
    obtain ⟨s', e, a'⟩ := hy
    exact ⟨s', e, k + 1, a'⟩
omit S W in
theorem heads (n rank first : Usize) (hn : n.val < 2 ^ 32) (hr : rank.val ≤ 2 ^ 20) (hf : 4 * first.val < rank.val) :
    inner.Label.vector_loop0_loop0 ⟨0#usize, glaze_lasting.lanes.LANES⟩ n rank first (Array.repeat 4#usize 0#u64) (Array.repeat 4#usize 0#usize) 0#usize ⦃ y =>
      (∀ l < 4, y.1.val[l]!.val = n.val + 2 ^ 32 * (4 * first.val + l) ∧ y.2.1.val[l]!.val = if 4 * first.val + l < rank.val then 0 else 256) ∧
      y.2.2.val + (y.2.1.val[0]!.val + y.2.1.val[1]!.val + y.2.1.val[2]!.val + y.2.1.val[3]!.val) = 1024 ⦄ := by
  have := usize_big
  have nD : params.DEGREE.val = 256 := by simp [params.DEGREE]
  have nL : glaze_lasting.lanes.LANES.val = 4 := by unfold glaze_lasting.lanes.LANES; rfl
  unfold inner.Label.vector_loop0_loop0
  refine index_loop _ (fun k (y : Std.Array U64 4#usize × Std.Array Usize 4#usize × Usize) =>
    (∀ l < k, y.1.val[l]!.val = n.val + 2 ^ 32 * (4 * first.val + l) ∧ y.2.1.val[l]!.val = if 4 * first.val + l < rank.val then 0 else 256) ∧
    y.2.2.val = 256 * min k (rank.val - 4 * first.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' ⟨h, d, left⟩ hl e ⟨I, J⟩
    dsimp only at I J
    rw [nL] at hl
    simp only [inner.Label.vector_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i1, h1⟩
    rw [nL] at h1
    step as ⟨i2, h2⟩
    step as ⟨i4, h4⟩
    have c2 : (UScalar.cast .U64 i2).val = i2.val := by scalar_tac
    have cn : (UScalar.cast .U64 n).val = n.val := by scalar_tac
    have e4 : i4.val = 2 ^ 32 * i2.val := by
      rw [h4, c2, Nat.shiftLeft_eq]; simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega
    have or : (UScalar.cast .U64 n ||| i4).val = n.val + 2 ^ 32 * i2.val := by
      rw [UScalar.val_or, cn, e4, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hn, Nat.add_comm]
    step as ⟨a, ha⟩
    step as ⟨i6, h6⟩
    rw [nL] at h6
    step as ⟨i7, h7⟩
    have pick : (if i7 < rank then ok 0#usize else ok params.DEGREE : Result Usize) ⦃ z => z.val = if 4 * first.val + l.val < rank.val then 0 else 256 ⦄ := by
      split
      · next c => rw [spec_ok, if_pos (by scalar_tac)]; rfl
      · next c => rw [spec_ok, if_neg (by scalar_tac)]; exact nD
    step with pick as ⟨i8, h8⟩
    step as ⟨d2, hd⟩
    step as ⟨i9, h9⟩
    have e9 : i9 = i8 := by rw [h9]; simp [hd]
    have : i9.val ≤ 256 := by rw [e9, h8]; split <;> omega
    step as ⟨i10, h10⟩
    step as ⟨l1, hl1⟩
    refine ⟨_, rfl, fun m hm => ?_, ?_⟩
    · dsimp only
      rw [ha, hd, Array.set_val_eq, Array.set_val_eq, set_at _ _ _ (by simp; omega), set_at _ _ _ (by simp; omega)]
      split
      · next c => rw [c, or, h8]; exact ⟨by omega, rfl⟩
      · exact I m (by omega)
    · dsimp only
      rw [hl1, h10, J, e9, h8, nD]; split <;> omega
  · intro it it' ⟨h, d, left⟩ e ⟨I, J⟩
    simp only [inner.Label.vector_loop0_loop0.body, e, bind_tc_ok]
    rw [nL] at I J
    dsimp only at I J
    refine (spec_ok _).2 ⟨_, rfl, I, ?_⟩
    dsimp only
    rw [J, (I 0 (by omega)).2, (I 1 (by omega)).2, (I 2 (by omega)).2, (I 3 (by omega)).2]
    split_ifs <;> omega
omit W in
theorem prefix_spec (x : inner.Label) : x.prefix ⦃ p => IsPrefix p (prefixOf "glaze-samples/vector" (fields x)) ⦄ := by
  have sp : Spells (Rust.toStr "glaze-samples/vector") "glaze-samples/vector" := ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
  have one (p : Usize) : [byte (UScalar.cast .U8 p)] = le 1 p.val := by
    rw [← le_one, UScalar.cast_val_eq]; simp [le, UScalarTy.numBits, Fin.ofNat]
  have four (p : Usize) : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 p)).val = le 4 p.val := by
    rw [u32_to_le, UScalar.cast_val_eq, ← le_number (le 4 p.val), le_length, number_le]; rfl
  have go (kind : U8) (block : Usize) : glaze_lasting.lanes.Prefix.new (Rust.toStr "glaze-samples/vector") (Array.make 4#usize [x.setup.to_slice, x.run.to_slice,
      (Array.make 2#usize [UScalar.cast .U8 x.prover, kind]).to_slice, (core.num.U32.to_le_bytes (UScalar.cast .U32 block)).to_slice]).to_slice ⦃ p =>
      IsPrefix p (prefixOf "glaze-samples/vector" [bytes x.setup.val, bytes x.run.val, le 1 x.prover.val ++ le 1 kind.val, le 4 block.val]) ⦄ := by
    refine spec_mono (S.new _ sp ⟨by simp, by simp⟩) fun p hp => ?_
    rw [← one, le_one, ← four]
    simpa [parts, bytes] using hp
  unfold inner.Label.prefix fields
  cases x.using <;> simp only [lift, bind_tc_ok] <;> exact go _ _
theorem vector_runs (x : inner.Label) (n rank : Usize) (hn : n.val < 2 ^ 32) (hr : rank.val ≤ 2 ^ 20) :
    Runs (x.vector n rank) (vector x n.val rank.val) fun r y => r.val.map big = y.map Nat.cast := by
  have := usize_big
  have nD : params.DEGREE.val = 256 := by simp [params.DEGREE]
  have nL : glaze_lasting.lanes.LANES.val = 4 := by unfold glaze_lasting.lanes.LANES; rfl
  set F : ℕ → Flow := fun u => turbo (prefixOf "glaze-samples/vector" (fields x)) (n.val + 2 ^ 32 * u) (zeros 32) with hF
  unfold inner.Label.vector inner.Label.vector_loop0
  refine Runs.step (spec_mono (prefix_spec x) fun p hp => ?_)
  refine Runs.step ?_; step as ⟨c, hc⟩
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ c rfl) fun g ⟨_, lg⟩ => ?_)
  refine Runs.step (spec_mono (S.empty _) fun sp _ => ?_)
  refine Runs.step ?_; step as ⟨m, hm⟩
  rw [nL] at hm; rw [nD] at hc
  have run := Runs.index_loop (fun (iter1, out1, sponges1, bytes1) => inner.Label.vector_loop0.body n rank p iter1 out1 sponges1 bytes1)
    (fun _ i => if Ends rank.val i (fun l => F (4 * i + l)) then some () else none)
    (fun k (s : alloc.vec.Vec I192 × glaze_lasting.lanes.Sponges 4#usize × Std.Array U8 136#usize) _ => s.1.val.length = 256 * rank.val ∧
      ∀ u < 4 * k, u < rank.val → ∀ c < 256, big s.1.val[256 * u + c]! = ((entry (F u)).getD [])[c]!)
    (fun g _ => g.val.length = 256 * rank.val ∧ ∀ u < rank.val, ∀ c < 256, big g.val[256 * u + c]! = ((entry (F u)).getD [])[c]!)
    0#usize m (g, sp, Array.repeat 136#usize 0#u8) () (by simp) ⟨by rw [← hc]; exact lg, by simp⟩ ?_ ?_
  · rw [fold_all] at run
    rw [vector, mapM_all _ []]
    split at run
    · next all =>
      have all u (h : u < rank.val) : (entry (F u)).isSome := by
        have := all (u / 4) (by simp; omega) (u % 4) (by omega) (by omega); beta_reduce at this; rwa [Nat.div_add_mod] at this
      rw [if_pos fun u h => all u (List.mem_range.1 h)]
      refine spec_mono run fun g ⟨lg, I⟩ => ?_
      have rows : ∀ y ∈ (List.range rank.val).map fun u => (entry (F u)).getD [], y.length = 256 := fun y m => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 m
        obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (all u (List.mem_range.1 hu))
        rw [e]; exact (entry_shape e).1
      have fl := GlazeLasting.Matrix.flat_length _ rows
      rw [List.length_map, List.length_range] at fl
      refine List.ext_getElem (by rw [List.length_map, List.length_map, lg]; exact fl.symm) fun i h1 h2 => ?_
      have h1' : i < 256 * rank.val := by simpa [lg] using h1
      have q : i / 256 < rank.val := by omega
      have a := I _ q _ (Nat.mod_lt i (by omega))
      have b := GlazeLasting.Matrix.flat_row _ (i / 256) rows (by simpa using q)
      rw [getElem!_pos (List.map _ _) _ (by simpa using q), List.getElem_map, List.getElem_range] at b
      have z := Nat.div_add_mod i 256
      rw [← b, z, getElem!_pos g.val i (by omega), getElem!_pos _ _ (by rw [List.length_take, List.length_drop, fl]; omega), List.getElem_take, List.getElem_drop] at a
      rw [List.getElem_map, List.getElem_map]
      simp only [z] at a
      exact a
    · next some =>
      rw [if_neg fun all => some fun i h l hl on => all _ (by simpa using on)]
      exact run
  · intro i it it' ⟨g, sp, b⟩ _ _ hi e ⟨lg, I⟩
    dsimp only at lg I
    have hf : 4 * i.val < rank.val := by omega
    simp only [inner.Label.vector_loop0.body, e, bind_tc_ok]
    refine Runs.step (spec_mono (heads n rank i hn hr hf) fun ⟨h, d, left⟩ ⟨H, sum⟩ => ?_)
    refine Runs.step (spec_mono (S.start sp h _ hp) fun s hs => ?_)
    have G := group (rank := rank.val) (first := i) hr (f := fun l => F (4 * i.val + l)) (g₀ := g.val) (s := (g, s, b, d, left))
      ⟨⟨lg, fun l h => by rw [(H l h).2]; simp [kept], fun l h _ c _ z => by simp [kept] at z, sum, fun _ _ => rfl⟩, fun l hl => by
        have := hs l (by simpa using hl)
        rw [(H l hl).1] at this
        convert this using 2
        interval_cases l <;> simp [Array.repeat, List.range_succ, le, zeros] <;> decide⟩
    have e' : (if Ends rank.val i.val (fun l => F (4 * i.val + l)) then some () else none) =
      (if Ends rank.val i.val (fun l => F (4 * i.val + l)) then some () else none).map id := by simp
    rw [e']
    refine Runs.map G fun ⟨g', s', b'⟩ _ _ ⟨a, r, c⟩ => (spec_ok _).2 ⟨_, rfl, a, fun u hu on y hy => ?_⟩
    dsimp only at r c ⊢
    by_cases o : u < 4 * i.val
    · rw [r _ (by omega), I u o on y hy]
    · have := c (u - 4 * i.val) (by omega) (by omega) y hy
      rwa [show 4 * i.val + (u - 4 * i.val) = u by omega] at this
  · intro it it' ⟨g, sp, b⟩ _ e ⟨lg, I⟩
    simp only [inner.Label.vector_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lg, fun u hu => I u (by omega) hu⟩

end Refine.GlazeSamples.Vector.Drawn
namespace Refine.GlazeSamples.Vector
open Drawn

theorem claim : Claim := fun {_ _} => ⟨Four.new_spec, Four.words_spec, Scanned.scans, vector_runs⟩
theorem shaped : Shaped := fun x n rank y h => by
  simp only [vector, Option.mem_def, Option.map_eq_some_iff] at h
  obtain ⟨rows, e, rfl⟩ := h
  rw [GlazeLasting.Matrix.mapM_all _ []] at e
  split at e
  swap
  · cases e
  next all =>
  cases e
  have shape : ∀ y ∈ (List.range rank).map fun u => (entry (GlazeLasting.turbo (GlazeLasting.prefixOf "glaze-samples/vector" (fields x)) (n + 2 ^ 32 * u)
      (GlazeJoined.zeros 32))).getD [], y.length = 256 ∧ ∀ v ∈ y, v < Q2 := fun y m => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 m
    obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (all u hu)
    rw [e]; exact entry_shape e
  refine ⟨by simpa using GlazeLasting.Matrix.flat_length _ fun y m => (shape y m).1, fun v m => ?_⟩
  obtain ⟨y, m1, m2⟩ := List.mem_flatten.1 m
  exact (shape y m1).2 v m2

end Refine.GlazeSamples.Vector
