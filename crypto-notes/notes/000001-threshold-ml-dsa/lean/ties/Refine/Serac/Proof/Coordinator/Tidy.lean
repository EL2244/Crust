import Refine.Serac.Proof.Coordinator.Close
/-! # Items and pools with no further use -/
noncomputable section
namespace Refine.Serac.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.NunatakCores.Proof.Coord (cout_length cout_mem cout_map cswap_spec Shorter head_length le_cast le_mod2 array_iff empties_spec)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)

/-- A loop that counts the entries that meet a test. -/
theorem count_loop {α : Type} (body : Span × Usize → Result (ControlFlow (Span × Usize) Usize)) (hit : α → Bool) (l : List α)
    (n : Usize) (hn : n.val = l.length)
    (hs : ∀ (i : Usize) it it' (x : Usize) (hi : i.val < l.length), x.val < Usize.max → nextOf it = ok (some i, it') → body (it, x) ⦃ r =>
      ∃ y : Usize, r = .cont (it', y) ∧ y.val = x.val + if hit l[i.val] then 1 else 0 ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, 0#usize) ⦃ r => r.val = l.countP hit ⦄ := by
  refine index_loop _ (fun k (x : Usize) => x.val = (l.take k).countP hit) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    have hi' : i.val < l.length := by omega
    have : x.val ≤ i.val := h ▸ List.countP_le_length.trans (by simp)
    refine spec_mono (hs i it it' x hi' (by have := n.hBounds; scalar_tac) e) ?_
    rintro _ ⟨y, rfl, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy, h, List.take_add_one, List.getElem?_eq_getElem hi', List.countP_append]
    simp [List.countP_cons]
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun _ k => ⟨_, k, by rw [h, hn, List.take_length]⟩
theorem flag_val (b : Bool) : (UScalar.cast_fromBool .Usize b).val = if b then 1 else 0 := by cases b <;> simp

@[step] theorem naming_spec (l : Slice coordinator.Known) (g : Array U8 64#usize) :
    coordinator.naming l g ⦃ r => r.val = naming (l.val.map known) (bytes g.val) ⦄ := by
  unfold coordinator.naming coordinator.naming_loop
  refine count_loop _ _ (l.val.map known) _ (by simp) ?_ ?_
  · intro i it it' x hi hx e
    have hi : i.val < l.val.length := by simpa using hi
    simp only [coordinator.naming_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    simp only [digest_eq, lift, bind_tc_ok]
    step as ⟨y, hy⟩
    · rw [flag_val]; split <;> omega
    exact ⟨_, rfl, by rw [hy, flag_val]; simp [known, hk]⟩
  · intro it it' x e
    simp [coordinator.naming_loop.body, e]
theorem state_free (s : pool.State) : pool.State.Insts.CoreCmpPartialEqState.eq s .Free = ok (decide (stand s = .free)) := by
  cases s <;> simp [pool.State.Insts.CoreCmpPartialEqState.eq, stand, read_discriminant, pool.State.read_discriminant]
@[step] theorem free_nonces_spec (l : Slice coordinator.Known) :
    coordinator.free_nonces l ⦃ r => r.val = (l.val.map known).countP fun h => h.part = 0 ∧ h.state = .free ⦄ := by
  unfold coordinator.free_nonces coordinator.free_nonces_loop
  refine count_loop _ _ (l.val.map known) _ (by simp) ?_ ?_
  · intro i it it' x hi hx e
    have hi : i.val < l.val.length := by simpa using hi
    simp only [coordinator.free_nonces_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    have flag : (if k.part = 0#usize then do
          let k1 ← Slice.index_usize l i
          pool.State.Insts.CoreCmpPartialEqState.eq k1.state pool.State.Free
        else ok false : Result Bool) ⦃ b => b = decide ((known k).part = 0 ∧ (known k).state = .free) ⦄ := by
      split
      · rename_i c
        step as ⟨k1, hk1⟩
        simp [state_free, known, c, hk1, ← hk]
      · rename_i c
        have : k.part.val ≠ 0 := fun z => c (UScalar.eq_of_val_eq z)
        simp [known, this]
    refine spec_bind flag fun b hb => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨y, hy⟩
    · rw [flag_val]; split <;> omega
    exact ⟨_, rfl, by rw [hy, flag_val, hb]; simp [hk]⟩
  · intro it it' x e
    simp [coordinator.free_nonces_loop.body, e]
theorem last_spec {α : Type} (l : Slice α) (i : Usize) (h : l.val ≠ []) (hi : i.val = l.val.length - 1) :
    Slice.index_usize l i ⦃ x => l.val.getLast? = some x ⦄ := by
  have := List.length_pos_iff.mpr h
  step as ⟨x, hx⟩
  rw [List.getLast?_eq_getElem?, ← hi, hx, List.getElem?_eq_getElem]
@[step] theorem room_spec (W : Words64) (pools : Slice coordinator.Kits) (l : Slice coordinator.Known) (n : Usize) (hl : l.val.length < 2 ^ 30)
    (hn : n.val < 2 ^ 30) : coordinator.room pools l n ⦃ r =>
      (r = true ↔ ∃ s ∈ (pools.val.map stock).getLast?, 2 * (naming (l.val.map known) s.id + n.val) ≤ s.free.length) ⦄ := by
  unfold coordinator.room
  have big : Usize.max = 2 ^ 64 - 1 := by have : System.Platform.numBits = 64 := W; simp [Usize.max, Usize.numBits, this]
  step as ⟨b, hb⟩
  split
  · rename_i c
    have : pools.val = [] := by simpa [c] using hb
    simp [this]
  rename_i c
  have ne : pools.val ≠ [] := by simpa [c] using hb
  have := List.length_pos_iff.mpr ne
  step as ⟨i, hi⟩
  step with last_spec pools i ne (by scalar_tac) as ⟨x, hx⟩
  step as ⟨m, hm⟩
  have : m.val ≤ l.val.length := by rw [hm]; exact List.countP_le_length.trans (by simp)
  step as ⟨a, ha⟩
  step as ⟨a2, ha2⟩
  simp [List.getLast?_map, hx, stock, ← hm, ha2, ha]

/-- A free nonce whose pool has no kit left. -/
abbrev Stranded (pools : List Stock) (h : Known) : Prop := h.state = .free ∧ h.pool ≠ none ∧ stocked pools h.pool = none
@[step] theorem stranded_spec (x : coordinator.Known) (pools : Slice coordinator.Kits) :
    coordinator.stranded x pools ⦃ r => (r = true ↔ Stranded (pools.val.map stock) (known x)) ⦄ := by
  unfold coordinator.stranded
  simp only [state_free, bind_tc_ok]
  split
  · rename_i c
    have c : stand x.state = .free := by simpa using c
    split
    · rename_i d
      step as ⟨o, ho, _⟩
      have : x.pool ≠ none := by simpa [Option.isSome_iff_ne_none] using d
      simp only [Stranded, known, c, ← ho]
      cases o <;> simp [this]
    · rename_i d
      have : x.pool = none := by simpa using d
      simp [Stranded, known, this]
  · rename_i c
    have c : ¬ stand x.state = .free := by simpa using c
    simp [Stranded, known, c]
theorem drop_stranded_spec (l : Items) (pools : Slice coordinator.Kits) (d : Names) (h : l.val.length + d.val.length < 2 ^ 31) :
    coordinator.drop_stranded l pools d ⦃ n l' d' =>
      (l'.val.map known, d'.val.map nameId) = pull (Stranded (pools.val.map stock)) (l.val.map known) (d.val.map nameId) ∧
      n.val + l'.val.length = l.val.length ∧ (∀ x ∈ l'.val, x ∈ l.val) ∧ d'.val.length = d.val.length + n.val ⦄ := by
  unfold coordinator.drop_stranded coordinator.drop_stranded_loop pull
  have big := usize_big
  generalize hH : (fun (m : List Known × List Ident) (i : ℕ) => ∃ h ∈ m.1[i]?, Stranded (pools.val.map stock) h) = H
  generalize hA : (fun (m : List Known × List Ident) (i : ℕ) => (out m.1 i, m.2 ++ (m.1[i]?.map (·.id)).toList)) = A
  refine loop.spec_decr_nat (fun x : Items × Names × Usize × U64 => x.1.val.length - x.2.2.1.val)
    (fun x => x.2.2.1.val ≤ x.1.val.length ∧ x.2.2.2.val + x.1.val.length = l.val.length ∧ (∀ y ∈ x.1.val, y ∈ l.val) ∧
      x.2.1.val.length = d.val.length + x.2.2.2.val ∧
      sweep H A (x.1.val.length - x.2.2.1.val) x.2.2.1.val (x.1.val.map known, x.2.1.val.map nameId) =
        sweep H A (l.val.map known).length 0 (l.val.map known, d.val.map nameId)) _ _ _ ?_ ⟨by simp, by simp, fun _ m => m, by simp, by simp⟩
  rintro ⟨a, e, i, n⟩ ⟨h0, h1, h2, h3, h4⟩
  dsimp only at h0 h1 h2 h3 h4
  simp only [coordinator.drop_stranded_loop.body]
  split
  · rename_i c
    have hi : i.val < a.val.length := by scalar_tac
    step as ⟨k, hk⟩
    step as ⟨f, hf⟩
    obtain ⟨m, hm⟩ : ∃ m, a.val.length - i.val = m + 1 := ⟨a.val.length - i.val - 1, by omega⟩
    have hit : H (a.val.map known, e.val.map nameId) i.val ↔ f = true := by rw [← hH, hf, hk]; simp [hi]
    rw [hm, sweep] at h4
    split
    · rename_i c'
      step with cswap_spec as ⟨k1, a', hk1, ha'⟩
      step as ⟨e', he'⟩
      step as ⟨n', hn'⟩
      have la : a'.val.length = a.val.length - 1 := by rw [ha', cout_length]
      refine ⟨by omega, by omega, fun x m => h2 x (cout_mem (ha' ▸ m)), by simp [he']; omega, ?_, by omega⟩
      rw [← h4, if_pos (hit.2 c'), show a'.val.length - i.val = m by omega, ← hA]
      simp [hi, known, ha', he', hk1, cout_map]
    · rename_i c'
      step as ⟨j, hj⟩
      refine ⟨by omega, h1, h2, h3, ?_, by omega⟩
      rw [← h4, if_neg (mt hit.1 c'), show a.val.length - j.val = m by omega, hj]
  · rename_i c
    have hi : a.val.length - i.val = 0 := by scalar_tac
    rw [hi, sweep] at h4
    exact (spec_ok _).2 ⟨h4, h1, h2, h3⟩

/-- A pool with no further use. -/
def Idle (items : List Known) (used : Option Bytes) (first : Prop) (s : Stock) : Bool :=
  decide (used ≠ some s.id ∧ if first then naming items s.id = 0 else s.free = [])
theorem idle_spec (x : coordinator.Kits) (l : Slice coordinator.Known) (used : Option (Array U8 64#usize)) (first : Bool) (F : Prop)
    (hF : first = true ↔ F) : coordinator.idle x l used first ⦃ r => r = Idle (l.val.map known) (used.map (bytes ·.val)) F (stock x) ⦄ := by
  unfold coordinator.idle Idle
  simp only [digest_eq, bind_tc_ok]
  split
  · rename_i c
    have c : used.map (bytes ·.val) = some (bytes x.«name».val) := by simpa using c
    simp [stock, c]
  rename_i c
  have c : used.map (bytes ·.val) ≠ some (stock x).id := by simpa [stock] using c
  split
  · rename_i d
    step as ⟨m, hm⟩
    simp only [c, hF.1 d, if_true, ne_eq, not_false_eq_true, true_and, UScalar.eq_equiv, hm]
    rfl
  · rename_i d
    step as ⟨b, hb⟩
    simp only [c, mt hF.2 d, if_false, ne_eq, not_false_eq_true, true_and]
    rw [hb]; cases z : x.free.val <;> simp [stock, z]
theorem remove_at {α : Type} (v : alloc.vec.Vec α) (i : Usize) (a : List α) (x : α) (b : List α) (h : v.val = a ++ x :: b) (hi : i.val = a.length) :
    alloc.vec.Vec.remove Global v i ⦃ y r => y = x ∧ r.val = a ++ b ⦄ := by
  unfold alloc.vec.Vec.remove
  have : v.val[i.val]? = some x := by simp [h, hi]
  rw [this]
  exact (spec_ok _).2 ⟨rfl, by simp [h, hi, List.eraseIdx_append_of_length_le]⟩
theorem drop_idle_spec (P : Pools) (l : Slice coordinator.Known) (used : Option (Array U8 64#usize)) (first : Bool) (d : Names) (F : Prop)
    (hF : first = true ↔ F) (h : P.val.length + d.val.length < 2 ^ 31) (hP : ∀ s ∈ P.val, s.free.val.length ≤ 1024) :
    coordinator.drop_idle P l used first d ⦃ n P' d' =>
      let idle := Idle (l.val.map known) (used.map (bytes ·.val)) F
      let gone := (P.val.map stock).dropLast.filter idle
      P'.val.map stock = (P.val.map stock).dropLast.filter (!idle ·) ++ (P.val.map stock).getLast?.toList ∧
      d'.val.map nameId = d.val.map nameId ++ gone.map (·.id, 65535) ∧ n.val = (gone.map (·.free.length)).sum ∧ n.val < 2 ^ 41 ∧
      (∀ x ∈ P'.val, x ∈ P.val) ⦄ := by
  unfold coordinator.drop_idle coordinator.drop_idle_loop
  have big := usize_big
  generalize hI : Idle (l.val.map known) (used.map (bytes ·.val)) F = I
  refine loop.spec_decr_nat (fun x : Pools × Names × Usize × U64 => x.1.val.length - x.2.2.1.val)
    (fun x => ∃ A B, P.val = A ++ B ∧ (B = [] → A = []) ∧ x.1.val = A.filter (fun y => !I (stock y)) ++ B ∧
      x.2.2.1.val = (A.filter fun y => !I (stock y)).length ∧
      x.2.1.val.map nameId = d.val.map nameId ++ ((A.map stock).filter I).map (·.id, 65535) ∧
      x.2.2.2.val = (((A.map stock).filter I).map (·.free.length)).sum ∧ x.2.2.2.val ≤ 1024 * A.length ∧
      x.2.1.val.length ≤ d.val.length + A.length) _ _ _ ?_ ⟨[], P.val, by simp⟩
  rintro ⟨a, e, i, n⟩ ⟨A, B, hp, h0, h1, h2, h3, h4, h5, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6
  have le : i.val ≤ A.length := h2 ▸ List.length_filter_le ..
  have la : a.val.length = i.val + B.length := by rw [h1, h2]; simp
  have lp : P.val.length = A.length + B.length := by rw [hp]; simp
  simp only [coordinator.drop_idle_loop.body]
  have : i.val + (1#usize).val ≤ Usize.max := by show _ + 1 ≤ _; omega
  step as ⟨j, hj⟩
  split
  · rename_i c
    have hk : 1 < B.length := by scalar_tac
    obtain ⟨z, B, rfl⟩ := List.exists_cons_of_length_pos (show 0 < B.length by omega)
    simp only [List.length_cons] at la lp hk
    have ne : B = [] → A ++ [z] = [] := fun k => by simp [k] at hk
    step as ⟨x, hx⟩
    have ex : x = z := by rw [hx]; simp only [h1, h2]; simp
    step with idle_spec x l used first F hF as ⟨b, hb⟩
    rw [hI, ex] at hb
    split
    · rename_i c'
      step with remove_at a i _ _ _ h1 h2 as ⟨y, a', hy, ha'⟩
      have := hP z (by simp [hp])
      simp only [lift, bind_tc_ok]
      have cast : (UScalar.cast .U64 (alloc.vec.Vec.len y.free)).val = z.free.val.length := by rw [usize_cast_u64, hy]; simp
      step as ⟨n', hn'⟩
      step as ⟨e', he'⟩
      have hi : I (stock z) = true := hb ▸ c'
      refine ⟨⟨A ++ [z], B, by simp [hp], ne, by simp [ha', hi], by simp [h2, hi], ?_, ?_, by simp; omega, by simp [he']; omega⟩,
        by simp only [ha', List.length_append]; omega⟩
      · rw [he', List.map_append, h3]; simp [List.filter_append, List.filter_cons, hi, hy, nameId, pool.WHOLE]; rfl
      · rw [hn', h4, cast]; simp [List.filter_append, List.filter_cons, hi]; simp [stock]
    · rename_i c'
      step as ⟨i', hi'⟩
      have hi : I (stock z) = false := by simpa [← hb] using c'
      refine ⟨⟨A ++ [z], B, by simp [hp], ne, by simp [h1, hi], by simp [hi', h2, hi], ?_, ?_, by simp; omega, by simp; omega⟩, by omega⟩
      · rw [h3]; simp [List.filter_append, hi]
      · rw [h4]; simp [List.filter_append, hi]
  · rename_i c
    have hk : B.length ≤ 1 := by scalar_tac
    have e1 : (P.val.map stock).dropLast = A.map stock ∧ (P.val.map stock).getLast?.toList = B.map stock := by
      rcases B with _ | ⟨z, _ | _⟩
      · simp [hp, h0 rfl]
      · simp [hp]
      · simp at hk
    refine (spec_ok _).2 ⟨?_, by rw [e1.1]; exact h3, by rw [e1.1]; exact h4, by dsimp only; omega, fun x m => ?_⟩
    · rw [e1.1, e1.2, h1, List.map_append, List.filter_map]; rfl
    · rw [hp]
      rcases List.mem_append.1 (h1 ▸ m) with m | m
      exacts [List.mem_append_left _ (List.mem_of_mem_filter m), List.mem_append_right _ m]

theorem tidy_spec (c : Coordinator) (hc : FitCoordinator c) (h : c.items.val.length + c.pools.val.length + c.dropped.val.length < 2 ^ 31)
    (hk : c.counts.lost.1.val + c.counts.lost.2.val < 2 ^ 62) :
    Coordinator.tidy c ⦃ c' => Becomes c c' ((board c).tidy c) ∧ c'.items.val.length ≤ c.items.val.length ⦄ := by
  unfold Coordinator.tidy
  have used : Coordinator.used c ⦃ r => r.map (bytes ·.val) = (board c).current.map (·.pool) ⦄ := by
    unfold Coordinator.used board
    rcases c.current with _ | x <;> simp [live]
  refine spec_bind used fun u hu => ?_
  step as ⟨first, hf⟩
  step with drop_stranded_spec c.items c.pools.deref c.dropped (by omega) as ⟨n, l, d, e1, e2, e3, e4⟩
  rcases el : c.counts.lost with ⟨i1, i2⟩
  simp only [el] at hk ⊢
  step as ⟨i3, h3⟩
  step with drop_idle_spec c.pools l.deref u first d _ hf (by omega) (fun s m => (hc.pools s m).2.1) as ⟨n', P, d', g1, g2, g3, g4, g5⟩
  step as ⟨i5, h5⟩
  simp only [deref_val] at e1 g1 g2 g3
  have dl : d.val.length ≤ d'.val.length := by
    have := congrArg List.length g2
    simp only [List.length_map, List.length_append] at this; omega
  refine ⟨⟨same_refl c, { hc with items := fun x m => hc.items x (e3 x m), pools := fun x m => hc.pools x (g5 x m), asked := ?_ }, ?_⟩, by omega⟩
  · have := hc.asked
    exact ⟨this.1, by dsimp only; omega⟩
  · have a : n.val = (c.items.val.map known).length - (l.val.map known).length := by simp; omega
    rw [hu] at g1 g2 g3
    unfold Board.tidy
    simp only [board, counts, el, h3, h5, g1, g2, g3, a] at e1 ⊢
    rw [← e1]
    rfl

theorem lacks_spec (W : Words64) (c : Coordinator) (a n : Usize) (hc : FitCoordinator c) (hr : Room (board c)) (hn : n.val < 2 ^ 30) :
    Coordinator.lacks c a n ⦃ r c' => r = ((board c).lacks c a.val n.val).1 ∧ Becomes c c' ((board c).lacks c a.val n.val).2 ⦄ := by
  unfold Coordinator.lacks Board.lacks
  have big := usize_big
  obtain ⟨r1, -, r3⟩ := hr
  have first : (if core.option.Option.is_none c.message then Coordinator.close_flights c else ok c : Result Coordinator) ⦃ d =>
      Becomes c d (if (board c).message = none then (board c).closeFlights else board c) ⦄ := by
    rcases e : c.message with _ | m
    · simp only [core.option.Option.is_none, Option.isNone_none, if_true, show (board c).message = none by simp [board, e]]
      exact close_flights_spec c hc (by simp only [board, List.length_map] at r1; omega) (by simp only [board, List.length_map] at r1; omega)
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false,
        show ¬ (board c).message = none by simp [board, e]]
      exact (spec_ok _).2 ⟨same_refl c, hc, rfl⟩
  refine spec_bind first fun d ⟨sd, fd, ed⟩ => ?_
  have sizes : (board d).items.length = (board c).items.length ∧ (board d).pools = (board c).pools ∧ (board d).dropped.length ≤ (board c).dropped.length + 5 ∧
      (board d).counts = (board c).counts := by
    rw [ed]; split
    · obtain ⟨i, dr, k, tl, nm, hi, hd, -, e⟩ := closeFlights_eq (board c)
      rw [e]; refine ⟨hi, rfl, hd.trans (Nat.succ_le_succ (Nat.add_le_add_left (m := 4) ?_ _)), rfl⟩
      rcases ec : c.current with _ | x
      · simp [board, ec]
      · simpa [board, ec, live, due] using names_le hc (hc.current x ec).of
    · exact ⟨rfl, rfl, by omega, rfl⟩
  have r4 := sizes.2.2.1
  rw [← sizes.1, ← sizes.2.1] at r1
  rw [← sizes.2.2.2] at r3
  simp only [board, counts, List.length_map] at r1 r3 r4
  step with tidy_spec d fd (by omega) (by omega) as ⟨d', hd', ld⟩
  obtain ⟨sd', fd', ed'⟩ := hd'
  have et : Board.tidy d = Board.tidy c := by funext b; simp only [Board.tidy, sd.1]
  rw [et, ed] at ed'
  have sc := sd.trans sd'
  step as ⟨free, hfree⟩
  step with room_spec W d'.pools.deref d'.items.deref n (by rw [deref_val]; omega) hn as ⟨room, hroom⟩
  simp only [deref_val] at hfree hroom
  rw [← ed']
  change free.val = (board d').items.countP _ at hfree
  change _ ↔ ∃ s ∈ (board d').pools.getLast?, 2 * (naming (board d').items s.id + n.val) ≤ s.free.length at hroom
  simp only [← hfree, ← hroom]
  split
  · rename_i g
    exact (spec_ok _).2 ⟨(if_pos (by scalar_tac)).symm, sc, fd', rfl⟩
  rename_i g
  have g : ¬ a.val ≤ free.val := by scalar_tac
  step as ⟨b, hb⟩
  rw [sc.1] at hb
  rw [if_neg g, ← hb]
  cases b <;> cases room <;> exact (spec_ok _).2 ⟨by simp, sc, fd', rfl⟩

end Refine.Serac.Proof.Coord
