import Refine.MoulinMajorityFull.Proof.BatchRunGameDefs
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Program Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
variable {pts : Bool → ℕ → Fp} {ys : Ys} {m m₁ m₂ : Prog} {α β : Type} {n w K : ℕ}

theorem all_congr [Zero α] {f g : ℕ → Program Fp α} (h : ∀ i < n, f i = g i) : all n f = all n g := by
  rw [all_eq, all_eq, List.map_congr_left fun i hi => h i (List.mem_range.1 hi)]
theorem all_side [Zero α] (f : ℕ → Program Fp α) : all n f = sideBySide ((List.range n).map f) := rfl
theorem all_done [Zero α] (v : ℕ → α) : all n (fun i => (done (v i) : Program Fp α)) = done fun i => if i < n then v i else 0 := by
  rw [all_side, show (fun i => (done (v i) : Program Fp α)) = done ∘ v from rfl, ← List.map_map, side_done]
  refine congrArg _ (funext fun i => ?_)
  by_cases h : i < n <;> simp [h]
theorem steps_all [Zero α] {f g : ℕ → Program Fp α} (h : Steps pts ys m m₁ ((List.range n).map f) ((List.range n).map g)) :
    Steps pts ys m m₁ [all n f] [all n g] := steps_side h
theorem boards_nil (m : Prog) : Boards pts ys m m [] := ⟨by simp, rfl⟩
theorem masked_pairs {b : Bool} {P P' : Pairs Fp} {v v' : ℕ → Fp} (h : ∀ k < n, (P.map fun x => (x.1 k, x.2 k)) = P'.map fun x => (x.1 k, x.2 k))
    (h' : ∀ k < n, v k = v' k) : maskedOpen b n P v = maskedOpen b n P' v' := by
  unfold maskedOpen openRelations
  rw [List.map_congr_left fun k hk => by rw [h k (List.mem_range.1 hk), h' k (List.mem_range.1 hk)]]
theorem tell_first (P : Pairs Fp) (u : ℕ → Fp) : (reveal w P u).first = (List.range w).map fun i => ⟨P.map fun x => (x.1 i, x.2 i), u i, none⟩ := rfl
theorem nexts_tells (P : ℕ → Pairs Fp) (u : ℕ → ℕ → Fp) (g : ℕ → Fp × Fp) : ∀ n,
    (((List.range n).map fun b => reveal w (P b) (u b)).flatMap Program.first).length = w * n ∧
    nexts ((List.range n).map fun b => reveal w (P b) (u b)) ((List.range (w * n)).map g) =
      (List.range n).map fun b => done (below w fun i => (g (w * b + i)).1)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨l, ih⟩ := nexts_tells P u g n
    rw [List.range_succ (n := n), List.map_append, List.map_append, nexts_append, List.flatMap_append, List.length_append, l, Nat.mul_succ,
      List.range_add, List.map_append, List.take_left' (by simp), List.drop_left' (by simp), ih]
    refine ⟨by simp [tell_first], congrArg _ ?_⟩
    simp only [List.map_cons, List.map_nil, nexts, tell_first, List.length_map, List.length_range]
    rw [List.take_of_length_le (by simp)]
    refine congrArg (fun x => [done x]) (funext fun i => ?_)
    by_cases hi : i < w <;> simp [below, hi]
theorem steps_tells {P : ℕ → Pairs Fp} {u : ℕ → ℕ → Fp} (h : Boards pts ys m m₁ (((List.range n).map fun b => reveal w (P b) (u b)).flatMap Program.first)) :
    Steps pts ys m m₁ [all n fun b => reveal w (P b) (u b)] [done (shownAt ys m.count n w)] := by
  have := steps_all (f := fun b => reveal w (P b) (u b)) (g := fun b => done (below w (after (m.count + w * b) ys))) ⟨by
    intro p hp; obtain ⟨b, -, rfl⟩ := List.mem_map.1 hp; trivial, h, ?_⟩
  · rwa [all_done] at this
  obtain ⟨l, e⟩ := nexts_tells (w := w) P u (fun i => (ys (m.count + i), 0 + ys (m.count + i))) n
  rw [reply, masks_same (o := none) (by
    intro x hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (tell_first .. ▸ hx); rfl), l]
  rw [show (((List.range (w * n)).map fun i => (none : Option Bool).elim (0 : Fp) fun b => pts b (m.taken b + i)).zipIdx.map
    fun z => (ys (m.count + z.2), z.1 + ys (m.count + z.2))) = (List.range (w * n)).map fun i => (ys (m.count + i), 0 + ys (m.count + i)) from
    List.ext_getElem (by simp) fun i _ _ => by simp, e]
  simp only [← add_assoc]; rfl
theorem rounds_facts' : ∀ (n : ℕ) (l : List (Fp × Fp)), (mergeRounds n l).Live
  | 0, _ => trivial
  | n + 1, l => (rounds_facts n l).1
theorem tests_live (L : List (List (Fp × Fp))) : (testsOf n L).Live := by
  refine (live_map ..).2 (live_beside fun p hp => ?_).1
  simp only [List.mem_map] at hp
  obtain ⟨_, ⟨k, -, rfl⟩, rfl⟩ := hp
  exact (live_map ..).2 (rounds_facts' n k)
theorem side_live [Zero α] {l : List (Program Fp α)} (h : ∀ p ∈ l, p.Live) : (sideBySide l).Live := (live_map ..).2 (live_beside h).1
theorem side_rows [Zero α] {f : ℕ → List (Program Fp α)} (hK : 0 < K) (h : ∀ i, f i ≠ [] ∧ ∀ p ∈ f i, p.Flies) : (sideBySide (rows K f)).Flies := by
  refine side_sends (fun p hp => ?_) ?_
  · obtain ⟨i, -, u⟩ := List.mem_flatMap.1 hp; exact ((h i).2 p u).live
  · obtain ⟨p, u⟩ := List.exists_mem_of_ne_nil _ (h 0).1
    exact ⟨p, List.mem_flatMap.2 ⟨0, List.mem_range.2 hK, u⟩, (h 0).2 p u⟩
theorem hot_sends (x : MoulinMajority.Num Fp) : x.oneHot.Flies := by rw [hot_eq]; exact (((join_facts _ _).1.bind _).1.bind _).1
theorem hotAfter_sends (s : ℕ → Fp) : (hotAfter s).Flies := ((join_facts _ _).1.bind _).1
theorem hots_done (s : ℕ → ℕ → ℕ → Fp) : ∃ hot, sideBySide (hotsDone K s) = done hot ∧ ∀ k < 2 * K, hot k = hotEnd (s (k / 2) (k % 2)) := by
  refine ⟨fun k => (rows K fun i => [hotEnd (s i 0), hotEnd (s i 1)]).getD k 0, ?_, fun k hk => ?_⟩
  · rw [← side_done, hotsDone, rows, rows, List.map_flatMap]; rfl
  · have := getD_parts (K := K) (n := 2) (i := k / 2) (u := k % 2) (f := fun i => [hotEnd (s i 0), hotEnd (s i 1)]) (fun _ _ => rfl) (by omega) (by omega) 0
    rw [Nat.div_add_mod] at this
    rw [rows]; beta_reduce; rw [this]
    rcases Nat.mod_two_eq_zero_or_one k with c | c <;> rw [c] <;> rfl
variable {kept e : ℕ → Fp} {p p' : ℕ → ℕ → Fp} {L L' : List (List (Fp × Fp))} {H H' : List (Program Fp (ℕ → Fp))}
theorem last_congr {b lt hot} (h : ∀ i < K, p i = p' i) : coinsLast K b p lt hot = coinsLast K b p' lt hot := by
  unfold coinsLast
  rw [all_congr fun k hk => masked_pairs (P' := []) (v' := coinTie b p' lt hot k) (fun _ _ => rfl) fun j _ => by
    cases j <;> simp only [coinTie, h (k / 2) (by omega)]]
theorem steps_coins {n'} (h : Steps pts ys m m₁ [testsOf n L] [testsOf n' L']) (h' : Steps pts ys m₁ m₂ [sideBySide H] [sideBySide H'])
    (f : ((testsOf n L).par (sideBySide H)).Flies) : Steps pts ys m m₂ [coinsAt e K p n L H] [coinsAt e K p n' L' H'] := (h.par h').bind f _
theorem steps_stage {T T' C C'} (h : Steps pts ys m m₁ [T] [T']) (h' : Steps pts ys m₁ m₂ [C] [C']) (f : C.Flies) :
    Steps pts ys m m₂ [stage kept K T C] [stage kept K T' C'] :=
  (h.par h').bind (flies_par (h.1 _ List.mem_cons_self) f.live (.inr f)) _
theorem stage_sends {T C} (l : T.Live) (f : C.Flies) : (stage kept K T C).Flies := ((flies_par l f.live (.inr f)).bind _).1
end Refine.MoulinMajorityFull.Batch
