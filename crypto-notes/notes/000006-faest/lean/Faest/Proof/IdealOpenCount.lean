import Faest.Proof.IdealOpenAdv
import Faest.Proof.IdealTreeSized
/-! Counting the hidden keys that the expansion of an opening tests. -/
namespace Faest.Ideal.Tree.Open
open Prog hiding pure bind
open Ctx SimBad
variable {C : Ctx} {α : Type} {κ : Nat}

abbrev flat (cs : List (Chal κ)) : List Block := cs.flatMap (·.ins)

theorem chosen_split {t a v : Tab κ 128} (h : ∀ e ∈ t, e ∈ a ∨ e ∈ v) (cs) : chosen t cs ≤ chosen a cs + chosen v cs := by
  unfold chosen
  rw [← lsum_add]
  refine lsum_mono fun c _ => ?_
  rw [← lsum_add]
  refine lsum_mono fun k _ => Rat.le_trans (ind_mono ?_) (ind_or_le _ _)
  rintro ⟨e, he, h'⟩
  exact (h e he).imp (fun x => ⟨e, x, h'⟩) fun x => ⟨e, x, h'⟩

theorem chosen_append (t : Tab κ 128) (cs cs') : chosen t (cs ++ cs') = chosen t cs + chosen t cs' := lsum_append _ _ _

theorem chosen_fwd {v : Tab κ 128} (h : ∀ e ∈ v, e.fwd = true) (cs) :
    chosen v cs ≤ lsum v fun e => lsum cs fun c => ind (e.x ∈ c.ins) := by
  rw [lsum_comm]
  refine lsum_mono fun c _ => Rat.le_trans
    (lsum_ind_le_length (s := (v.filter fun e => decide (e.x ∈ c.ins)).map (·.k)) Enum.nodup ?_) ?_
  · rintro k - ⟨e, he, rfl, h'⟩
    rw [ite_eq_left (h e he)] at h'
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨he, by simpa using h'⟩)
  · rw [List.length_map, ← List.countP_eq_length_filter, ← lsum_ind_eq_countP]
    simp only [decide_eq_true_eq, Rat.le_refl]

theorem sum_mem_le (cs : List (Chal κ)) (x : Block) :
    (lsum cs fun c => ind (x ∈ c.ins)) ≤ lsum (flat cs) fun y => ind (y = x) := by
  rw [flat, lsum_flatMap]
  refine lsum_mono fun c _ => Rat.le_trans (ind_mono fun h => ⟨x, h, rfl⟩) (ind_exists_le _ _)

theorem lazyE_tab {n} (c : CipherQ κ n) (t) : All (fun r => r.2 = t ∨ r.2 = mk c r.1 :: t) (lazyE c t) := by
  unfold lazyE
  split
  · exact .inl rfl
  · exact all_bind.2 (all_of_forall (fun _ => .inr rfl) _)

variable {H : HFun C} {D : Draw}

theorem world_viaE {Q} {P : Prog (PSig C) α} (h : Runs Q P) (iv s t cs) :
    All (fun r => ∃ l u, Q r.1 l ∧ r.2 = (s, u ++ t, cs) ∧
      (u.reverse.map fun e => (e.fwd, e.k, e.x)).Sublist (l.map fun q => (true, q.1, ivAdd iv q.2.1 q.2.2)))
      ((P.lift (S := PSig C) (viaE iv)).simulate (world (treeH C H) D) (s, t, cs)) := by
  induction P generalizing Q t with
  | pure a => exact ⟨[], [], h, rfl, .refl _⟩
  | unif n k ih => exact fun i => ih i (h i) t
  | query q k ih =>
    refine all_bind.2 (all_bind.2 ((lazyE_tab _ t).mono fun r hr => (ih r.1 (h r.1) r.2).mono ?_))
    rintro x ⟨l, u, h1, h2, h3⟩
    rcases hr with e | e
    · exact ⟨q :: l, u, h1, e ▸ h2, h3.cons _⟩
    · exact ⟨q :: l, u ++ [mk ⟨true, q.1, ivAdd iv q.2.1 q.2.2⟩ r.1], h1, by rw [h2, e]; simp,
        by simpa [mk] using h3⟩

theorem world_ro (q s t cs) : world (treeH C H) D (.inl (.ro q)) (s, t, cs) =
    (eagerRO (enc4 C) H q s).bind fun r => .pure (r.1, (r.2, t, cs)) := by
  simp only [world, call, treeH, pi_simulate_embed, pi_embed_empty, bind_assoc', pure_bind', List.nil_append]

theorem world_viaRO (p : Prog C.O α) (s t cs) :
    (p.lift (S := C.O) viaRO).simulate (world (treeH C H) D) (s, t, cs) =
      (eager C H p s).bind fun r => .pure (r.1, (r.2, t, cs)) := by
  induction p generalizing s with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i s)
  | query q k ih =>
    show (world (treeH C H) D (.inl (.ro q)) (s, t, cs)).bind _ = ((eagerRO (enc4 C) H q s).bind _).bind _
    rw [world_ro, bind_assoc', bind_assoc']
    exact congrArg _ (funext fun r => ih r.1 r.2)

/-- The entries that an expansion adds to the table. -/
def Added (δ : C.Chal) (iv : Block) (u : Tab C.P.lam 128) : Prop :=
  (u.reverse.map (·.x)).Sublist (pts iv (offs C)) ∧ ∃ KL KS : Nat → List C.Key,
    (∀ i < C.P.tau, (KL i).length = C.P.N i ∧ (KS i).length = C.P.N i ∧ (C.P.em = true → KS i = KL i)) ∧
    ∀ e ∈ u, e.fwd = true ∧ ∃ q, Kind δ KL KS q ∧ e.k = q.1 ∧ e.x = ivAdd iv q.2.1 q.2.2

theorem world_after (hP : ParamsOK C.P) (mu δ o) {s} (hs : Inv C H s) (t cs) :
    All (fun r => Inv C H r.2.1 ∧ ∃ u, r.2.2 = (u ++ t, cs) ∧ Added δ ((H (o.ivpre, mu)).setWidth 128) u)
      ((after mu δ o).simulate (world (treeH C H) D) (s, t, cs)) := by
  obtain ⟨c', hc, e⟩ := Link.hash_eager hs o.ivpre mu
  simp only [after, simulate_bind, world_viaRO, eager, e, pure_bind', bind_assoc', simulate_pure]
  refine (Link.all_eager hc _).bind fun r hr => (world_viaE (runs_expand hP _ _ _) _ _ _ _).bind ?_
  rintro x ⟨l, u, ⟨KL, KS, h1, h2⟩, h3, h4⟩
  refine ⟨by show Inv C H x.2.1; rw [h3]; exact hr, u, by show x.2.2 = _; rw [h3], ?_, KL, KS, h1, fun e he => ?_⟩
  · have := (h4.map (·.2.2)).trans (by simpa [Function.comp_def] using h2.1.map fun tj => ivAdd _ tj.1 tj.2)
    simpa [pts, Function.comp_def] using this
  · obtain ⟨q, hq, e'⟩ := List.mem_map.1 (h4.subset (List.mem_map_of_mem (List.mem_reverse.2 he)))
    simp only [Prod.mk.injEq] at e'
    exact ⟨e'.1.symm, q, h2.2 q hq, e'.2.1.symm, e'.2.2.symm⟩

theorem lsum_range_ge (D n : Nat) (x : Rat) :
    (lsum (List.range (D + n)) fun h => if h < D then 0 else x) = n * x := by
  induction n with
  | zero =>
    rw [Nat.add_zero, lsum_congr (g := fun _ => 0) fun h hh => ite_eq_left (List.mem_range.1 hh), lsum_zero]; simp
  | succ n ih =>
    rw [← Nat.add_assoc, List.range_succ, lsum_append, ih, Rat.natCast_add]
    simp only [lsum_cons, lsum_nil, ite_eq_right (Nat.not_lt.2 (Nat.le_add_right D n))]; grind

theorem lsum_cast (l : List Nat) (f : Nat → Nat) : (lsum l fun i => (f i : Rat)) = ((l.map f).sum : Nat) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Within one call, only the keys of leaves and seeds meet the inputs of a hidden key. -/
theorem same_call (hP : ParamsOK C.P) {δ iv u} (hu : Added δ iv u) {cs : List (Chal C.P.lam)}
    (hc : (cs.map (·.ins)).reverse = (items C δ).map fun it => pts iv (C.levelSet it.1 it.2)) :
    chosen u cs ≤ (if C.P.em then 1 else 2) * C.P.L := by
  obtain ⟨-, KL, KS, hK, hu⟩ := hu
  have hL := hP.L_lt
  let F (xs : List Block) := lsum Enum.elems fun k => ind (∃ e ∈ u, e.k = k ∧ e.x ∈ xs)
  have e1 : chosen u cs = lsum (items C δ) fun it => F (pts iv (C.levelSet it.1 it.2)) := by
    rw [← lsum_map (items C δ) _ F, ← hc, lsum_perm (List.reverse_perm _), lsum_map]
    refine lsum_congr fun c _ => lsum_congr fun k _ => ind_congr (exists_congr fun e => and_congr_right fun he => ?_)
    rw [ite_eq_left (hu e he).1]
  have key (h a) (hh : h < C.nh) (ha : a ∈ C.level h δ) (s : List C.Key)
      (hs : ∀ q, Kind δ KL KS q → q.2 ∈ C.levelSet h a → q.1 ∈ s) : F (pts iv (C.levelSet h a)) ≤ s.length := by
    refine lsum_ind_le_length Enum.nodup ?_
    rintro k - ⟨e, he, rfl, hx⟩
    obtain ⟨-, q, hq, e1, e2⟩ := hu e he
    obtain ⟨tj, h1, h2⟩ := List.mem_map.1 hx
    have lt := allSets_lt hP δ tj (List.mem_flatMap.2 ⟨(h, a), List.mem_flatMap.2
      ⟨h, List.mem_range.2 hh, List.mem_map_of_mem ha⟩, h1⟩)
    have := pi_ivAdd_inj iv lt.1 lt.2 (by rcases hq.2 with x | ⟨i, _, x, _⟩ | ⟨i, _, x, _⟩ <;> omega) hq.1 (h2.trans e2)
    rw [e1]; exact hs q hq (by rw [show q.2 = tj from (Prod.ext this.1 this.2).symm]; exact h1)
  rw [e1, items, lsum_flatMap]
  refine Rat.le_trans (lsum_mono (g := fun h => if h < C.D then 0 else (C.P.L : Rat)) fun h hh => ?_) ?_
  · have hh := List.mem_range.1 hh
    rw [lsum_map]
    split
    · rename_i hD
      refine Rat.le_trans (lsum_mono (g := fun _ => 0) fun a ha => key h a hh ha [] fun q hq hm => ?_) (by simp [lsum_zero])
      have := (mem_level_lt hD).1 ha
      simp only [levelSet, ite_eq_left hD, List.mem_append, mem_prgSet] at hm
      have t : q.2.1 = a ∨ q.2.1 = 2 ^ 31 - 1 := hm.imp (·.1) fun x => by
        split at x
        · exact (mem_prgSet.1 x).1
        · cases x
      rcases hq.2 with x | ⟨i, _, x, _⟩ | ⟨i, _, x, _⟩
      · rcases t with t | t
        · rw [t, this.2.1] at x; cases x.2
        · omega
      all_goals omega
    · rename_i hD
      rw [← Params.sum_N hP, ← lsum_cast, level, ite_eq_right hD]
      refine lsum_mono fun a ha => ?_
      have ha' := List.mem_range.1 ha
      have ha2 := (mem_level_ge (δ := δ) hD).2 ha'
      by_cases h2 : h > C.D
      · rw [← (hK a ha').2.1]
        refine key h a hh ha2 _ fun q hq hm => ?_
        simp only [levelSet, ite_eq_right hD, ite_eq_left h2, mem_prgSet] at hm
        rcases hq.2 with x | ⟨i, _, x, _⟩ | ⟨i, _, x, y⟩
        · omega
        · omega
        · rwa [show a = i by omega]
      · rw [← (hK a ha').1]
        refine key h a hh ha2 _ fun q hq hm => ?_
        simp only [levelSet, ite_eq_right hD, ite_eq_right h2] at hm
        have L2 := Params.L_ge hP; have := hP.tau_ge
        split at hm
        · rename_i em
          simp only [List.mem_append, mem_prgSet] at hm
          rcases hq.2 with x | ⟨i, _, x, y⟩ | ⟨i, _, x, y⟩
          · omega
          · rwa [show a = i by omega]
          · rwa [← (hK a ha').2.2 em, show a = i by omega]
        · simp only [mem_prgSet] at hm
          rcases hq.2 with x | ⟨i, _, x, y⟩ | ⟨i, _, x, y⟩
          · omega
          · rwa [show a = i by omega]
          · omega
  · rw [nh, lsum_range_ge]
    split <;> exact Rat.le_refl

end Faest.Ideal.Tree.Open
