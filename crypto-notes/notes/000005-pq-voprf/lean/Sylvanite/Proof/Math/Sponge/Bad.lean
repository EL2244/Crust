import Sylvanite.Proof.Math.Sponge.Inv
/-! A completed run of the ideal world ends in a `Full` state except with probability `N² / |C|`. -/
open ENNReal PMF
namespace Sylvanite.Sponge
open Privacy _root_.Sylvanite.Comp
variable {M R C α : Type}

theorem pr_mem_list [Fintype C] [Nonempty C] (l : List C) :
    Pr (uniformOfFintype C) (· ∈ l) ≤ (l.length : ℝ≥0∞) / Fintype.card C := by
  induction l with
  | nil => simp [Pr]
  | cons c l ih =>
    simp only [List.mem_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine (Pr_or _ _ _).trans ?_
    rw [add_comm (l.length : ℝ≥0∞), ENNReal.add_div]
    gcongr
    rw [Pr_eq_tsum, tsum_eq_single c] <;> simp +contextual

theorem pr_snd_mem_list [Fintype R] [Nonempty R] [Fintype C] [Nonempty C] (l : List C) :
    Pr (uniformOfFintype (R × C)) (·.2 ∈ l) ≤ (l.length : ℝ≥0∞) / Fintype.card C := by
  classical
  have : (uniformOfFintype (R × C)).map Prod.snd = uniformOfFintype C := by
    ext c
    rw [PMF.map_apply, ENNReal.tsum_prod', tsum_fintype]
    simp only [tsum_fintype, Finset.sum_ite_eq, Finset.mem_univ, if_true, uniformOfFintype_apply,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
    rw [ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [← Pr_map _ Prod.snd (· ∈ l), this]
  exact pr_mem_list l

variable (S : Sponge M R C) [DecidableEq M] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
  [DecidableEq R] [DecidableEq C] {l : ℕ}

/-- One step of the ideal world. -/
noncomputable abbrev step (l : ℕ) (q : PermQ (R × C) ⊕ M) (s : St M R C) :
    PMF (SumR (fun _ => R × C) (fun _ => R) q × St M R C) := (S.ideal l).step q s

theorem step_hash (m : M) (t : Tab R C) (L : Log M fun _ => R) :
    S.step l (.inr m) (t, L) = (ro (unif fun _ => R) m L).map fun o => (o.1, t, o.2) := rfl

theorem step_perm (q : PermQ (R × C)) (t : Tab R C) (L : Log M fun _ => R) :
    S.step l (.inl q) (t, L) =
      ((S.sim l q t).run (ro (unif fun _ => R)) L).map fun o => (o.1.1, o.1.2, o.2) := rfl

/-- The rate part of the answer at the end of the path `p`. -/
noncomputable def rate (p : List R) (L : Log M fun _ => R) : PMF (R × Log M fun _ => R) :=
  ((S.unpad p).elim (coin (uniformOfFintype R)) ask : Comp M (fun _ => R) R).run
    (ro (unif fun _ => R)) L

omit [Fintype C] [Nonempty C] [DecidableEq R] [DecidableEq C] in
theorem mem_rate {p L o} (ho : o ∈ (S.rate p L).support) :
    L.Le o.2 ∧ (∀ m, S.unpad p = some m → o.2.get m = some o.1) ∧
      ∀ m, (o.2.get m).isSome → (L.get m).isSome ∨ p = S.pad m := by
  unfold rate at ho
  cases e : S.unpad p with
  | none =>
    simp only [e, Option.elim, run_coin, mem_support_map_iff] at ho
    obtain ⟨_, -, rfl⟩ := ho
    exact ⟨.refl _, nofun, fun _ => .inl⟩
  | some m =>
    simp only [e, Option.elim, run_ask] at ho
    refine ⟨ro_le _ ho, fun _ e' => Option.some.inj e' ▸ ro_get _ ho, fun m' h => ?_⟩
    by_cases c : m' = m
    · exact .inr (c ▸ ((S.unpad_iff _ _).1 e).symm)
    · rcases mem_support_ro _ ho with ⟨-, e'⟩ | ⟨-, -, e'⟩ <;> rw [e'] at h
      · exact .inl h
      · exact .inl (by rwa [Log.get_cons_ne c] at h)

/-- The four forms of a call of the simulator. -/
theorem step_cases (q : PermQ (R × C)) (t : Tab R C) (L : Log M fun _ => R) :
    (∃ r, S.step l (.inl q) (t, L) = PMF.pure (r, t, L) ∧ ∀ x, q = .fwd x → (x, r) ∈ t.pairs) ∨
    (∃ x, q = .fwd x ∧ x ∉ t.pairs.map Prod.fst ∧ (∀ n ∈ t.nodes, n.cap = x.2 → l ≤ n.path.length) ∧
      S.step l (.inl q) (t, L) =
        (uniformOfFintype _).map fun y => (y, { t with pairs := (x, y) :: t.pairs }, L)) ∨
    (∃ y, q = .inv y ∧ y ∉ t.pairs.map Prod.snd ∧ S.step l (.inl q) (t, L) =
        (uniformOfFintype _).map fun x => (x, { t with pairs := (x, y) :: t.pairs }, L)) ∨
    ∃ x n, q = .fwd x ∧ x ∉ t.pairs.map Prod.fst ∧ n ∈ t.nodes ∧ n.cap = x.2 ∧
      S.step l (.inl q) (t, L) = (S.rate (n.path ++ [S.xor n.out x.1]) L).bind fun o =>
        (uniformOfFintype C).map fun c => ((o.1, c),
          ⟨(x, (o.1, c)) :: t.pairs, S.child n (x, (o.1, c)) :: t.nodes⟩, o.2) := by
  rw [step_perm]
  rcases q with x | y
  · cases e : t.pairs.lookup x with
    | some y =>
      refine .inl ⟨y, by simp [sim, e, PMF.pure_map], ?_⟩
      rintro _ ⟨⟩
      obtain ⟨l₁, l₂, h, -⟩ := List.lookup_eq_some_iff.1 e
      simp [h]
    | none =>
      have hx : x ∉ t.pairs.map Prod.fst := fun h => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
        simpa using List.lookup_eq_none_iff.1 e a ha
      cases e' : t.nodes.find? fun n => n.cap = x.2 ∧ n.path.length < l with
      | none =>
        refine .inr (.inl ⟨x, rfl, hx, by simpa using e', ?_⟩)
        simp only [sim, e, e']
        simp [PMF.map_comp, Function.comp_def]
      | some n =>
        refine .inr (.inr (.inr ⟨x, n, rfl, hx, List.mem_of_find?_eq_some e',
          by have := List.find?_some e'; exact (of_decide_eq_true this).1, ?_⟩))
        simp only [sim, e, e', run_bind, run_coin, pure_def, run_pure, PMF.map_bind, PMF.bind_map,
          Function.comp_def, PMF.pure_map, rate]
        rfl
  · cases e : t.pairs.find? (·.2 = y) with
    | some a => exact .inl ⟨a.1, by simp [sim, e, PMF.pure_map], nofun⟩
    | none =>
      refine .inr (.inr (.inl ⟨y, rfl, fun h => ?_, ?_⟩))
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
        simpa using List.find?_eq_none.1 e a ha
      simp [sim, e, PMF.map_comp, Function.comp_def]

/-- A call breaks the invariant only if its fresh capacity value is in use. -/
theorem step_bad (q : PermQ (R × C)) {s : St M R C} (h : S.Inv l s.1 s.2) :
    Pr (S.step l (.inl q) s) (fun o => ¬ S.Inv l o.2.1 o.2.2) ≤
      (2 * s.1.pairs.length + 1 : ℕ) / (Fintype.card C : ℝ≥0∞) := by
  obtain ⟨t, L⟩ := s
  rw [← S.length_caps]
  rcases S.step_cases q t L with ⟨r, e, -⟩ | ⟨x, -, hx, hn, e⟩ | ⟨y, -, hy, e⟩ |
    ⟨x, n, -, hx, hn, hc, e⟩ <;> rw [e]
  · rw [pr_eq_zero (by simpa using h)]; exact zero_le
  · rw [Pr_map]
    refine (Pr_mono _ fun y _ => mt' fun hy => h.free hx (fun m => ?_) hn).trans (pr_snd_mem_list _)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
    exact hy (mem_caps_out ha)
  · rw [Pr_map]
    refine (Pr_mono _ fun x _ => mt' fun hx => h.free (fun m => ?_) hy
      fun n hn c => (hx (c ▸ h.capIn n hn)).elim).trans (pr_snd_mem_list _)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
    exact hx (mem_caps_in ha)
  · refine Pr_bind_le _ _ _ fun o ho => ?_
    rw [Pr_map]
    exact (Pr_mono _ fun c _ => mt' fun hy => h.node (y := (o.1, c)) hx hn hc hy (S.mem_rate ho).1
      (S.mem_rate ho).2.1).trans (pr_mem_list _)
where mt' {a b : Prop} (h : ¬ a → b) : ¬ b → a := fun nb => Classical.byContradiction fun na => nb (h na)

/-- Every message in the oracle's table is still to be walked or has its node. -/
def Pending (ms : List M) (s : St M R C) : Prop :=
  ∀ m, (s.2.get m).isSome → m ∈ ms ∨ S.Seen s.1 m

theorem step_grow {q : PermQ (R × C)} {s : St M R C} {o} (ho : o ∈ (S.step l (.inl q) s).support) :
    s.1.nodes ⊆ o.2.1.nodes ∧ o.2.1.pairs.length ≤ s.1.pairs.length + 1 ∧
      (∀ x, q = .fwd x → (x, o.1) ∈ o.2.1.pairs) ∧ ∀ ms, S.Pending ms s → S.Pending ms o.2 := by
  obtain ⟨t, L⟩ := s
  rcases S.step_cases q t L with ⟨r, e, h⟩ | ⟨x, rfl, -, -, e⟩ | ⟨y, rfl, -, e⟩ |
    ⟨x, n, rfl, -, -, -, e⟩ <;> rw [e] at ho
  · obtain rfl := (mem_support_pure_iff _ _).1 ho
    exact ⟨List.Subset.refl _, Nat.le_succ _, h, fun _ => id⟩
  · obtain ⟨y, -, rfl⟩ := (mem_support_map_iff _ _ _).1 ho
    exact ⟨List.Subset.refl _, le_rfl, by rintro _ ⟨⟩; exact List.mem_cons_self, fun _ => id⟩
  · obtain ⟨x, -, rfl⟩ := (mem_support_map_iff _ _ _).1 ho
    exact ⟨List.Subset.refl _, le_rfl, nofun, fun _ => id⟩
  · obtain ⟨a, ha, ho⟩ := (mem_support_bind_iff _ _ _).1 ho
    obtain ⟨c, -, rfl⟩ := (mem_support_map_iff _ _ _).1 ho
    refine ⟨List.subset_cons_self _ _, le_rfl, by rintro _ ⟨⟩; exact List.mem_cons_self,
      fun ms h m hm => ?_⟩
    rcases (S.mem_rate ha).2.2 m hm with hm | hm
    · exact (h m hm).imp_right fun ⟨n, hn, p⟩ => ⟨n, List.mem_cons_of_mem _ hn, p⟩
    · exact .inr ⟨_, List.mem_cons_self, hm⟩

theorem step_hash_mem {m : M} {s : St M R C} {o} (ho : o ∈ (S.step l (.inr m) s).support) :
    o.2.1 = s.1 ∧ s.2.Le o.2.2 ∧ ∀ ms, S.Pending ms s → S.Pending (m :: ms) o.2 := by
  obtain ⟨t, L⟩ := s
  obtain ⟨a, ha, rfl⟩ := (mem_support_map_iff _ _ _).1 (S.step_hash m t L ▸ ho)
  refine ⟨rfl, ro_le _ ha, fun ms h m' hm => ?_⟩
  by_cases c : m' = m
  · exact .inl (c ▸ List.mem_cons_self)
  · refine (h m' ?_).imp_left (List.mem_cons_of_mem _)
    rcases mem_support_ro _ ha with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp only [e] at hm
    · exact hm
    · rwa [Log.get_cons_ne c] at hm

/-- `K` holds at the end of every run along which the invariant holds. -/
def Wp (l : ℕ) (K : α → St M R C → Prop) : Prog M R C α → St M R C → Prop
  | .pure a, s => K a s
  | .query q k, s => ∀ o ∈ (S.step l q s).support, S.Inv l o.2.1 o.2.2 → Wp l K (k o.1) o.2
  | .sample _ k, s => ∀ b, Wp l K (k b) s

theorem wp_bind {β} {K : β → St M R C → Prop} {c : Prog M R C α} {f : α → Prog M R C β} {s}
    (h : S.Wp l (fun a s => S.Wp l K (f a) s) c s) : S.Wp l K (c.bind f) s := by
  induction c generalizing s with
  | pure a => exact h
  | query q k ih => exact fun o ho hi => ih _ (h o ho hi)
  | sample p k ih => exact fun b => ih _ (h b)

/-- Counts the calls of the simulator. -/
abbrev permCalls : PermQ (R × C) ⊕ M → ℕ := Sum.elim (fun _ => 1) fun _ => 0

theorem wp_hazard {K : α → St M R C → Prop} {c : Prog M R C α} {N : ℕ} (hc : c.Cost permCalls N)
    {s : St M R C} {n : ℕ} (hi : S.Inv l s.1 s.2) (hn : s.1.pairs.length ≤ n) (hw : S.Wp l K c s) :
    Pr (Comp.run (S.step l) c s) (fun o => ¬ K o.1 o.2) ≤
      (N * (2 * n + N) : ℕ) / (Fintype.card C : ℝ≥0∞) := by
  classical
  induction hc generalizing s n with
  | pure a N => rw [pr_eq_zero (by simpa [Wp] using hw)]; exact zero_le
  | query q k N _ ih =>
    rw [run_query]
    rcases q with q | m
    · have b := S.step_bad q hi
      rw [pr_eq_ex] at b
      rw [pr_bind_ex]
      refine ((ex_le_add _ (c := (N * (2 * (n + 1) + N) : ℕ) / (Fintype.card C : ℝ≥0∞))
        fun o ho => ?_).trans (add_le_add b le_rfl)).trans ?_
      · split_ifs with e
        · rw [zero_add]; exact ih _ e ((S.step_grow ho).2.1.trans (by omega)) (hw o ho e)
        · exact (Pr_le_one _ _).trans le_self_add
      · rw [← ENNReal.add_div, ← Nat.cast_add]
        gcongr
        simp only [Sum.elim_inl]; nlinarith
    · refine Pr_bind_le _ _ _ fun o ho => ?_
      obtain ⟨e, hL, -⟩ := S.step_hash_mem ho
      have := (e ▸ hi.mono hL : S.Inv l o.2.1 o.2.2)
      simpa using ih _ this (e ▸ hn) (hw o ho this)
  | sample p k N _ ih => exact Pr_bind_le _ _ _ fun b _ => ih b hi hn (hw b)

theorem wp_walk {K : R × C → St M R C → Prop} {ms : List M} (p : List R) {s : St M R C}
    {n : Node R C} (hi : S.Inv l s.1 s.2) (hp : S.Pending ms s) (hn : n ∈ s.1.nodes)
    (hl : n.path.length + p.length ≤ l)
    (hK : ∀ r s', S.Inv l s'.1 s'.2 → S.Pending ms s' → (∃ n' ∈ s'.1.nodes, n'.path = n.path ++ p) →
      K r s') : S.Wp l K (S.walk p (n.out, n.cap)) s := by
  induction p generalizing s n with
  | nil => exact hK _ _ hi hp ⟨n, hn, by simp⟩
  | cons b p ih =>
    intro o ho hi'
    obtain ⟨h₁, -, h₂, h₃⟩ := S.step_grow ho
    exact ih hi' (h₃ _ hp) (hi'.closed _ (h₂ _ rfl) n (h₁ hn) rfl (by simp at hl; omega))
      (by simp at hl ⊢; omega) fun r s' a b c =>
      hK r s' a b (by simpa [S.xor_xor] using c)

theorem wp_walkAll (ms : List M) {s : St M R C} (hi : S.Inv l s.1 s.2) (hp : S.Pending ms s)
    (hl : ∀ m ∈ ms, (S.pad m).length ≤ l) : S.Wp l (fun _ => S.Full) (S.walkAll ms) s := by
  induction ms generalizing s with
  | nil => exact hi.full fun m hm => (hp m hm).resolve_left nofun
  | cons m ms ih =>
    refine S.wp_bind (S.wp_walk _ hi hp hi.root (by simpa using hl m List.mem_cons_self)
      fun _ s' hi' hp' hm => ih hi' (fun m' h' => ?_) fun m h => hl m (List.mem_cons_of_mem _ h))
    rcases hp' m' h' with h | h
    · rcases List.mem_cons.1 h with rfl | h
      exacts [.inr hm, .inl h]
    · exact .inr h

theorem wp_hat (c : Prog M R C α) (ms : List M) {s : St M R C} (hi : S.Inv l s.1 s.2)
    (hp : S.Pending ms s) (hc : c.Cost (S.long l) 0) (hl : ∀ m ∈ ms, (S.pad m).length ≤ l) :
    S.Wp l (fun _ => S.Full) (S.hat c ms) s := by
  induction c generalizing ms s with
  | pure a => exact S.wp_bind (S.wp_walkAll ms hi hp hl)
  | query q k ih =>
    have ⟨a, e⟩ := hc.of_query
    have e := fun r => (e r).mono (Nat.sub_le ..)
    rcases q with q | m
    · exact fun o ho hi' => ih _ _ hi' ((S.step_grow ho).2.2.2 _ hp) (e _) hl
    · exact fun o ho hi' => ih _ _ hi' ((S.step_hash_mem ho).2.2 _ hp) (e _)
        (List.forall_mem_cons.2 ⟨by simpa [long] using a, hl⟩)
  | sample p k ih => exact fun b => ih b _ hi hp (hc.of_sample b) hl

section
omit [DecidableEq M] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] [DecidableEq R] [DecidableEq C]

theorem cost_walk (p : List R) (s : R × C) : (S.walk p s).Cost permCalls p.length := by
  induction p generalizing s with
  | nil => exact .pure _ _
  | cons b p ih => exact .query' ih (by simp [add_comm])

theorem cost_walkAll (ms : List M) :
    (S.walkAll ms).Cost permCalls (ms.map fun m => (S.pad m).length).sum := by
  induction ms with
  | nil => exact .pure _ _
  | cons m ms ih => exact (S.cost_walk _ _).bind fun _ => ih

theorem cost_hat {c : Prog M R C α} {N : ℕ} (hc : c.Cost S.calls N) (ms : List M) :
    (S.hat c ms).Cost permCalls (N + (ms.map fun m => (S.pad m).length).sum) := by
  induction hc generalizing ms with
  | pure a N => exact ((S.cost_walkAll ms).bind (m := 0) fun _ => .pure _ _).mono (by omega)
  | query q k N _ ih =>
    rcases q with q | m
    · exact .query' (fun r => ih r ms) (by simp [calls, add_assoc])
    · exact .query' (fun r => ih r (m :: ms)) (by simp [calls]; omega)
  | sample p k N _ ih => exact .sample _ _ _ fun b => ih b ms
end

theorem badGoal : S.BadGoal l := fun _ c N hc hl => by
  have := S.wp_hazard (S.cost_hat hc []) (s := (S.start, [])) (n := 0) S.inv_start le_rfl
    (S.wp_hat c [] S.inv_start nofun hl nofun)
  refine this.trans_eq ?_
  simp [sq]

end Sylvanite.Sponge
