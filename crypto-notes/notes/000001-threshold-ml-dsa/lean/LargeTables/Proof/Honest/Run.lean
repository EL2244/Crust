import LargeTables.Proof.Honest.Walk

/-! # An honest batch passes -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
open scoped ENNReal
namespace Setting
variable {G : Setting} {C' : Finset G.H} {X : G.Profile}
theorem mean_meets (ρ : G.Rg) : mean (unif (G.Dg × G.Coins)) (fun a => ind (Meets (G.kind ρ).node (a.2 ρ).2)) ≤ 15 / residues (G.Λ ρ) := by
  rw [mean_unif_prod]
  refine mean_le _ fun _ _ => ?_
  let φ : G.Coins →+ G.Λ ρ := (AddMonoidHom.snd _ _).comp (Pi.evalAddMonoidHom _ ρ)
  have e := Proof.Check.unif_map_onto φ fun z => ⟨Pi.single ρ (0, z), by simp [φ]⟩
  have := Proof.Check.mean_residue_mem ((fun m => IsLocalRing.residue (G.Λ ρ) ((G.kind ρ).node m)) '' (range 15 : Finset ℕ)) 15
    ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard, card_range]))
  rw [← e, mean_map] at this
  refine le_trans (mean_ind_mono _ fun c _ ⟨m, hm, h⟩ => ?_) this
  rw [Proof.Check.isUnit_sub_iff, not_not] at h
  exact ⟨m, by simpa using hm, h.symm⟩
theorem mean_meets_any (P : G.Program) (E : G.Rg → Prop) : mean (unif (G.Dg × G.Coins))
    (fun a => ind (∃ ρ ∈ P.rings, E ρ ∧ Meets (G.kind ρ).node (a.2 ρ).2)) ≤ .ofReal (15 * P.load) := by
  refine (mean_ind_exists_le ..).trans ?_
  rw [Program.load, mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine sum_le_sum fun ρ _ => ((mean_ind_mono _ fun _ _ h => h.2).trans (mean_meets ρ)).trans_eq ?_
  rw [mul_one_div, ENNReal.ofReal_div_of_pos (by exact_mod_cast Proof.Check.residues_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

/-- No call of the chain from this reply on was made. -/
def Fresh (T : Tab (Hash.Ans G)) (n : ℕ) : Prop := ∀ r, n ≤ r → ∀ g e, T (.chain r g e) = none
/-- The results of all holders. -/
abbrev results : Prog G.Call (Call.Ans G) (G.H → Option (G.Dg × G.Outs)) := all fun j => call (R := Call.Ans G) (Call.result j 1)
namespace Fixed
variable {F : G.Fixed} {M : G.Moving}
/-- The chance that a holder has no result after i more rounds. -/
def fails (C' : Finset G.H) (X : G.Profile) (F : G.Fixed) (i : ℕ) (m : G.H → G.Sent) (s : G.State) : ℝ≥0∞ :=
  mean (lawWith (host C' X) (rounds F.P F.B F.c 1 i m >>= fun _ => results) s) fun r => ind (¬ ∀ j, r.1 j ≠ none)
theorem fails_le_one (i m s) : fails C' X F i m s ≤ 1 := mean_ind_le_one ..
theorem fails_succ (i : ℕ) (s : G.State) : fails C' X F (i + 1) (F.msgs M) s = mean (lawWith (host C' X) (F.round M) s) fun r => fails C' X F i r.1 r.2 := by
  simp only [fails, rounds, mean_lawWith_seq]; rfl
theorem fails_zero {s : G.State} (h : ∀ j, ∃ L, s.1.parties.runs j 1 = .passed L) (m) : fails C' X F 0 m s = 0 := by
  simp only [fails, rounds, mean_lawWith_seq, mean_lawWith_pure]
  refine (mean_ind_eq_zero ..).2 fun r hr => not_not.2 (all_inv (Q := fun u => u = s) (pre := fun _ _ => True) (post := fun _ b _ => b ≠ none) ?_ rfl
    (fun _ => trivial) r hr).2
  rintro j u rfl - r hr
  obtain ⟨L, e⟩ := h j
  simp only [lawWith_call, host, under, engine, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
  subst hr
  exact ⟨rfl, by simp [Parties.result, e], fun _ _ => ⟨id, fun _ => id⟩⟩
/-- A round in which each party moves to its state in M'. -/
theorem moved {s : G.State} (hs : At C' F M s.1) {N : G.H → G.Live → Prop}
    (hT : ∀ j, ∀ p ∈ (lawWith (ro (Hash.law G)) (F.take M j) s.2).support, p.2 = s.2 ∧ ∃ L, p.1 = some L ∧ N j L) {I : G.Moving → Prop}
    (hN : ∀ L : G.H → G.Live, (∀ j, N j (L j)) → ∃ M', I M' ∧ M'.taken ≠ F.levels + 4 ∧ ∀ j, L j = F.live M' j) :
    ∀ r ∈ (lawWith (host C' X) (F.round M) s).support, r.2.2 = s.2 ∧ ∃ M', I M' ∧ At C' F M' r.2.1 ∧ r.1 = F.msgs M' := by
  intro r hr
  obtain ⟨⟨e, t⟩, h⟩ := round_support hs hT r hr
  choose L hL e' using h
  obtain ⟨M', i, ne, eL⟩ := hN L hL
  have e'' (j) : (r.1 j, r.2.1.parties.runs j 1) = (F.msgs M' j, .live (F.live M' j)) := by rw [e' j, eL j]; exact if_neg ne
  exact ⟨e, M', i, ⟨t, fun j => congrArg Prod.snd (e'' j)⟩, funext fun j => congrArg Prod.fst (e'' j)⟩
/-- A round with one call of the hash. -/
theorem hashed [Nonempty G.H] {s : G.State} (hs : At C' F M s.1) {z : G.Hash} {bad : Hash.Ans G z → Prop} {N : Hash.Ans G z → G.Moving}
    (hT : ∀ j, F.take M j = (fun a => if bad a then none else some (F.live (N a) j)) <$> call z) (ne : ∀ a, (N a).taken ≠ F.levels + 4) {i : ℕ} {x δ : ℝ≥0∞}
    (hδ : mean (ro (Hash.law G) z s.2) (fun a => ind (bad a.1)) ≤ δ)
    (ih : ∀ a (u : G.State), u.2 = update s.2 z (some a) → At C' F (N a) u.1 → fails C' X F i (F.msgs (N a)) u ≤ x) :
    fails C' X F (i + 1) (F.msgs M) s ≤ x + δ := by
  rw [fails_succ, round_first hs hT]
  refine le_trans (mean_mono _ fun a ha => ?_) ((mean_add _ (fun _ => x) fun a => ind (bad a.1)).trans_le (add_le_add (mean_const ..).le hδ))
  by_cases b : bad a.1
  · exact (mean_le_one _ fun _ => fails_le_one ..).trans (by rw [ind_pos b]; exact le_add_self)
  refine (mean_le _ fun r hr => ?_).trans le_self_add
  have e := (mem_ro _ ha).1
  obtain ⟨e1, M', rfl, h1, h2⟩ := moved (s := (s.1, a.2)) hs (N := fun j L => L = F.live (N a.1) j) (I := (· = N a.1)) (fun j p hp => by
    rw [hT, mem_lawWith_map, lawWith_call, ro_some _ (v := a.1) (by rw [e]; simp)] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
    exact ⟨rfl, _, if_neg b, rfl⟩) (fun L h => ⟨_, rfl, ne _, h⟩) r hr
  rw [h2]; exact ih _ _ (e1.trans e) h1
theorem hashed' [Nonempty G.H] {s : G.State} (hs : At C' F M s.1) {z : G.Hash} {N : Hash.Ans G z → G.Moving}
    (hT : ∀ j, F.take M j = (fun a => some (F.live (N a) j)) <$> call z) (ne : ∀ a, (N a).taken ≠ F.levels + 4) {i : ℕ} {x : ℝ≥0∞}
    (ih : ∀ a (u : G.State), u.2 = update s.2 z (some a) → At C' F (N a) u.1 → fails C' X F i (F.msgs (N a)) u ≤ x) :
    fails C' X F (i + 1) (F.msgs M) s ≤ x := by
  simpa using hashed (bad := fun _ => False) (δ := 0) hs (by simpa using hT) ne (by simp) ih
theorem Fresh.chain {T : Tab (Hash.Ans G)} (h : Fresh T M.seen.length) (e a e' a') :
    Fresh (update T (.chain M.seen.length M.now e) (some a)) (chained M e' a').seen.length := fun r hr g e => by
  have : M.seen.length < r := by simpa [chained] using hr
  rw [update_of_ne (by intro c; injection c; omega)]; exact h r this.le ..
theorem fails_le (ok : F.Ok) (i : ℕ) : ∀ (M : G.Moving) (s : G.State), M.taken + (i + 1) = F.levels + 4 → F.Inv M → At C' F M s.1 → Fresh s.2 M.seen.length →
    fails C' X F (i + 1) (F.msgs M) s ≤ (min (F.levels - M.taken) F.P.height : ℕ) * .ofReal (15 * F.P.load) := by
  haveI : Nonempty G.H := Fintype.card_pos_iff.1 (by have := ok.ok.holders; omega)
  have e : F.levels = F.P.depth + 1 + F.P.height := rfl
  induction i with
  | zero =>
    intro M s hM h hs _
    rw [fails_succ]
    refine (mean_le _ fun r hr => (fails_zero (fun j => ?_) _).le).trans zero_le
    obtain ⟨L, rfl, e'⟩ := (round_support hs (N := fun j L => L = F.live { M with taken := M.taken + 1 } j) (fun j p hp => by
      rw [take_last ok h (by omega), mem_lawWith_pure] at hp; subst hp; exact ⟨rfl, _, rfl, rfl⟩) r hr).2 j
    exact ⟨_, (congrArg Prod.snd e').trans (congrArg Prod.snd (if_pos hM))⟩
  | succ i ih =>
    intro M s hM h hs fr
    have same {M' : G.Moving} (hM' : M'.taken = M.taken + 1) (c : M.taken ≤ F.P.depth ∨ F.levels ≤ M.taken) (h' : F.Inv M') {u : G.State} (a : At C' F M' u.1)
        (fr : Fresh u.2 M'.seen.length) : fails C' X F (i + 1) (F.msgs M') u ≤ (min (F.levels - M.taken) F.P.height : ℕ) * .ofReal (15 * F.P.load) :=
      (ih M' u (by omega) h' a fr).trans_eq (by congr 2; omega)
    rcases lt_trichotomy M.taken F.P.depth with c | c | c
    · rw [fails_succ]
      refine mean_le _ fun r hr => ?_
      obtain ⟨e1, M', ⟨n, rfl⟩, h1, h2⟩ := moved hs (N := fun j L => ∃ n, L = F.live { M with taken := M.taken + 1, slices := F.next M, note := fun _ => n } j)
        (I := fun M' => ∃ n, M' = { M with taken := M.taken + 1, slices := F.next M, note := n }) (fun j p hp => by
          rw [take_slices ok c, mem_lawWith_map] at hp
          obtain ⟨x, hx, rfl⟩ := hp
          refine ⟨?_, _, rfl, _, rfl⟩
          split_ifs at hx
          exacts [(mem_lawWith_sample.1 hx).2, congrArg Prod.snd (mem_lawWith_pure.1 hx)])
        (fun L hL => by choose n hn using hL; exact ⟨_, ⟨n, rfl⟩, by simp only; omega, hn⟩) r hr
      rw [h2]; exact same rfl (.inl c.le) (h.slices ok c n) h1 (e1 ▸ fr)
    · exact hashed' hs (take_notes ok c) (fun _ => by simp only [chained]; omega) fun a u e1 h1 =>
        same rfl (.inl c.le) (h.notes ok c _ a) h1 (e1 ▸ Fresh.chain fr _ _ _ _)
    rcases lt_trichotomy M.taken F.levels with d | d | d
    · refine (hashed (z := .chain M.seen.length M.now (.level (levelSum F M))) (N := chained M (.level (levelSum F M)))
        (bad := fun a : G.Dg × G.Coins => ∃ ρ ∈ F.P.rings, M.seen.length ≤ (F.P.blocks ρ).length ∧ Meets (G.kind ρ).node (a.2 ρ).2) (x := (min (F.levels - (M.taken + 1)) F.P.height : ℕ) * .ofReal (15 * F.P.load)) hs (fun j => by convert take_level ok c d j)
        (fun _ => by simp only [chained]; omega) (δ := .ofReal (15 * F.P.load)) ?_ fun a u e1 h1 =>
        ih _ u (by simp only [chained]; omega) (h.level ok c d a) h1 (e1 ▸ Fresh.chain fr _ _ _ _)).trans_eq ?_
      · rw [ro_none _ (fr _ le_rfl _ _), mean_map]; exact mean_meets_any F.P fun ρ => M.seen.length ≤ (F.P.blocks ρ).length
      · rw [← add_one_mul, ← Nat.cast_succ]; congr 2; omega
    · refine hashed' hs (take_echo ok d) (fun _ => by simp only; omega) fun a u e1 h1 => same rfl (.inr d.ge) (h.echo d a) h1 fun r hr g e => ?_
      rw [e1, update_of_ne (show Hash.chain r g e ≠ .form M.now from nofun)]; exact fr r hr ..
    rcases (by omega : M.taken = F.levels + 1 ∨ M.taken = F.levels + 2) with k | k
    · exact hashed' hs (take_form ok h k) (fun _ => by simp only [chained]; omega) fun a u e1 h1 =>
        same rfl (.inr d.le) (h.form ok k a) h1 (e1 ▸ Fresh.chain fr _ _ _ _)
    · exact hashed' hs (take_blind ok k) (fun _ => by simp only [chained]; omega) fun a u e1 h1 =>
        same rfl (.inr d.le) (h.blind ok k a) h1 (e1 ▸ Fresh.chain fr _ _ _ _)
end Fixed

theorem stores_support (l : List ((ρ : G.Rg) × G.Stored ρ × (G.H → G.P ρ))) (s : G.State) :
    ∀ r ∈ (lawWith (host C' X) (l.forM fun z => call (R := Call.Ans G) (Call.store z.1 z.2.1 z.2.2)) s).support,
      r.2 = ({ s.1 with store := l.foldl (fun t z => t.put z.1 z.2.1 z.2.2) s.1.store }, s.2) := by
  induction l generalizing s with
  | nil => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; rfl
  | cons z l ih =>
    intro r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 (show r ∈ (lawWith _ (call (R := Call.Ans G) (Call.store z.1 z.2.1 z.2.2) >>= fun _ => l.forM _) s).support from hr)
    simp only [lawWith_call, host, under, engine, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hx
    subst hx
    exact ih _ r hr
theorem store_fits (l : List ((ρ : G.Rg) × G.Stored ρ × (G.H → G.P ρ))) {t : G.Store}
    (h : ∀ ρ a y, t ρ a = some y → (G.kind ρ).Fits univ (G.f + #(G.storedAt ρ a) - 1) y) :
    ∀ ρ a y, l.foldl (fun t z => t.put z.1 z.2.1 z.2.2) t ρ a = some y → (G.kind ρ).Fits univ (G.f + #(G.storedAt ρ a) - 1) y := by
  induction l generalizing t with
  | nil => exact h
  | cons z l ih =>
    refine ih fun ρ a y e => ?_
    simp only [Store.put] at e
    split_ifs at e with c
    · by_cases e1 : ρ = z.1
      · subst e1
        by_cases e2 : a = z.2.1
        · subst e2; simp only [update_self, Option.some.injEq] at e; exact e ▸ c.2
        · rw [update_self, update_of_ne e2] at e; exact h _ _ _ e
      · rw [update_of_ne e1] at e; exact h _ _ _ e
    · exact h _ _ _ e
end Setting
end LargeTables
