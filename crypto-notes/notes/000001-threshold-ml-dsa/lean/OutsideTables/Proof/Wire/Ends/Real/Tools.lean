import MoulinTables.Proof.Wire.Ends.Real.Tools

/-! # Draws of many entries, late or ahead -/
noncomputable section
namespace OutsideTables.Wire.Ends.Real
open Common Function Classical
open MoulinTables.Wire.Ends.Real (fill fill_congr fill_update fill_last)
variable {M : ℕ} {β γ : Type} (law : ℕ → Fin M → PMF β)

/-- The law of the entries of `n`, given those that `S` names. -/
def pend (S : ℕ → Fin M → Prop) (y : ℕ → Fin M → β) (n : ℕ) : PMF (Fin M → β) := each M fun a => if S n a then pure (y n a) else law n a
/-- One entry changed. -/
def put (y : ℕ → Fin M → β) (n : ℕ) (a : Fin M) (z : β) : ℕ → Fin M → β := update y n (update (y n) a z)
/-- Draws the entries of `a` at the names of a list. -/
def drawAll (a : Fin M) : List ℕ → (ℕ → Fin M → β) → PMF (ℕ → Fin M → β)
  | [], y => .pure y
  | n :: ns, y => (law n a).bind fun z => drawAll a ns (put y n a z)
variable {law} {S : ℕ → Fin M → Prop} {y : ℕ → Fin M → β} {L : List ℕ} {n : ℕ} {a : Fin M}

theorem fill_off {ν : ℕ → PMF γ} {y w : ℕ → γ} (h : w ∈ (fill ν y L).support) (hn : n ∉ L) : w n = y n := by
  induction L generalizing w with
  | nil => rw [(PMF.mem_support_pure_iff ..).1 h]
  | cons m L ih =>
    obtain ⟨z, hz, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    rw [update_of_ne (List.ne_of_not_mem_cons hn), ih hz fun e => hn (List.mem_cons_of_mem _ e)]
theorem fill_kept {w} (h : w ∈ (fill (pend law S y) y L).support) (nd : L.Nodup) (hS : S n a) : w n a = y n a := by
  by_cases hn : n ∈ L
  · rw [fill_last _ _ nd hn] at h
    obtain ⟨z, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    have := Ladder.each_support hv a
    rw [if_pos hS] at this
    rw [update_self]; exact (PMF.mem_support_pure_iff ..).1 this
  · rw [fill_off h hn]
/-- One entry may be drawn first. -/
theorem fill_one (nd : L.Nodup) (hn : n ∈ L) (hS : ¬ S n a) :
    ((law n a).bind fun z => fill (pend law (fun m c => S m c ∨ m = n ∧ c = a) (put y n a z)) (put y n a z) L) = fill (pend law S y) y L := by
  let f (c : Fin M) : PMF β := if S n c then pure (y n c) else law n c
  have here (z) : pend law (fun m c => S m c ∨ m = n ∧ c = a) (put y n a z) n = (each M f).map (update · a z) := by
    rw [← Ladder.each_update_pure]
    refine congrArg _ (funext fun c => ?_)
    by_cases e : c = a
    · subst e; simp [put]
    · simp only [e, and_false, or_false, put, update_self, update_of_ne e, f]
  have e (z) : fill (pend law (fun m c => S m c ∨ m = n ∧ c = a) (put y n a z)) (put y n a z) (L.erase n) =
      (fill (pend law S y) y (L.erase n)).map (update · n (update (y n) a z)) := by
    rw [put, fill_update _ _ _ _ nd.not_mem_erase, fill_congr fun m hm => ?_]
    have ne : m ≠ n := fun u => nd.not_mem_erase (u ▸ hm)
    simp only [pend, ne, false_and, or_false, update_of_ne ne]
  simp only [fill_last _ _ nd hn, e, here, PMF.bind_map, PMF.map_comp]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun w => ?_)
  rw [show pend law S y n = each M f from rfl]
  conv_rhs => rw [Ladder.each_resample f a, show f a = law n a from if_neg hS, PMF.map_bind]
  refine congrArg _ (funext fun z => ?_)
  simp only [comp_apply, PMF.map_comp]
  congr 1
  exact funext fun v => by simp
theorem fill_all {ns : List ℕ} (nd : L.Nodup) (nn : ns.Nodup) (h : ∀ n ∈ ns, n ∈ L ∧ ¬ S n a) :
    ((drawAll law a ns y).bind fun w => fill (pend law (fun m c => S m c ∨ m ∈ ns ∧ c = a) w) w L) = fill (pend law S y) y L := by
  induction ns generalizing S y with
  | nil => simp [drawAll]
  | cons n ns ih =>
    have n₁ := List.nodup_cons.1 nn
    rw [drawAll, PMF.bind_bind, ← fill_one nd (h n List.mem_cons_self).1 (h n List.mem_cons_self).2]
    refine congrArg _ (funext fun z => ?_)
    rw [← ih n₁.2 fun m hm => ⟨(h m (List.mem_cons_of_mem _ hm)).1, fun u => u.elim (h m (List.mem_cons_of_mem _ hm)).2 fun u => n₁.1 (u.1 ▸ hm)⟩]
    congr! 6
    simp only [List.mem_cons]; tauto
theorem drawAll_off {ns : List ℕ} {w} (h : w ∈ (drawAll law a ns y).support) (hn : n ∉ ns) : w n = y n := by
  induction ns generalizing y with
  | nil => rw [(PMF.mem_support_pure_iff ..).1 h]
  | cons m ns ih =>
    obtain ⟨z, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    rw [ih h fun e => hn (List.mem_cons_of_mem _ e), put, update_of_ne (List.ne_of_not_mem_cons hn)]
theorem bind_congr_support {α : Type} (μ : PMF α) {f f' : α → PMF γ} (h : ∀ a ∈ μ.support, f a = f' a) : μ.bind f = μ.bind f' :=
  ext_mean fun φ => by rw [mean_bind, mean_bind]; exact mean_congr _ fun a ha => by rw [h a ha]
/-- A law that draws once from each `ν n` may take these values from draws made before. -/
theorem draw_first {Φ : (ℕ → PMF β) → PMF γ} {ns : List ℕ} (nn : ns.Nodup) (h : ∀ ν, ∀ n ∈ ns, Φ ν = (ν n).bind fun z => Φ (update ν n (pure z)))
    {ν} (e : ∀ n ∈ ns, ν n = law n a) : Φ ν = (drawAll law a ns y).bind fun w => Φ fun n => if n ∈ ns then pure (w n a) else ν n := by
  induction ns generalizing ν y with
  | nil => simp [drawAll]
  | cons n ns ih =>
    have n₁ := List.nodup_cons.1 nn
    rw [h ν n List.mem_cons_self, e n List.mem_cons_self, drawAll, PMF.bind_bind]
    refine congrArg _ (funext fun z => ?_)
    rw [ih (y := put y n a z) n₁.2 (fun ν m hm => h ν m (List.mem_cons_of_mem _ hm)) fun m hm => by
      rw [update_of_ne (ne_of_mem_of_not_mem hm n₁.1), e m (List.mem_cons_of_mem _ hm)]]
    refine bind_congr_support _ fun w hw => congrArg Φ (funext fun m => ?_)
    by_cases u : m = n
    · subst u; simp [n₁.1, drawAll_off hw n₁.1, put]
    · simp [u]
/-- One factor of independent draws may be drawn first. -/
theorem each_first {n : ℕ} {α : Type} (f : Fin n → PMF β) (i : Fin n) (μ : PMF α) (k : α → PMF β) (h : f i = μ.bind k) :
    each n f = μ.bind fun z => each n (update f i (k z)) := by
  simp only [Ladder.each_update]
  rw [← PMF.bind_bind, ← h, ← Ladder.each_resample]
/-- A coupling carries points of the support. -/
theorem coupled_support {α α' : Type} {Rel : α → α' → Prop} {μ : PMF α} {μ' : PMF α'} (c : Coupled Rel 1 0 μ μ') {a} (ha : a ∈ μ.support) :
    ∃ b, Rel a b := by
  by_contra hn
  have := c (fun x => ind (x = a)) (fun _ => 0) (fun _ => ind_le_one _) fun x b r => by
    rw [ind_neg fun e : x = a => hn ⟨b, e ▸ r⟩]
  rw [mean_const, mul_zero, add_zero, nonpos_iff_eq_zero, mean_ind_eq_zero] at this
  exact this a ha rfl

end OutsideTables.Wire.Ends.Real
