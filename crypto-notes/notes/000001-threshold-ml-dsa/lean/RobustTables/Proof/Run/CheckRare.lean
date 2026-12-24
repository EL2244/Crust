import RobustTables.Proof.Run.CheckFree

/-! # The run for `u`: collisions and lucky views are rare

The values and masks of a batch stand before the first call on one of its names. So each call of the chain meets a fixed test. -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
open SeedEngine.Proof.Chain (Safe Rounds sz)
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f} {val : Under → Under}

/-- Offers and known streams stay, and an offer needs known streams. -/
def Stands (P P' : Pub Y C) : Prop := (∀ b, P.offers b ≠ none → P'.offers b = P.offers b) ∧ (P.known ≠ none → P'.known = P.known) ∧
  ∀ b, P'.offers b ≠ none → P.offers b ≠ none ∨ P'.known ≠ none
/-- The code draws masks only for batches with no offer, and leaves the table `T`. -/
def Quiet {α : Type} (P : Pub Y C) (T : ChainTab Y) : Code (Y := Y) (C := C) (α × Pub Y C) → Prop
  | .ret r => Stands P r.2 ∧ r.2.ch = T
  | .draw _ k => ∀ a, Quiet P T (k a)
  | .ask o k => (∀ b, o = .fresh b → P.offers b = none) ∧ ∀ a, Quiet P T (k a)

theorem Quiet.mem {α : Type} {P : Pub Y C} {T : ChainTab Y} {x : Code (Y := Y) (C := C) (α × Pub Y C)} (h : Quiet P T x) {S : Priv Y C} :
    ∀ r ∈ (lawWith (valued U val) x S).support, Stands P r.1.2 ∧ r.1.2.ch = T ∧ ∀ b, P.offers b ≠ none → r.2.masks b = S.masks b := by
  induction x generalizing S with
  | ret a => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨h.1, h.2, fun _ _ => rfl⟩
  | draw l k ih => intro r hr; obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih a (h a) r hr
  | ask o k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨h₁, h₂, h₃⟩ := ih y.1 (h.2 _) r hr
    refine ⟨h₁, h₂, fun b hb => (h₃ b hb).trans ?_⟩
    cases o with
    | fresh b' =>
      obtain ⟨μ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact update_of_ne (fun e : b = b' => hb (e ▸ h.1 b' rfl)) _ _
    | say => obtain ⟨μ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy; rfl
    | enter => obtain ⟨μ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy; rfl

theorem stands_of {P P' : Pub Y C} (h₁ : P'.offers = P.offers) (h₂ : P'.known = P.known) : Stands P P' :=
  ⟨fun _ _ => by rw [h₁], fun _ => h₂, fun _ h => .inl (h₁ ▸ h)⟩
theorem offered {P : Pub Y C} {b G} (h : P.ground b = some G) : P.offers b ≠ none := fun e => by
  simp only [Pub.ground, e] at h
  split at h <;> simp_all

theorem onward_quiet (G : Y.Ground) (j b u) (P : Pub Y C) (T : ChainTab Y) : Quiet P T (onward G j b u { P with ch := T }) := by
  unfold onward
  split_ifs
  · exact ⟨nofun, fun _ => ⟨stands_of rfl rfl, rfl⟩⟩
  · exact ⟨nofun, fun _ _ _ => ⟨stands_of rfl rfl, rfl⟩⟩
  · exact ⟨stands_of rfl rfl, rfl⟩

/-- A step makes no call of the chain, or begins with one. -/
theorem front_shape (c : Ask Y C) (P : Pub Y C) : Quiet P P.ch (front c P) ∨ c.Chains ∧ ∃ z k, (∀ b x, z = .name (b, x) → P.offers b ≠ none) ∧
    front c P = sample (chainRo z P.ch) >>= k ∧ ∀ a, Quiet P a.2 (k a) := by
  obtain ⟨F, v, x⟩ := c
  have still {α : Type} (a : α) : Quiet P P.ch (pure (a, P)) := ⟨stands_of rfl rfl, rfl⟩
  rcases x with (z | z) | k | ⟨b, o⟩ | ⟨j, b, x⟩ | ⟨j, b, y⟩ | ⟨j, b, ρ⟩ | ⟨j, b, E⟩ <;> simp only [front, steps]
  · split_ifs with h
    · exact .inl (still _)
    · exact .inr ⟨rfl, z, fun r => pure ((some r.1, none), { P with ch := r.2 }), fun b x e n => h ⟨b, x, e, n⟩, rfl, fun _ => ⟨stands_of rfl rfl, rfl⟩⟩
  · exact .inl fun _ => ⟨stands_of rfl rfl, rfl⟩
  · exact .inl ⟨⟨fun _ _ => rfl, fun h => by obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 h; simp [e], fun _ h => .inl h⟩, rfl⟩
  · split_ifs with h
    · refine .inl ⟨fun b' e => by cases e; exact h.2.1, fun _ => ⟨⟨fun b' hb => update_of_ne (fun e : b' = b => hb (e ▸ h.2.1)) _ _, fun _ => rfl, fun _ _ => .inr h.1⟩, rfl⟩⟩
    · exact .inl (still _)
  · split
    · rename_i G hG
      split_ifs
      · exact .inr ⟨rfl, _, _, fun b' x e => by cases e; exact offered hG, rfl, fun _ => ⟨nofun, fun _ => ⟨stands_of rfl rfl, rfl⟩⟩⟩
      · exact .inl (still _)
    · exact .inl (still _)
  · split
    · split_ifs
      · refine .inr ⟨rfl, _, _, ?_, rfl, fun a => ?_⟩
        · exact nofun
        split_ifs
        · exact ⟨stands_of rfl rfl, rfl⟩
        · exact onward_quiet ..
      · exact .inl (still _)
    · exact .inl (still _)
  · split
    · split_ifs
      · exact .inl ⟨stands_of rfl rfl, rfl⟩
      · exact .inl (still _)
    · exact .inl (still _)
  · split
    · split_ifs
      · refine .inl fun r => ⟨stands_of ?_ ?_, ?_⟩ <;> dsimp only <;> split_ifs <;> rfl
      · exact .inl (still _)
    · exact .inl (still _)

variable (val) in
/-- The transcript is not free on the values and masks of its batch. -/
def Caught (s : Pub Y C × Priv Y C) (x : Name × Bytes) (g : Y.Dg) (t : List (Y.Reply × Y.Coins)) : Prop :=
  ¬ ∃ G, s.1.ground x.1 = some G ∧ Free (val G.under) (s.2.masks x.1) x.1 g t
/-- Names are called after their offer only. -/
def Ordered (P : Pub Y C) (T : ChainTab Y) : Prop := ∀ b x, T (.name (b, x)) ≠ none → P.offers b ≠ none
/-- What a step leaves standing of the values and masks. -/
def Same (s s' : Pub Y C × Priv Y C) : Prop := Stands s.1 s'.1 ∧ ∀ b, s.1.offers b ≠ none → s'.2.masks b = s.2.masks b

theorem Same.safe {s s' : Pub Y C × Priv Y C} (h : Same s s') (known : ∀ b, s.1.offers b ≠ none → s.1.known ≠ none) {T : ChainTab Y} (o : Ordered s.1 T)
    (safe : Safe T (Caught val s)) : Safe T (Caught val s') := fun x g₀ g t c => by
  have off := o x.1 x.2 (by rw [c.name]; exact Option.some_ne_none _)
  have := safe x g₀ g t c
  unfold Caught Pub.ground at this ⊢
  rwa [h.1.1 _ off, h.1.2.1 (known _ off), h.2 _ off]

theorem rounds_caught (ok : Y.Ok) (s : Pub Y C × Priv Y C) : Rounds (Caught val s) (14 / residues Y.Λ) := by
  intro x g t e h
  cases k : s.1.ground x.1 with
  | none => exact mean_le _ fun c _ => (ind_neg fun n => n fun ⟨_, e, _⟩ => by simp [k] at e).le.trans zero_le
  | some G =>
    refine le_trans (mean_ind_mono _ fun c _ n => ?_) (rounds_free (v := val G.under) (μ := s.2.masks x.1) (b := x.1) ok g t e fun f => h ⟨G, k, f⟩)
    obtain ⟨G', k', f⟩ := not_not.1 n
    rw [k] at k'
    cases k'
    exact f

/-- The law of the table after a step, and what the step leaves standing. -/
theorem world_shape (c : Ask Y C) (s : Pub Y C × Priv Y C) : ∃ L : PMF (ChainTab Y),
    (L = .pure s.1.ch ∨ c.Chains ∧ ∃ z, (∀ b x, z = .name (b, x) → s.1.offers b ≠ none) ∧ L = (chainRo z s.1.ch).map Prod.snd) ∧
    (∀ r ∈ (world U val c s).support, Same s r.2 ∧ r.2.1.ch ∈ L.support) ∧
    ∀ φ : ChainTab Y → ℝ≥0∞, mean (world U val c s) (fun r => φ r.2.1.ch) = mean L φ := by
  rcases front_shape c s.1 with h | ⟨ch, z, k, guard, e, h⟩
  · have mem : ∀ r ∈ (world U val c s).support, Same s r.2 ∧ r.2.1.ch = s.1.ch := fun r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      have := h.mem y hy
      exact ⟨⟨this.1, this.2.2⟩, this.2.1⟩
    refine ⟨_, .inl rfl, fun r hr => ⟨(mem r hr).1, by simp [(mem r hr).2]⟩, fun φ => ?_⟩
    rw [mean_pure, mean_congr _ fun r hr => congrArg φ (mem r hr).2, mean_const]
  · refine ⟨_, .inr ⟨ch, z, guard, rfl⟩, fun r hr => ?_, fun φ => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      rw [e, lawWith_sample_seq] at hy
      obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
      have := (h a).mem y hy
      exact ⟨⟨this.1, this.2.2⟩, (PMF.mem_support_map_iff _ _ _).2 ⟨a, ha, this.2.1.symm⟩⟩
    · rw [world, under, mean_map, e, mean_lawWith_sample_seq, mean_map]
      refine mean_congr _ fun a _ => ?_
      rw [mean_congr _ fun y hy => congrArg φ ((h a).mem y hy).2.1, mean_const]

theorem rare (Y : X.Course) (C : Finset p.Party) (U : Sets p.Party p.f) : Rare Y C U := by
  intro fit val α A n hA
  have run := mean_lawWith_le_calls (h := world U val) (Ψ := fun s => ind ¬ (s.1.Clean ∧ Safe s.1.ch (Caught val s)))
    (δ := 14 / Y.least + 2 * n / Fintype.card Y.Dg) (o := Ask.Chains) (c := Ask.Chains)
    (Inv := fun k s => Ordered s.1 s.1.ch ∧ (∀ b, s.1.offers b ≠ none → s.1.known ≠ none) ∧ sz s.1.ch + k ≤ n)
    (fun c s k hk inv r hr => ?_) (fun c s k hk inv => ?_) hA hA (s := ({}, {})) ⟨fun _ _ h => (h rfl).elim, fun _ h => (h rfl).elim, by simp [Proof.Chain.sz_empty]⟩
  · refine le_trans (mean_ind_mono _ fun r _ bad good => ?_) (run.trans (le_of_eq ?_))
    · rcases bad with bad | ⟨b, u, G, hG, ⟨x, c⟩, len, miss, z⟩
      · exact bad good.1
      · exact good.2 _ _ _ _ c ⟨G, hG, free_of_wires len miss z⟩
    · rw [ind_neg fun k => k ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ _ c => nomatch Proof.Chain.Leads.name c⟩, zero_add, mul_add, sq]
      simp only [div_eq_mul_inv]; ring
  · obtain ⟨L, hL, mem, -⟩ := world_shape (U := U) (val := val) c s
    obtain ⟨same, hT⟩ := mem r hr
    have off (b) (h : s.1.offers b ≠ none) : r.2.1.offers b ≠ none := by rwa [same.1.1 b h]
    refine ⟨fun b x h => off b ?_, fun b h => (same.1.2.2 b h).elim (fun h => by rw [same.1.2.1 (inv.2.1 b h)]; exact inv.2.1 b h) id, ?_⟩
    · rcases hL with rfl | ⟨-, z, guard, rfl⟩
      · exact inv.1 b x (by rwa [(PMF.mem_support_pure_iff _ _).1 hT] at h)
      · obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hT
        by_cases k : z = .name (b, x)
        · exact guard b x k
        · rw [← e, (mem_ro _ ha).1, update_of_ne (Ne.symm k)] at h; exact inv.1 b x h
    · refine le_trans ?_ inv.2.2
      rcases hL with rfl | ⟨ch, z, -, rfl⟩
      · rw [(PMF.mem_support_pure_iff _ _).1 hT]; gcongr; exact Nat.sub_le _ _
      · obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hT
        rw [ch] at hk ⊢
        calc _ ≤ sz s.1.ch + 1 + (k - 1 : ℕ) := by rw [← e]; gcongr; exacts [Proof.Chain.sz_ro ha, le_rfl]
          _ = _ := by rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' (show 1 ≤ k from hk)]
  · by_cases good : s.1.Clean ∧ Safe s.1.ch (Caught val s)
    swap
    · rw [ind_pos good]; exact (mean_ind_le_one _ _).trans le_self_add
    obtain ⟨L, hL, mem, law⟩ := world_shape (U := U) (val := val) c s
    have ord : ∀ T ∈ L.support, Ordered s.1 T := fun T hT b x h => by
      rcases hL with rfl | ⟨-, z, guard, rfl⟩
      · exact inv.1 b x (by rwa [(PMF.mem_support_pure_iff _ _).1 hT] at h)
      · obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hT
        by_cases k : z = .name (b, x)
        · exact guard b x k
        · rw [← e, (mem_ro _ ha).1, update_of_ne (Ne.symm k)] at h; exact inv.1 b x h
    refine le_trans (mean_ind_mono _ (E' := fun r : c.Ans × Pub Y C × Priv Y C => ¬ (Proof.Chain.Clean r.2.1.ch ∧ Safe r.2.1.ch (Caught val s))) fun r hr bad k =>
      bad ⟨k.1, (mem r hr).1.safe inv.2.1 (ord _ (mem r hr).2) k.2⟩)
      ((law fun T => ind ¬ (Proof.Chain.Clean T ∧ Safe T (Caught val s))).le.trans ?_)
    rcases hL with rfl | ⟨ch, z, -, rfl⟩
    · rw [mean_pure, ind_neg fun k => k good]; exact zero_le
    · rw [mean_map, ch]
      refine (Proof.Chain.fresh_call (fun _ _ ⟨_, _, f⟩ => f.1 rfl) (rounds_caught fit.ok s) good.1 good.2 z).trans (le_trans ?_ le_add_self)
      have := le_self_add.trans inv.2.2
      have := fit.ok.ring.2.2
      simp only [Bool.toNat_true, Nat.cast_one, one_mul]
      gcongr

end RobustTables.Run
