import MoulinHelped.Adaptive.Proof.HeldBack
import MoulinHelped.Adaptive.Proof.LiesStatic
import MoulinHelped.Adaptive.Proof.TopSim
/-! # From the static game to the game with falls, with no union over sets -/
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Apart (Gone Went)
open scoped ENNReal
variable {G : Setup} {α : Type} {g : Oracles}

theorem drawn_up [Bad] (ok : G.Ok) {pay : Pay (heldOn G g (fun _ => drawWideMask) State.padded) α} (hp : (heldOn G g _ _).Ok pay) (B) :
    worth Task.plan (heldMode g 0) pay B Held.init ≤ worth Task.plan (heldMode g G.maxRuns) pay B Held.init := by
  let U := heldOn G g (fun _ => drawWideMask) State.padded
  have hρ : Fitting (G := G) Task.plan := planned G ok
  have up (k : ℕ) : worth Task.plan (mode' Task.plan U true (·.redraw Task.plan) 0) pay B Held.init ≤
      worth Task.plan (mode' Task.plan U true (·.redraw Task.plan) k) pay B Held.init := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (redraws G α _ U pay B _ ok hρ hp k)
  have e : heldMode g 0 = mode' Task.plan U true (·.redraw Task.plan) 0 := by
    unfold heldMode mode'
    congr 1
    funext w a κ
    simp only [Nat.not_lt_zero, and_false, exists_false, if_false]
    rfl
  rw [e]
  exact (up _).trans (worth_redraw_le programs keeps ok hρ U G.maxRuns pay B _)

variable (g) in
/-- The value of the game where no flag is set and the caps hold, for a payoff that reads the set of fallen parties. -/
def open' (pay : Finset (Party G) → α → State G → ℝ≥0∞) (A : Prog (Act G) Act.Reply α) : ℝ≥0∞ :=
  Hop.val (flagged (realHost g)) (fun o z => if z.2 = false ∧ z.1.1.Capped then pay z.1.1.fallen o z.1.1.s else 0) A ((.init, ()), false)
theorem open_eq (pay : Finset (Party G) → α → State G → ℝ≥0∞) (A : Prog (Act G) Act.Reply α) :
    open' g pay A = ∑ C with G.Bears C, fallsOn g C (pay C) A := by
  have e (o) (z : (Stand G × Unit) × Bool) (hz : z.1.1.Orderly) : (if z.2 = false ∧ z.1.1.Capped then pay z.1.1.fallen o z.1.1.s else 0) =
      ∑ C with G.Bears C, if z.2 = false ∧ z.1.1.fallen = C ∧ z.1.1.Capped then pay C o z.1.1.s else 0 := by
    rw [sum_eq_single z.1.1.fallen (fun C _ ne => if_neg fun c => ne c.2.1.symm) fun h => absurd (mem_filter.2 ⟨mem_univ _, hz.2⟩) h]
    exact if_congr (by simp) rfl rfl
  unfold fallsOn
  rw [← val_sum]
  exact le_antisymm (val_le_on (·.1.1.Orderly) (flagged_keeps (real_orderly g)) (fun o z hz => (e o z hz).le) _ _ orderly_init)
    (val_le_on (·.1.1.Orderly) (flagged_keeps (real_orderly g)) (fun o z hz => (e o z hz).ge) _ _ orderly_init)

variable (both : WrapsBoth) (static : ∀ [Bad], Static) (mirrors : Mirrors) (fit : G.Fit)
include both static mirrors fit
theorem nice_always (A : Prog (Act G) Act.Reply α) :
    open' g (fun C _ s => letI := Bad.of C; if Gone C s ∧ ¬ (s.outside C).Torn ∧ ¬ Nice g s then 1 else 0) A = 0 := by
  rw [open_eq]
  refine sum_eq_zero fun C hC => le_antisymm ?_ zero_le
  let _ := Bad.of C
  have ok := ok_at fit (mem_filter.1 hC).2
  obtain ⟨B, hB⟩ := both G α g C A fit (mem_filter.1 hC).2
  let pay' (_ : α × List (Party G)) (s : State G) : ℝ≥0∞ := if ¬ s.Torn ∧ ¬ Nice g s then 1 else 0
  refine ((hB _ pay').1 fun o z s' _ _ m => ?_).trans ((drawn_up ok (heldOf_ok g fun _ _ => ?_) B).trans
    (le_of_le_of_eq (val_mono (fun o z => ?_) ..) (static G _ g B ok).1))
  · split_ifs with c
    · obtain ⟨-, n, -⟩ := mirrors G g C z.s s' m c.1
      exact (if_pos ⟨fun e => c.2.1 (m.torn.1 e), fun e => c.2.2 (n e)⟩).ge
    · exact zero_le
  · unfold pay'; split_ifs; exacts [le_rfl, zero_le]
  · show (if z.2.lost = true then 0 else o.elim 0 (pay' · z.2.s)) ≤ if z.2.lost = false ∧ _ then _ else _
    by_cases l : z.2.lost = true
    · rw [if_pos l]; exact zero_le
    rw [if_neg l]
    rcases o with _ | o
    · exact zero_le
    · exact (if_congr (and_iff_right (Bool.eq_false_iff.2 l)).symm rfl rfl).le
theorem strike_le (small : G.maxRuns ≤ 2 ^ 168) (A : Prog (Act G) Act.Reply (Option (Act G))) :
    open' g (fun C o s => letI := Bad.of C; if Gone C s ∧ ¬ (s.outside C).Torn ∧ ¬ Told g s ∧ ∃ x ∈ o, Struck g C x s then 1 else 0) A ≤
      open' g (fun _ o s => o.elim 0 (toll g · s)) A := by
  rw [open_eq, open_eq]
  refine sum_le_sum fun C hC => ?_
  let _ := Bad.of C
  have ok := ok_at fit (mem_filter.1 hC).2
  have e : G.corrupt = C := show @Setup.corrupt (Bad.of C) G = C by ext j; simp [Setup.corrupt, Bad.mem, Fin.val_inj]
  obtain ⟨B, hB⟩ := both G _ g C A fit (mem_filter.1 hC).2
  let aim (o : Option (Act G) × List (Party G)) : Option (ℕ × Broadcast G) :=
    (o.1.bind aimOf).bind fun p => if ∃ j ∈ o.2[p.1]?, j ∉ C then some (handle C o.2 p.1, p.2) else none
  let p₁ (o) (s : State G) : ℝ≥0∞ := if ¬ s.Torn ∧ ¬ Told g s ∧ ∃ p ∈ aim o, Strikes g s (marksOf s) p.1 p.2 then 1 else 0
  let p₂ (o) (s : State G) : ℝ≥0∞ := (aim o).elim 0 fun p => weighs g s p.1 p.2
  have one (o s) : p₂ o s ≤ 1 := by
    unfold p₂; cases aim o
    exacts [zero_le, weighs_le ..]
  refine ((hB _ p₁).1 fun o z s' _ _ m => ?_).trans ((drawn_up ok (heldOf_ok g fun _ _ => ?_) B).trans
    (((val_mono (fun o z => ?_) ..).trans ((static G _ g B ok).2 (·.bind aim) small)).trans ((val_mono (fun o z => ?_) ..).trans
      ((back G _ _ (heldOf g p₂) B _ ok (heldOf_ok g one) (heldOf_ok g one).most).trans
        (((hB (fun o s => if Gone C s then o.elim 0 (toll g · s) else ⊤) p₂).2 fun o z s' _ _ m => ?_).trans ?_)))))
  · split_ifs with c
    swap
    · exact zero_le
    obtain ⟨-, -, n, w⟩ := mirrors G g C z.s s' m c.1
    obtain ⟨x, rfl, p, hp, st⟩ := c.2.2.2
    obtain ⟨y, hy, stand, -⟩ := id st
    obtain ⟨a, ha, hy⟩ := Option.bind_eq_some_iff.1 hy
    obtain ⟨k, -, hy⟩ := Option.bind_eq_some_iff.1 hy
    have ea : y.1 = a := by split at hy <;> cases hy; rfl
    have out : a.party ∉ C := e ▸ ea ▸ stand
    refine (if_pos ⟨fun h => c.2.1 (m.torn.1 h), fun h => c.2.2.1 (n h), (_, p.2), ?_, (w p.1 p.2 a ha out).2 st⟩).ge
    show ((aimOf x).bind _) = _
    rw [hp]
    exact if_pos ⟨a.party, by rw [List.getElem?_map, ha]; rfl, out⟩
  · unfold p₁; split_ifs; exacts [le_rfl, zero_le]
  · show (if z.2.lost = true then 0 else o.elim 0 (p₁ · z.2.s)) ≤ if z.2.lost = false ∧ _ then _ else _
    by_cases l : z.2.lost = true
    · rw [if_pos l]; exact zero_le
    rw [if_neg l]
    rcases o with _ | o
    · exact zero_le
    · exact (if_congr (and_iff_right (Bool.eq_false_iff.2 l)).symm rfl rfl).le
  · show (if z.2.lost = true then 0 else _) ≤ if z.2.lost = true then 0 else o.elim 0 (p₂ · z.2.s)
    cases o <;> exact le_rfl
  · split_ifs with c
    swap
    · exact le_top
    obtain ⟨-, -, -, w⟩ := mirrors G g C z.s s' m c
    rcases o with _ | x
    · exact le_rfl
    show ((aimOf x).bind _).elim 0 _ ≤ (aimOf x).elim 0 _
    rcases aimOf x with _ | p
    · exact le_rfl
    simp only [Option.bind_some]
    split_ifs with h
    · obtain ⟨j, hj, out⟩ := h
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ hj)
      exact (w p.1 p.2 a ha out).1.le
    · exact zero_le
  · exact Apart.fallsOn_inv (P := fun z => z.Tidy ∧ Gone z.fallen z.s) ⟨Stand.tidy_init, (fun _ h => nomatch h), fun _ h => nomatch h⟩
      (fun _ _ h i => ⟨h.tidy i.1, h.gone i.1 i.2⟩) (fun o z i f => (if_pos (f ▸ i.2)).le) A
omit both static mirrors fit

abbrev Twice (G : Setup) := ((Stand G × Unit) × Bool) × Bool
/-- The second flag changes no value that does not read it. -/
theorem val_torn (f : α → (Stand G × Unit) × Bool → ℝ≥0∞) (A : Prog (Act G) Act.Reply α) : ∀ z : Twice G,
    Hop.val (tornHost g) (fun o z => f o z.1) A z = Hop.val (flagged (realHost g)) f A z.1 := by
  induction A with
  | ret a => intro z; rw [val_ret, val_ret]
  | draw q k ih => intro z; simp only [val_draw, ih]
  | ask x k ih => intro z; simp only [val_ask, ih, tornHost, Up.mean_map]
def Good (z : Twice G) : Prop := z.1.2 = false ∧ z.2 = false ∧ z.1.1.1.Capped
def Kept (z : Twice G) : Prop := (z.1.1.1.Tidy ∧ Gone z.1.1.1.fallen z.1.1.1.s) ∧ (z.1.1.1.Split → z.2 = true)
theorem torn_mem {x : Act G} {z : Twice G} {r} (hr : r ∈ (tornHost g x z).support) : (r.1, r.2.1.1) ∈ (realHost g x z.1.1).support ∧
    (r.2.1.2 = false → z.1.2 = false) ∧ r.2.2 = (z.2 || decide r.2.1.1.1.Split) := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact ⟨hu, fun e => (Bool.or_eq_false_iff.1 e).1, rfl⟩
theorem kept_init : Kept (G := G) (((.init, ()), false), false) :=
  ⟨⟨Stand.tidy_init, (fun _ h => nomatch h), fun _ h => nomatch h⟩, fun h => h.elim (fun ⟨_, h⟩ => absurd ⟨0, nofun, nofun⟩ h) fun ⟨_, h, _⟩ => nomatch h⟩
theorem Kept.step {x : Act G} {z : Twice G} (k : Kept z) : ∀ r ∈ (tornHost g x z).support, Kept r.2 := fun r hr => by
  obtain ⟨m, -, e⟩ := torn_mem hr
  have w := Apart.realHost_went m
  exact ⟨⟨w.tidy k.1.1, w.gone k.1.1 k.1.2⟩, fun s => by simp [e, s]⟩
/-- A payoff on good states is a payoff of the game with one flag. -/
theorem good_le {p : α → Twice G → Prop} {_ : ∀ o z, Decidable (Good z ∧ p o z)} {pay : Finset (Party G) → α → State G → ℝ≥0∞}
    (e : ∀ o z, Gone z.1.1.1.fallen z.1.1.1.s → ¬ z.1.1.1.Split → p o z → 1 ≤ pay z.1.1.1.fallen o z.1.1.1.s) (A : Prog (Act G) Act.Reply α) :
    Hop.val (tornHost g) (fun o z => if Good z ∧ p o z then 1 else 0) A (((.init, ()), false), false) ≤ open' g pay A := by
  refine le_of_le_of_eq (val_le_on Kept (fun x z k => k.step) (fun o z k => ?_) _ _ kept_init) (val_torn _ A _)
  by_cases c : Good z ∧ p o z
  · rw [if_pos c, if_pos ⟨c.1.1, c.1.2.2⟩]
    exact e o z k.1.2 (fun s => by have := k.2 s; simp [c.1.2.1] at this) c.2
  · rw [if_neg c]; exact zero_le

theorem lies_of (ever : SplitsEver) (both : WrapsBoth) (static : ∀ [Bad], Static) (mirrors : Mirrors) (backs : Backs) (tolls : Tolls) : Lies := by
  intro G α g A fit
  by_cases small : G.maxRuns ≤ 2 ^ 168
  swap
  · refine (Up.mean_le (c := 1) _ fun _ _ => by dsimp only; split_ifs; exacts [le_rfl, zero_le]).trans ?_
    rw [ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), one_mul]
    exact_mod_cast (not_le.1 small).le
  let z₀ : Twice G := (((.init, ()), false), false)
  let nice (z : Twice G) : Prop := @Nice G g (Bad.of z.1.1.1.fallen) z.1.1.1.s
  let told (z : Twice G) : Prop := @Told G g (Bad.of z.1.1.1.fallen) z.1.1.1.s
  have zero {β : Type} (B : Prog (Act G) Act.Reply β) : Hop.val (tornHost g) (fun _ z => if Good z ∧ ¬ nice z then 1 else 0) B z₀ = 0 :=
    le_antisymm (le_of_le_of_eq (good_le (fun _ _ a b c => (if_pos ⟨a, mt .inl b, c⟩).ge) B) (nice_always both static mirrors fit B)) zero_le
  let Φ (z : Twice G) : ℝ≥0∞ := if Good z ∧ told z then 1 else 0
  let jump (x : Act G) (z : Twice G) : ℝ≥0∞ :=
    (if Good z ∧ ¬ nice z then 1 else 0) + if Good z ∧ ¬ told z ∧ Struck g z.1.1.1.fallen x z.1.1.1.s then 1 else 0
  have first : Hop.val (tornHost g) (fun _ => Φ) A z₀ ≤ Φ z₀ + along (tornHost g) jump A z₀ := by
    refine val_le_along Kept Φ (fun _ _ _ => le_rfl) (fun x z k r hr => ⟨k.step r hr, ?_⟩) A z₀ kept_init
    obtain ⟨m, f, e⟩ := torn_mem hr
    obtain ⟨cap, back⟩ := backs G g x z.1.1 fit k.1.1 k.1.2 _ m
    by_cases c : Good r.2 ∧ told r.2
    swap
    · exact (if_neg c).le.trans zero_le
    have good : Good z := ⟨f c.1.1, (Bool.or_eq_false_iff.1 (e ▸ c.1.2.1)).1, cap c.1.2.2⟩
    refine (if_pos c).le.trans ?_
    by_cases n : nice z
    swap
    · exact (if_pos ⟨good, n⟩).ge.trans (le_self_add.trans le_add_self)
    by_cases t : told z
    · exact (if_pos ⟨good, t⟩).ge.trans le_self_add
    · exact (if_pos ⟨good, t, (back n c.2).resolve_left t⟩).ge.trans (le_add_self.trans le_add_self)
  obtain ⟨Ψ, start, drop⟩ := tolls G g
  have sum : along (tornHost g) jump A z₀ ≤ Ψ .init := by
    refine le_trans (ENNReal.tsum_le_tsum fun n => ?_) (along_le (h := flagged (realHost g)) (j := fun x z => toll g x z.1.1.s)
      (fun z => Ψ z.1.1) (fun x z r hr => ?_) A z₀.1)
    · refine (val_mono (f' := fun o z => (if Good z ∧ ¬ nice z then 1 else 0) +
        if Good z ∧ ¬ told z ∧ ∃ x ∈ o, Struck g z.1.1.1.fallen x z.1.1.1.s then 1 else 0) (fun o z => ?_) ..).trans ?_
      · rcases o with _ | x
        · exact zero_le
        · refine add_le_add_right ?_ _
          by_cases c : Good z ∧ ¬ told z ∧ Struck g z.1.1.1.fallen x z.1.1.1.s
          exacts [(if_pos c).le.trans (if_pos ⟨c.1, c.2.1, x, rfl, c.2.2⟩).ge, (if_neg c).le.trans zero_le]
      rw [val_plus, zero, zero_add]
      refine (le_trans (good_le (fun _ _ a b c => (if_pos ⟨a, mt .inl b, c⟩).ge) _) (strike_le both static mirrors fit small _)).trans (val_mono (fun o z => ?_) ..)
      split_ifs; exacts [le_rfl, zero_le]
    · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact drop x z.1 u hu
  have none : Φ z₀ = 0 := if_neg fun ⟨_, _, h, _⟩ => nomatch h
  rw [← val_torn _ A z₀]
  refine (val_mono (f' := fun _ z => (if z.1.2 = false ∧ z.2 = true ∧ z.1.1.1.Capped then 1 else 0) +
    ((if Good z ∧ ¬ nice z then 1 else 0) + Φ z)) (fun o z => ?_) ..).trans ?_
  · by_cases c : z.1.2 = false ∧ z.1.1.1.Lied g ∧ z.1.1.1.Capped
    swap
    · exact (if_neg c).le.trans zero_le
    refine (if_pos c).le.trans ?_
    by_cases d : z.2 = true
    · exact (if_pos ⟨c.1, d, c.2.2⟩).ge.trans le_self_add
    have good : Good z := ⟨c.1, Bool.eq_false_iff.2 d, c.2.2⟩
    by_cases n : nice z
    · exact (if_pos ⟨good, @Nice.norm G g (Bad.of z.1.1.1.fallen) _ n c.2.1⟩).ge.trans (le_add_self.trans le_add_self)
    · exact (if_pos ⟨good, n⟩).ge.trans (le_self_add.trans le_add_self)
  rw [val_plus, val_plus, zero, zero_add]
  refine (add_le_add (ever G α g A fit) (first.trans ((add_le_add none.le sum).trans ((zero_add _).trans_le start)))).trans ?_
  have sets : (G.sets : ℝ≥0∞) / 2 ^ 335 ≤ (2 ^ 183)⁻¹ := by
    rw [inv_pow 183 152, div_eq_mul_inv]
    refine mul_le_mul_left (le_trans ?_ (pow_le_pow_right₀ one_le_two (show 127 ≤ 152 by decide))) _
    exact_mod_cast sets_le fit
  rw [mul_div_assoc, ← mul_add, div_eq_mul_inv (G.maxRuns : ℝ≥0∞), add_comm]
  exact mul_le_mul_right ((add_le_add_right sets _).trans prices_le) _
theorem splits_of_ever (ever : SplitsEver) : Splits := fun G α g A fit => by
  rw [← val_torn _ A (((.init, ()), false), false)]
  refine (val_le_on Kept (fun x z k => k.step) (fun o z k => ?_) _ _ kept_init).trans (ever G α g A fit)
  by_cases c : z.1.2 = false ∧ z.1.1.1.Split ∧ z.1.1.1.Capped
  exacts [(if_pos c).le.trans (if_pos ⟨c.1, k.2 c.2.1, c.2.2⟩).ge, (if_neg c).le.trans zero_le]
end MoulinHelped.Adaptive.Liar
