import Ml87.Glaze.Moulin.Proof.Engine.RedrawObeyCalc
import Ml87.Glaze.Moulin.Proof.Engine.RunCapCount
-- A copy of `Moulin.Proof.Engine.RedrawObey`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u u' : Secrets}

variable {t : Task G} {j : Party G} {β ι κ' : Type} [Fintype ι] [Fintype κ'] {hs hs' : Hist G} {D : Scene G}
attribute [local irreducible] Quiet

theorem one_on (v : Var) (σ : Var → Fq) : (one v).on σ = σ v := by
  simp only [Form.on, one]
  rw [Finset.sum_eq_single v (fun w _ hw => by rw [Pi.single_eq_of_ne hw, zero_mul]) (fun h => (h (mem_univ _)).elim),
    Pi.single_eq_same, one_mul]
theorem seals_congr {D' : Scene G} (ht : D'.t = D.t) (hL : D'.L = D.L) {σ σ' : Var → Fq}
    (h : ∀ x, σ (.inl x) = σ' (.inl x)) (lo : Inputs) : D'.dealing j σ lo = D.dealing j σ' lo := by
  funext o
  simp only [Scene.dealing, Scene.share, ht, hL, Engine.base, one_on, h]
theorem elim_inl (σ : Var → Fq) (g : Fin 192 × Cell → Fq) (x) : Sum.elim (σ ∘ .inl) g (.inl x) = σ (.inl x) := rfl
theorem Holds.mono {lo fresh o} (h : Holds D j lo fresh hs o) (hp : hs <+: hs') : Holds D j lo fresh hs' o := fun κ hκ =>
  let ⟨⟨y, hy, z, hz, e⟩, h4, hr⟩ := h κ hκ
  ⟨⟨y, at_prefix hp hy, z, at_prefix hp hz, e⟩, Fourth.mono h4 hp, hr⟩
theorem holds_of {lo fresh g y₁ y₂ y₃} {κ : Kept G} (hj : j ∈ D.t.old) (hp : [y₁, y₂] ++ [y₃] <+: hs)
    (h1 : κ.given = y₂.2.given) (h2 : y₂.1.dealing = D.dealing j κ.σ lo) (h2' : κ.lo = lo) (h3 : ∀ z ∈ fresh, ∀ v,
      κ.σ (.inl v) = z v - cell (D.rest y₁.2.body.ring y₁.1.body.ring (y₁.2.rest.getD 0) (.ph v.1)) v.2)
    (h4 : Fourth D.t j hs κ) (h5 : Ran D.L κ g) : Holds D j lo fresh hs (some κ) := by
  rintro _ ⟨⟩
  exact ⟨⟨y₁, at_prefix hp rfl, y₂, at_prefix hp rfl, h1, fun _ => ⟨h2, h2'⟩, fun h => (h hj).elim, h3⟩, h4, fun _ => ⟨g, h5⟩⟩

theorem quiet_elts (d : ℕ) {p : PartyProg G ℤ} (hp : Quiet p) : Quiet (family fun _ : ι => elt d p) :=
  .family fun _ => .elt _ hp
theorem ob_back (f : Front G) {x m mw me} (hL : Late j hs) :
    Ob (Tells t j) (fun _ a => a = f.kept) hs (f.back j x m mw me toss) := by
  unfold Front.back toss
  refine Ob.guard fun _ => Ob.lift (.family fun _ => quiet_elts _ (.cube _)) fun _ =>
    Ob.lift (.family fun _ => quiet_elts _ (.draw _)) fun _ => Ob.fly (hL.tells (by simp) (by simp) (by simp)) fun r _ => ?_
  have hL' := hL.snoc
  exact Ob.lift (.unif _) fun c => Ob.opening ((hL' _).tells (by simp) (by simp) (by simp)) fun r' =>
    Ob.guard fun _ => ob_finish ((hL' _).snoc _)
theorem ob_member (ht : D.L.Fits D.t) (x : FirstDraws G) :
    Ob (Tells D.t j) (fun hs κ => j ∈ D.t.old → Holds D j x.loose none hs (some κ)) [] (D.party j x) := by
  unfold Scene.party Scene.front toss
  simp only [bind_assoc, pure_bind]
  refine Ob.fly (tells_first rfl) fun r1 h1 => Ob.lift (.family fun _ => quiet_elts _ (.draw _)) fun ga =>
    Ob.lift (.unif _) fun c => Ob.fly (tells_second rfl (first_of h1)) fun r2 _ => Ob.guard fun _ =>
    Ob.lift (.unif _) fun u => Ob.lift (quiet_elts _ (.draw _)) fun pm => ?_
  have hL := fun z => late_of (z := z) (first_of h1)
  refine ob_products (by rfl) (by rfl) (by exact hL _) fun m r3 hm => ?_
  refine ob_middle (by rfl) (by exact ht) (by rfl) (by exact hL _) hm fun hs κ D' hp e1 e2 e0 e3 e4 => ?_
  refine Ob.lift (.secrets _ _) fun w => Ob.mono (ob_back _ (by exact ((hL _).snoc _).mono hp)) fun hs' a hp' e hj => ?_
  subst e
  refine Holds.mono (holds_of hj hp e2 ?_ e0 (fun _ h => nomatch h) e3 e4) hp'
  exact seals_congr (by rfl) (by rfl) (fun x => by rw [e1]; exact (elim_inl _ _ x).symm) _
theorem obeys_member (ht : (ρ.lay t).Fits t) (hj : j ∈ t.old) (x : FirstDraws G) :
    Obeys (Sends t j) (Holds (scene ρ s t) j x.loose none) [] ((scene ρ s t).party j x).run :=
  ((ob_member (D := scene ρ s t) ht x).mono fun _ _ _ h => h hj _ rfl).sends fun _ _ => Tells.sends

theorem obeys_newcomer (hj : j ∈ t.new \ t.old) (lo : Inputs) :
    Obeys (Sends t j) (Holds (scene ρ s t) j lo none) [] (newcomer j (t.to.getD 0)).run := by
  obtain ⟨hn, ho⟩ := mem_sdiff.1 hj
  have h2 : t.to.isSome ∧ before t = 2 := ⟨by cases e : t.to <;> simp_all [Task.new], rfl⟩
  have hS (hs : Hist G) (h : hs.length ≠ 1) (b) : Sends t j hs { body := b } := by simp [Sends, h, ho]
  change Ob (Sends t j) _ [] _
  unfold newcomer
  refine Ob.call (hS _ (by simp) _) fun r1 => Ob.call (by simp [Sends, ho]) fun r2 =>
    Ob.call (by simp [Sends, ho, h2]) fun r3 => Ob.call (hS _ (by simp) _) fun r4 => Ob.guard fun hg => ?_
  refine Obeys.fly (hS _ (by simp) _) fun _ => Obeys.fly (hS _ (by simp) _) fun _ => Obeys.fly (hS _ (by simp) _) fun _ =>
    Obeys.fly (hS _ (by simp) _) fun _ => Obeys.fly (hS _ (by simp) _) fun _ => Obeys.ret ?_
  rintro _ ⟨⟩
  refine ⟨⟨_, rfl, _, rfl, rfl, fun h => (ho h).elim, fun _ => rfl, fun _ h => nomatch h⟩, fun _ => ?_, fun h => (ho h).elim⟩
  exact ⟨_, rfl, _, rfl, rfl, rfl, rfl, fun _ => hg.1⟩

theorem quiet_bind {p : Steps G α} {f : α → Steps G β} (hp : Quiet p.run) (hf : ∀ a, Quiet (f a).run) :
    Quiet (p >>= f).run := hp.bind fun | some a => hf a | none => .pure _
theorem quiet_grid (r : ℝ) : Quiet (grid (G := G) r) := (Quiet.draw _).map _
theorem quiet_hidden (d : ι → ℕ) (a l μ) : Quiet (hidden (G := G) d a l μ).run :=
  quiet_lift ((Quiet.family fun _ => .draw _).bind fun _ => (Quiet.family fun _ => .family fun _ => quiet_grid _).bind fun _ =>
    (Quiet.family fun _ => .below _).bind fun _ => (Quiet.family fun _ => .draw _).bind fun _ => .pure _)
theorem quiet_hint {d : ι → ℕ} (h : Hidden d) (n l) (d' : κ' → ℕ) (f) : Quiet (h.hint (G := G) n l d' f).run :=
  quiet_lift ((Quiet.family fun _ => quiet_grid _).bind fun _ => (Quiet.family fun _ => .draw _).map _)
theorem quiet_hintℤ {d : ι → ℕ} (h : Hidden d) (n l) (f : (ι → O) → κ' → ℤ) : Quiet (h.hintℤ (G := G) n l f).run :=
  quiet_bind (quiet_hint h _ _ _ _) fun _ => .pure _
theorem quiet_lists : Quiet (lists (G := G)).run := by
  refine quiet_bind (quiet_hidden _ _ _ _) fun _ => quiet_bind (quiet_hidden _ _ _ _) fun _ =>
    quiet_bind (quiet_hidden _ _ _ _) fun _ => quiet_bind (quiet_hidden _ _ _ _) fun _ =>
    quiet_bind (quiet_lift (.family fun _ => .family fun _ => .cube _)) fun _ =>
    quiet_bind (quiet_lift (quiet_elts _ (.cube _))) fun _ => quiet_bind ?_ fun _ =>
    quiet_bind (quiet_lift .flat) fun _ => .pure _
  unfold guard; split <;> exact .pure _
theorem ob_closing {a m res R D3 c3 lf ko pr sums N lane} {κ : Kept G} (hL : Late j hs) :
    Ob (Tells t j) (fun _ a => a = κ) hs (closing D j a m res R D3 c3 lf ko pr sums N lane κ) := by
  unfold closing
  refine Ob.quiet (quiet_hintℤ _ _ _ _) fun _ => Ob.quiet (quiet_hint _ _ _ _ _) fun _ =>
    Ob.quiet (quiet_hint _ _ _ _ _) fun _ => Ob.quiet (quiet_hint _ _ _ _ _) fun _ => Ob.quiet (quiet_hint _ _ _ _ _) fun _ =>
    Ob.fly (hL.tells (by simp) (by simp) (by simp)) fun r _ => ?_
  have hL' := hL.snoc
  exact Ob.opening ((hL' _).tells (by simp) (by simp) (by simp)) fun r' => ob_finish ((hL' _).snoc _)
theorem ob_second (ht : D.L.Fits D.t) {a m res R pad σ lo y} (h1 : First j [y]) :
    Ob (Tells D.t j) (fun hs κ => ∃ y₂ y₃ g, [y, y₂] ++ [y₃] <+: hs ∧ κ.given = y₂.2.given ∧ y₂.1.dealing = D.dealing j κ.σ lo ∧ κ.lo = lo ∧
      (∀ v, κ.σ (.inl v) = σ (.inl v)) ∧ Fourth D.t j hs κ ∧ Ran D.L κ g) [y] (second D j a m res R pad σ lo) := by
  unfold second toss
  refine Ob.lift (.unif _) fun c3 => Ob.quiet (quiet_hint _ _ _ _ _) fun lf => Ob.lift (.unif _) fun c =>
    Ob.fly (tells_second rfl h1) fun r2 _ => Ob.guard fun _ => Ob.quiet (quiet_hintℤ _ _ _ _) fun _ =>
    Ob.quiet (quiet_hintℤ _ _ _ _) fun _ => Ob.quiet (quiet_hintℤ _ _ _ _) fun _ => Ob.quiet (quiet_hint _ _ _ _ _) fun _ =>
    Ob.lift (.unif _) fun held => ?_
  have hL := fun z => late_of (z := z) h1
  refine ob_products (by rfl) (by rfl) (by exact hL _) fun m r3 hm => ?_
  refine ob_middle (by rfl) (by exact ht) (by rfl) (by exact hL _) hm fun hs κ D' hp e1 e2 e0 e3 e4 => ?_
  refine Ob.mono (ob_closing (by exact ((hL _).snoc _).mono hp)) fun hs' a hp' e => ?_
  subst e
  have e5 (v) : a.σ (.inl v) = σ (.inl v) := by rw [e1]; exact elim_inl _ _ v
  exact ⟨_, _, _, hp.trans hp', e2, seals_congr rfl rfl (fun x => (e5 x).symm) _, e0, e5, e3.mono hp', e4⟩
theorem rest_took (r : Got G) (m k n) :
    (D.took 1 r).rest (D.took 1 r).V m k (.ph n) = D.rest r.body.ring m k (.ph n) := by
  simp only [Scene.rest, Scene.took, Field.step, if_true]
theorem ob_veil (ht : D.L.Fits D.t) (x : FirstDraws G) :
    Ob (Tells D.t j) (fun hs κ => j ∈ D.t.old → Holds D j u.2 (some u.1) hs (some κ)) [] (veil u D j x) := by
  unfold veil rear
  refine Ob.lift .flat fun f => Ob.quiet quiet_lists fun a => Ob.fly (tells_first rfl) fun r1 h1 => ?_
  dsimp only
  split
  · rename_i keys hk
    refine Ob.guard fun _ => (ob_second (D := D.took 1 r1) ht (first_of h1)).mono ?_
    rintro hs κ - ⟨y₂, y₃, g, hp, e1, e2, e0, e3, e4, e5⟩ hj
    refine holds_of hj hp e1 (e2.trans (seals_congr rfl rfl (fun _ => rfl) _)) e0 ?_ e4 e5
    rintro _ ⟨⟩ v
    rw [e3, Sum.elim_inl, rest_took, hk, Option.getD_some]
  · exact Ob.failure
theorem obeys_veil (ht : (ρ.lay t).Fits t) (hj : j ∈ t.old) (x : FirstDraws G) :
    Obeys (Sends t j) (Holds (scene ρ s t) j u.2 (some u.1)) [] (veil u (scene ρ s t) j x).run :=
  ((ob_veil (D := scene ρ s t) ht x).mono fun _ _ _ h => h hj _ rfl).sends fun _ _ => Tells.sends

theorem code_mode (b : Bool) (c : ℕ) : (mode (F := F) ρ s π i u b).code c = veil u ∨
    (mode (F := F) ρ s π i u b).code c = fun D => D.party := by
  by_cases h : c = i <;> simp [mode, hybrid, Option.filter, h]
theorem Opens.quiet {own : Prop} {p : Steps G α} {f : α → Steps G β} (hp : Quiet p.run) (hf : ∀ a, Opens j own (f a)) :
    Opens j own (p >>= f) := fun y h => by
  rcases next_bind.1 h with ⟨o, -, h⟩ | ⟨m, k, hm, -⟩
  · cases o with
    | none => cases h; exact .inl rfl
    | some a => exact hf a y h
  · obtain ⟨a, ha⟩ := next_quiet hp hm; cases ha
theorem flies_second {a m res R pad σ lo} : FliesOne (second D j a m res R pad σ lo) := by
  unfold second toss Hidden.hint
  refine FliesOne.lift_bind (.unif _) fun _ => FliesOne.lift_bind
    ((Quiet.family fun _ => quiet_grid _).bind fun _ => (Quiet.family fun _ => .draw _).map _) fun _ =>
    FliesOne.lift_bind (.unif _) fun _ => FliesOne.fly _ _ _ ?_ _
  rfl
theorem opens_veil (x : FirstDraws G) : Opens j True (veil u D j x) := by
  unfold veil rear
  refine Opens.quiet (quiet_lift .flat) fun f => Opens.quiet quiet_lists fun a => opens_fly D j rfl fun r D' y h => ?_
  dsimp only at h
  split at h
  · rcases next_guard_bind h with ⟨-, rfl⟩ | ⟨-, h⟩
    · exact .inl rfl
    · exact flies_second _ h
  · cases h; exact .inl rfl
theorem opening_mode (b : Bool) : (mode (F := F) ρ s π i u b).Opening ρ s := fun c t j x => by
  rcases code_mode (F := F) b c with h | h <;> rw [h]
  exacts [opens_veil x, opens_member _ j x]
theorem fours_succ {p : PartyProg G α} {n : ℕ} (h : Fours p n) : Fours p (n + 1) := by
  induction h with
  | ret a n => exact .ret _ _
  | coin _ ih => exact .coin ih
  | draw _ ih => exact .draw ih
  | fly h _ ih => exact .fly h ih
  | four _ ih => exact .four ih
theorem Obeys.fours {T : Hist G → α → Prop} {p : PartyProg G α} (h : Obeys (Tells t j) T hs p) :
    Fours p (if t.to.isSome ∧ hs.length ≤ before t then 1 else 0) := by
  induction h with
  | ret => exact .ret _ _
  | coin _ ih => exact .coin ih
  | draw _ ih => exact .draw ih
  | @fly hs m k h _ ih =>
    simp only [List.length_append, List.length_singleton] at ih
    by_cases e : m.echo = some .four
    · have := h.2.2.1 e
      rw [if_pos ⟨this.1, this.2.le⟩]
      exact .four fun r => by have := ih r; rwa [if_neg (by omega)] at this
    · refine .fly e fun r => ?_
      have := ih r
      by_cases a : t.to.isSome ∧ hs.length + 1 ≤ before t
      · rw [if_pos a] at this
        rwa [if_pos ⟨a.1, by omega⟩]
      · rw [if_neg a] at this
        split
        exacts [fours_succ this, this]
theorem once_mode (b : Bool) : (mode (F := F) ρ s π i u b).Once ρ s := fun c t j x ht => by
  have e : (if t.to.isSome then 1 else 0) = if t.to.isSome ∧ ([] : Hist G).length ≤ before t then 1 else 0 := by simp
  rw [e]
  rcases code_mode (F := F) b c with h | h <;> rw [h]
  exacts [Obeys.fours (ob_veil (D := scene ρ s t) ht x), Obeys.fours (ob_member (D := scene ρ s t) ht x)]
end Moulin.Engine.Redraw
