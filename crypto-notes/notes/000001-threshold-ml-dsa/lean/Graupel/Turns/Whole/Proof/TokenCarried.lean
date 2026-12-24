import Common.Tools.Encoding
import Graupel.Turns.Whole.Proof.TokenLayer
/-! # Graupel with tokens: the layer plays the signer with tokens until its flag is up -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens
open Classical Finset Function Common Common.Hop
open Graupel.Lock (Stage)
open Graupel.Turns (Token lockLength)
open scoped ENNReal
variable {C : Caps} {E : Two.Sign.Engine} {g : (z : Top) → z.Ans E}

abbrev Entries := Name → Option (Entry (Vec 5 Fq))
/-- The layer's entry is that of the signer, and a masked z that it holds is the signer's z under the mask of a string. -/
def Match (g : (z : Top) → z.Ans E) (st : Stage (Vec 5 Fq)) (τ : Name) (a : Option (Entry (Vec 5 Fq))) (b : Option (Entry Spare)) :
    Prop := ∃ y : Spare, b = a.map (·.put y) ∧ ∀ o ∈ a,
  (∀ v ∈ y, ∃ sd, v.2 = raised o.y + g (hidden τ o.j sd)) ∧ ∀ n c z, st = .ready n c z → o.y = z
def Carry (g : (z : Top) → z.Ans E) (s : (Holder × GeneratorSeed) × (Tries E.Block × Unit) × Entries)
    (u : (Cells × Bool) × (Holder × GeneratorSeed) × Tries E.Block × Unit) : Prop :=
  u.2 = (s.1, s.2.1) ∧ ∀ τ, Match g (s.2.1.1.stage τ) τ (s.2.2 τ) (u.1.1 τ)
variable {st st' : Name → Stage (Vec 5 Fq)} {e : Entries} {e' : Cells} {τ : Name}
theorem Match.set (h : ∀ τ, Match g (st τ) τ (e τ) (e' τ)) (same : ∀ k, k ≠ τ → st' k = st k) {a b} (now : Match g (st' τ) τ a b) (k) :
    Match g (st' k) k (update e τ a k) (update e' τ b k) := by
  by_cases c : k = τ
  · subst c; rwa [update_self, update_self]
  · rw [update_of_ne c, update_of_ne c, same k c]; exact h k
theorem shown_part (n : ℕ) (y : Fin (n + 3840) → Lock.Symbol) : shown n (y ∘ Fin.castAdd 3840) = shown n y := by
  funext π
  by_cases c : π.val < n
  · exact (dif_pos ⟨c, c⟩).trans (Eq.symm (dif_pos ⟨c, by omega⟩))
  · exact (dif_neg fun h => c h.1).trans (Eq.symm (dif_neg fun h => c h.1))
attribute [local irreducible] each in
/-- The symbols on the places of the lock do not depend on the further places. -/
theorem placed_part {l w n pos fits fits'} {u : Fin n → ℝ} {u' : Fin (n + 3840) → ℝ} (h : ∀ π, u' (Fin.castAdd 3840 π) = u π) (M)
    (F : LockShare → ℝ≥0∞) : mean (placed C ⟨l, w, n, u, pos, fits⟩ M) (fun y => F (shown n y)) =
      mean (placed C ⟨l, w, n + 3840, u', pos, fits'⟩ M) fun y => F (shown n y) := by
  refine Eq.trans ?_ ((Tool.mean_each_part _ (Fin.castAdd_injective n 3840) fun y => F (shown n y)).symm.trans
    (congrArg _ (funext fun y => congrArg F (shown_part n y))))
  exact congrArg (mean · _) (congrArg (each n) (funext fun π => by simp only [h]; rfl))
variable (C E)
/-- Graupel's signer at a fixed table. -/
def signed (g : (z : Top) → z.Ans E) (x : Sign.Call Top Batch) (t : (Holder × GeneratorSeed) × Tries E.Block × Unit) :=
  fixed g (hosting C (signing C E) (·.1.pk) x t)
variable {C E}
theorem mean_signed (x k t F) : mean (signed C E g x (k, t)) F =
    mean (fixed g ((signing C E k).serve C k.1.pk x t)) fun r => F (r.1, k, r.2) := by
  rw [signed, hosting, fixed_map, mean_map]
theorem carry_step (spread : Spread g) (x : Call) (s u F F') (rel : Carry g s u) (one : ∀ r, F r ≤ 1)
    (won : ∀ r, r.2.1.2 = true → 1 ≤ F' r) (next : ∀ r s' u', Carry g s' u' → F (r, s') ≤ F' (r, u')) :
    mean (fixed g ((fun r => (r.1, s.1, r.2)) <$> answer C E s.1 x s.2)) F ≤ mean (above (signed C E g) x u) F' := by
  obtain ⟨k, ⟨t, ⟨⟩⟩, e⟩ := s
  obtain ⟨⟨e', up⟩, _⟩ := u
  obtain ⟨rfl, rel⟩ := rel
  dsimp only at rel
  have still (r) : F (r, k, (t, ()), e) ≤ F' (r, (e', up), k, t, ()) := next _ _ _ ⟨rfl, rel⟩
  rw [fixed_map, mean_map]
  rcases x with z | x | ⟨x, A, j⟩ | x | ⟨τ, w⟩
  · rw [above_ora]
    refine (mean_pure ..).trans_le (le_trans ?_ (Eq.ge (mean_pure ..)))
    exact still _
  · rw [above_more, mean_signed, answer, fixed_map, mean_map]
    refine mean_mono _ fun r hr => next _ _ _ ⟨rfl, fun τ => ?_⟩
    exact (Tool.leaves_fixed (more_keeps _ C _ t () x) r hr).1 ▸ rel τ
  · rw [above_moment, mean_signed, answer, fixed_bind, mean_bind]
    refine mean_mono _ fun ⟨r, t'⟩ hr => ?_
    rcases Tool.leaves_fixed (moment_keeps _ C _ t () x) _ hr with ⟨rfl, rfl⟩ | ⟨ne, -, -, same⟩
    · exact (mean_pure ..).trans_le (still _)
    obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 ne
    refine (mean_bind ..).trans_le (mean_mono _ fun tk _ => (mean_pure ..).trans_le (next _ _ _ ⟨rfl, ?_⟩))
    refine Match.set rel same ⟨none, rfl, ?_⟩
    rintro _ ⟨⟩
    exact ⟨nofun, fun n c z h => by dsimp only at h ⊢; rw [h]⟩
  · obtain ⟨y, a', m⟩ := rel x.τ
    have idle (c : ∀ n a z, t.stage x.τ = .ready n a z → ∀ o ∈ e x.τ, ¬ lockLength #o.A ≤ 10380) :
        answer C E k (.lock x) ((t, ()), e) = pure (none, (t, ()), e) := by
      rw [answer]; split
      · next n a z o u v => exact dif_neg (c n a z u o v)
      · rfl
    by_cases c : ∀ o ∈ e x.τ, ¬ lockLength #o.A ≤ 10380
    · rw [idle fun _ _ _ _ => c, above_unlocked _ _ _ (by rw [a']; simpa [Entry.put] using c)]
      exact (mean_pure ..).trans_le (still _)
    simp only [not_forall, not_not] at c
    obtain ⟨o, a, c⟩ := c
    rw [above_lock (o := o.put y) _ _ _ (by rw [a', a]; rfl) c, mean_signed]
    by_cases r : ∀ n a z, t.stage x.τ ≠ .ready n a z
    · rw [idle fun n a z h => (r n a z h).elim, serve_locked _ _ _ _ (y := (o.put y).close x c) r]
      refine (mean_pure ..).trans_le (le_trans ?_ (Eq.ge (mean_pure ..)))
      exact still _
    simp only [not_forall, not_not] at r
    obtain ⟨n, b, z, r⟩ := r
    have read {δ : Type} : Yields (fixed g : Prog Top (Top.Ans E) δ → _)
        (each 5 fun i => call (Sum.inl (Sum.inl (Sum.inr ⟨(x.τ, n), lockTag i x.l'⟩)))) _ := .each fun i => .call g _
    rw [serve_lock _ _ _ _ (y := (o.put y).close x c) r, fixed_map, mean_map]
    simp only [answer, r, Option.mem_def.1 a, dif_pos c]
    rw [read]
    refine le_trans ?_ (mean_bind ..).ge
    refine le_mean _ fun sd _ => le_trans ?_ (congrArg (mean · _) (read _)).ge
    refine (mean_bind ..).trans_le (le_trans ?_ (mean_bind ..).ge)
    refine (congrArg _ (funext fun v => mean_pure ..)).trans_le ((placed_part (u' := ((o.put y).close x c).u sd) (fun π => if_pos π.2) _
      fun v => F (some v, k, (t.closed ((o.put y).close x c), ()), e)).trans_le
        (mean_mono _ fun v _ => le_trans ?_ (Eq.ge (mean_pure ..))))
    refine next _ _ _ ⟨rfl, fun τ => ?_⟩
    have := Match.set (st' := update t.stage x.τ .over) rel (fun k h => update_of_ne h ..) (a := some o)
      ⟨some (further _ v, raised z + g (hidden x.τ o.j sd)), rfl, ?_⟩ τ
    · rw [show update e x.τ (some o) = e by rw [← a]; exact update_eq_self ..] at this; exact this
    rintro _ ⟨⟩
    exact ⟨fun _ h => ⟨sd, by cases h; rw [(m o a).2 n b z r]⟩, fun _ _ _ h => by simp at h⟩
  · obtain ⟨y, a', m⟩ := rel τ
    by_cases c : ∀ o ∈ e τ, o.tested
    · rw [above_untested _ _ _ (by rw [a']; simpa [Entry.put] using c), answer, fixed_pure, mean_pure]
      refine le_trans (le_of_eq ?_) (still _)
      split
      · next o a => rw [if_pos (c o a)]
      · rfl
    simp only [not_forall] at c
    obtain ⟨o, a, c⟩ := c
    have a' : e' τ = some (o.put y) := by rw [a', a]; rfl
    have done (r) : F (r, k, (t, ()), update e τ (some o.done)) ≤ F' (r, (update e' τ (some (o.put y).done), up), k, t, ()) :=
      next _ _ _ ⟨rfl, Match.set rel (fun _ _ => rfl) ⟨y, rfl, by rintro _ ⟨⟩; exact m o a⟩⟩
    rw [answer, fixed_pure, mean_pure]
    simp only [Option.mem_def.1 a, if_neg c]
    by_cases p : o.Passes w
    swap; · rw [above_fails _ _ _ a' c p, if_neg p]; exact done _
    cases y with
    | none => rw [above_bare _ _ _ a' c p rfl]; exact (one _).trans (won _ rfl)
    | some v =>
      rw [above_spare _ _ _ a' c p rfl, if_pos p]
      refine le_trans ?_ (Eq.ge (mean_pure ..))
      split_ifs with d
      swap; · exact (one _).trans (won _ rfl)
      obtain ⟨sd, h⟩ := (m o a).1 v rfl
      have back : v.2 - g (hidden τ o.j (decode v.1)) = raised o.y := by
        have := d.sub (even_raised o.y)
        rw [h, sub_right_comm, add_sub_cancel_left] at this
        rw [h, ← spread _ _ _ _ this, add_sub_cancel_right]
      refine (done _).trans_eq (congrArg (fun z => F' (some (some z), _)) ?_)
      exact (raised_back o.y).symm.trans (by rw [← back]; rfl)
/-- The last step below: the output is the flag, or a forgery on the state that μ leaves. -/
def ending (C : Caps) (μ : Tries E.Block × Unit → Tries E.Block × Unit) (o : Output)
    (s : (Holder × GeneratorSeed) × Tries E.Block × Unit) : Prog Top (Top.Ans E) Bool :=
  if o = flag then pure true else (signing C E s.1).forges s.1.1.pk o (μ s.2)
variable {μ : Tries E.Block × Unit → Tries E.Block × Unit} {v : Up.Held.Ends E Output}
theorem ending_flag (s) : fixed g (ending C μ flag s) true = 1 := by
  rw [ending, if_pos rfl]; exact PMF.pure_apply_self _
variable (same : ∀ k o s, v o k.1.pk s.1.mus = (signing C E k).forges k.1.pk o (μ s))
include same
theorem carry_last (o : Output) (s u) (rel : Carry g s u) :
    fixed g (v o s.1.1.pk s.2.1.1.mus) true ≤ fixed g (ending C μ (out flag o u.1.2) u.2) true := by
  obtain ⟨⟨e', up⟩, _⟩ := u
  obtain ⟨rfl, -⟩ := rel
  cases up
  swap; · exact (PMF.coe_le_one ..).trans_eq (ending_flag _).symm
  by_cases c : o = flag
  · rw [same, (yields_forges (signing C E s.1) _ _ _ fun y => .call g _).fixed, c]
    have no (v) : ¬ Valid v s.1.1.pk ([], ⟨[], 0, fun _ => false⟩) := fun h => by
      simpa [length_take48] using congrArg List.length h.2
    simp [flag, forgesOf, no]
  · simp only [same, ending, out, if_neg c, Bool.false_eq_true, if_false, le_refl]
theorem carry_run (spread : Spread g) (B : Caller E) (y : Public E × Holder × GeneratorSeed) :
    val (fun x s => fixed g ((fun r => (r.1, s.1, r.2)) <$> answer C E s.1 x s.2))
      (fun o s => fixed g (v o s.1.1.pk s.2.1.1.mus) true) (B y.1) (y.2, (Tries.start, ()), fun _ => none) ≤
    val (above (signed C E g)) (fun o u => fixed g (ending C μ (out flag o u.1.2) u.2) true) (B y.1)
      ((fun _ => none, false), y.2, Tries.start, ()) :=
  Tool.val_le_won (Carry g) (fun u => u.1.2 = true) (fun _ _ => PMF.coe_le_one ..)
    (fun a u w => by rw [w]; exact (ending_flag _).ge) (above_up _) (carry_last same) (carry_step spread) _ _ _
    ⟨rfl, fun _ => ⟨none, rfl, nofun⟩⟩
attribute [local irreducible] Two.Sign.start in
/-- The step holds for each last step that tests a forgery. -/
theorem carry_le (B : Caller E) : (tokens C E v).chance B ≤ (Game.on (Top.dist E)
    ((fun r => (r.1, r.2, Tries.start, ())) <$> Two.Sign.start E) (hosting C (signing C E) (·.1.pk)) (ending C μ)).chance
      ((toTokens E flag).run B) + eMask := by
  refine (chance_on ..).trans_le (le_trans (off_clash fun g spread => ?_) (add_le_add_left (chance_layered ..).ge _))
  refine (Tool.fixed_play ..).trans_le (le_trans ?_ (fixed_layered ..).ge)
  rw [fixed_map, fixed_map, mean_map, mean_map]
  exact mean_mono _ fun y _ => carry_run same spread B y
omit same
theorem carried : Carried := fun _ _ B => carry_le (μ := blank) (fun _ o _ => by cases o <;> rfl) B
end Graupel.Proof.Sign.Tokens
