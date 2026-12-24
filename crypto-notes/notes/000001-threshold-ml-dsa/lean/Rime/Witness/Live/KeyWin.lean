import Rime.Model.OpenForm
import Rime.Witness.Live.KeyRun
import Shared.Games.Signatures.FormatZRime
noncomputable section
namespace Rime.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common
attribute [local irreducible] keyCheck gaussianSample
theorem forged_exists (o : Out) : ∃ y, Strong.sigDecode y = some ⟨take 48 o, 0, fun _ => false⟩ := by
  obtain ⟨v, lv, ev⟩ := Strong.Format.z_bytes 0 fun i => by simp [centred]
  have hc : (take 48 o).length = 48 := by rw [take, List.length_take, List.length_ofFn]; rfl
  have d : (take 48 o ++ (v ++ List.replicate 61 0)).drop 3248 = List.replicate 61 0 := by
    rw [← List.append_assoc]; exact List.drop_left' (by rw [List.length_append, hc, lv])
  have e : Strong.unpackH true true (List.replicate 61 0) = some fun _ => false := by
    simp [-List.reduceReplicate, Strong.unpackH]
  refine ⟨take 48 o ++ (v ++ List.replicate 61 0), ?_⟩
  rw [Strong.sigDecode_form, if_pos (by simp [hc, lv]), d, e, List.take_left' hc, List.drop_left' hc, List.take_left' lv, ev]; rfl
def forged (o : Out) : Bytes := (forged_exists o).choose
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {hash : Bytes → Prog Z V Out} {o : Out}
theorem ev_pointOf (h : ∀ y, ev g (hash y) = o) (k : PK) (msg : Bytes) : ∃ x, ev g (pointOf hash k msg (forged o)) = some x := by
  simp [pointOf, forged, (forged_exists o).choose_spec, verify, recompute, digest, h, size, centred]
theorem ev_verdict {G : Setting} (T : Signer G) (hT : ∀ msg x, ¬ T.Released [] msg x) (c : Win) (h : ∀ y, ev g (hash y) = o)
    (k : PK) : ev g (verdict T c hash k [] [] [] (forged o) (forged o)) = true := by
  obtain ⟨x, e⟩ := ev_pointOf g h k (format [] [])
  cases c <;> simp [verdict, e, hT]
theorem open_given (ℓ W msg x) : ¬ (Open.signer ℓ W).Released [] msg x := fun ⟨_, _, _, _, _, _, _, h, _⟩ => by simp at h
theorem masked_given (ρ W msg x) : ¬ (Masked.signer ρ W).Released [] msg x := fun ⟨_, _, _, ⟨_, h⟩, _⟩ => by simp at h
theorem last_eq {G : Setting} (T : Signer G) (c o s p) (h : s.description = some p) : (game T c).last o s = Hop.lower (do
    (← (check p o.recoveryData).run).elim (pure false) fun g =>
      verdict T c (fun y => call (Ora.f y)) g.pk (under s.log g.gid) o.ctx o.msg o.first o.second) := by
  simp only [game, h]; rfl
theorem last_mem {G : Setting} (T : Signer G) (c) (g : (z : Ora T) → z.Ans) (o s p) (h : s.description = some p) (e : ev g (do
    (← (check p o.recoveryData).run).elim (pure false) fun g =>
      verdict T c (fun y => call (Ora.f y)) g.pk (under s.log g.gid) o.ctx o.msg o.first o.second) = true) :
    true ∈ (fixed (onGame g) ((game T c).last o s)).support :=
  ((congrArg (fun q => (fixed (onGame g) q).support) (last_eq T c o s p h)).trans
    (congrArg PMF.support (fixed_lower g _))).ge (Set.mem_of_eq_of_mem e.symm (ev_mem _ _))
theorem ev_last {y : Toy} (T : Signer y.G) (hT : ∀ msg x, ¬ T.Released [] msg x) (c : Win) {sess} :
    ev (toyTable T sess fun _ => 0) (do
      (← (check (p0 y) (rec0 y)).run).elim (pure false) fun g =>
        verdict T c (fun y => call (Ora.f y)) g.pk [] [] [] (forged 0) (forged 0)) = true := by
  have := val_check (T := T) (sess := sess) (fips := fun _ => 0)
  rw [val] at this; rw [ev_bind, this]
  exact ev_verdict (toyTable T sess fun _ => 0) (hash := fun y => call (Ora.f y)) (o := 0) T hT c (fun _ => rfl) (group0 y).pk
attribute [local irreducible] verdict check in
theorem game_wins {y : Toy} (hy : y.Fit) (T : Signer y.G) (hT : ∀ msg x, ¬ T.Released [] msg x) (c : Win) :
    ∃ A, 0 < (game T c).chance A := by
  let sess := fun x => (T.law x).support_nonempty.some
  have h₀ := first_mem (T := T) (sess := sess) (fips := fun _ => 0) c
  have h₁ := (goes_key (T := T) (sess := sess) (fips := fun _ => 0) hy).game c
  have h₂ := last_mem T c _ ⟨rec0 y, [], [], forged 0, forged 0⟩ (keyState T) (p0 y) rfl (ev_last (sess := sess) T hT c)
  have h₃ := toyTable_support T sess (fun _ => 0) fun x => (T.law x).support_nonempty.some_mem
  exact wins_of (game T c) _ h₃ _ h₀ h₁ h₂
abbrev lineToy (ℓ : Line) (C : Finset (Fin ℓ.n)) (h : Fin ℓ.n) (F : Prf) : Toy :=
  ⟨ℓ.n, ℓ.t, ℓ.dist, false, fun i S C => if (S \ C).min = some i then 1 else 0,
    fun i S => Open.checkAt ℓ (Open.placeOf ℓ i S), Open.checkAt ℓ (ℓ.place 0), C, h, F⟩
abbrev rowToy (ρ : Row) (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (F : Prf) : Toy :=
  ⟨ρ.n, ρ.t, ρ.dist, true, fun i S C => if i ∉ C then ρ.L / #(S \ C) else 0,
    fun _ _ => keyCheck ρ.nb ρ.nom ρ.tilt ρ.off, ρ.keeps, C, h, F⟩
theorem draw_zeroStr {d : PieceDist} (h : d = .uniform ∨ ((d.v₁, 256), d.v₂, 256) ∈ widths) :
    d.draw (zeroStr ((d.v₁, 256), d.v₂, 256)) = some 0 := by
  cases d with
  | gauss a b => exact samp_zeroStr _ (h.resolve_left nofun)
  | uniform => exact (congrArg stockPiece (if_pos rfl)).trans bounded_zero
theorem lineToy_fit : ∀ ℓ ∈ lines.take 2, ∀ C h (F : Prf), (∀ K lab, F.use K (.piece lab) = zeroStr ((ℓ.vp1, 256), ℓ.vp2, 256)) →
    (∀ K c lab, F.use K (.id c lab) = (0 : Dig)) → (lineToy ℓ C h F).Fit := by
  intro ℓ hl C h F h₁ h₂
  have : ((ℓ.vp1, 256), ℓ.vp2, 256) ∈ widths ∧ 1 ≤ ℓ.t ∧ ℓ.t ≤ ℓ.n ∧ ℓ.n ≤ 99 ∧ ℓ.off + ℓ.tilt + 1176 ≤ 0 := by
    clear h₁ h₂; clear C h F; revert ℓ; decide
  exact ⟨fun K lab => (by rw [h₁]; exact draw_zeroStr (.inr this.1)), h₂, this.2.1, this.2.2.1, this.2.2.2.1, fun _ _ => keyCheck_zero _ _ _ _ this.2.2.2.2,
    keyCheck_zero _ _ _ _ this.2.2.2.2⟩
theorem rowToy_live : ∀ ρ ∈ liveRows, ∀ C h (F : Prf), (∀ K lab, F.use K (.piece lab) = zeroStr ((ρ.vp1, 256), ρ.vp2, 256)) →
    (∀ K c lab, F.use K (.id c lab) = (0 : Dig)) → (rowToy ρ C h F).Fit := by
  intro ρ hl C h F h₁ h₂
  have : (ρ.dist = .uniform ∨ ((ρ.vp1, 256), ρ.vp2, 256) ∈ widths) ∧ 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 99 ∧ ρ.off + ρ.tilt + 1176 ≤ 0 := by
    clear h₁ h₂; clear C h F; revert ρ; exact anyK (by decide) fun _ _ h => h
  exact ⟨fun K lab => (by rw [h₁]; exact draw_zeroStr this.1), h₂, this.2.1, this.2.2.1, this.2.2.2.1, fun _ _ => keyCheck_zero _ _ _ _ this.2.2.2.2,
    by simp only [Row.keeps, keyCheck_zero _ _ _ _ this.2.2.2.2, Bool.or_true]⟩
theorem rowToy_fit : ∀ ρ ∈ rows.take 2, ∀ C h (F : Prf), (∀ K lab, F.use K (.piece lab) = zeroStr ((ρ.vp1, 256), ρ.vp2, 256)) →
    (∀ K c lab, F.use K (.id c lab) = (0 : Dig)) → (rowToy ρ C h F).Fit := fun ρ m => rowToy_live ρ (live_of_take m)
end Rime.Live
