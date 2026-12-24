import Glaze.Game.Quantum.Proof.Sessions.HopsDesks
/-! # The first desk, with keys and seeds in cells -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Desks
open Common hiding Vec box
open Common.Hop Function Classical
open scoped ENNReal
variable {Γ : Setting} {U : Finset (Party Γ.ρ)}
namespace First

/-! ## Commitment and pads of a seed lie in one cell -/
abbrev Part (Γ : Setting) : Option (Fin Γ.ρ.K) → Type | none => Dig | some _ => Pad 10
instance (w : Option (Fin Γ.ρ.K)) : Fintype (Part Γ w) := by cases w <;> infer_instance
instance (w : Option (Fin Γ.ρ.K)) : Nonempty (Part Γ w) := by cases w <;> infer_instance
abbrev Other (Γ : Setting) := Text Γ ⊕ B32 × Dig × ℕ
abbrev Other.Ans : Other Γ → Type := Two (fun _ => Dig) fun _ => Response
def Other.law : (z : Other Γ) → PMF z.Ans := laws (fun _ => Common.unif Dig) fun _ => Common.unif Response
def toParts : Ora Γ → Other Γ ⊕ (_ : Site Γ × B32) × Option (Fin Γ.ρ.K)
  | .padCommit id i b sd => .inr ⟨((id, b, i), sd), none⟩
  | .cellPad id i b sd k => .inr ⟨((id, b, i), sd), some k⟩
  | .content id tag b mu cms sums => .inl (.inl (id, tag, b, mu, cms, sums))
  | .mask key ct n => .inl (.inr (key, ct, n))
def ofParts : (z : Ora Γ) → Two Other.Ans (fun c : (_ : Site Γ × B32) × Option (Fin Γ.ρ.K) => Part Γ c.2) (toParts z) → z.Ans
  | .padCommit .., y | .cellPad .., y | .content .., y | .mask .., y => y
def toCel : Other Γ ⊕ Site Γ × B32 → Cel U
  | .inl (.inl c) => .content c
  | .inl (.inr c) => .mask c.1 c.2
  | .inr x => .sown x.1 x.2
def joint : Crop Γ ≃ ((w : Option (Fin Γ.ρ.K)) → Part Γ w) := (Equiv.piOptionEquivProd (β := Part Γ)).symm
def ofCel : (z : Other Γ ⊕ Site Γ × B32) → (toCel (U := U) z).Ans → Two Other.Ans (fun _ => (w : Option (Fin Γ.ρ.K)) → Part Γ w) z
  | .inl (.inl _), y | .inl (.inr _), y => y
  | .inr _, y => joint y
theorem reads_curried {O X : Type} {VO : O → Type} (νO : (z : O) → PMF (VO z)) (W : X → Type) (Y : (x : X) → W x → Type) [∀ x, Fintype (W x)]
    [∀ x w, Fintype (Y x w)] [∀ x w, Nonempty (Y x w)] : Reads (laws νO fun c : (x : X) × W x => Common.unif (Y c.1 c.2))
      (laws νO fun x => Common.unif ((w : W x) → Y x w)) fun g z => eval g (curried z) := fun p =>
  ⟨_, Moment.tables.2.1 O X Bool VO νO W Y p, fun _ => fixed_via (fun z => by cases z <;> rfl) p⟩
theorem reads_typed : Reads Ora.law Cel.law fun g z => partOf z (g (cellOf (U := U) z)) := by
  have a : Embeds Ora.law (laws Other.law fun c : (_ : Site Γ × B32) × Option (Fin Γ.ρ.K) => Common.unif (Part Γ c.2)) toParts ofParts :=
    ⟨fun z z' e => by cases z <;> cases z' <;> simp_all [toParts], fun z => by cases z <;> exact PMF.map_id _⟩
  have := (a.reads.trans (reads_curried Other.law (fun _ : Site Γ × B32 => Option (Fin Γ.ρ.K)) fun _ w => Part Γ w)).trans
    (Embeds.reads (ν' := Cel.law) (e := toCel (U := U)) (m := ofCel)
    ⟨fun z z' e => by rcases z with (z | z) | z <;> rcases z' with (z' | z') | z' <;> simp_all [toCel, Prod.ext_iff], fun z => by
      rcases z with (z | z) | z
      iterate 2 exact PMF.map_id _
      simp only [toCel, Cel.law, laws]
      exact @unif_map_equiv _ _ (_) (_) (_) (_) joint⟩)
  convert this using 2 with g
  funext z; cases z <;> rfl

/-! ## Keys of hidden pairs are drawn at the start -/
abbrev Wide (U : Finset (Party Γ.ρ)) : Cel U ⊕ Hid U → Type := Two Cel.Ans fun _ => B32
abbrev Wide.law : (z : Cel U ⊕ Hid U) → PMF (Wide U z) := laws Cel.law fun _ => Common.unif B32
def plant (f : Hid U → B32) : Tab (Wide U) | .inl _ => none | .inr h => some (f h)
def Early : Cel U ⊕ Hid U → Prop | .inl (.seed _) | .inr _ => True | _ => False
theorem planted (p : Prog _ (Wide U) Bool) :
    ((Common.unif (Hid U → B32)).map plant).bind (lazy Wide.law p) = lazy Wide.law p fun _ => none := by
  rw [PMF.bind_map]
  exact Moment.fill_all (V := Wide U) (e := Sum.inr) Sum.inr_injective (fun _ => rfl) (fun _ => rfl) plant (fun _ _ => rfl)
    (fun g z c => by rcases z with z | h; exacts [rfl, absurd rfl (c h)]) p
theorem mean_keys (φ : (Hid U → B32) → ℝ≥0∞) :
    mean (Common.unif (Sess.Keys Γ)) (fun K => φ fun h => K h.1.1 h.1.2) = mean (Common.unif (Hid U → B32)) φ := by
  have := mean_unif_congr ((Equiv.curry (Party Γ.ρ) (Party Γ.ρ) B32).symm.trans
    (Equiv.piEquivPiSubtypeProd (fun p => p.1 < p.2 ∧ p.1 ∉ U ∧ p.2 ∉ U) fun _ => B32)) fun y => φ y.1
  rw [mean_unif_prod] at this
  simp only [mean_const] at this
  exact this

/-! ## The simulation -/
variable (U) in
def firstHost : (x : Desk Γ) → Sess.Keys Γ × (Site Γ → B32) → Prog (Ora Γ) Ora.Ans (x.Ans × Sess.Keys Γ × (Site Γ → B32))
  | .ask z, s | .look z, s => (·, s) <$> call z
  | .seal a, s => do
    let sd ← sample (Common.unif B32); let cm ← call (R := Ora.Ans) (.padCommit a.1 a.2.2 a.2.1 sd)
    let pads ← each Γ.ρ.K fun k => call (R := Ora.Ans) (.cellPad a.1 a.2.2 a.2.1 sd k)
    pure ((cm, pads), s.1, update s.2 a sd)
  | .open a, s => pure (s.2 a, s)
  | .pair i l ct n, s => if i ∉ U ∧ l ∉ U ∧ i ≠ l then (·, s) <$> call (R := Ora.Ans) (.mask (s.1 (min i l) (max i l)) ct n) else pure (0, s)
  | .list .., s => pure ((), s)
theorem first_eq : first U = .on (V := Ora.Ans) Ora.law ((fun K => ((), K, fun _ => 0)) <$> sample (Common.unif (Sess.Keys Γ)))
    (firstHost U) fun b _ => pure b := by
  unfold first; congr 1
theorem averages_first (D : Caller (Desk.Ans (Γ := Γ))) : ∃ a, (first U).chance D = a.toReal ∧ Averages Ora.law a fun g =>
    mean (Common.unif (Sess.Keys Γ)) fun K => val (fun x s => fixed g (firstHost U x s)) (good fun _ => True) (D ()) (K, fun _ => 0) := by
  refine ⟨_, by rw [first_eq, chance_on], _, rfl, fun g => ?_⟩
  refine (bind_true ..).trans (congrArg _ (funext fun K => (fixed_run g (firstHost U) (fun b _ => pure b) ..).trans ?_))
  refine congrArg (val _ · _ _) (funext₂ fun b s => ?_)
  exact Eq.trans (by cases b <;> simp [fixed_pure]) (pure_good (fun _ => True) b s)
/-- Keys and seeds of the first desk stand in the table, and the seeds of other sites are undrawn. -/
structure Stands (S : Set (Site Γ)) (s : Sess.Keys Γ × (Site Γ → B32)) (t : Unit × Tab (Wide U)) : Prop where
  key : ∀ h : Hid U, t.2 (.inr h) = some (s.1 h.1.1 h.1.2)
  seed : ∀ a ∈ S, a.2.1 < 2 ^ 16 ∧ t.2 (.inl (.seed (spot a))) = some (s.2 a)
  free : ∀ h, site h ∉ S → t.2 (.inl (.seed h)) = none
theorem Stands.seal {S s u T a} {i : DecidableEq (Cel U ⊕ Hid U)} (r : Stands S s (u, T)) (al : Allowed S (.seal a)) (sd : B32) :
    Stands (insert a S) (s.1, update s.2 a sd) (u, @update _ _ i T (.inl (.seed (spot a))) (some sd)) := by
  have e := site_spot al.2
  refine ⟨fun h => (Moment.upd_ne (by simp)).trans (r.key h), fun b hb => ?_, fun h hh => ?_⟩
  · by_cases c : b = a
    · subst c; exact ⟨al.2, Moment.upd_self.trans (by simp)⟩
    · have m := r.seed b (hb.resolve_left c)
      refine ⟨m.1, (Moment.upd_ne fun q => c ?_).trans (m.2.trans (by simp [update_of_ne c]))⟩
      rw [← site_spot m.1, ← e]; exact congrArg site (by simpa using q)
  · refine (Moment.upd_ne fun q => hh (.inl ?_)).trans (r.free h fun m => hh (.inr m))
    rw [← e]; exact congrArg site (by simpa using q)
theorem sure {σ τ ρ : Type} {P : σ → τ → Prop} {u : PMF (ρ × σ)} {u' : PMF (ρ × τ)} {r s t} (e : u = .pure (r, s)) (e' : u' = .pure (r, t))
    (h : P s t) : Lock P u u' := e ▸ e' ▸ Lock.pure h
theorem host₁_typed (z : Ora Γ) (s : Unit) : (((·, s) <$> typed z).via sowing).via keying =
    (fun y => (partOf z y, s)) <$> call (R := Wide U) (.inl (cellOf z)) := by cases z <;> rfl
theorem first_step (g : (z : Cel U ⊕ Hid U) → Wide U z) (S x s t) (al : Allowed S x) (r : Stands S s t) : Lock (Stands (next S x))
    (fixed (fun z => partOf z (g (.inl (cellOf z)))) (firstHost U x s)) (Common.under (half Early Wide.law g) (host₁ U) x t) := by
  obtain ⟨u, T⟩ := t
  have read (z : Ora Γ) : (lawWith (half Early Wide.law g) ((((·, u) <$> typed z).via sowing).via keying) T).map
      (fun r => (r.1.1, r.1.2, r.2)) = .pure (partOf z (g (.inl (cellOf z))), u, T) := by
    rw [host₁_typed, lawWith_map, lawWith_call, half_off (by cases z <;> exact id), PMF.pure_map, PMF.pure_map]
  cases x with
  | ask z => exact sure rfl (read z) r
  | look z => exact sure rfl (read z) r
  | list a cm => exact sure rfl (PMF.pure_map ..) r
  | «open» a =>
    have e : Common.under (half Early Wide.law g) (host₁ U) (.open a) (u, T) = .pure (s.2 a, u, T) := by
      show ((half Early Wide.law g (.inl (.seed (spot a))) T).bind _).map _ = _
      rw [half_some trivial (r.seed a al).2, PMF.pure_bind]; exact PMF.pure_map ..
    exact sure rfl e r
  | pair i l ct n =>
    simp only [Common.under, host₁, host₂, still, base, firstHost]
    by_cases h : i ∉ U ∧ l ∉ U ∧ i ≠ l
    · rw [if_pos h, dif_pos h]
      show Lock _ _ (((half Early Wide.law g (.inr (hid h)) T).bind _).map _)
      rw [half_some trivial (r.key _), PMF.pure_bind]
      show Lock _ _ (((half Early Wide.law g (.inl (.mask _ _)) T).bind _).map _)
      rw [half_off id, PMF.pure_bind]
      exact sure rfl (PMF.pure_map ..) r
    · rw [if_neg h, dif_neg h]
      exact sure rfl (PMF.pure_map ..) r
  | «seal» a =>
    have e := site_spot al.2
    show Lock _ ((Common.unif B32).bind _) (((half Early Wide.law g (.inl (.seed (spot a))) T).bind _).map _)
    rw [half_none trivial (r.free _ (e.symm ▸ al.1)), PMF.bind_map, PMF.map_bind]
    refine Lock.bind _ fun sd => ?_
    show Lock _ (fixed _ (each Γ.ρ.K _ >>= _)) (((half Early Wide.law g (.inl (.sown (site (spot a)) sd)) _).bind _).map _)
    rw [half_off id, PMF.pure_bind, fixed_bind, fixed_eval _ (noDraw_each fun k => noDraw_call (V := Ora.Ans) (.cellPad a.1 a.2.2 a.2.1 sd k)), eval_each, PMF.pure_bind, e]
    refine sure rfl (PMF.pure_map ..) ?_
    dsimp only [next]
    convert r.seal al sd
end First
open First in
theorem first_le (U : Finset (Party Γ.ρ)) (D : Caller (Desk.Ans (Γ := Γ))) (o : Orderly (D ()) ∅) : (first U).chance D ≤ desk₁ U D := by
  obtain ⟨a, e, u⟩ := averages_first (U := U) D
  have left : Embeds (Cel.law (U := U)) Wide.law Sum.inl fun _ y => y := ⟨Sum.inl_injective, fun _ => PMF.map_id _⟩
  rw [e]
  refine ENNReal.toReal_mono won_ne_top ((u.read (reads_typed.trans left.reads)).le' (averages_kept Early _ planted (fun T hT z c => ?_) ..)
    fun g => ?_)
  · obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hT
    rcases z with z | h
    exacts [rfl, absurd trivial c]
  · rw [mean_map, ← mean_keys]
    exact mean_mono _ fun K _ => ordered Stands (fun _ _ _ _ => id) (first_step g) _ _ _ _ o ⟨fun _ => rfl, nofun, fun _ _ => rfl⟩
end Glaze.Game.Quantum.Sessions.Desks
