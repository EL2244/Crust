import MoulinCores.Proof.Engine.Provided.Whole
import MoulinCores.Witness.Engine.Supply.Met

/-! # From one supply to a provision

A supply for one pair of sets, read as one program reads it, is a provision. It keeps the premises and the sizes of this supply. -/
noncomputable section
namespace MoulinCores.Run.Pulled
open Common Finset Function Classical SeedEngine SeedEngine.Setting Run.Frame Provide
open SeedEngine.Specified (Dealing)
open SeedEngine.Setup.Setting (Hedging)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') (P : (F.setting C C').Program)

variable (C C') in
/-- A label under the engine's name, with its values. -/
def useAt : F.Use → (F.setting C C').Use
  | .seed n U => .seed n U | .join n j v => .join n j v | .pad r g a => .pad r g a | .verdict g v a => .verdict g v a | .cover r g S => .cover r g S
@[inherit_doc useAt] def valueOf : (u : F.Use) → Setting.Use.Ans _ (useAt C C' u) ≃ u.Ans
  | .seed n U => (valueAt (.seed n U)).symm | .join n j v => (valueAt (.join n j v)).symm | .pad r g a => (valueAt (.pad r g a)).symm
  | .verdict g v a => (valueAt (.verdict g v a)).symm | .cover r g S => (valueAt (.cover r g S)).symm
/-- The hash and the streams, as the program `P` reads them. -/
@[reducible] def streamed : F.Streamed where
  Page := K.hash.Page
  No := K.hash.No
  first := K.hash.first
  join := K.hash.join
  Fresh := K.hash.Fresh
  Beside := K.hash.Beside
  Key := K.streams.Key
  Other := K.streams.Other
  reach l := K.streams.reach (l.map (useAt C C') id)
  Plain l := K.streams.Plain (l.map (useAt C C') id)
  read _ u t := valueOf (C := C) (C' := C') u (K.streams.read P (useAt C C' u) t)
  seeds u h := by obtain ⟨n, U, e⟩ := K.streams.seeds _ h; cases u <;> cases e; exact ⟨_, _, rfl⟩
  Shown := K.streams.Shown
  shown _ u := K.streams.shown P (useAt C C' u)
/-- A label under the engine's name, with its answers. -/
def labelAt : (streamed K P).Label ↪ K.streams.short.Label :=
  ⟨Sum.map (useAt C C') id, Sum.map_injective.2 ⟨by rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> cases h <;> rfl, injective_id⟩⟩
@[inherit_doc labelAt] def shortOf : (l : (streamed K P).Label) → K.streams.short.Ans (labelAt K P l) ≃ (streamed K P).Short l | .inl _ | .inr _ => .refl _
/-- The function under seeds and keys for covers. -/
def form : (streamed K P).Form K.setup.Dg :=
  { K.form with
    π := { K.form.π with
      count z := K.form.π.count (z.1, labelAt K P z.2)
      part z := K.form.π.part (z.1, labelAt K P z.2)
      apart := fun ⟨(_, _), _⟩ ⟨(_, _), _⟩ h => by
        obtain ⟨e, i⟩ := Sigma.mk.inj (K.form.π.apart (a₁ := ⟨_, _⟩) (a₂ := ⟨_, _⟩) h)
        obtain ⟨rfl, e⟩ := Prod.mk.inj e
        cases (labelAt K P).injective e; cases i; rfl
      join z := (K.form.π.join (z.1, labelAt K P z.2)).trans (shortOf K P z.2) }
    seeds z i h := by
      obtain ⟨U, e⟩ := K.form.seeds _ i h
      rcases z with ⟨_, (_ | _ | _ | _ | _) | ⟨_ | _, _⟩⟩ <;> first | trivial | cases e
    count _ := K.form.count _ }
variable (split : F.Sketch → p.Party → ℕ → F.Str → List ((x : F.Spot) × (F.kind x.sort).V)) (fill : F.Sketch → p.Party → ℕ → F.Reply → F.Str → F.Str)
/-- The provision, for any way to take strings. -/
def provision : F.Provision where
  toStreamed := streamed K P
  split := split
  fill := fill
  setup := K.setup
  same := K.serves.same
  fits := K.serves.fits
  all := K.serves.all
  set := K.serves.set
  has τ h U := (K.serves.has τ h U).trans (congrArg (Finset.map K.serves.same) (Finset.ext fun j => by
    rw [mem_filter, and_iff_right (mem_univ j)]
    rcases U with U | B
    exacts [mem_compl.symm, and_iff_left B.2]))
  bytes := K.serves.key
  label := (labelAt K P).trans K.serves.label
  answer l := (K.serves.answer _).trans (shortOf K P l)
  form := form K P
  beside := K.beside
variable {K}
/-- The keys after the message. -/
def second (L : Keyed.Later K) : (provision K P split fill).Second := ⟨{ Key := L.Key, label := L.label, cut := L.cut }, L.release, L.pieces, L.pad, L.digest, L.name⟩
@[inherit_doc second] def first (L : First.Keyed.Later K) : (provision K P split fill).First := ⟨{ Key := L.Key, label := L.label, cut := L.cut }, L.pad, L.digest⟩

variable {D : F.Deployment} {z : Specified.Sizes}
theorem provision_ok (ok : K.Ok (D.rules C C') z) (apart : z.apart = 1) {o : F.Order} (ho : o.size ≤ F.most) :
    (provision K (o.program' ((D.plan o).at C C')) split fill).Ok D z := by
  obtain ⟨short, few, same⟩ := ok.enough
  refine ⟨ok.setup, ⟨ok.link, apart, ok.reads.pos⟩, fun _ u => near_equiv (valueOf u) (ok.reads.near (.inl o) _ (if_pos ho) _),
    fun _ u => leak_equiv (valueOf u) (ok.timed.near (.inl o) _ (if_pos ho) _), ⟨short, few, fun o ho t ht => ?_⟩, fun _ => ok.most _⟩
  obtain ⟨a, b⟩ := same (.inl o) _ (if_pos ho) t ht
  have one (r u) : (D.plan o).coins r (u, t) = (D.plan o).coins r ((Coins.at C C').symm 0, t) := by
    have := (Coins.at C C').injective (a r (Coins.at C C' u))
    rwa [Equiv.symm_apply_apply] at this
  exact ⟨fun r u => (one r u).trans (one r 0).symm, b⟩

open Bytewise in
/-- The premises of the four claims on deployment and provision, a bound on the price, and for each pair of sets the premises of `ErrorsAtSize` at degree 260. A KEM
and a dealer with 64 fresh bytes exist for each keyed function. In the claims on keys the price is read at the moves plus the reads of keys, so there `m` counts both.
The price is one term of the bounds: `kemRest` or `dealRest` and the terms after the engine stand beside it. -/
structure Ready (D : F.Deployment) (V : F.Provision) (u m : ℕ) : Prop where
  deployment : D.Ok sizes.k
  provision : V.Ok D sizes
  price : V.form.blocks = 0 ∧ ∀ n, V.cost sizes u m n (2 ^ 62) ≤ bits 121
  origins : (∃ τ, V.fits τ) ∧ (∀ f, ∃ (W : V.setup.Wiring) (E : Hedging W), W.F = f ∧ W.κ.failure ≤ bits 174 ∧ Fintype.card E.Fresh = 2 ^ 512) ∧
    ∀ derive f, ∃ E : Dealing V.setup, E.derive = derive ∧ E.F = f ∧ Fintype.card E.Fresh = 2 ^ 512
  each : ∀ (C : Finset p.Party) (C' : Sets p.Party p.f) O, C ⊆ C'.1 → Met (V.supply C C' O) (D.rules C C') sizes u m

open Bytewise in
set_option exponentiation.threshold 300 in
theorem ready (errors : ErrorsAtSize) (h : Narrow F) (dk : D.Ok sizes.k) {u m} (hm : m ≤ 2 ^ 113) (met : Met K (D.rules C C') sizes u m) (plain : K.form.blocks = 0)
    (all : ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → ∃ K : F.Supply C C', Met K (D.rules C C') sizes u m) {o : F.Order} (ho : o.size ≤ F.most) :
    Ready D (provision K (o.program' ((D.plan o).at C C')) split fill) u m := by
  have ok := provision_ok split fill met.ok rfl ho
  set V := provision K (o.program' ((D.plan o).at C C')) split fill
  have each (C₁ : Finset p.Party) (C₁' : Sets p.Party p.f) (O) (within : C₁ ⊆ C₁'.1) : Met (V.supply C₁ C₁' O) (D.rules C₁ C₁') sizes u m := by
    obtain ⟨_, other⟩ := all C₁ C₁' within
    obtain ⟨τ, kem, deal⟩ := met.ready
    obtain ⟨W, E, -, a, b⟩ := kem (Classical.arbitrary _)
    obtain ⟨E', -, -, c⟩ := deal (Classical.arbitrary _) (Classical.arbitrary _)
    exact { other with
      ok := (provides p F D V sizes ok C₁ C₁' O).1
      types := met.types
      ready := ⟨τ, fun f => ⟨⟨W.κ, W.ek, f⟩, { E with }, rfl, a, b⟩, fun derive f => ⟨⟨E'.Fresh, derive, f⟩, rfl, rfl, c⟩⟩ }
  refine ⟨dk, ok, ⟨plain, fun n => ?_⟩, met.ready, each⟩
  have one := each C C' ∅ met.joined.setting.within
  obtain ⟨E, -, -, c⟩ := one.ready.2.2 (Classical.arbitrary _) (Classical.arbitrary _)
  have a := (one.errors errors plain n).2 E (pure True) 0 0 c (Nat.zero_le _) (Nat.zero_le _)
  rw [Supply.dealError, cost_eq rfl rfl, Specified.dealtCost] at a
  have b : ((1 + p.N.choose 2 * (p.N + 1) + #F.family : ℕ) : ℝ) ≤ 2 ^ 14 := by
    have n := h.parties
    have := Nat.mul_le_mul (Nat.choose_le_choose 2 n) (Nat.add_le_add_right n 1)
    rw [show Nat.choose 31 2 = 465 by decide] at this
    rw [h.plain.2, card_empty]
    exact_mod_cast (by omega : 1 + p.N.choose 2 * (p.N + 1) + 0 ≤ 2 ^ 14)
  have m' : (m : ℝ) ≤ 2 ^ 113 := by exact_mod_cast hm
  have s : (0 : ℝ) ≤ (F.setting C C').perStep := Nat.cast_nonneg _
  have d : (((1 + p.N.choose 2 * (p.N + 1) + #F.family : ℕ) : ℝ) - (F.setting C C').perStep) * m * sizes.δ ≤ 2 ^ 14 * 2 ^ 113 * (1 / 2 ^ 257) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) m' (Nat.cast_nonneg _) (by positivity)) (by norm_num [sizes])
  rw [Join.bits_ofNat 122] at a
  rw [Join.bits_ofNat 121]
  have f : (1 : ℝ) / 2 ^ 122 + 2 ^ 14 * 2 ^ 113 * (1 / 2 ^ 257) ≤ 1 / 2 ^ 121 := by norm_num
  simp only [Nat.cast_zero, zero_mul, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at a
  linarith

end MoulinCores.Run.Pulled
