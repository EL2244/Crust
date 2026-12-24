import MoulinCores.Witness.Engine.Supply.Met
import MoulinCores.Witness.Engine.First.Deployed

/-! # The premises on the engine as specified are met on the rows 17 of 25 and 13 of 25 -/
noncomputable section
namespace MoulinCores.Run.Bytewise
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Run.Frame MoulinCores.Witness Run.Witness
attribute [-instance] Slots.primeQ

theorem rank_le {n : ℕ} {K : Type} [Field K] [Finite K] (G : Witness.Cover n K) : 2 ^ Fintype.card G.ι ≤ Nat.card K := by
  have inj : Injective fun v : G.ι → ZMod 2 => G.red (G.basis.equivFun.symm fun i => ((v i).val : ZMod (2 ^ (n + 1)))) := fun v w h => funext fun i => by
    obtain ⟨t, ht⟩ := G.ker _ ((map_sub G.red _ _).trans (sub_eq_zero.2 h))
    have := congrArg (fun y => ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero n)) (ZMod 2) (G.basis.equivFun y i)) ht
    simp only [map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply, map_natCast, ZMod.natCast_zmod_val, two_mul, map_add, Pi.add_apply,
      CharTwo.add_self_eq_zero] at this
    exact sub_eq_zero.1 this
  simpa using Nat.card_le_card_of_injective _ inj
/-- Galois rings of degree 260, with their coordinates. -/
def tower (n : ℕ) : Tower n Witness.Small Witness.Big := (exists_tower embed n).some
@[reducible, inherit_doc tower] def listed (n : ℕ) : Words (Fin 25) (Fin 1) n := (tower n).words exists_small.choose fifteen
theorem has_listed (n : ℕ) (h : n < 260) : Has (listed n).check.Λ 260 0 :=
  (Has.pi ((Nat.pow_le_pow_iff_right one_lt_two).1 ((rank_le (tower n).high).trans_eq Witness.card_big)) fun _ => .bits n h).via
    (tower n).high.basis.equivFun.symm.toEquiv
theorem listed_residues (n : ℕ) : residues (listed n).check.Λ = 2 ^ 260 := (tower n).high.residues_eq.trans Witness.card_big
theorem has_big : Has Witness.Big 1 0 := (Has.bits 259 (by norm_num)).via ((ZMod.finEquiv _).symm.toEquiv.trans ((finFunctionFinEquiv (m := 2) (n := 260)).symm.trans
  (Module.finBasisOfFinrankEq (ZMod 2) Witness.Big (GaloisField.finrank 2 (by norm_num))).equivFun.symm.toEquiv))
theorem has_odd : Has (GaloisField Common.q 11) 11 0 := (Has.fin le_rfl fun _ => .residue).via basisQ.equivFun.symm.toEquiv
theorem has_wide : Has (GaloisField prime 6) 6 6 := (Has.fin le_rfl fun _ => .wide).via
  (Module.finBasisOfFinrankEq Fp (GaloisField prime 6) (GaloisField.finrank prime (by norm_num))).equivFun.symm.toEquiv
/-- A MAC from 32 bytes. -/
def macBits : Word ≃ (Fin 256 → ZMod 2) :=
  (Equiv.piCongrRight fun _ => (finFunctionFinEquiv (m := 2) (n := 8)).symm).trans (Specified.Witness.Size.flat (a := 32) (b := 8))

section Refit
variable {p : Profile} (F : Frame p) (s : Words p.Party F.Position 16) (l : Words p.Party F.Position 40)
/-- The frame with other Galois rings, whose hash answers with pages. -/
@[reducible] def refit : Frame p := { F with short := s, long := l, Tail := Coin, tail := inferInstance, tail' := inferInstance }
theorem spots_refit : Fintype.card (refit F s l).Spot = Fintype.card F.Spot :=
  Fintype.card_congr ((proxy_equiv% (refit F s l).Spot).symm.trans (proxy_equiv% F.Spot))
variable {F}
theorem refit_ok (h : F.Ok) : (refit F s l).Ok := { h with }
theorem roomy_refit (h : Roomy F) : Roomy (refit F s l) :=
  have e : Run.Witness.rows (refit F s l) = Run.Witness.rows F := congrArg (· + _) (spots_refit F s l)
  ⟨h.layers, e ▸ h.pairs, e ▸ h.levels⟩
theorem sized_refit {C C' k n} (h : (F.setting C C').Sized k) (hs : residues s.check.Λ = n) (hl : residues l.check.Λ = n) :
    ((refit F s l).setting C C').Sized k ∧ ∀ b, residues (((refit F s l).setting C C').more b).Λ = n :=
  ⟨⟨h.two, h.odd, h.star, h.digest, h.mac⟩, fun b => by cases b; exacts [hs, hl]⟩
theorem rings_refit {P : Wire.Rings p → Prop} (h : P F.rings) : P (refit F s l).rings := h
end Refit

theorem deployed {p : Profile} {F : Frame p} (ok : p.Ok) (h : F.Ok) (room : Roomy F) [IsEmpty F.Bundle] (few : 1 ≤ p.f ∧ p.f ≤ p.N)
    (link : IsField F.K.Λ ∧ CharP F.K.Λ 2 ∧ orderOf F.w = F.star ∧ ∀ d : Fin F.sums → Fq, ∑ t, F.θ t * F.embQ (d t) = 0 → d = 0) {C C'}
    (z : (F.setting C C').Sized 260 ∧ ∀ b, residues ((F.setting C C').more b).Λ = 2 ^ 260) (odd : residues F.F.Λ = Common.q ^ 11) (read) :
    ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (Common.q ^ 11) := by
  obtain ⟨e⟩ : Nonempty (F.Row ↪ _ × _) := Embedding.nonempty_of_card_le (Plain.card_rows.trans (room.pairs.trans_eq (Fintype.card_prod _ _).symm))
  have small : Common.q ^ 11 ≤ 2 ^ 260 := le_trans (by norm_num) (pow_le (m := 253) (by norm_num))
  refine ⟨Plain.plan e (fun _ => none, fun _ b => isEmptyElim b), ok, h, few, link,
    fun o _ => Plain.plan_ok h room e _ o nofun, by norm_num, fun c => ?_⟩
  rcases c with _ | _ | b
  exacts [le_of_le_of_eq small z.1.two.symm, odd.ge, le_of_le_of_eq small (z.2 b).symm]

/-- For each way to read replies, one deployment serves each corrupt set inside a set of `f` holders. Its programs read coins by courses and name only the
rings that they test. A seed gives its values by spare strings, and time shows the refused ones. For each way to take strings, each hash of the set-up, each keyed function and up to
`2^64` runs, all premises hold for `2^127` calls of `H'` and `2^113` moves. -/
def Supplied {p : Profile} (F : Frame p) : Prop := ∃ h : Narrow F, ∀ read, ∃ D : F.Deployment, D.read = read ∧
  ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → Shaped (D.rules C C') ∧ ∃ R : Readers F C C', BySpares R.seed R.refused ∧
    ∀ I n H F₀, n ≤ 2 ^ 64 → Met (supply h R I n H F₀) (D.rules C C') sizes (2 ^ 127) (2 ^ 113)

/-- The frames of the two rows, with `t` levels and two vectors of `a` weights. -/
abbrev secondAt (t a : ℕ) : Frame chained := refit (resize wider t a) (listed 16) (listed 40)
@[inherit_doc secondAt] abbrev firstAt (t a : ℕ) : Frame (Tagged.row Tagged.chains.dev) :=
  refit (resize (Tagged.frame Tagged.chains.dev) t a) (listed 16) (listed 40)
@[inherit_doc secondAt] abbrev second := secondAt 13 (2 ^ 13)
@[inherit_doc secondAt] abbrev first := firstAt 13 9000

theorem spots_le {p : Profile} (F : Frame p) (t a s l) : Fintype.card (refit (resize F t a) s l).Spot ≤ Run.Witness.rows F :=
  (spots_refit ..).trans_le ((Nat.le_add_right ..).trans_eq (rows_resize F t a))
theorem rows_wider : Run.Witness.rows wider ≤ 2 ^ 26 := (show _ = Run.Witness.rows frame by rw [rows_eq, rows_eq]).trans_le rows_frame
theorem products_widen {p : Profile} (F : Frame p) (v t a) : products (resize (Witness.widen F v) t a) = products F := rfl
section At
variable (t a : ℕ)
theorem roomy_second (h₁ : 2 ^ 26 ≤ a * a) (h₂ : 2 ^ 26 * 1300 < 8 ^ t) : Roomy (resize wider t a) := by
  refine ⟨(by norm_num : 128 * 272 * 23 + 9 * 66 ≤ 2 ^ 20), ?_, ?_⟩ <;> rw [rows_resize]
  · have : Fintype.card (resize wider t a).A = a := Fintype.card_fin _
    exact rows_wider.trans (h₁.trans_eq (congrArg₂ (· * ·) this this).symm)
  · exact (Nat.mul_le_mul rows_wider ((products_widen frame _ t a).trans_le products_frame)).trans_lt h₂
theorem narrow_second (ht : t ≤ 16) (ha : a ≤ 2 ^ 14) : Narrow (secondAt t a) :=
  have a := (Fintype.card_fin a).trans_le ha
  ⟨has_big, has_odd, has_listed 16 (by norm_num), has_listed 40 (by norm_num), has_wide, rfl, (by norm_num : 25 ≤ 31), le_rfl, core_holders.trans_le (by norm_num),
    (spots_le ..).trans (rows_wider.trans (by norm_num)),
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (by norm_num : 128 * (272 * 21) ≤ 2 ^ 20)),
    ⟨nonceCircuit_small.choose_spec.2.1.trans_le (by norm_num), (kitCircuit_small (k := 480) (.inr (.inr rfl))).choose_spec.2.1.trans_le (by norm_num)⟩,
    ⟨a, a⟩, ⟨ht, le_rfl, le_rfl⟩, (Fintype.card_fin 1).trans_le (by norm_num), inferInstanceAs (IsEmpty Empty), rfl⟩
theorem narrow_first (ht : t ≤ 16) (ha : a ≤ 2 ^ 14) : Narrow (firstAt t a) :=
  have a := (Fintype.card_fin a).trans_le ha
  ⟨has_big, has_odd, has_listed 16 (by norm_num), has_listed 40 (by norm_num), has_wide, rfl, (by norm_num : 25 ≤ 31), le_rfl,
    Tagged.core_holders.trans_le (by norm_num), (spots_le ..).trans ((Tagged.rows_frame _).trans (by norm_num)),
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (by norm_num : 128 * (308 * 25) ≤ 2 ^ 20)),
    ⟨nonceCircuit_small.choose_spec.2.1.trans_le (by norm_num), (kitCircuit_small (k := 320) (.inl rfl)).choose_spec.2.1.trans_le (by norm_num)⟩,
    ⟨a, a⟩, ⟨ht, le_rfl, le_rfl⟩, (Fintype.card_fin 1).trans_le (by norm_num), inferInstanceAs (IsEmpty Empty), rfl⟩
theorem sized_second (C C') : ((secondAt t a).setting C C').Sized 260 ∧ ∀ b, residues (((secondAt t a).setting C C').more b).Λ = 2 ^ 260 :=
  sized_refit _ _ (wider_sized t a C C').1 (listed_residues 16) (listed_residues 40)
theorem sized_first (C C') : ((firstAt t a).setting C C').Sized 260 ∧ ∀ b, residues (((firstAt t a).setting C C').more b).Λ = 2 ^ 260 :=
  sized_refit _ _ (Tagged.sized Tagged.chains.dev t a C C').1 (listed_residues 16) (listed_residues 40)
theorem supplied_second (ht : t ≤ 16) (ha : a ≤ 2 ^ 14) (room : Roomy (resize wider t a)) : Supplied (secondAt t a) := by
  refine ⟨narrow_second t a ht ha, fun read => ?_⟩
  have := (narrow_second t a ht ha).plain.1
  obtain ⟨C', hC⟩ : ∃ C' : Finset chained.Party, #C' = chained.f := ⟨_, (Deploy.widen_spec (C := ∅) (by decide) (Nat.zero_le _)).2⟩
  have s := wider_setting t a (C := ∅) (C' := ⟨C', hC⟩) (empty_subset _)
  obtain ⟨plan, ok⟩ := deployed Witness.met.2 (refit_ok (listed 16) (listed 40) (wider_ok t a)) (roomy_refit _ _ room) ⟨s.one, (by norm_num : 8 ≤ 25)⟩
    ⟨s.field, s.char, s.order, s.free ()⟩ (sized_second t a ∅ ⟨C', hC⟩) (residues_galoisField Common.q 11) read
  obtain ⟨D, a, -, b⟩ := met (narrow_second t a ht ha) (.refl _) macBits _ ok (sized_second t a) (by norm_num : 34 ≤ 2 ^ 10) (by norm_num : 2 * 8 + 1 ≤ 25)
  exact ⟨D, a, b⟩
theorem supplied_first (ht : t ≤ 16) (ha : a ≤ 2 ^ 14) (room : Roomy (resize (Tagged.frame Tagged.chains.dev) t a)) : Supplied (firstAt t a) := by
  refine ⟨narrow_first t a ht ha, fun read => ?_⟩
  have := (narrow_first t a ht ha).plain.1
  obtain ⟨C', hC⟩ : ∃ C' : Finset (Tagged.row Tagged.chains.dev).Party, #C' = (Tagged.row Tagged.chains.dev).f :=
    ⟨_, (Deploy.widen_spec (C := ∅) (by decide) (Nat.zero_le _)).2⟩
  have s := Tagged.setting_ok _ t a (C := ∅) (C' := ⟨C', hC⟩) (empty_subset _)
  obtain ⟨plan, ok⟩ := deployed Tagged.met.2 (refit_ok (listed 16) (listed 40) (Tagged.frame_ok _ t a)) (roomy_refit _ _ room) ⟨s.one, (by norm_num : 12 ≤ 25)⟩
    ⟨s.field, s.char, s.order, s.free ()⟩ (sized_first t a ∅ ⟨C', hC⟩) (residues_galoisField Common.q 11) read
  obtain ⟨D, a, -, b⟩ := met (narrow_first t a ht ha) (.refl _) macBits _ ok (sized_first t a) (by norm_num : 2 ≤ 2 ^ 10) (by norm_num : 2 * 12 + 1 ≤ 25)
  exact ⟨D, a, b⟩
end At

/-- **The second kind on the engine as specified.** On the row 17 of 25 beside 8, at the widths of its chains and with batches of up to 128, the premises of
`OnSpecified` and `ErrorsAtSize`, but for the counts of an adversary (`Calls`, `Sends`), hold together in the form with Keccak. The frame has one slot, no packed place and checks in degree 260, where the
specification has nine slots and degree 256. It has six lines on 21 dealers, where the specification has five lines on 20. Positions in streams and the order of
coins are any, and not those of the
specification. The readers of streams are chosen after the corrupt set and `C⁺`, and the streams are too long to run (`Supply/Streams`). The KEM is a toy whose public key
is its secret key, so its terms cannot be small. Hashes and keyed functions are any, so the other terms may be large. -/
theorem second_supplied : chains.Serve chained ⟨2 ^ 67, 2 ^ 65⟩ ∧ second.most = 128 ∧ second.rings.Ok (bits 252) ∧ Supplied second :=
  ⟨chained_row.1, rfl, rings_refit (P := fun R => R.Ok (bits 252)) _ _ (wider_rings 13 (2 ^ 13)),
    supplied_second _ _ (by norm_num) (by norm_num) (roomy_second _ _ (by norm_num) (by norm_num))⟩
theorem preparers_first (v t a) (c) : (univ : Finset _) ⊆ (refit (resize (Tagged.frame v) t a) (listed 16) (listed 40)).preparers c :=
  fun _ _ => mem_univ _
/-- **The first kind on the engine as specified.** The same holds on the row 13 of 25 beside 12, with tags and all 25 holders as the panel. -/
theorem first_supplied : Tagged.chains.Serve (Tagged.row Tagged.chains.dev) ⟨2 ^ 67, 2 ^ 65⟩ ∧ first.most = 128 ∧ first.tagged ∧
    (∀ c, (univ : Finset _) ⊆ first.preparers c) ∧ Wire.First.Ok first.rings (fun _ => univ) (bits 252) ∧ Supplied first :=
  ⟨first_row.2.1, rfl, rfl, fun c => preparers_first _ _ _ c,
    rings_refit (P := fun R => Wire.First.Ok R (fun _ => univ) (bits 252)) _ _ (Tagged.rings_ok _ 13 9000), supplied_first _ _ (by norm_num) (by norm_num) (Tagged.roomy _)⟩

end MoulinCores.Run.Bytewise
