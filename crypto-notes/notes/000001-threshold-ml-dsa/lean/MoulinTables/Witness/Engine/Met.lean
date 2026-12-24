import MoulinTables.Witness.Engine.Below
import MoulinTables.Witness.Engine.Solvers
import MoulinTables.Statement.Engine.Work

/-! # One instance meets all premises of the whole bound, on a KEM and on a dealer

`Together` leaves out the sizes of the set-up. Here they are met together with all other premises of `WholeBound`, and the caps are met by an adversary that wins. From a dealer the right side is under `2^-93` on blank outputs. On a KEM no such
figure is shown. There the solvers against the KEM have no advantage on such outputs, but the terms also hold finders of collisions in fixed hashes, which an adversary with no bound on its work can serve whatever it outputs (by reading). -/
noncomputable section
set_option exponentiation.threshold 800
namespace MoulinTables.Opened.Witness
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified SeedEngine.Setup.Witness SeedEngine.Setup.Witness.Serving
open GyreHelped.Links (Key Digest)
variable {G : Setting} [G.Chosen]

/-- A build can take the set-up with one run for each holder. -/
theorem narrowed (V : Build G) (a : AsSpecified V) {X z b} (h : V.Ok X z b) (j₀ : G.H) : ∃ U : Build G, AsSpecified U ∧ U.Ok X z b ∧
    Fintype.card U.P.K = 2 ^ 256 ∧ Fintype.card U.P.Id = Fintype.card G.H ∧ Fintype.card U.P.H = Fintype.card G.H := by
  have k : Fintype.card Key = 2 ^ 256 := (Fintype.card_fun ..).trans (by rw [ZMod.card, Fintype.card_fin])
  have d : Fintype.card Digest = 2 ^ 512 := (Fintype.card_fun ..).trans (by rw [ZMod.card, Fintype.card_fin])
  let P := under G V.S.short j₀ Key (fun _ => 0) (fun _ => 0) fun _ => 0
  obtain ⟨τ, fits⟩ := a.runs.terms
  have ok : P.Ok := fun _ U => by
    refine ⟨subset_univ _, fun ne => ?_⟩
    have e : V.P.members τ (V.T.set U) = (having G U).map V.T.same := V.T.has τ fits U
    obtain ⟨x, y, xy⟩ := (h.setup τ (V.T.set U)).2 (e ▸ Finset.Nonempty.map ne)
    have two : 1 < #(having G U) := by rw [← card_map V.T.same, ← e]; exact one_lt_card.2 ⟨_, x, _, y, xy⟩
    obtain ⟨b, u, v⟩ := exists_mem_ne two (least j₀ (having G U))
    have n := least_mem j₀ (B := (having G U).erase (least j₀ (having G U))) ⟨b, mem_erase.2 ⟨v, u⟩⟩
    exact ⟨least_mem j₀ ne, mem_of_mem_erase n, (ne_of_mem_erase n).symm⟩
  refine ⟨⟨V.Y, V.S, P, serves (Fintype.equivOfCardEq (k.trans a.key.symm)), V.I, fun j _ => V.beside j (Classical.arbitrary _),
    .dealer { Fresh := Unit, derive := fun k _ => k, F := Classical.arbitrary _ }⟩,
    ⟨a.page, a.key, a.fresh, a.first, d, a.seed, a.layer, a.runs.plain, ⟨(), trivial⟩, ⟨id, injective_id⟩, div_nonneg (sq_nonneg _) (by positivity)⟩,
    ⟨ok, h.reads, h.timed, h.suffices', h.most, h.pages⟩, k, rfl, rfl⟩
/-- Each set-up has a KEM and a dealer of the sizes of the figure. Both are toys. -/
theorem origins_sized (P : Setup.Setting) (kem : Bool) : ∃ O : Origin P, onKem O = kem ∧ O.Sized (2 ^ 64) (2 ^ 128) := by
  have e : Fintype.card (Fin 64 → Fin 256) = 2 ^ 512 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
  cases kem
  · exact ⟨.dealer { Fresh := Fin 64 → Fin 256, derive := fun k _ => k, F := fun _ _ => Classical.arbitrary _ }, rfl, e, le_rfl, le_rfl⟩
  · exact ⟨.kem _ (Fresh.toyHedging _ (fun _ z => Classical.choice (Setup.Setting.Label.some _ z)) (Fin 64 → Fin 256)), rfl, e,
      toy_failure.trans_le (by positivity), by norm_num, le_rfl⟩
/-- From a dealer, the solvers of a game whose chance no host changes have no advantage. -/
theorem solvers_zero (V : Build G) (X : G.Profile) {A : V.Game Prop} {y} (a : Always A y) (h : onKem V.O = false) (d : ℕ) :
    overF V.S V.P (fun f => V.O.solvers (above V.T X V.I f (A.at f)) d) = 0 := by
  obtain ⟨Y, S, P, T, I, z, _ | D⟩ := V
  · cases h
  have t := no_solver_term ⟨Y, S, P, T, I, z, .dealer D⟩ X a D rfl d 0
  have c : (Fintype.card (P.Dg → S.short.Fn) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Build.terms, overF, Origin.terms, sum_add_distrib, add_div, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ c] at t
  exact add_eq_right.1 t
open Setup.Setting (Slot client unhedged reorder) in
/-- **On a KEM, the solvers against it have no advantage** in a game whose chance no host changes. The terms for the PRF and the three finders stay, with no figure. -/
theorem kem_zero {P : Setup.Setting} (W : P.Wiring) (D : Setup.Setting.Hedging W) {A y} (a : Always A y) (x) :
    W.κ.kem.cca Env.closed (GyreHelped.Links.Kem.opener Slot.host (client (unhedged D (A.via (reorder D)))) x) = 0 := by
  have u : Always (unhedged D (A.via (reorder D))) y := (a.via _).serve _ _
  have c (ek) : Always (client (unhedged D (A.via (reorder D))) ek) y := by
    refine Always.serve (fun _ _ _ => ?_) _ _
    rw [mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
    exact u ..
  have o (w) : Always (GyreHelped.Links.Kem.opener Slot.host (client (unhedged D (A.via (reorder D)))) x w) y :=
    Always.sample _ fun _ => Always.sample _ fun _ => Always.sample _ fun _ => (c _).via _
  refine sub_eq_zero.2 (Eq.trans (b := y.toReal) ?_ (.symm ?_)) <;>
    exact (Always.sample _ fun _ => Always.sample _ fun _ => Always.sample _ fun _ => (o _).via _).pr _
end MoulinTables.Opened.Witness

namespace MoulinTables.Run.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened Opened.Witness
open _root_.MoulinTables.Run.Frame
open MoulinCores (bits)
open MoulinCores.Join
open MoulinCores.Witness (steal)
open MoulinTables.Witness (large)
variable {p : Profile} {F : Frame p}

/-- **The counts are met by an adversary that wins.** The forger of `digested_won` makes four calls of the hash, one other move and no signing move, which is within the caps. The caps are also met at their stated values. -/
theorem thief_capped {C C'} {V : Build (F.setting C C')} {L : Layers V} (G : Digests L) : G.Calls (digestThief G) ⟨4, 0, 0, 0, 0, 1, 0, 0, 0⟩ 0 0 ∧
    (G.plain (digestThief G)).Calls (Sum.elim (fun _ => false) (·.1.signs)) 0 ∧ Capped ⟨4, 0, 0, 0, 0, 1, 0, 0, 0⟩ 0 0 ∧
    Capped ⟨2 ^ 128, 2 ^ 127, 2 ^ 128, 2 ^ 128, 2 ^ 99, 2 ^ 127, 2 ^ 100, 0, 0⟩ (2 ^ 127) (2 ^ 127) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun o => ?_, ?_⟩, ?_⟩, ?_, by norm_num [Capped], by norm_num [Capped]⟩ <;> refine ⟨by simp [Turn.signs], ?_⟩ <;> rintro (_ | k) <;>
    simp [steal, challengeOf, digest, call, Prog.Calls, bind, pure, Prog.bind, Prog.via]
/-- **The counts in work are met at `W` itself,** and the sizes of the set-up in `Met` serve from `2^128` calls on. -/
theorem worked_met (W : ℕ) : Worked ⟨W, W, W, W, 2 ^ 99, W, 2 ^ 100, 0, 0⟩ W W W ∧
    ∀ (P : Setup.Setting) (O : Origin P), O.Sized (2 ^ 64) (2 ^ 128) → 2 ^ 128 ≤ W → O.Worked (2 ^ 64) W W := by
  refine ⟨by simp [Worked], ?_⟩
  rintro P (_ | _) h hW
  exacts [⟨h.1, h.2.1, le_trans (by norm_num) hW, le_rfl⟩, ⟨h.1, le_rfl, le_rfl⟩]
/-- **Work that needs no honest party is no signing move:** calls of `H₊`, of `Hash` and of the engine (`F`, `H'`, layer keys), looks, starts and takings of batches. -/
theorem not_signing {C C' Z} : (∀ κ l i, (Call.plus κ l i : Call p).signs = false) ∧ (∀ κ k, (Call.kit κ k : Call p).signs = false) ∧ (∀ a k, (Call.nonce a k : Call p).signs = false) ∧
    (∀ z, (Move.hash z : Move F.R).signs = false) ∧ (∀ κ l i n, (Move.call (.plus κ l i) n : Move F.R).signs = false) ∧
    ∀ x : F.Turn C C' Z, match x with | .hash _ | .read _ | .start .. | .collect .. | .engine _ | .late (.plus ..) => x.signs = false | _ => True :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun x => by split <;> trivial⟩

/-- Under each pair of sets some build has this property. With any three hashes of the set-up, a KEM and a dealer of the stated sizes exist, and with any KEM or dealer some layers and digests meet the premises and sizes of
`WholeBound`. From a dealer its right side at `a = 128` is under `2^-93` for each adversary whose output is blank. -/
def Met (D : F.Deployment) (d : Chains) : Prop := D.Ok (2 ^ 256) (bits 256) ∧ ∀ C C', C ⊆ C'.1 → let X := D.rules C C'
  let z : Specified.Sizes := ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 300, 1 / 2 ^ 300⟩
  ∃ V₀ : Build (F.setting C C'), AsSpecified V₀ ∧ ∀ h₁ h₂ h₃, (∀ kem, ∃ O : Origin (rehash V₀ h₁ h₂ h₃), onKem O = kem ∧ O.Sized (2 ^ 64) (2 ^ 128)) ∧
    ∀ O, let V := rebuilt V₀ h₁ h₂ h₃ O
    ∃ (L : Layers V) (G : Digests L) (b : ℕ), V.Ok X.profile z b ∧ L.Near (drawn 17 d) (1 / 2 ^ 300) ∧ Run.Sizes V L z b (bits 256) (1 / 2 ^ 300) ∧
      ∀ (N n : ℕ) (P : KeyShown → G.Player (Bytes × Sig)), onKem O = false → (∀ w, Blank (P w)) →
        let B := forger C C'.1 N (Wire.translate C C'.1 N (Wire.moving (roundings 17) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))))
        overF V.S V.P (fun f => V.O.solvers (above V.T X.profile V.I f ((G.play N P).at f)) n) + 1.003 * bits 94 +
          1.002 * 2 ^ (0.19 + (128 : ℝ) / 256) * max (World.rom.nma65 true B + bits 188) (bits 128) < bits 93
theorem blank_figure {u : ℝ} (hu : u ≤ 0.5) {y : ℝ} (hy : bits 125 ≤ y) : 1.002 * 2 ^ (u + (128 : ℝ) / 256) * max (0 + bits 188) (bits 128) < y := by
  have f : (2 : ℝ) ^ (u + (128 : ℝ) / 256) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num at hu ⊢; linarith)).trans_eq (Real.rpow_one 2)
  have g : max (0 + bits 188) (bits 128) = 1 / 2 ^ 128 := by rw [bits_ofNat 188, bits_ofNat 128]; exact max_eq_right (by norm_num)
  rw [bits_ofNat 125] at hy
  rw [g]; norm_num at *; linarith
theorem Built.met {D : F.Deployment} (B : Built D (2 ^ 17)) {d : Chains} (fit : ChainsFit d) (n : 0 < p.N ∧ p.N ≤ 25) (z : Sized F) (fam : #F.family ≤ 2 ^ 16) : Met D d := by
  refine ⟨B.1, fun C C' sub => ?_⟩
  obtain ⟨U, -, ua, uok⟩ := (B.2 C C' sub).2.2 false
  obtain ⟨V₀, as, vok, k, i, h⟩ := narrowed U ua uok ⟨0, n.1⟩
  obtain ⟨L₀, ⟨G₀⟩, s₁, s₂, s₃, near⟩ := digests_exist V₀ as fit
  have few : Fintype.card (F.setting C C').H ≤ 25 := (Fintype.card_fin _).trans_le n.2
  refine ⟨V₀, as, fun h₁ h₂ h₃ => ⟨origins_sized _, fun O => ?_⟩⟩
  intro V
  let L : Layers V := { L₀ with }
  let G : Digests L := { G₀ with }
  refine ⟨L, G, _, any_hashes h₁ h₂ h₃ vok O, near, ⟨⟨n.2, z.most.trans_le (by norm_num), z.hash.1, z.hash.2, fam, le_rfl⟩,
    ⟨as.fresh, as.key, as.first.trans_le (by norm_num), by norm_num⟩, ⟨rfl, rfl, le_rfl, le_rfl, by norm_num, by norm_num⟩, ⟨s₁, s₂, s₃, by norm_num⟩,
    k, as.names, (i.trans_le few).trans (by norm_num), (h.trans_le few).trans (by norm_num)⟩, fun N m P dealer blank => ?_⟩
  have e := blank_figure (u := 0.19) (by norm_num) (y := 0.9 * bits 94) (by rw [bits_ofNat 125, bits_ofNat 94]; norm_num)
  have b : bits 93 = 2 * bits 94 := by rw [bits_ofNat 93, bits_ofNat 94]; norm_num
  intro B'
  rw [solvers_zero V _ (blank_loses G N blank) dealer, show World.rom.nma65 true B' = 0 from blank_forger G _ N blank, b]
  linarith [bits_pos 94]

/-- **All premises of the whole bound hold together,** on the row 17 of 25 beside 8, at the widths of chains that fit, with batches of up to 128, on one slot and on nine. -/
theorem whole_met : ∃ d : Chains, ChainsFit d ∧ let p : Profile := { large with dev := devs 17 d }
    ∀ κ ∈ [1, 9], ∃ F : Frame p, Fintype.card F.R.Slot = κ ∧ F.most = 128 ∧ ∃ D : F.Deployment, Met D d := by
  obtain ⟨d, fit, -, -, h⟩ := row_as_specified (2 ^ 17) le_rfl
  refine ⟨d, fit, fun κ hκ => ?_⟩
  obtain ⟨F, -, z, sl, fam, D, B, -⟩ := h κ hκ
  exact ⟨F, sl, z.most, D, B.met fit ⟨(by decide : 0 < 25), le_rfl⟩ z fam⟩

end MoulinTables.Run.Witness
