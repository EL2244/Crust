import MoulinTables.Witness.Two.Engine.Below
import MoulinTables.Witness.Engine.Met

/-! # One instance meets all premises of the whole bound, in two rounds

As in three rounds (`Witness/Engine/Met`). -/
noncomputable section
set_option exponentiation.threshold 800
namespace MoulinTables.Two.Run.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified _root_.MoulinTables.Two.Wire Opened Opened.Witness
open _root_.MoulinTables.Two.Run.Frame
open MoulinCores (bits)
open MoulinCores.Join
open MoulinCores.Witness (steal)
open MoulinTables.Two.Witness (large middle)
open MoulinTables.Run.Witness (Blank blank_figure)
variable {p : Profile} {F : Frame p}

/-- **The counts are met by an adversary that wins.** The forger of `digested_won` makes four calls of the hash, one other move and no signing move. -/
theorem thief_capped {C C'} {V : Build (F.setting C C')} {L : Layers V} (G : Digests L) : G.Calls (digestThief G) ⟨4, 0, 0, 0, 0, 1, 0, 0, 0⟩ 0 0 ∧
    (G.plain (digestThief G)).Calls (Sum.elim (fun _ => false) (·.1.signs)) 0 := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun o => ?_, ?_⟩, ?_⟩, ?_⟩ <;> refine ⟨by simp [Turn.signs], ?_⟩ <;> rintro (_ | k) <;>
    simp [steal, challengeOf, digest, call, Prog.Calls, bind, pure, Prog.bind, Prog.via]
/-- **Work that needs no honest party is no signing move.** -/
theorem not_signing {C C' Z} : (∀ κ l i, (Call.plus κ l i : Call p).signs = false) ∧ (∀ a k, (Call.attempt a k : Call p).signs = false) ∧
    (∀ z, (Move.hash z : Move F.R).signs = false) ∧ (∀ κ l i n, (Move.call (.plus κ l i) n : Move F.R).signs = false) ∧
    ∀ x : F.Turn C C' Z, match x with | .hash _ | .read _ | .start .. | .collect .. | .engine _ | .late (.plus ..) => x.signs = false | _ => True :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun x => by split <;> trivial⟩

/-- Under each pair of sets some build has this property. With any three hashes of the set-up, a KEM and a dealer of the stated sizes exist, and with any KEM or dealer some layers and digests meet the premises and sizes of
`WholeBound`. From a dealer its right sides at `a = 128` are under `2^-103` and `2^-93` for each adversary whose output is blank. The first is claimed on rows 2 and 2f alone. -/
def Met (D : F.Deployment) (d : Chains) : Prop := D.Ok (2 ^ 256) (bits 256) ∧ ∀ C C', C ⊆ C'.1 → let X := D.rules C C'
  let z : Specified.Sizes := ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 300, 1 / 2 ^ 300⟩
  ∃ V₀ : Build (F.setting C C'), AsSpecified V₀ ∧ ∀ h₁ h₂ h₃, (∀ kem, ∃ O : Origin (rehash V₀ h₁ h₂ h₃), onKem O = kem ∧ O.Sized (2 ^ 64) (2 ^ 128)) ∧
    ∀ O, let V := rebuilt V₀ h₁ h₂ h₃ O
    ∃ (L : Layers V) (G : Digests L) (b : ℕ), V.Ok X.profile z b ∧ L.Near (drawn p.row.n d) (1 / 2 ^ 300) ∧ Run.Sizes V L z b (bits 256) (1 / 2 ^ 300) ∧
      ∀ (N n : ℕ) (P : KeyShown → G.Player (Bytes × Sig)), onKem O = false → (∀ w, Blank (P w)) →
        let B := forger C C'.1 N (Wire.translate C C'.1 N (Wire.moving (roundings p.row.n) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))))
        let S := overF V.S V.P fun f => V.O.solvers (above V.T X.profile V.I f ((G.play N P).at f)) n
        let E := 1.002 * 2 ^ (0.21 + (128 : ℝ) / 256) * max (World.rom.nma65 true B + bits 188) (bits 128)
        S + bits 104 + E < bits 103 ∧ S + 1.003 * bits 94 + E < bits 93
theorem Built.met {D : F.Deployment} (B : Built D (2 ^ 17)) {d : Chains} (fit : ChainsFit d) (n : 0 < p.N ∧ p.N ≤ 25) {κ} (z : Sized F κ) (fam : #F.family ≤ 2 ^ 16) : Met D d := by
  refine ⟨B.1, fun C C' sub => ?_⟩
  obtain ⟨U, -, ua, uok⟩ := (B.2 C C' sub).2.2 false
  obtain ⟨V₀, as, vok, k, i, h⟩ := narrowed U ua uok ⟨0, n.1⟩
  obtain ⟨L₀, ⟨G₀⟩, s₁, s₂, s₃, near⟩ := digests_exist V₀ as fit
  have few : Fintype.card (F.setting C C').H ≤ 25 := (Fintype.card_fin _).trans_le n.2
  refine ⟨V₀, as, fun h₁ h₂ h₃ => ⟨origins_sized _, fun O => ?_⟩⟩
  intro V
  let L : Layers V := { L₀ with }
  let G : Digests L := { G₀ with }
  refine ⟨L, G, _, any_hashes h₁ h₂ h₃ vok O, near, ⟨⟨n.2, z.most.le, z.hash.1, z.hash.2, fam, le_rfl⟩,
    ⟨as.fresh, as.key, as.first.trans_le (by norm_num), by norm_num⟩, ⟨rfl, rfl, le_rfl, le_rfl, by norm_num, by norm_num⟩, ⟨s₁, s₂, s₃, by norm_num⟩,
    k, as.names, (i.trans_le few).trans (by norm_num), (h.trans_le few).trans (by norm_num)⟩, fun N m P dealer blank => ?_⟩
  have e := blank_figure (u := 0.21) (by norm_num) (y := bits 125) le_rfl
  intro B' S E
  have s : S = 0 := solvers_zero V _ (blank_loses G N blank) dealer _
  have b : E < bits 125 := by simp only [E]; rw [show World.rom.nma65 true B' = 0 from blank_forger G _ N blank]; exact e
  rw [s, bits_ofNat 104, bits_ofNat 103, bits_ofNat 94, bits_ofNat 93]
  rw [bits_ofNat 125] at b
  constructor <;> norm_num at b ⊢ <;> linarith

/-- **All premises of the whole bound hold together,** at 17 of 25 beside 8 on row 2 and at 7 of 10 beside 3 on row 2s, at the widths of chains that fit, with batches of up to 128, on one slot and on slots. -/
theorem whole_met : ∀ x ∈ [(large, 9), (middle, 4)], ∃ d : Chains, ChainsFit d ∧ let p : Profile := { x.1 with dev := devs x.1.row.n d }
    ∀ κ ∈ [1, x.2], ∃ F : Frame p, Fintype.card F.R.Slot = κ ∧ F.most = 128 ∧ ∃ D : F.Deployment, Met D d := fun x hx => by
  obtain ⟨d, fit, -, n, ⟨F, -, z, fam, D, B, -⟩, F', -, z', fam', D', B', -⟩ := rows_as_specified (n := 2 ^ 17) le_rfl x hx
  have pos : 0 < x.1.N := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨d, fit, ⟨F, z.slots.1, z.most, D, B.met fit ⟨pos, n⟩ z fam⟩, F', z'.slots.1, z'.most, D', B'.met fit ⟨pos, n⟩ z' fam'⟩

end MoulinTables.Two.Run.Witness
