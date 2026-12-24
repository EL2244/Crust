import Refine.Seed.Proof.KeyEpoch
import Seed.Witness.EpochListed

/-! # A world of the epoch on the code's keys phase

The keys phase is the renumbered game of Refine.Seed.KeyEpoch, with the code's committee, checks, orders, places of
extraction, decoders and root. The links of session and phase run ML-KEM on bytes, and digests have 48 bytes. The
session is that of Seed.Witness.EpochPrinted on the code's committee and quorum, and not the code's. The signature
schemes and the parts of ML-KEM for sealing are those of any world v. This world meets the premises of
Seed.epoch_printed. No play in it is shown, and its game is the model's: it does not run the code's rounds. -/

noncomputable section
namespace Refine.Seed.Witness.KeyWorld

open Classical Finset varve Refine.Seed.Batch Refine.Seed.KeyEpoch
open _root_.Seed.Phase (KeyCols Laid printed)
open _root_.Seed.EpochReal _root_.Seed.EpochReal.World
open _root_.Seed.Witness _root_.Seed.Witness.Session
open _root_.Seed.Session.Real (Signable Spread)
open Refine.Seed.Session (Wide)
open SessionTop (Block Ct)

variable (v : World) {st : setup.Setup} (G : BatchTop.Given st) (c : ℕ) {U V : Type} [Fintype U] [Fintype V]
  (row : U → V) (key : Fin (keys st) ↪ V)
abbrev rows := Printed.setup st.n.val st.f.val st.t.val (keys st) row key
abbrev session := Printed.seedFrame st.n.val st.f.val st.t.val (keys st) c row key (v.VK × v.VK) (BatchTop.kem G)
abbrev phase := frame (BatchTop.frame G) v.keys.kem
abbrev Posted := F × _root_.Seed.Phase.Ctx (_root_.Seed.Phase.Real.τ (phase v G).keys Dig) ×
  _root_.Seed.Phase.Body F (_root_.Seed.Phase.Real.τ (phase v G).keys Dig)
/-- Each party has c processes, and the keyed views lie on the rows key u. H and H' give the digests of posts. -/
def world (H : Signable (session v G c row key) Dig ⊕ Unit × F × Dig → v.Dp) (H' : Posted v G → v.Dp) : World where
  S := Unit; U := U; V := V; P := F; Pr := _root_.Seed.Witness.pts st.n.val × Fin c; K := Refine.Seed.Key
  G := Weights (rows row key) 36; Col := Fin (cols (rows row key)); Y := v.Y; R := Fin (keys st)
  G' := Fin (keys st * 8268 + 36) → F; Col' := KeyCols (keys st) st.f.val; I := Batch.Places st; Root := Dig; C := v.C
  Lb := v.Lb; Bs := Refine.Seed.Key; Sd := Wide; Cn := Refine.Seed.Key; EK := Block 1568; DK := List ℕ; Ct := Ct
  VK := v.VK; Ss := v.Ss; SK := v.SK; O := v.O; Rn := v.Rn; Sg := v.Sg; Dp := v.Dp; Dg := Dig; Gs := v.Gs; Lg := v.Lg
  k := 36; k' := 36; f := st.f.val
  p := rows row key
  seed := session v G c row key
  keys := phase v G
  row := key
  kem := BatchTop.kem G
  sig := v.sig
  hash := H
  core := v.core
  digest := H'
  mine _ := True
  blank := v.blank

theorem committee_eq : committee st = _root_.Seed.Witness.pts st.n.val := by
  ext x
  simp only [committee, Refine.Seed.Session.parties, _root_.Seed.Witness.pts, List.mem_toFinset, List.mem_map,
    List.mem_range'_1, mem_image, mem_range]
  exact ⟨fun ⟨i, a, e⟩ => ⟨i - 1, by omega, by rwa [Nat.sub_add_cancel a.1]⟩, fun ⟨i, a, e⟩ => ⟨i + 1, by omega, e⟩⟩

/-- For each well-formed setup with a keyed view, the world has the form that Seed.epoch_printed asks and meets its
premises. Session and phase have one committee, one quorum and one f. -/
theorem code_fits (H H') (hs : SetupOk st) (hk : keys st ≠ 0) (hc : c ≠ 0) (hl : G.limit = st.f.val)
    (hm : v.keys.kem.Ex = KeyForms.matrixOf G.base) {γ : ℝ} (hγ : Spread (BatchTop.kem G) γ) :
    let w := world v G c row key H H'
    numbered (v := w) (phase v G).keys key H' = w ∧ Laid (printed (keys st) w.f) w.keys.kem (phase v G).keys ∧
    (numbered (v := w) (phase v G).keys key H').Ok st.n.val (st.n.val.choose (st.f.val + 2)) (BatchTop.sets st) c
      (1 / 3329 ^ 21) (1 / 3329 ^ 36) (1 / 3329 ^ 36) γ ∧
    Nonempty (_root_.Seed.Phase.Real.Code (phase v G).keys Dig) ∧
    w.p.committee () = w.keys.keys.base.committee ∧ w.p.T () = w.keys.keys.base.T ∧ w.p.f () = w.f := by
  obtain ⟨⟨l, ok⟩, -, code⟩ := Proof.met st G _ v.keys.kem hs hl hm
  obtain ⟨h1, h2, h3, h4, -⟩ := hs
  have h : Printed.Sizes st.n.val st.f.val st.t.val (keys st) c := by constructor <;> omega
  have : Nonempty V := ⟨key ⟨0, h.3.1⟩⟩
  obtain ⟨-, a, b⟩ := digests_fit st.n.val st.f.val st.t.val c h2 row fun x => ∃ u, key u = x
  rw [Fintype.card_fin, ← BatchTop.Proof.card_dig] at a b
  exact ⟨rfl, l, ⟨Printed.seed_ok row key _ _ h, ok, Printed.restarts row key _ _ h, hγ,
    ⟨by omega, EpochReal.le_inst a, EpochReal.le_inst b⟩, key.injective, fun u => (if_pos ⟨u, rfl⟩).ge⟩, code hk,
    committee_eq.symm, rfl, rfl⟩

end Refine.Seed.Witness.KeyWorld
