import Refine.MoulinHelpedSealed.ChosenMoves.Filed.RunsStatement
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Run
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.FileRun
/-! # The run that signs a key file is a run on the code -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Filed
open Classical Finset Function Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen (seed one plot ageAt pk fixed_through)
open MoulinHelped.Sessions (types)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros trio_on0)
open Refine.Helped (Tables)
open MoulinHelped.Sealed.OnBytes.Run.Later (Sequel)
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen (funs)
open Three

theorem file_short (wide : System.Platform.numBits = 64) {key : KeyInfo} {U : Sequel} (hk : key.committee = 0) {n} (hn : n < 25) (j) :
    Short (Filing.moveAt key U n j) ∧ ∀ p k y, Filing.moveAt key U n j ≠ .inr (.feed p (.sign k y)) := by
  have h := move_short wide (U := U) hk hn j
  unfold Filing.moveAt; unfold moveAt at h
  split_ifs at h ⊢ with c₁ c₂ c₃
  · exact ⟨h, nofun⟩
  · exact ⟨trivial, nofun⟩
  · exact ⟨⟨(Filing.reported_short key).trans (by norm_num), by decide⟩, nofun⟩
  · exact ⟨h, fun p k y e => Filing.not_sign (by unfold ageAt; split_ifs <;> omega) k y (Bid.feed.inj (Sum.inr.inj e)).2⟩
theorem signs_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) : FileSigns := fun wide => by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨U, ok'⟩ := Sealed.OnBytes.Run.Later.sequel S.key S.v ok.home fun _ => rfl
  obtain ⟨l, s', h⟩ := Filing.runs_at ok ok'
  let o : (z : Making.Octet Tri) → Making.Octet.Ans Tri z := tbl S.g S.T U.T 0
  have s (x) (m : x ∈ l) : Short x.2 ∧ ∀ p k y, x.2 ≠ .inr (.feed p (.sign k y)) :=
    (s' x m).elim (fun ⟨n, u, v⟩ => v ▸ ⟨bid_short S n x.1 u, by unfold bid; split_ifs <;> nofun⟩) fun ⟨n, u, v⟩ => v ▸ file_short wide ok.home u x.1
  replace h := h 0
  obtain ⟨e₁, e₂, e₃, e₄, e₀, e₅, e₇⟩ := h.ends ok' ok.home
  have len (x : Dig) : (kem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  have hT : Suits Tri (tablesAt o).K := ⟨Keys.tri_laid, ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]),
    fun _ => Iff.rfl⟩, len, wide⟩
  obtain ⟨At, Mv, l₁, l₂, hp⟩ := parts_at us mk mv hT (spareAt o) seed 0 0
  obtain ⟨w, mw, rel⟩ := follows_told wp l₁ l₂ (fun i n k m => (hp i n k m).1) (fun i n k m => (hp i n k m).2) l (fun x m => (s x m).1)
    ⟨⟨([], ()), []⟩, seed, 0, fun _ => {}, false⟩ start ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, nofun⟩, rfl, rfl, rfl, rfl, fun i => ⟨rfl, .nil, fun _ => .none⟩, fun _ => rfl⟩ fun t => t.elim e₄ e₀
  have valid : fixed S.g (do KeyOnly.accepts hash 55 (S.key.pk (← call (Box.Ora.a S.key.rho))) Filing.note (Sealed.OnBytes.Run.Later.signature S.key)) = .pure True :=
    ok.table ▸ Sealed.OnBytes.Run.Later.valid S.key Filing.note
  have lg : w.log = viewed (told o l start) := rel.log
  have nt : (255 :: List.ofFn ((tablesAt o).hashOf "holds" [Filing.reported S.key]) : Bytes) = Filing.note := by
    rw [show (tablesAt o).hashOf "holds" [Filing.reported S.key] = (0 : Dig) from Filing.holds_zero _, ← zeros_eq]; rfl
  refine ⟨Tri, tablesAt o, l, S.key, Filing.reported S.key, one, Sealed.OnBytes.Run.Later.signature S.key, seed, 0, hT, tri_fits, ok.home ▸ trio_on0, rfl, rfl, rfl, s, ?_⟩
  dsimp only
  rw [nt]
  refine ⟨((), w), mw, rel.sound, lg ▸ e₁, lg ▸ e₂, lg ▸ e₃, lg ▸ e₅, fun i => ?_, ?_, valid⟩
  · obtain ⟨nm, ab, m, e⟩ := h.keeps (g := S.g) (T := S.T) (T' := U.T) i
    rw [rel.kept i] at m
    obtain ⟨x, u, v⟩ := List.mem_map.1 m
    obtain ⟨rfl, v'⟩ := Prod.mk.inj v
    obtain ⟨k, rfl⟩ := Prod.mk.inj v'
    exact ⟨x, u, k, e⟩
  · show Yields S.g w.log _ _ _ _ _
    rw [lg]; exact (congrArg (Yields · _ _ _ _ _ _) ok.table).mpr e₇
end Refine.MoulinHelpedSealed.ChosenMoves.Filed
