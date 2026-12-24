import MoulinMajority.Model.AllKeys
import MoulinMajority.Witness.IdealSigner.Path
open Shared.Gauss.Live MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys.Witness
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Shared.Gauss.Core (support_fixed leaves_any leaves_ite leaves_mono)
open Shared.Gauss.Live (mem_bind mem_pure mem_map mem_lazy)
open Moulin.Proof.Chain (table table_mem full offset mu0 gv0 coin0 tries0 tries0_y signs0 key_zero any_mem mem_sample image_zero H serve_map' noDraw_mu noDraw_forges mem_eval ring_left)

abbrev box (C : Caps) := IdealSigner.answer C (step C)
def hostP (C : Caps) : (x : Call) → List KeyState → X (x.Reply × List KeyState)
  | .under κ (.use u), l => if Room C (l.map KeyState.tries) u then box C (.under κ (.use u)) l else pure (none, l)
  | x, l => box C x l
theorem pooled_on (C : Caps) : pooled C = Game.on Ora.law (pure ((), [])) (hostP C) verdict := rfl
theorem signs_on (C : Caps) : idealGame C = Game.on Ora.law (pure ((), [])) (box C) verdict := rfl

theorem set_last (l : List KeyState) (k k' : KeyState) : (l ++ [k]).set l.length k' = l ++ [k'] := by simp
theorem get_last (l : List KeyState) (k : KeyState) : (l ++ [k])[l.length]? = some k := by simp
theorem ans_at {C : Caps} {l : List KeyState} {κ : ℕ} {k : KeyState} {x : IdealSigner.Step} {v k'} (e : l[κ]? = some k)
    (h : Does C x k v k') : (some v, l.set κ k') ∈ (fixed table (box C (.under κ x) l)).support := by
  simp only [box, IdealSigner.answer, e]
  exact Shared.Gauss.Live.mem_map (fun | some r => (some r.1, l.set κ r.2) | none => (none, l)) h
theorem ans_last {C : Caps} {l : List KeyState} {k : KeyState} {x : IdealSigner.Step} {v k'} (h : Does C x k v k') :
    (some v, l ++ [k']) ∈ (fixed table (box C (.under l.length x) (l ++ [k]))).support :=
  set_last l k k' ▸ ans_at (get_last l k) h
theorem ans_key {C : Caps} {l : List KeyState} (cls) {s : Pair} (hl : l.length < C.keys) (hs : s ∈ keyLaw.support) :
    (some l.length, l ++ [⟨cls, s, [], none, none, ⟨[], []⟩⟩]) ∈ (fixed table (box C (.key cls) l)).support := by
  simp only [box, IdealSigner.answer]; rw [if_pos hl]; exact Shared.Gauss.Live.mem_map _ (mem_sample hs)
theorem zero_key : (0 : Pair) ∈ keyLaw.support :=
  (PMF.mem_support_map_iff ..).2 ⟨signs0, PMF.mem_support_uniformOfFintype _, key_zero⟩

def signsD : Signs := (fun _ => 0, fun _ => 3)
theorem keyD_two (i : Fin (6 * 256)) : (keyOf signsD).2 i = -1 := rfl
theorem keyD_mem : keyOf signsD ∈ keyLaw.support := (PMF.mem_support_map_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩
theorem dies_at (r : Row) : ¬ Lives (bits r (keyOf signsD)) (opened 0 (keyOf signsD) 0) := by
  rintro ⟨-, h⟩
  have e : opened 0 (keyOf signsD) 0 0 = -1 := by
    simp only [opened, keyD_two]
    simp [ringMul]
  have := h 0
  rw [e] at this
  revert this; decide +kernel
end MoulinMajority.AllKeys.Witness
