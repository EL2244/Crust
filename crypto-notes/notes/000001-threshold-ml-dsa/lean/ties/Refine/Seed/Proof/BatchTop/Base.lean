import Refine.Seed.Statement.BatchTop
import Refine.Seed.Proof.Batch
import Refine.Seed.Proof.SessionTop.Machine.Code

/-! # BatchTop: the machine on bytes, apart from the code -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Refine.Seed.SessionTop (Posts Vk Msg ran vec ringOf fit)
open _root_.Seed.Phase (Host Scene Act)
open _root_.Refine.Seed.Session (parties present)

variable {st : setup.Setup} {G : Given st} (T : Posts) (Nm : Names st) (vk : Holder → Vk) (y : Y G)

/-- The state after a call, with proofs of roots tested as the machine does. -/
def mNext (g : Ghost G) (c : CCall G) : Ghost G := moved T Nm vk y g (fun k => Proof G T vk (rootOf G k)) c
def gAfter (cs : List (CCall G)) : Ghost G := cs.foldr (fun c g => mNext T Nm vk y g c) { σ := .start G.first }
theorem gAfter_cons (c cs) : gAfter T Nm vk y (c :: cs) = mNext T Nm vk y (gAfter T Nm vk y cs) c := rfl
/-- The machine's state after the calls cs on the draw z, and its answer to a call. -/
abbrev gOn (z : CDraws G) (cs : List (CCall G)) : Ghost G := gAfter z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 cs
def mReply (z : CDraws G) (g : Ghost G) (c : CCall G) : c.Reply := answer z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g z.2.1
  ((asked z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g c).map (signWith G z.2.1)).join c
theorem machine_eq (z : CDraws G) (W : World G) (c) : machine z W c = mReply z W.ghost c := rfl

variable {T Nm vk y}
theorem moved_met {g : Ghost G} {cert c} (h : g.met) : (moved T Nm vk y g cert c).met := by
  cases c <;> simp only [moved] <;> (try split) <;> first | exact h | exact .inl h
theorem moved_forged {g : Ghost G} {cert c} (h : g.forged) : (moved T Nm vk y g cert c).forged := by
  cases c <;> simp only [moved] <;> (try split) <;> first | exact h | exact .inl h
theorem later {P : List (CCall G) → Prop} (hP : ∀ c cs, P cs → P (c :: cs)) {ys cs} (h : ys <:+ cs) (hy : P ys) : P cs := by
  obtain ⟨l, rfl⟩ := h
  induction l with
  | nil => exact hy
  | cons c l ih => exact hP c _ ih
theorem met_later {ys cs} (h : ys <:+ cs) : (gAfter T Nm vk y ys).met → (gAfter T Nm vk y cs).met :=
  later (P := fun cs => (gAfter T Nm vk y cs).met) (fun _ _ => moved_met) h
theorem forged_later {ys cs} (h : ys <:+ cs) : (gAfter T Nm vk y ys).forged → (gAfter T Nm vk y cs).forged :=
  later (P := fun cs => (gAfter T Nm vk y cs).forged) (fun _ _ => moved_forged) h

theorem like_testing : Like G.base (testing G T) := by
  have : ∀ n, (fit n []).length = n := fun n => by simp [fit]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun n =>
    ⟨fun _ _ _ _ _ => this n, fun _ _ _ _ _ => this n, fun _ _ _ _ _ => this n, fun _ _ _ _ => this n⟩⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

open _root_.Refine.Seed.SessionTop.Proof.Machine _root_.Refine.Seed.Session.Proof in
theorem keys_ok (ok : Ok G) (z : CDraws G) : Log.KeysOk (setupOf z).keys := by
  show Log.KeysOk (lastingRing st (keysOf G z.2.1))
  unfold lastingRing ringOf
  generalize hl : present (parties st) _ = l
  have h : l.length ≤ Usize.max := (hl ▸ present_length ..).trans (by
    rw [parties_length]; exact (ok.2.1.2.1.trans (by norm_num)).trans ok.1)
  have e1 := vec_val (l := l.map (word ·.1)) (by rwa [List.length_map])
  have e2 := vec_val (l := l.map (·.2)) (by rwa [List.length_map])
  refine ⟨?_, fun k hk => ?_⟩
  · show (vec _).val.length = (vec _).val.length
    rw [e1, e2, List.length_map, List.length_map]
  · rw [show _ = _ from e2] at hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
    rw [← hl] at ha
    rw [← Option.some.inj (mem_present.1 ha).2]
    exact (ok.2.2.2.2.2.2.2.1 _).2

/-- The code's test of a proof passes exactly on T signatures. -/
theorem certified_eq (ok : Ok G) (z : CDraws G) (k b) :
    ran (@varve_keys.batch.certified (G.ext (testing G z.2.2.1)) (setupOf z) (digArr G.root) (digArr k) b) =
      some (decide (Proof G z.2.2.1 (keysOf G z.2.1) (rootOf G k) b)) := by
  obtain ⟨a, e, h⟩ := SessionTop.Proof.Machine.ran_of ((@Batch.Proof.tells (G.ext (testing G z.2.2.1)) (testing G z.2.2.1)
    (setupOf z) (ok.2.2.2.2.2.2.1 _ like_testing).1 ok.2.1 (keys_ok ok z)).1 (digArr G.root) (digArr k) b)
  rw [Refine.Seed.Proof.Games.dig_digArr, Refine.Seed.Proof.Games.dig_digArr] at h
  rw [e]
  exact congrArg some (Bool.eq_iff_iff.2 (h.trans decide_eq_true_iff.symm))

theorem ghost_eq (ok : Ok G) (z : CDraws G) (cs) : (worldOf z cs).ghost = gOn z cs := by
  have e : (fun k b => ran (@varve_keys.batch.certified (G.ext (testing G z.2.2.1)) (setupOf z) (digArr G.root)
      (digArr k) b) = some true) = fun k => Proof G z.2.2.1 (keysOf G z.2.1) (rootOf G k) := by
    funext k b
    rw [certified_eq ok]
    simp
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show (step z (worldOf z cs) c).ghost = _
    unfold step
    rw [e, ih]
    dsimp only
    split <;> (try split) <;> rfl

end Refine.Seed.BatchTop.Proof
