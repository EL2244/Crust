import MoulinMajority.Proof.Invariants.Grow
import MoulinMajority.Proof.KeyConsistency.AboveInv
import MoulinMajority.Proof.KeyConsistency.StepWorldLost
import MoulinMajority.Proof.KeyConsistency.StepWorldPass
import MoulinMajority.Proof.KeyConsistency.StepWorldSane
import MoulinMajority.Proof.KeyConsistency.StepWorldTots
import MoulinMajority.Proof.Packed.UpAfter
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles}
namespace Key.SW

theorem keyTots_congr {r : Row} {X Y : OutputShares} (hk : X .key = Y .key) (hq : X .quotient = Y .quotient) (hb : X .testBits = Y .testBits)
    (h : KeyTots r X) : KeyTots r Y := by
  obtain ⟨s, hs, qm, e1, e2, e3⟩ := h
  exact ⟨s, hs, qm, hk ▸ e1, hq ▸ e2, hb ▸ e3⟩
theorem keyTots_aim {w : World G} {b : PrepRun G} {κ : PrepResult G} {aim : OutputShares} {ρ : ℕ} (h : aim ∈ (w.ideal0 b κ).support)
    (hρ : b.transcript.task = .keygen ρ) : KeyTots (G.params ρ).row aim := by
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  simp only [World.idealOn, hρ] at hv
  simp only [pmf_bind_eq, pmf_pure_eq, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
  obtain ⟨s, hs, qm, -, ω, -, u, -, rfl⟩ := hv
  exact ⟨s, hs, qm, by simp [Function.update, Task.row, Task.committee], by simp [Function.update],
    by simp [Function.update, Task.row, Task.committee]⟩
theorem passed_old {z : Upst G} {n : ℕ → Omega} {no : ℕ} {I : SessionId G} {v1 : Party G → OutputShares}
    (h : (z.plant n).1.committed[no]? = some (I, v1)) : ∃ v0, z.1.committed[no]? = some (I, v0) := by
  simp only [Upst.plant, List.getElem?_map, List.getElem?_zipIdx] at h
  cases e : z.1.committed[no]? with
  | none => simp [e] at h
  | some y => simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨y.2, by rw [← h.1]⟩
theorem tots_old (passed : AllCommitted) (planned : Planned) (ok : G.Ok) {z : Upst G} {n : ℕ → Omega} {W : World G}
    (hs0 : (z.plant n).1.Sane Task.plan) (hs1 : W.Sane Task.plan) (gr : (z.plant n).1.Grows W) {no : ℕ} {I : SessionId G}
    {v1 : Party G → OutputShares} (h1 : (z.plant n).1.committed[no]? = some (I, v1)) (hk : I.1.slots = 0) {d : Transcript G}
    (hd : d.sid = some I) {x : Output} (hx : x ≠ .seedCoin) : W.tots d x = z.1.tots d x := by
  have hI : I ∈ (z.plant n).1.committed.map (·.1) := List.mem_map.2 ⟨_, List.mem_of_getElem? h1, rfl⟩
  have hdt : I.1 = d.task := rid_task hd
  show secretOf d.task.parties d.task.f (W.keepAt d) x = secretOf d.task.parties d.task.f (z.1.keepAt d) x
  refine total_eq_of fun j hj => ?_
  rw [keepAt_grows passed planned ok hs0 hs1 gr hI hk hd (by rw [hdt]; exact hj), keepAt_plant z n d j hx]

theorem step_tots' (keeps : Keeps) (planned : Planned) (passed : AllCommitted) (ok : G.Ok) (x : Move G) (z : Upst G)
    (a : ℕ → Omega) (h : z.Inv g) :
    ∀ r ∈ (upStep0 g x (z.plant a)).support, r.2.2.2 = false → ∀ (no : ℕ) (I : SessionId G) (v : Party G → OutputShares),
      r.2.1.committed[no]? = some (I, v) → ∀ ρ, I.1 = .keygen ρ → ∀ d : Transcript G, d.sid = some I →
        KeyTots (G.params ρ).row (r.2.1.tots d) := by
  intro r hr hlost no I v hno ρ hρ d hd
  have hzc : z.Clauses g := h.2.2.resolve_left fun hz => by
    have := upLost0 g x (z.plant a) hz r hr
    rw [hlost] at this; cases this
  have hs0 := sane_plant z a h.1
  have k := keeps G Task.plan ok (planned G ok)
  have mv := k.2.2 (later G g) _ x (z.plant a) r hr
  have hs1 : r.2.1.Sane Task.plan := k.2.1 x _ _ hs0 mv
  have gr : (z.plant a).1.Grows r.2.1 := grows_move ok (planned G ok) hs0 mv
  have old : ∀ v1, (z.plant a).1.committed[no]? = some (I, v1) → KeyTots (G.params ρ).row (r.2.1.tots d) := by
    intro v1 h1
    obtain ⟨v0, h0⟩ := passed_old h1
    exact keyTots_congr (tots_old passed planned ok hs0 hs1 gr h1 (Task.plain_of_make hρ) hd (x := .key) (fun e => nomatch e)).symm
      (tots_old passed planned ok hs0 hs1 gr h1 (Task.plain_of_make hρ) hd (x := .quotient) (fun e => nomatch e)).symm
      (tots_old passed planned ok hs0 hs1 gr h1 (Task.plain_of_make hρ) hd (x := .testBits) (fun e => nomatch e)).symm (hzc.tots no I v0 h0 ρ hρ d hd)
  rcases world_step x (z.plant a) r hr with hp | ⟨w2, b, κ, I', v', hW, hp2, hb, hk, hr', hl, hcase⟩
  · rw [hp] at hno; exact old v hno
  have hno' : (w2.committed ++ [(I', v')])[no]? = some (I, v) := by rw [← hno, hW]
  rcases Nat.lt_or_ge no w2.committed.length with hlt | hge
  · rw [List.getElem?_append_left hlt, hp2] at hno'; exact old v hno'
  rw [List.getElem?_append_right hge] at hno'
  have e : (I', v') = (I, v) := by
    rcases h' : no - w2.committed.length with _ | m
    · rw [h'] at hno'; simpa using hno'
    · rw [h'] at hno'; simp at hno'
  cases e
  rcases hcase with hl' | ⟨hsnd, aim, haim, π, rfl⟩ | ⟨rfl, hni⟩
  · rw [hlost] at hl'; cases hl'
  · have hsane : ({ w2 with committed := w2.committed ++ [(I, w2.added b κ aim π)] } : World G).Sane Task.plan := hW ▸ hs1
    have hbρ : b.transcript.task = .keygen ρ := by rw [← rid_task hr', hρ]
    have tn (y : Output) (hy : y ≠ .pad) : r.2.1.tots d y = aim y := by
      rw [hW]; exact tots_new passed planned ok hsane hb hk hr' hl hbρ hd hy
    exact keyTots_congr (tn .key (fun e => nomatch e)).symm (tn .quotient (fun e => nomatch e)).symm (tn .testBits (fun e => nomatch e)).symm
      (keyTots_aim haim hbρ)
  · exact absurd (index_below (hW ▸ hs1) hb hr') hni
end Key.SW
end MoulinMajority
