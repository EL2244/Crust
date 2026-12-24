import AllLive.Proof.Box.FreshCount
import AllLive.Proof.Facts.Input
import AllLive.Proof.Facts.Smooth
import Rime.Proof.Tools.All
/-! # Challenge inputs are set afresh

At a completion the box reads the values of the hash at the eight challenge inputs of each attempt. The points depend on
a new nonce, whose image under a good matrix is within `es` of uniform, so each point is new up to the mass of a
challenge input (`fits_of`). Rime's reprogramming box then bounds the change when the box writes fresh values there. -/
noncomputable section
namespace AllLive.Proof.Fresh
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (B Cells)
open Rime.Core.Anew (Ask sets rd blank merge Fits run world isSet Cost tr)
variable {r : Row} (C : Finset r.Party) (qs : ℕ)

theorem calls_then {Q α β : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ} (k : ℕ) {p : Prog Q R α} {f : α → Prog Q R β}
    (h : Law.Calls c p k) (l : k ≤ n) (h' : ∀ a, Law.Calls c (f a) (n - k)) : Law.Calls c (p >>= f) n :=
  calls_le h h' (by omega)
section
variable {Q : Type} {R : Q → Type} {c : Q → Bool} {hash : Bytes → Prog Q R Out} (hh : ∀ y, Law.Calls c (hash y) 1)
include hh
theorem calls_digest' (pk : PK) (msg : Bytes) : Law.Calls c (digest hash pk msg) 2 := by
  unfold digest; exact calls_then 1 (hh _) (by omega) fun _ => calls_then 1 (hh _) (by omega) fun _ => calls_pure _
theorem calls_verify' (pk : PK) (msg : Bytes) (s : Sig) : Law.Calls c (verify hash pk msg s) 4 := by
  unfold verify recompute
  exact calls_then 3 (calls_then 2 (calls_digest' hh pk msg) (by omega) fun _ => calls_then 1 (hh _) (by omega) fun _ => calls_pure _)
    (by omega) fun _ => calls_then 1 (hh _) (by omega) fun _ => calls_pure _
end
def shutP (o : Bytes × Sig) (s : Wst r) : Code Bool := close s.1 o s.2
theorem ending_via (o : Bytes × Sig) (st : St r) : Held.ending o st = (endP o st).via (Inner.look (base st.g) st.set) := by
  simp only [Held.ending, endP, Common.via_bind, via_accepts', via_digest', Common.via_call, Common.via_pure]
theorem world_stage (hF : Flat) (hI : InputMass) (ok : r.Ok) (σ : PMF (Start r)) (hσ : Sound σ) (new : Bool) (B : Inner.Caller r) :
    (world (qs * r.K) inputMass new (begin C σ) (host C qs) shutP).chance B = (held C qs σ true new).chance B := by
  refine Rime.Core.Anew.world_eq proj (cap C) J (fun G => ?_) (fun y hy => ?_) (fun x s hJ => ?_)
    (fun G x s c T hJ hc hT => ?_) (fun G a s c T => ?_) B
  · simp only [begin, PMF.map_bind, PMF.map_comp, if_true, fixed_bind, Rime.Core.Anew.fixed_sample, fixed_map]
    refine congrArg _ (funext fun k => ?_)
    rw [PMF.bind_map, ← PMF.bind_pure_comp]
    refine congrArg _ (funext fun g => ?_)
    simp only [Function.comp, proj, merge_blank_blank]; rfl
  · obtain ⟨k, hk, y', hy', rfl⟩ : ∃ k ∈ σ.support, ∃ g ∈ (unif Table).support, y = (k.shown C, g, (⟨k, none, [], blank⟩ : St r)) := by
      simp only [begin, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
      obtain ⟨k, hk, g, hg, rfl⟩ := hy; exact ⟨k, hk, g, hg, rfl⟩
    exact ⟨rfl, fun l => (hσ k hk l).1⟩
  · obtain ⟨j, -, -, a, -, b⟩ := code_counts C qs x s
    refine ⟨_, a, ?_⟩
    have h2 := leaves_bind (P' := fun y => cap C s + j * r.K ≤ cap C y.2 ∧ J y.2) (f := pure) b fun y u =>
      (⟨by show full C s.2.contents * r.K + j * r.K ≤ full C y.2.2.contents * r.K
           rw [← add_mul]; exact Nat.mul_le_mul_right _ u.1.1,
        u.1.2.2.trans hJ.1, fun l => by rw [u.1.2.1] at l ⊢; exact hJ.2 l⟩ : _ ∧ _)
    rwa [bind_pure] at h2
  · rcases x with y | mu | ⟨m, i, off⟩ | ⟨m, i, streams⟩ | ⟨m, i, want⟩
    · exact step_f C qs G y s c T
    · exact step_other C qs G (x := .start mu) trivial s c T
    · exact step_bind C qs G hF hI ok m i off s c T hJ hc hT
    · exact step_other C qs G (x := .flag m i streams) trivial s c T
    · exact step_other C qs G (x := .respond m i want) trivial s c T
  · rw [ending_via, shutP, close, Rime.Core.Anew.run_via (v := Rime.Core.Anew.seen G s.1 (merge blank T)) G new
      (fun y => Rime.Core.Anew.run_rd ..), PMF.map_comp]
    rw [Rime.Core.Anew.fixed_via (fun y => by rw [proj, look_eq]; exact Rime.Core.Anew.fixed_read ..)]
    exact (PMF.map_id _).symm

/-- What a state may still spend: eight calls for each attempt of a session that may yet complete, and eight for the end. -/
def remaining (s : Wst r) : ℕ := (qs - full C s.2.contents) * r.K * 8 + 8
theorem calls_endP (o : Bytes × Sig) (st : St r) : Law.Calls (fun _ => true) (endP o st) 8 := by
  have hh (y : Bytes) : Law.Calls (fun _ => true) (call (R := fun _ : Bytes => Out) y) 1 := calls_one _
  unfold endP accepts
  exact calls_then 4 (calls_then 4 (calls_verify' hh _ _ _) (by omega) fun _ => calls_pure _)
    (by omega) fun _ => calls_then 2 (calls_digest' hh _ _) (by omega) fun _ => calls_pure _
theorem host_f (y : Bytes) (s : Wst r) : host C qs (.f y) s = (·, s) <$> rd s.1 blank y := by
  simp only [host, code, Functor.map_map]
end AllLive.Proof.Fresh

namespace AllLive.Proof
open Classical Common Common.Hop Fresh
theorem freshens : Freshens := by
  have hF := flatImages; have hI := input_mass
  intro r C S qs B ok few dis card σ hσ v bounds
  have pos : 0 ≤ inputMass := by
    unfold inputMass es MomentMatching.e1r εs; positivity
  have := Rime.Core.Anew.near (m := qs * r.K) (ε := inputMass) (new := false) (f := begin C σ) (h := host C qs) (l := shutP)
    Rime.tools Inner.Call.isOra (remaining C qs) (8 * (qs * r.K) + 8) pos (fun x s h => ?_) (fun y hy => ?_) (fun x s h => ?_)
    (fun a s => ?_) B v bounds
  · rwa [world_stage C qs hF hI ok σ hσ, world_stage C qs hF hI ok σ hσ] at this
  · rcases x with y | _ | _ | _ | _ <;> simp only [Inner.Call.isOra, reduceCtorEq] at h
    rw [host_f]; exact Rime.Core.Anew.ora_rd ..
  · obtain ⟨k, -, g, -, rfl⟩ : ∃ k ∈ σ.support, ∃ g ∈ (unif Table).support, y = (k.shown C, g, (⟨k, none, [], Rime.Core.Anew.blank⟩ : St r)) := by
      simp only [begin, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
      obtain ⟨k, hk, g, hg, rfl⟩ := hy; exact ⟨k, hk, g, hg, rfl⟩
    simp only [remaining, full, List.countP_nil, Nat.sub_zero]; rw [Nat.mul_comm (qs * r.K) 8]
  · obtain ⟨j, j1, a, -, b, c⟩ := code_counts C qs x s
    have key (fy : ℕ) (u : full C s.2.contents + j ≤ fy) :
        (qs - fy) * r.K * 8 + 8 + j * r.K * 8 ≤ (qs - full C s.2.contents) * r.K * 8 + 8 := by
      have e : qs - fy + j ≤ qs - full C s.2.contents := by
        rcases Nat.lt_or_ge j 1 with l | l
        · omega
        · have := b (by omega); omega
      have := Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right r.K e)
      rw [add_mul, add_mul] at this; omega
    refine ⟨j * r.K * 8, a (by simpa using h), ?_, ?_⟩
    · have := key (full C s.2.contents + j) le_rfl; unfold remaining; omega
    · have h2 := leaves_bind (P' := fun y => remaining C qs y.2 + j * r.K * 8 ≤ remaining C qs s) (f := pure) c fun y u => key _ u.1.1
      rwa [bind_pure] at h2
  · have e8 : 8 ≤ remaining C qs s := by unfold remaining; omega
    have hc : Law.Calls (fun _ => true) (endP a s.2) (remaining C qs s) := Law.calls_mono (calls_endP a s.2) e8
    have e : shutP a s = (endP a s.2).via (Rime.Core.Anew.rd s.1 Rime.Core.Anew.blank) := by unfold shutP close; rfl
    rw [e]
    generalize endP a s.2 = p at hc ⊢
    generalize remaining C qs s = n at hc ⊢
    exact Rime.Core.Anew.cost_via (r := Rime.Core.Anew.rd s.1 Rime.Core.Anew.blank) hc fun y => Rime.Core.Anew.cost_rd s.1 _ y
end AllLive.Proof
