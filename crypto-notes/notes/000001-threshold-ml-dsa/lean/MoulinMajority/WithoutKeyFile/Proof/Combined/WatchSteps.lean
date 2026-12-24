import MoulinMajority.Proof.RealXAboveMarks
import MoulinMajority.WithoutKeyFile.Proof.Combined.Front
import MoulinMajority.WithoutKeyFile.Proof.Combined.MetAll
open MoulinMajority.Linking MoulinMajority.WithoutKeyFile.Approvals
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.WithoutKeyFile.Approvals.Join
open Common (Layer Game Nothing onBelow onSide)
open Common.Hop (tools)
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {α β : Type} (k : Kit G)

abbrev sides {Z : Type} : Empty ⊕ Z → Bool := Sum.elim (fun _ => false) fun _ => true
theorem ringed_calls {p : Sf G β} {n : ℕ} (h : Law.Calls KemSeed.isF p n) (t : (kemGame k).σ) :
    Law.Calls sides (p.serve ((kemGame k).inner Fun.Ans) t) n := by
  induction p generalizing n t with
  | ret a => trivial
  | draw q g ih => exact fun b m => ih b (h b m) t
  | ask y g ih =>
    rcases y with y | z
    · exact Law.calls_mono (calls_add (calls_right_all (ByteMove.calls_none ((kemGame k).host y t))) fun r => ih r.1 (h.2 r.1) r.2)
        (by simp [KemSeed.isF])
    · exact ⟨h.1, fun r => ih r (h.2 r) t⟩
theorem safe_steps : ((safe k true).comp (kemGame k)).Steps Sec.isOra sides (fun _ => True) 8 :=
  ⟨fun _ => Law.calls_iff.1 (Law.calls_mono (calls_add (a := 0) (b := 0) (calls_right_all (ByteMove.calls_none ((kemGame k).first _))) fun _ => trivial)
      (by omega)),
    fun x s _ _ => Law.calls_iff.1 (Law.calls_map.2 (ringed_calls k (KemSeed.safe_calls k s.1 x) s.2)), fun _ _ _ => trivial⟩
theorem safe_profile : ((safe k true).comp (kemGame k)).Profile Sec.isOra (fun _ => false) fun _ => 1 := by
  intro x s hx
  cases x with
  | ask f => exact ⟨.ask (.inr (.inl f)) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | _ => exact absurd hx (by simp [Sec.isOra])
abbrev bare (α : Type) := onBytes k fun (_ : α) _ => pure false
theorem bare_steps (ok : k.Ok) : ∃ Inv, (bare k α).Steps ByteMove.isOra sides Inv (2 ^ 40) := by
  obtain ⟨Inv, s1, s2⟩ := above_steps G k α (fun _ _ => pure false) ok fun _ _ => trivial
  exact ⟨_, steps_mono (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ (above k _) ((safe k true).comp (kemGame k)) ByteMove.isOra Sec.isOra
    (fun _ => false) (fun _ => 1) Inv _ (2 ^ 39) (2 ^ 30) 8 (safe_profile k) s1 s2 (safe_steps k)) (by norm_num)⟩
theorem bare_profile : (bare k α).Profile ByteMove.isOra (fun _ => false) fun _ => 2 := by
  intro x s hx
  cases x with
  | ora z => exact ⟨_, host_ora k _ z s, fun _ => ⟨one_le_two, fun _ => trivial⟩⟩
  | fn f =>
    cases f with
    | g a y =>
      refine ⟨_, host_g k _ a y s, fun _ => ⟨one_le_two, fun z => ?_⟩⟩
      dsimp only
      split
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    | hash y => exact ⟨_, host_fun k _ _ (by simp) s, fun _ => ⟨one_le_two, fun _ => trivial⟩⟩
    | prf a b y => exact ⟨_, host_fun k _ _ (by simp) s, fun _ => ⟨one_le_two, fun _ => trivial⟩⟩
  | _ => exact absurd hx (by simp [ByteMove.isOra])

theorem all_below {Q : Type} (c : Q → Bool) : (Sum.elim c fun _ => true : Q ⊕ Empty → Bool) = onBelow c :=
  funext fun | .inl _ => rfl | .inr e => e.elim
abbrev gatedBare : Game (Party G → Bytes) (Approvals.Reply (G := G)) (End G) := (approvalLayer k fun o => tested o.1).comp (bare k _)
theorem gated_steps (ok : k.Ok) : ∃ Inv, (gatedBare k).Steps Approvals.isOra sides Inv (2 ^ 41 + 2 ^ 6) := by
  obtain ⟨Inv, s⟩ := bare_steps k (α := LayerOutput G (End G)) ok
  have one (x : ByteMove G) : x.isOra.toNat ≤ true.toNat := Bool.toNat_le _
  have s1 := gate_steps k (fun o : End G => tested o.1) ByteMove.isOra 32
    (fun x s => Law.calls_mono (calls_less (answer_cnt k x s).1 one) (by norm_num)) fun a s => calls_less (small_tested a s).1 one
  have s2 := gate_steps k (fun o : End G => tested o.1) (!ByteMove.isOra ·) 1 (fun x s => (answer_cnt k x s).2.1)
    fun a s => Law.calls_mono (small_tested a s).2.1 (Nat.zero_le _)
  exact ⟨_, steps_mono (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ (approvalLayer k _) (bare k _) Approvals.isOra ByteMove.isOra (fun _ => false) (fun _ => 2)
    _ Inv 32 1 (2 ^ 40) (bare_profile k) ((all_below ByteMove.isOra).symm ▸ s1) s2 s) (by norm_num)⟩
theorem gated_profile : (gatedBare k).Profile Approvals.isOra (fun _ => false) fun _ => 2 :=
  (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (gate_profile k _)).2.2 _ _ _ _ _ _ _ (bare_profile k)

def flagged : Game (Party G → Bytes) (Approvals.Reply (G := G)) (End G) := { gatedBare k with last := fun o _ => pure o.2.2 }
theorem flagged_steps (ok : k.Ok) (n : ℕ) :
    ∃ Inv, ((meeting k (coordinator n) Aim).comp (flagged k)).Steps Play.isOra sides Inv (2 ^ 49) := by
  obtain ⟨Inv, s⟩ := gated_steps k ok
  obtain ⟨s1, s2⟩ := meeting_steps k (α := Aim) (steady_hub ok.1 n)
  exact ⟨_, steps_mono (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ (meeting k (coordinator n) Aim) (flagged k) Play.isOra Approvals.isOra (fun _ => false)
    (fun _ => 2) _ Inv (2 ^ 22) 128 (2 ^ 41 + 2 ^ 6) (gated_profile k) ((all_below Approvals.isOra).symm ▸ s1) s2
    ⟨s.first, s.host, fun _ _ _ => trivial⟩) (by norm_num)⟩
theorem flagged_profile (n : ℕ) : ((meeting k (coordinator n) Aim).comp (flagged k)).Profile Play.isOra (fun _ => false) fun _ => 2 :=
  (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (meeting_profile k _)).2.2 _ _ _ _ (flagged k) _ _ (gated_profile k)

def notA : Ora → Bool | .a _ => false | _ => true
theorem lost_calls (level : ℕ) (o : LayerOutput G (End G)) (s : State G) : Law.Calls notA (lost level o s) 2048 := by
  have un (o : LayerOutput G (ℕ × Bytes × Sig)) : Law.Calls notA (unapproved o s) 1024 := by
    unfold unapproved; cases s.stored[o.1.1]?
    · trivial
    · exact Law.calls_mono (calls_add (a := 1) (b := 4 + 0) (Hop.calls_one _)
        fun _ => calls_add (calls_add (a := 3) (b := 1) (Shared.Gauss.Core.calls_recompute calls_hash ..) fun ⟨_, _, _⟩ =>
          calls_add (b := 0) (calls_hash _) fun _ => trivial) fun _ => trivial) (by omega)
  have w : Law.Calls notA (outputWins o.2.1 o.2.2 s o.1.1) 2048 := by
    rcases o.1.1 with w | ⟨no, r, σ⟩ | ⟨no, r, f⟩
    · cases w
      · exact calls_add (a := 1024) (b := 1024) (Law.calls_map.2 (calls_verdict ..)) fun _ => Law.calls_map.2 (un _)
      exacts [Law.calls_mono (calls_verdict false (.key ..) s) (by omega), Law.calls_mono (calls_verdict false (.shareModP ..) s) (by omega),
        Law.calls_mono (calls_verdict false (.shareModQ ..) s) (by omega)]
    all_goals trivial
  have b : Law.Calls notA (inconsistent () s) 0 := by
    have all (l : List (Party G × KeyInfo)) : Law.Calls notA (l.mapM fun x => (x.2, ·) <$> (call (Ora.a x.2.rho) : X _)) 0 := by
      induction l with
      | nil => trivial
      | cons x l ih => rw [List.mapM_cons]; exact calls_add (a := 0) (b := 0) ⟨le_rfl, fun _ => trivial⟩ fun _ => calls_add (a := 0) (b := 0) ih fun _ => trivial
    exact calls_add (a := 0) (b := 0) (all _) fun _ => trivial
  refine Law.calls_mono (calls_add (a := 0) (b := 2048 + (0 + 0)) ?_ fun _ => calls_add w fun _ => calls_add b fun _ => trivial) (by omega)
  cases o.1.2.1 <;> trivial
theorem last_calls (c : Empty ⊕ (bare k α).Z → Bool) {p : X Bool} {n : ℕ}
    (h : Law.Calls (fun z => c (.inr (oraPt k _ z))) p n) (a : α) (s : (bare k α).σ) :
    Law.Calls c ((onBytes k fun _ _ => p).last a s) n := by
  induction p generalizing n with
  | ret b => trivial
  | draw q g ih => exact fun b m => ih b (h b m)
  | ask z g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end MoulinMajority.WithoutKeyFile.OnBytes
