import Common.Threshold.Refused.Statement.Roles
import Common.Threshold.Refused.Proof.Bearing
/-! # Consent in the old role alone -/
noncomputable section
namespace Common.Threshold.Refused.Proof
open Classical Finset Function Common Common.Threshold
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {old : τ.Aux → Prop} {w : Log S}

theorem reach_of_dealt {h h'} (d : M.Dealt old w h h') : M.Reach w true h h' := by
  induction d with
  | first => exact .first
  | next _ _ e ih => exact .next ih ⟨_, e⟩
theorem between : Between := fun τ O RO S M old E C level P A h => by
  have s : strictAt level = true := by simp [strictAt, h]
  constructor <;> refine adv_le (fun f g => ?_) E C A <;>
    simp only [Model.forged, Model.forgedBy, Model.valid, LawfulMonad.bind_assoc, pure_bind, s]
  · exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨a, b⟩, c⟩ => ⟨a, ⟨b.1, fun h' d => b.2 h' (reach_of_dealt d)⟩, c⟩
  · exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨a, b, c⟩ => ⟨⟨a, protects_bearing.2 b.1⟩, c⟩
theorem join_keeps (i run h' new aux o n h) (no : ¬ old aux) (K : M.Keeps old w h) (st : ¬ M.mobile) :
    M.Keeps old (w.add (.step i run (.inl (.reshare h' new aux)) o n)) h := by
  set w' := w.add (.step i run (.inl (.reshare h' new aux)) o n) with hw
  have cor (j) : w'.Corrupt j ↔ w.Corrupt j := by simp [hw, Log.Corrupt, Log.add]
  have hon (x c) : M.Honest w' x c ↔ M.Honest w x c := by
    simp only [Model.Honest, Log.Party, cor, st, false_and, not_false_eq_true, and_true]; rfl
  have fit (x) : M.Fit w' x ↔ M.Fit w x := by simp only [Model.Fit, hon]
  have dealt {x} (d : M.Dealt old w' h x) : M.Dealt old w h x := by
    induction d with
    | first => exact .first
    | @next x y a _ oa e ih =>
      refine .next ih oa (e.trans (card_le_card fun c hc => mem_filter.2 ⟨(mem_filter.1 hc).1, ?_⟩))
      rcases (mem_filter.1 hc).2 with ⟨j, ej, r, o', n', m⟩ | z
      · rcases List.mem_cons.1 m with q | q
        · cases q; exact (no oa).elim
        · exact .inl ⟨j, ej, r, o', n', q⟩
      · exact .inr fun y => z ((hon ..).2 y)
  refine ⟨?_, fun x d => (fit x).2 (K.2 x (dealt d))⟩
  rcases K.1 with g | ⟨c, hc, j, ej, r, a, ⟨o1, n1, m1⟩, x, o2, n2, m2, k⟩
  · exact .inl g
  · exact .inr ⟨c, hc, j, ej, r, a, ⟨o1, n1, List.mem_cons_of_mem _ m1⟩, x, o2, n2, List.mem_cons_of_mem _ m2, k⟩
theorem rolesLeft : RolesLeft := fun τ O RO S M old w h => by
  refine ⟨fun new aux o e n k => n (k.2 _ (.next .first o e)), fun tol none' => ⟨fun k => ⟨k.1, k.2 h .first⟩, fun ⟨b, f⟩ => ⟨b, fun h' d => ?_⟩⟩,
    fun st i run h' new aux o n no K => join_keeps i run h' new aux o n h no K st⟩
  induction d with
  | first => exact f
  | next _ o e ih =>
    exact absurd (e.trans (card_le_card fun c hc => mem_filter.2 ⟨(mem_filter.1 hc).1, (mem_filter.1 hc).2.resolve_left
      fun ⟨_, _, _, s⟩ => none' _ _ _ _ _ s o⟩)) (tol _ _ ih).not_ge
end Common.Threshold.Refused.Proof
