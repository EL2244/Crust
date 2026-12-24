import SeedEngine.Statement.Shields
import SeedEngine.Proof.PlainRules
/-! Programs that shield lasting values. -/
noncomputable section
namespace SeedEngine.Proof.Plain
open Finset Function Classical Common Setting Setting.Program
variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program}

/-- If only loose places read lasting wires, the run does not read them. -/
theorem run_las (lo : P.LooseOnly) (h : G.Hand) (las : G.Lass) (x named r) :
    P.run { h with las := las } x named r = P.run h x named r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext p
    simp only [Program.run, ih]
    split_ifs with a b
    · unfold Formed at b
      unfold truth masked
      cases k : P.role p with
      | input j v => rfl
      | kept S φ =>
        simp only [form_exact (all_mono (lo p S φ (.inl k)) fun w hw => wire_las P none h _ hw las)]
      | opened S φ how =>
        simp only [form_exact (all_mono (lo p S φ (.inr ⟨how, k⟩)) fun w hw => wire_las P none h _ hw las)]
      | loose S φ w => simp only [k] at b
      | _ => rfl
    · rfl
    · rfl

theorem looseOnly_of (hs : P.Shape X) (lo : P.Sealed → P.LooseOnly) : P.LooseOnly := by
  by_cases sl : P.Sealed
  · exact lo sl
  · intro p S φ k
    have := (hs.places p).1
    unfold Fitted at this
    rcases k with k | ⟨how, k⟩ <;> rw [k] at this <;>
      exact all_mono this.2.2.1 fun w hw => placed_not P hw fun c => sl c.1

theorem looseShields : LooseShields := by
  intro G _ X P M hs hc lo lf h h' x named r hV hV' al e e' hr ve
  replace lo := looseOnly_of hs lo
  have al' : M.Alike h { h' with las := h.las } := al
  have cov : ∀ p, P.Opens p .covered → P.run h x named r p = P.run { h' with las := h.las } x named r p := fun p hp => by
    obtain ⟨S, φ, k⟩ := hp
    have f : P.Formed p := by simp only [Formed, k]
    have m := round_mem P hs (formed_ne_idle P f)
    have d := (hs.round_depth (p := p) fun ⟨_, _, _, l⟩ => by simp [k] at l).trans hr
    rw [run_las lo h', run_formed P h x named m.1 d f, run_formed P h' x named m.1 d f]
    exact ve p (.inr ⟨S, φ, k⟩)
  refine ⟨((hc h _ x named r hV al' rfl fun p hp _ => cov p hp).2 hr).2.2.1, fun s o u hu ht => ?_⟩
  rw [lf h _ x named r hV al' rfl hr cov s o u hu ht, run_las lo h', wire_las P none h' _ (hs.outputs s o u hu).1]

theorem wiredShields : WiredShields := by
  intro G _ X P L gap hs hw lo hb
  refine looseShields G X P _ hs (cancels hs hw) lo fun h h' x named r hV al hl hr _ s o u hu ht => ?_
  have hk := kin_of_alike al
  have ag := (runs_alike hs hw hV al hl x named r).whole hs hr (P.span + 1)
  have lt (p) : P.round p < P.span + 1 := Nat.lt_succ_of_le (hs.places p).2
  exact eq_of_exact (hw.outputs s o u hu).2 (wire_mem P _ _ (fun s c => (hV.1 s c).1) hV.2 _)
    (wire_mem P _ _ (fun s c => hk.car ▸ (hV.1 s c).1) (hl ▸ hV.2) _)
    (built_pr hk hl hV (pub_congr fun p => ag.other (lt p)) (fun p _ _ => ag p (lt p)) (fun _ f => f.elim) (hb s o u hu ht))

end SeedEngine.Proof.Plain
