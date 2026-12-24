import Model.PB.RfKey
namespace E2E.PB.Rf
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog

attribute [local irreducible] form hidden G2.hid Vec.plus hk shut

theorem step_form (E : Env) (cap : Caps) (k : FKey) (j : Nat) (hs : Short k.s) (hp : k.pass = true) (n i w) :
    StepB E cap k j (.form n i w) := by
  rintro ⟨h, g⟩ ⟨s, ps⟩ τ f f' hI L0 hl C
  have hv : g.s.v = s.v := by rw [L0.core]; rfl
  have hr : g.s.runs = s.runs := by rw [L0.core]; rfl
  have hn : g.s.lin = s.lin := by rw [L0.core]; rfl
  have ho : s.out = none := L0.out
  simp only [core2, ex_ret, coreF, ex_map]
  by_cases c : n ∈ g.s.lin
  · obtain ⟨R, ω, t, x, e, _, hk⟩ := truth_run hI c (.inl hl)
    have lin : w.lin = true → Sure ((hidden s n w).via (funH E k cap.blk) ps) τ (Post E cap k j h g n i w (g.entry E k n i w)) →
        Sure (((hidden s n w).map fun r => ((.vec ((form E (s.v.out n i) (s.v.key n i).sec w).plus r.1 R.cOld i) : VA), r.2)).via
          (funH E k cap.blk) ps) τ (PostE E cap k j h g n i w) := fun hw S => by
      have ee : g.entry E k n i w =
          (form E (s.v.out n i) (s.v.key n i).sec w).plus (form E (g.hid k n) (PB.hk k) w) R.cOld i := by
        simp only [G2.entry, hw, e, c, if_true, hv]
      exact Sure.via_map _ S fun r τ' ⟨a, b, d⟩ => ⟨by rw [ee, ← a], b.to_link d⟩
    have S : Sure ((entry E s R x.cs n i (form E (s.v.out n i) (s.v.key n i).sec w) w).via (funH E k cap.blk) ps) τ
        (PostE E cap k j h g n i w) := by
      cases w with
      | seed => exact lin rfl (hid_keygen hI L0 hs hp c e hk).1
      | tz ρ d => exact lin rfl ((hid_keygen hI L0 hs hp c e hk).2.1 ρ d hl)
      | tee V => exact lin rfl ((hid_keygen hI L0 hs hp c e hk).2.2 V hl)
      | load ρ K => exact lin rfl (hid_load' hI L0 ⟨c, hk, ω, t, e⟩ hl)
      | _ => exact ent_job hI L0 ⟨c, hk, ω, t, e⟩ rfl hl _
    have es : sim E j s (.form n i w) = entry E s R x.cs n i (form E (s.v.out n i) (s.v.key n i).sec w) w := by
      simp only [sim, ho, ← hr, e, ← hn, c, if_true, Option.isSome_none, Bool.false_eq_true, if_false]
    rw [es]
    refine S.le (C.stable _) fun r τ' ⟨a, b⟩ => ?_
    rw [a]; exact C.le _ _ _ _ b
  · have es : sim E j s (.form n i w) = .ret (.vec (form E (s.v.out n i) (s.v.key n i).sec w), s) := by
      simp only [sim, ho, ← hn, c, if_false, Option.isSome_none, Bool.false_eq_true]
      split <;> rfl
    have ee : g.entry E k n i w = form E (s.v.out n i) (s.v.key n i).sec w := by
      simp only [G2.entry, G2.tout, G2.tkey, c, if_false, hv]
      split <;> split <;> rfl
    rw [es, ← ee]
    simp only [via, ex_ret]
    exact C.le _ _ _ _ ((LB.of_link hI L0 _).to_link fun z => absurd z c)

theorem step_encResp (E : Env) (cap : Caps) (k : FKey) (j : Nat) (n i I y) : StepB E cap k j (.encResp n i I y) := by
  rintro ⟨h, g⟩ ⟨s, ps⟩ τ f f' hI L0 hl C
  have hv : g.s.v = s.v := by rw [L0.core]; rfl
  have hn : g.s.lin = s.lin := by rw [L0.core]; rfl
  have hb : s.blk n = g.s.blk n := by rw [L0.core]; rfl
  have ho : s.out = none := L0.out
  have fin : ∀ b τ', Ext τ τ' → f (.bytes b, ((.encResp n i I y, .bytes b) :: h, g)) τ' ≤ f' (.bytes b, (s, ps)) τ' :=
    fun b τ' e => C.le _ _ _ _ ((LB.of_link hI L0 _).ext e).to_encResp
  simp only [core2, coreF, ex_map]
  by_cases q : n ∈ g.s.lin
  · obtain ⟨R, ω, t, x, e, hk⟩ : ∃ R ω t x, g.s.runs[n]? = some (R, ω, t, some x) ∧ R.kind = .batch := by
      cases y with
      | encResp l c =>
        obtain ⟨st, L, v, _, _, a, -⟩ := hl.2.2.2
        obtain ⟨R, ω, t, x, e, _, hk⟩ := truth_run hI q (.inr ⟨v, a⟩)
        exact ⟨R, ω, t, x, e, hk⟩
      | part G L l =>
        obtain ⟨-, -, -, v, a⟩ := hl.2.2.2
        obtain ⟨R, ω, t, x, e, _, hk⟩ := truth_run hI q (.inr ⟨v, a⟩)
        exact ⟨R, ω, t, x, e, hk⟩
    simp only [sim, ho, ← hn, q, if_true, Option.isSome_none, Bool.false_eq_true, if_false, via, hb,
      encResp_eq hI L0 ⟨q, hk, ω, t, e⟩ hl, ex_bind, ex_map, ex_ret]
    exact ex_ext _ _ fin
  · have e1 : g.tout k n i = s.v.out n i := by simp only [G2.tout, q, if_false, hv]; split <;> rfl
    have e2 : g.tkey k n i = (s.v.key n i).sec := by simp only [G2.tkey, q, if_false, hv]; split <;> rfl
    simp only [sim, ho, ← hn, q, Option.isSome_none, Bool.false_eq_true, if_false, Prog.map, ex_via_bind, ex_via_liftH, via, ex_ret, e1, e2]
    exact ex_ext _ _ fin

end E2E.PB.Rf
