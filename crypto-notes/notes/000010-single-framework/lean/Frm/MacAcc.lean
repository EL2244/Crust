import Frm.MacInv
namespace Frm.Mac
open Skel Skel.Dist Classical Lean.Grind Frm.Lss
variable {Pt R K Pb L X O : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K} {B : BoxPar Pt X O} {ω : Keys Pt K} {lam : Nat}

omit [Mod K X] in
theorem mac_true (m e : O) (a : K) : m + Mod.smul (-a) e + Mod.smul a e = m := by
  rw [Mod.add_assoc (K := K), ← Mod.add_smul, show -a + a = 0 by grind, Mod.zero_smul, madd_zero]
omit [Mod K X] in
theorem mac_once (hF : Free K O) {m u e : O} (hne : e ≠ u) {a a' : K}
    (h : m + Mod.smul (-a) u + Mod.smul a e = m + Mod.smul (-a') u + Mod.smul a' e) : a = a' := by
  have d : ∀ a : K, m + Mod.smul (-a) u + Mod.smul a e = Mod.smul a (e + Mod.smul (-1 : K) u) + m := fun a => by
    rw [Mod.smul_add, ← Mod.mul_smul, show a * -1 = -a by grind, Mod.add_assoc (K := K), Mod.add_comm (K := K) m,
      Mod.add_comm (K := K) (Mod.smul (-a) u)]
  rw [d, d] at h
  have h2 := add_cancel (K := K) h
  rcases hF (a + -a') (e + Mod.smul (-1 : K) u) (by
    rw [Mod.add_smul, h2, ← Mod.add_smul, show a' + -a' = 0 by grind, Mod.zero_smul]) with h3 | h3
  · grind
  · exact absurd (add_cancel (K := K) (h3.trans (add_neg u).symm)) hne

def Wrong (S : Par Pt R K) (cor : Pt → Bool) (v : Fix Pt R K X) (q : Dlv Pt R L X O) (p : Pt × R) : Prop :=
  p.1 ∈ q.2.1.W ∧ p.1 ≠ q.1 ∧ p.2 ∈ S.rows p.1 ∧ cor p.1 = true ∧ q.2.2.1 p.1 p.2 ≠ visE S v (S.com q.1) q.2.1 p.2
def Pass (S : Par Pt R K) (v : Fix Pt R K X) (q : Dlv Pt R L X O) (p : Pt × R) (t : Nat) (a : K) : Prop :=
  q.2.2.2 p.1 p.2 t = visM v (S.com q.1) q.2.1 p.1 q.1 p.2 t + Mod.smul (-a) (visE S v (S.com q.1) q.2.1 p.2) +
    Mod.smul a (q.2.2.1 p.1 p.2)
def Forged (S : Par Pt R K) (cor : Pt → Bool) (lam : Nat) (v : Fix Pt R K X) (q : Dlv Pt R L X O) (ω : Keys Pt K) : Prop :=
  ∃ h : ∃ p, Wrong S cor v q p, ∀ t, t < lam → Pass S v q (choose h) t (ω q.1 (choose h).1 t)
theorem ind_imp {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p → q) : ind (decide p) ≤ ind (decide q) := by
  by_cases hp : p
  · rw [decide_eq_true hp, decide_eq_true (h hp)]; exact Rat.le_refl
  · rw [decide_eq_false hp, ind_false]; exact ind_nonneg _
theorem forged_le (hF : Free K O) {Ω : Dist (Keys Pt K)} {ε : Rat} (hG : Guess Ω lam ε) (cor) (v : Fix Pt R K X)
    (q : Dlv Pt R L X O) : Ω.Pr (fun ω => decide (Forged S cor lam v q ω)) ≤ ε := by
  by_cases h : ∃ p, Wrong S cor v q p
  · refine Rat.le_trans (E_mono _ fun ω => ind_imp fun ⟨_, hp⟩ t ht => ?_)
      (hG q.1 (choose h).1 fun t => if x : ∃ a, Pass S v q (choose h) t a then choose x else 0)
    have x : ∃ a, Pass S v q (choose h) t a := ⟨_, hp t ht⟩
    rw [dif_pos x]
    exact mac_once hF (choose_spec h).2.2.2.2 ((hp t ht).symm.trans (choose_spec x))
  · exact Rat.le_trans (E_mono _ fun ω => ind_imp fun ⟨x, _⟩ => absurd x h) (hG q.1 q.1 fun _ => 0)

/-- A key meets lam equations α • d = μ with d ≠ 0 with probability at most ε. -/
def Sound (O : Type) [Mod K O] (Ω : Dist (Keys Pt K)) (lam : Nat) (ε : Rat) : Prop :=
  ∀ j i (d : O) (μ : Nat → O), d ≠ 0 → Ω.Pr (fun ω => decide (∀ t, t < lam → Mod.smul (ω j i t) d = μ t)) ≤ ε
theorem forged_sound {Ω : Dist (Keys Pt K)} {ε : Rat} (hG : Sound O Ω lam ε) (hε : 0 ≤ ε) (cor) (v : Fix Pt R K X)
    (q : Dlv Pt R L X O) : Ω.Pr (fun ω => decide (Forged S cor lam v q ω)) ≤ ε := by
  by_cases h : ∃ p, Wrong S cor v q p
  · refine Rat.le_trans (E_mono _ fun ω => ind_imp fun ⟨_, hp⟩ t ht => ?_) (hG q.1 (choose h).1
      (q.2.2.1 (choose h).1 (choose h).2 + Mod.smul (-1 : K) (visE S v (S.com q.1) q.2.1 (choose h).2))
      (fun t => q.2.2.2 (choose h).1 (choose h).2 t + Mod.smul (-1 : K) (visM v (S.com q.1) q.2.1 (choose h).1 q.1 (choose h).2 t))
      fun e => (choose_spec h).2.2.2.2 (add_cancel (K := K) (e.trans (add_neg _).symm)))
    have := hp t ht
    rw [Pass] at this
    show _ = q.2.2.2 (choose h).1 (choose h).2 t + _
    rw [this, Mod.smul_add, ← Mod.mul_smul, Mod.add_assoc (K := K) (visM ..), Mod.add_comm (K := K) (visM ..), Mod.add_assoc (K := K),
      add_neg, madd_zero, Mod.add_comm (K := K), show ω q.1 (choose h).1 t * -1 = -ω q.1 (choose h).1 t by grind]
  · exact E_le_const _ hε fun ω _ => by
      show ind (decide (Forged S cor lam v q ω)) ≤ ε
      rw [decide_eq_false (show ¬ Forged S cor lam v q ω from fun ⟨x, _⟩ => h x), ind_false]; exact hε

variable {ps : Pt → St Pt R Pb L X O} {c : Cache Pb X} {v sv : Fix Pt R K X} {T : List (Pt × Msg Pt R L X O)} {b : BSt Pt Pb L X O}
theorem Inv.of_tag (h : Inv S B ω ps c v T sv b) {j : Pt} {r : Req Pt L X O} {e : R → O} (hx : (j, r, e, none) ∈ T) :
    (j, r, r.fn (c.val B.x0)) ∈ b.log ∧ e = tE S sv j r (r.fn (c.val B.x0)) := by
  rw [h.tags] at hx
  obtain ⟨y, hy, he⟩ := mem_sent.1 hx
  have := (h.log _ hy).2.2.2.2
  simp only at this; subst this; exact ⟨hy, he⟩

def RealOk (S : Par Pt R K) (cor : Pt → Bool) (lam : Nat) (s : St Pt R Pb L X O) (α : Pt → Nat → K) (T : List (Pt × Msg Pt R L X O))
    (q : Dlv Pt R L X O) : Prop :=
  ((∃ β, (q.2.1, q.2.2.1 q.1, β) ∈ s.own ∧ MacOk S lam q β α) ∧ ∃ v, S.Code (S.com q.1) q.2.1.W q.2.2.1 v) ∧
    ∀ j ∈ q.2.1.W.filter (· ≠ q.1), cor j = true ∨ (j, q.2.1, q.2.2.1 j, none) ∈ T

section
variable {q : Dlv Pt R L X O} (hS : S.Hides B.cor) (hQ : B.Q q.2.1.W → S.Quorum (fun _ => false) (· = q.2.1.W))
  (h : Inv S B ω ps c v T sv b)
include hS hQ h
omit hS in
theorem Inv.com (hi : (q.1, q.2.1, q.2.1.fn (c.val B.x0)) ∈ b.log) : ∀ j ∈ q.2.1.W, S.com j = S.com q.1 := fun j hj => by
  obtain ⟨-, hW, hq, -⟩ := h.log _ hi
  obtain ⟨k, hk, -⟩ := hQ hq _ rfl
  exact (hk j hj).trans (hk _ hW).symm
theorem Inv.entry (hi : (q.1, q.2.1, q.2.1.fn (c.val B.x0)) ∈ b.log)
    (ht : ∀ j ∈ q.2.1.W.filter (· ≠ q.1), B.cor j = true ∨ (j, q.2.1, q.2.2.1 j, none) ∈ T) {j : Pt} (hj : j ∈ q.2.1.W)
    (hne : j ≠ q.1) {k : R} (hk : k ∈ S.rows j) :
    (B.cor j = true → tru S sv (S.com q.1) q.2.1 (q.2.1.fn (c.val B.x0)) k = visE S sv (S.com q.1) q.2.1 k) ∧
    (B.cor j ≠ true → q.2.2.1 j k = tru S sv (S.com q.1) q.2.1 (q.2.1.fn (c.val B.x0)) k) := by
  have hc := h.com hQ hi j hj
  refine ⟨fun x => by rw [tru, ← hc, hS j x k hk, Mod.zero_smul, madd_zero], fun x => ?_⟩
  rcases ht j (List.mem_filter.2 ⟨hj, by simpa using hne⟩) with h' | h'
  · exact absurd h' x
  · rw [(h.of_tag h').2, tE, if_pos hk, hc]
theorem Inv.accept (hb : ¬ Forged S B.cor lam sv q ω) : RealOk S B.cor lam (ps q.1) (ω q.1) T q ↔ SimOk S B.cor lam sv T q := by
  constructor
  · rintro ⟨⟨⟨β, hβ, hm⟩, hc⟩, ht⟩
    obtain ⟨y, hy, e1, rfl⟩ := (h.own _ _ _ _).1 hβ
    have ey := (h.log _ hy).2.2.2.2
    simp only at ey; subst ey
    have nw : ¬ ∃ p, Wrong S B.cor sv q p := fun x => hb ⟨x, fun t ht' => by
      obtain ⟨a1, a2, a3, a4, -⟩ := choose_spec x
      have := hm _ a1 a2 _ a3 t ht'
      rwa [tB, (h.entry hS hQ hy ht a1 a2 a3).1 a4] at this⟩
    refine ⟨by rw [h.tags]; exact mem_sent.2 ⟨_, hy, e1⟩, hc, ht, fun j hj hne k hk => ?_⟩
    have vis : B.cor j = true → q.2.2.1 j k = visE S sv (S.com q.1) q.2.1 k := fun x =>
      Classical.byContradiction fun y => nw ⟨(j, k), hj, hne, hk, x, y⟩
    refine ⟨vis, fun t ht' => ?_⟩
    have e := h.entry hS hQ hy ht hj hne hk
    rw [hm j hj hne k hk t ht', tB]
    by_cases x : B.cor j = true
    · rw [e.1 x, vis x, mac_true]
    · rw [e.2 x, mac_true]
  · rintro ⟨hi, hc, ht, hm⟩
    obtain ⟨hy, e1⟩ := h.of_tag hi
    refine ⟨⟨⟨_, (h.own _ _ _ _).2 ⟨_, hy, e1, rfl⟩, fun j hj hne k hk t ht' => ?_⟩, hc⟩, ht⟩
    have e := h.entry hS hQ hy ht hj hne hk
    rw [(hm j hj hne k hk).2 t ht', tB]
    by_cases x : B.cor j = true
    · rw [e.1 x, (hm j hj hne k hk).1 x, mac_true]
    · rw [e.2 x, mac_true]
theorem Inv.passes (hs : SimOk S B.cor lam sv T q) :
    (b.Asked q.1 q.2.1 ∧ ∀ j ∈ q.2.1.W, B.cor j = false → b.Asked j q.2.1) ∧
      S.value (S.com q.1) q.2.1.W q.2.2.1 = q.2.1.fn (c.val B.x0) := by
  obtain ⟨hi, hc, ht, hm⟩ := hs
  obtain ⟨hy, e1⟩ := h.of_tag hi
  refine ⟨⟨⟨_, hy⟩, fun j hj hc' => ?_⟩, ?_⟩
  · by_cases e' : j = q.1
    · subst e'; exact ⟨_, hy⟩
    · rcases ht j (List.mem_filter.2 ⟨hj, by simpa using e'⟩) with h' | h'
      · rw [hc'] at h'; cases h'
      · exact ⟨_, (h.of_tag h').1⟩
  · obtain ⟨hr, hW, hq, -⟩ := h.log _ hy
    obtain ⟨k, hk, Bs, a, hB, ha⟩ := hQ hq _ rfl
    rw [← hk _ hW] at ha
    refine value_true hr (fun x hx => ⟨(hB x hx).1, (hB x hx).2.2⟩) ha (ρ := fun g => (sv.at (g, S.com q.1)).1) (fun x hx => ?_) hc
    refine Eq.trans ?_ (full_form (sv := sv) hr (S.com q.1) (c.val B.x0) x.2).symm
    by_cases e' : x.1 = q.1
    · rw [e', e1, tE, if_pos (e' ▸ (hB x hx).2.2)]; rfl
    · have e := h.entry hS hQ hy ht (hB x hx).1 e' (hB x hx).2.2
      by_cases y : B.cor x.1 = true
      · exact ((hm _ (hB x hx).1 e' _ (hB x hx).2.2).1 y).trans (e.1 y).symm
      · exact e.2 y
end

end Frm.Mac
