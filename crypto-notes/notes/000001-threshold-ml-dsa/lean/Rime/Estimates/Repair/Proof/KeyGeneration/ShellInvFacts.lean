import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvOrigin
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {S F : Kept T} {L : Seen (Below T)} {p : Description G}
theorem spot_none {s : Now T} {l : List (Forged G)} (h : spot s (some l) = none) {f} (m : f ∈ l) {v} (hv : s.1.vk f.1.1 = some v)
    (y : G.W.identity.verify v f.2.1.1 f.2.1.2 f.2.2) : (f.1.1, f.2.1) ∈ s.2.signed := by
  by_contra n
  exact List.find?_eq_none.1 h f m (decide_eq_true ⟨⟨v, hv, y⟩, n⟩)
theorem certified (h : Inv g S) (hp : S.1.1.description = some p) (s : S.2 ⊆ L) (a : Apart mark L) {r : RecoveryData G}
    (l : logOf g (asked g ((seals (T := T) p r).run.via base)) ⊆ L) (n : spot S.1 (Hop.eval (plainly g) (seals (T := T) p r).run) = none)
    (c : Checks (plainly g) p r) {j} (hj : Honest j) : ∃ (m : ℕ) (q : Past G), S.1.2.past[m]? = some q ∧ q.i = j ∧
      Sealed S.1 m (gidOf (plainly g) p r.view r.publicValues) r.view r.publicValues (r.certifications j).1 := by
  obtain ⟨a1, a2, a3, a4⟩ := asked_seals (o := plainly g) (p := p) r
  rw [eval_seals] at n
  have y := spot_none n (List.mem_map_of_mem (mem_goods ⟨j, hj⟩)) ((h.params p hp).2 j hj) (c.2 j)
  rcases (seal_origin h s a (has_base l (a4 j hj) rfl) y).2 with ⟨m, q, hm, hq, -, V, P, t⟩ | ⟨z, V, pub, f, k, e⟩
  · obtain ⟨q', -, -, _, _, _, _, _, _, _, _, _, u⟩ := h.sealed hp t
    have := (has_base l a3 rfl).same a (u.group.1.mono s) (congrArg some u.gid')
    simp only [Point.group.injEq] at this
    obtain rfl := this.2.1
    cases (has_base l a2 rfl).same a (u.group.2.mono s) (congrArg some this.2.2)
    exact ⟨m, q, hm, hq, t⟩
  · exact (f.ne h hp s a (has_base l a1 rfl) (Point.group.inj ((has_base l a3 rfl).same a (k.mono s) (congrArg some e))).1.symm).elim
theorem certified_recover (h : Inv g S) (hp : S.1.1.description = some p) {i} {r : RecoveryData G} (s : looked g S (.recover i r) ⊆ L) (a : Apart mark L)
    (n : spotted g S.1 (.recover i r) = none) (c : Checks (plainly g) p r) {j} (hj : Honest j) :
    ∃ (m : ℕ) (q : Past G), S.1.2.past[m]? = some q ∧ q.i = j ∧ Sealed S.1 m (gidOf (plainly g) p r.view r.publicValues) r.view r.publicValues (r.certifications j).1 := by
  simp only [looked, spotted, brought, hp, Option.elim_some] at s n
  exact certified h hp (fun _ x => s (List.mem_append_right _ x)) a (fun _ x => s (List.mem_append_left _ x)) n c hj
theorem certified_adopt (h : Inv g S) (hp : S.1.1.description = some p) {r : RecoveryData G} {q l} (s : looked g S (.adopt r q l) ⊆ L)
    (a : Apart mark L) (n : spotted g S.1 (.adopt r q l) = none) (c : Checks (plainly g) p r) {j} (hj : Honest j) :
    ∃ (m : ℕ) (q : Past G), S.1.2.past[m]? = some q ∧ q.i = j ∧ Sealed S.1 m (gidOf (plainly g) p r.view r.publicValues) r.view r.publicValues (r.certifications j).1 := by
  simp only [looked, spotted, brought, hp, Option.elim_some] at s n
  exact certified h hp (fun _ x => s (List.mem_append_right _ x)) a (fun _ x => s (List.mem_append_left _ x)) n c hj
theorem At₂.heard (h : Inv g S) (hp : S.1.1.description = some p) (s : S.2 ⊆ L) (a : Apart mark L) {m : ℕ} {q : Past G} {e₁ s₂ e₂ E}
    (hq : S.1.2.past[m]? = some q) (u : At₂ g S p q e₁ s₂ e₂ E) {j} (hj : Honest j) : ∃ (m' : ℕ) (q' : Past G), S.1.2.past[m']? = some q' ∧
      q'.i = j ∧ ∃ s, At₁ g S p q' e₁ s ∧ secondOf (plainly g) q'.sigma q'.rs (view₁ (plainly g) p e₁) = (e₂ j).1 := by
  by_cases k : j = q.i
  · exact ⟨m, q, hq, k.symm, s₂, u.one, by rw [k, u.test.1]⟩
  have r := ran_flights ((h.chain hp hq).ran u.nth) k
  exact flight_origin h hp s a ((h.pid hp hq).mono s) (u.one.viewed.mono s) ((u.noted.has r.1 rfl).mono s) ((u.noted.has r.2 rfl).mono s)
    (h.heard q (List.mem_of_getElem? hq) _ _ _ _ _ _ _ _ (List.mem_of_getElem? u.nth) j hj k)
theorem lasting' {C' ld w} (f : Fit T C' ld w) (h : Inv g S) (e : Ext S F) (a : Apart mark F.2) {m : ℕ} {q : Past G} {σ rs V e₁ x y}
    (hq : S.1.2.past[m]? = some q) (n : q.steps[1]? = some (.two σ rs V e₁ x, y)) :
    ∃ (m' : ℕ) (q' : Past G), S.1.2.past[m']? = some q' ∧ q'.i = G.W.h ∧ q'.steps ≠ [] ∧ q'.one = e₁ G.W.h := by
  obtain ⟨-, p, hp, -⟩ := h.past m q hq
  obtain ⟨_, _, _, _, u, -⟩ := (h.chain hp hq).at₂ n
  cases Option.some.inj (n.symm.trans u.nth)
  obtain ⟨m', q', a, b, s, v, -⟩ := u.heard h hp e.log a hq f.honest
  exact ⟨m', q', a, b, fun k => (by have := v.nth; rw [k] at this; cases this), by rw [← b, v.test.1.1]⟩
theorem reopened (h : Inv g S) {i z V pub j b x} (hi : Honest i) (s : looked g S (.away i (.reopen z V pub j b x)) ⊆ L) (a : Apart mark L)
    (n : spotted g S.1 (.away i (.reopen z V pub j b x)) = none) (y : ∃ v ∈ S.1.1.vk i, G.W.identity.verify v (context "certify")
      (B.bytes (at' g (.certify (at' g (.group (rootOf' g z) V pub)) j b))) x) :
    ∃ w, Logged g S (.inr (.seed i (.mac (at' g (.group (rootOf' g z) V pub)) j w))) ∧
      b.2 = g (.inr (.seed i (.mac (at' g (.group (rootOf' g z) V pub)) j w))) := by
  simp only [looked, spotted, brought, dif_pos hi] at s n
  have e : Hop.eval (plainly g) (z.value (T := T)).run = some (rootOf' g z) := by cases z <;> rfl
  simp only [eval_optionBind, e, eval_H, Option.bind_some, eval_optionPure] at n
  obtain ⟨v, hv, y⟩ := y
  refine (seal_origin h (fun _ x => s (List.mem_append_right _ x)) a (has_base (fun _ x => s (List.mem_append_left _ x)) ?_ rfl)
    (spot_none n (List.mem_singleton.2 rfl) hv y)).1
  simp only [asked_optionBind, e, eval_H, Option.elim_some, asked_H, asked_optionPure]; simp [at', plainly]
theorem mac_same (a : Apart mark L) {i i' : Party G} {gid gid' j j' x x'} (h : ⟨.inr (.seed i (.mac gid j x)), g _⟩ ∈ L)
    (h' : ⟨.inr (.seed i' (.mac gid' j' x')), g _⟩ ∈ L) (e : (g (.inr (.seed i (.mac gid j x))) : Dig) = g (.inr (.seed i' (.mac gid' j' x')))) :
    i = i' ∧ gid = gid' ∧ j = j' ∧ x = x' := by simpa using a _ h _ h' (congrArg some e)
theorem At₄.same (a : Apart mark S.2) {q q' : Past G} {e₁ s₂ e₂ E e₃ z e₄ V P b x gid w e₁' s₂' e₂' E' e₃' z' e₄' V' P' b' x' w'}
    (u : At₄ g S p q e₁ s₂ e₂ E e₃ z e₄ V P b x gid w) (u' : At₄ g S p q' e₁' s₂' e₂' E' e₃' z' e₄' V' P' b' x' gid w') :
    e₁ = e₁' ∧ (∀ j, (e₂ j).1 = (e₂' j).1) ∧ e₃ = e₃' ∧ e₄ = e₄' ∧ V = V' ∧ P = P' := by
  have k := u.group.1.same a u'.group.1 (congrArg some (u.gid'.symm.trans u'.gid'))
  simp only [Point.group.injEq, true_and] at k
  have k4 := u.viewed.same a u'.viewed (u.view.symm.trans (k.1.trans u'.view))
  have k3 := u.three.viewed.same a u'.three.viewed k4.1
  have k2 := u.three.two.viewed.same a u'.three.two.viewed k3.1
  have k1 := u.three.two.one.viewed.same a u'.three.two.one.viewed k2.1
  exact ⟨funext fun j => by simpa using congrFun k1.2.2 j, fun j => by simpa using congrFun k2.2.2 j,
    funext fun j => by simpa using congrFun k3.2.2 j, funext fun j => by simpa using congrFun k4.2.2 j, k.1,
    Point.publicValues.inj (u.group.2.same a u'.group.2 (congrArg some k.2))⟩
theorem At₄.seeds (a : Apart mark S.2) {q q' : Past G} {e₁ s₂ e₂ E e₃ z e₄ V P b x gid w e₁' s₂' e₂' E' e₃' z' e₄' V' P' b' x' w'}
    (u : At₄ g S p q e₁ s₂ e₂ E e₃ z e₄ V P b x gid w) (u' : At₄ g S p q' e₁' s₂' e₂' E' e₃' z' e₄' V' P' b' x' gid w')
    {y y' : Bytes} (ey : Hop.eval (reads g q.i) (unbox (T := T) 0 gid (number q.i) b).run = some y)
    (ey' : Hop.eval (reads g q'.i) (unbox (T := T) 0 gid (number q'.i) b').run = some y') {C : PieceSet G} (hC : C ∈ held q.i)
    (hC' : C ∈ held q'.i) : (keys y).getD ((held q.i).idxOf C) 0 = (keys y').getD ((held q'.i).idxOf C) 0 := by
  obtain ⟨-, -, -, -, -, rfl⟩ := At₄.same a u u'
  obtain ⟨y₁, e₁'', h₁⟩ := u.ids
  obtain ⟨y₂, e₂'', h₂⟩ := u'.ids
  rw [ey] at e₁''; cases e₁''
  rw [ey'] at e₂''; cases e₂''
  have m₁ : q.i ∉ C.1 := by simpa [held] using (List.mem_filter.1 hC).2
  have m₂ : q'.i ∉ C.1 := by simpa [held] using (List.mem_filter.1 hC').2
  obtain ⟨k₁, d₁⟩ := h₁ C hC
  obtain ⟨k₂, d₂⟩ := h₂ C hC'
  have e := Option.some.inj (d₁.symm.trans d₂)
  rw [if_neg m₁, if_neg m₂] at e; rw [if_neg m₁] at k₁; rw [if_neg m₂] at k₂
  exact (Has.seed a k₁ k₂ e).1
theorem whole_of {C' ld w} (f : Fit T C' ld w) {r ms gid} (h : Inv g F) (a : Apart mark F.2) (c : Cert r F.1 ms gid) :
    ∃ D, D.gid = gid ∧ Whole F.1 ms D := by
  obtain ⟨-, V, P, b, t⟩ := c.2 _ f.honest
  have t' := t
  obtain ⟨q₀, hq₀, -⟩ := t'
  obtain ⟨-, p, hp, -⟩ := h.past _ q₀ hq₀
  obtain ⟨q, -, -, e₁, s₂, e₂, E, e₃, z, e₄, x, w, u⟩ := h.sealed hp t
  refine ⟨⟨e₁, view₁ (plainly g) p e₁, v₂ g p e₁ e₂, view₃ (plainly g) (v₂ g p e₁ e₂) e₃, V, gid, (tossOf g p e₁ e₂).2, fun j => (e₂ j).1,
    (tossOf g p e₁ e₂).1, e₃, e₄, P⟩, rfl, fun j hj => ?_⟩
  obtain ⟨hi, V', P', b', t'⟩ := c.2 j hj
  obtain ⟨q', hq', -, e₁', s₂', e₂', E', e₃', z', e₄', x', w', u'⟩ := h.sealed hp t'
  obtain rfl : q'.i = j := by simpa [hq'] using hi
  obtain ⟨rfl, k, rfl, rfl, rfl, rfl⟩ := u.same a u'
  have k2 : v₂ g p e₁ e₂ = v₂ g p e₁ e₂' := by simp only [v₂, k]
  have kt : tossOf g p e₁ e₂ = tossOf g p e₁ e₂' := by unfold tossOf; rw [show (fun j => (e₂ j).1.coin) = _ from funext fun j => congrArg _ (k j)]
  have m2 := congrArg Prod.fst u'.three.two.test.1
  have m3 := u'.three.test.1.2.2
  have m4 := u'.test.1.1
  refine ⟨q', hq', rfl, u'.three.two.one.test.1.1.symm, s₂', e₂', gave g p q' e₁ e₂', (outs g p q' e₁ e₂').map (·.1), E'.map (·.1), z',
    fun j => ((gots g p q' e₁ e₂' z')[j.val]?.map (·.2)).getD (gave g p q' e₁ e₂' j), fun j => ((gots g p q' e₁ e₂' z')[j.val]?.map (·.1)).getD [], b', x', fun j => (k j).symm, ?_⟩
  dsimp only at m2 ⊢
  rw [k, k2, kt, m2, m3, m4]
  refine List.ext_getElem? fun n => ?_
  rcases n with _ | _ | _ | _ | n
  · exact u'.three.two.one.nth
  · exact u'.three.two.nth
  · exact u'.three.nth
  · exact u'.nth
  · exact List.getElem?_eq_none (by rw [u'.last]; omega)
end Rime.Estimates.Repair.Still.Keygen.Shell
