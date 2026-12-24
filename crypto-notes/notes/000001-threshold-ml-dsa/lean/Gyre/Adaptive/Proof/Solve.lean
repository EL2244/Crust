import Gyre.Adaptive.Proof.Walk
import Gyre.Adaptive.Proof.Sum
import Gyre.Engine.Proof.Lift
/-! # Spent batches, slopes and headers -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : ℕ} {ω : Coins p} {F : Finset (Party p)} {s t : State p}

theorem spent_iff {sid : Sid p} : Spent g s sid ↔ (∃ V k, (sid, V, k) ∈ s.first) ∧
    ((sid.1 = .keygen ∧ s.born[g]? = some sid.2) ∨ Signs g s sid) := by
  rw [Spent, and_comm]
  refine and_congr_right fun hf => ?_
  rcases sid with ⟨_ | ⟨name, w, B⟩, M⟩
  · have := born_rule (l := s.born) List.prefix_rfl (nodup_eraseDups _) (mem_born.2 hf) (fun _ h => .inl h) g
    simp only [Chosen, Engine.Signs, reduceCtorEq, false_and, exists_false, or_false, true_and, ← this, not_or, not_not]
  · simp [Chosen, Engine.Signs]
theorem Spent.mono (e : Extends s t) {sid : Sid p} (h : Spent g s sid) : Spent g t sid := by
  obtain ⟨⟨V, k, h1⟩, h2⟩ := spent_iff.1 h
  exact spent_iff.2 ⟨⟨V, k, e.first.subset h1⟩, h2.imp (fun a => ⟨a.1, e.born_get a.2⟩) e.signs⟩
theorem born_of_mem (e : Extends s t) {M} (h : M ∈ s.born) (hg : t.born[g]? = some M) : s.born[g]? = some M := by
  obtain ⟨a, ha⟩ := List.getElem?_of_mem h
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 (e.born_get ha)
  obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 hg
  obtain rfl := (List.Nodup.getElem_inj_iff (nodup_eraseDups _)).1 (h4.trans h6.symm)
  exact ha
theorem Basic.key (B : Basic Γ H E ω F s) {name w b M j x} (hx : s.member (.sign name w b, M) j = some x) :
    name.members ∈ s.born ∧ ∃ y D h V, s.member (.keygen, name.members) j = some y ∧ y.view = .dealt D h :: V ∧ name.view = y.view := by
  obtain ⟨n, -, hn, rfl, ht, -⟩ := member_spec hx
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (B.holds x (List.mem_of_getElem? hn) name w b ht)
  obtain ⟨a, y, hy, e, hs⟩ := B.stored _ _ _ (stored_mem hv)
  obtain ⟨D, h, V, e', -⟩ := B.tested _ _ y hy (by intro h; rw [← e, h] at hs; cases hs)
  exact ⟨a, y, D, h, V, hy, e', e.symm⟩
theorem Basic.spent_back (B : Basic Γ H E ω F s) (e : Extends s t) {sid j x} (hx : s.member sid j = some x)
    (hf : ∃ V k, (sid, V, k) ∈ s.first) (h : Spent g t sid) : Spent g s sid := by
  refine spent_iff.2 ⟨hf, (spent_iff.1 h).2.imp (fun a => ⟨a.1, born_of_mem e ?_ a.2⟩) ?_⟩
  · obtain ⟨task, M⟩ := sid; cases a.1; exact mem_born.2 hf
  · rintro ⟨name, w, b, h1, h2⟩
    obtain ⟨task, M⟩ := sid; cases h1
    exact ⟨name, w, b, rfl, born_of_mem e (B.key hx).1 h2⟩
/-- `U` and `U'` agree on the processes that joined the batch. -/
def AgreeOn (s : State p) (sid : Sid p) (U U' : Fin p.procs → Rows p Fq) : Prop :=
  ∀ (n : Fin p.procs) y, s.procs[n.val]? = some y → y.task = sid.1 → y.members = some sid.2 → U n = U' n
theorem Basic.tape_congr (B : Basic Γ H E ω F s) {sid j x D h V U U'} (hx : s.member sid j = some x) (hV : x.view = .dealt D h :: V)
    (a : AgreeOn s sid U U') : tapeOf U sid.2 D h = tapeOf U' sid.2 D h := by
  obtain ⟨D', h', V', e, -, -, ht⟩ := B.tested sid j x hx (by simp [hV])
  rw [hV] at e; cases e
  funext y
  refine sum_congr rfl fun i hi => ?_
  have := ht i
  rw [if_pos hi] at this
  obtain ⟨-, k, hk, ⟨-, v, hv, -⟩ | ⟨⟨z, hz, -⟩, -⟩⟩ := this
  · simp only [show h i = some k from hk, Option.bind_some, show k.points = some v from hv, Option.isSome_some, if_true]
  · obtain ⟨m, hm, hz, -, z1, z2⟩ := member_spec hz
    dsimp only
    rw [hm, Option.getD_some, nth_lt U _ (B.honest m z hz).1, nth_lt U' _ (B.honest m z hz).1, a ⟨m, _⟩ z hz z1 z2]
theorem Basic.slope_congr (B : Basic Γ H E ω F s) {sid j x V U U'} (hx : s.member sid j = some x) (hV : V <+: x.view) (h₀ : V ≠ [])
    (a : AgreeOn s sid U U') (b : ∀ name w B, sid.1 = .sign name w B → AgreeOn s (.keygen, name.members) U U') :
    slope Γ H E U sid V = slope Γ H E U' sid V := by
  obtain ⟨D, h, W, e, -⟩ := B.tested sid j x hx (by intro h; rw [h] at hV; exact h₀ (List.prefix_nil.1 hV))
  obtain ⟨X, rfl⟩ := head_eq e h₀ (head_of_prefix hV h₀)
  have k : taskSlope Γ H E U sid.1 = taskSlope Γ H E U' sid.1 := by
    rcases sid with ⟨_ | ⟨name, w, c⟩, M⟩
    · rfl
    · obtain ⟨-, y, D', h', V', hy, e1, e2⟩ := B.key hx
      have := B.tape_congr hy e1 (b name w c rfl)
      simp only [taskSlope, keySlope, e2, e1]
      rw [show tapeOf U name.members D' h' = _ from this]
  simp only [slope, k, B.tape_congr hx e a]
theorem plus_none (ω : Coins p) (c : Poly p) : plus ω 0 c = ω := by funext n r; simp [plus]
theorem slope_zero (G : Γ.Good) {sid : Sid p} {V : View p}
    (hk : (skeleton Γ H E sid V).1.front.1 = 3 ∨ (skeleton Γ H E sid V).1.front.1 = 4) (i : ℕ) : slope Γ H E 0 sid V i = 0 := by
  have := polys_plus G (0 : Coins p) 0 (Pi.single 0 1) hk i 0
  rw [plus_none, one_poly] at this
  simpa using this
/-- Before its lock a batch does not feel a change outside its own dealings. -/
theorem Basic.front_plus (G : Γ.Good) (B : Basic Γ H E ω F s) {sid j x V U} (hx : s.member sid j = some x) (hV : V <+: x.view) (h₀ : V ≠ [])
    (a : AgreeOn s sid U 0) (hl : (skeleton Γ H E sid V).2 = false) (ω' : Coins p) (c : Poly p) :
    polys Γ H E (plus ω' U c) sid V = polys Γ H E ω' sid V := by
  obtain ⟨D, h, W, e, -⟩ := B.tested sid j x hx (by intro h; rw [h] at hV; exact h₀ (List.prefix_nil.1 hV))
  obtain ⟨X, rfl⟩ := head_eq e h₀ (head_of_prefix hV h₀)
  have : tapePoly (plus ω' U c) sid.2 D h = tapePoly ω' sid.2 D h := by
    funext y
    rw [tapePoly_plus, B.tape_congr hx e a, ← tapePoly_plus, plus_none]
  rw [skeleton_bare natural G ω'] at hl
  simp only [polys, sharing] at hl ⊢
  rw [this, front_keyless _ _ _ _ _ X hl]
theorem total_smul (γ : Ext Fq) (v : Rows p Fq) (a : Fq) : total γ (fun t => v t * a) = a • total γ v := by
  have (i : ℕ) : nth (fun t => v t * a) i = a * nth v i := by unfold nth; split <;> simp [mul_comm]
  funext e
  simp only [total, Ext.read, this, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_add, mul_sum, mul_assoc]
theorem header_plus (ω : Coins p) (U) (c : Poly p) {r n : ℕ} {γ : Ext Fq} (h : total γ (trim r (nth U n)) = 0) :
    header r ((plus ω U c).of n) γ = header r (ω.of n) γ := by
  simp only [header]; congr 1; funext k
  have : (fun t => trim r ((plus ω U c).of n) t k) = (fun t => trim r (ω.of n) t k) + fun t => trim r (nth U n) t * c k := by
    funext t; rw [trim_plus]; rfl
  rw [this, total_add, total_smul, h, smul_zero, add_zero]
theorem total_trim_zero (γ : Ext Fq) (r : ℕ) : total γ (trim r (0 : Rows p Fq)) = 0 := by
  have := total_smul γ (trim r (0 : Rows p Fq)) 0
  rw [zero_smul] at this
  rw [← this]; congr 1; funext t; simp [trim]
theorem at_plus (ω : Coins p) (U) {c : Poly p} {j : Party p} (h : c.at j = 0) (m r) : ((plus ω U c).of m r).at j = (ω.of m r).at j := by
  rw [of_plus, Poly.at_add, Poly.at_smul, h, mul_zero, add_zero]
theorem of_plus_zero (ω : Coins p) {U} (c : Poly p) {m : ℕ} (h : nth U m = 0) : (plus ω U c).of m = ω.of m := by
  funext r; rw [of_plus, h]; simp
end Gyre.Adaptive
