import Faest.QProof.SufFSA
import Faest.Proof.SufWalk2
import Faest.Proof.SufWalk
import Faest.Proof.Wire
/-! Leaves of the good game. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx}

def sf12 (e : Query × C.Ans) : Bool := e.1.tag = .H21 || e.1.tag = .H22

/-- What a programmed admissible point of `H₂³` comes from. -/
def SfSrc (st : QSt C) (c : Cache C.P.M) (e : Query × C.Ans) : Prop :=
  ∃ r ∈ st.recs, ∃ (σ : Signature C.P), r.sig = some σ.toBits ∧ σ.ch3 = e.2.setWidth _ ∧
    C.openingOk (σ.ch3.setWidth _) σ.nodes.toList = true ∧ ∃ iv uh com a1 a2 vt a0,
      evalIn c (C.hash .H4 (C.zH4 σ.ivpre r.mu) 128) = some iv ∧ evalIn c (C.uhash iv) = some uh ∧
      evalIn c (C.hashComs (C.openedComs (σ.ch3.setWidth _) σ.coms
        (C.leaves uh iv (C.openedKeys iv (σ.ch3.setWidth _) σ.nodes.toList)))) = some com ∧
      ((⟨.H21, C.z1 r.mu com σ.c σ.cmult σ.ivpre⟩ : Query), a1) ∈ st.prog ∧
      ((⟨.H22, C.z2 (a1.setWidth _) σ.ut vt σ.d⟩ : Query), a2) ∈ st.prog ∧
      e.1.inp = C.z3 (a2.setWidth _) (a0 :: σ.a.toList) σ.ctr

structure SfInv (H : Fn C.P.M) (st : QSt C) (c E : Cache C.P.M) : Prop where
  log : LogOK H c
  gh : ∀ q, E.lookup q = if sf12 (C := C) (q, 0) then st.prog.lookup q else none
  tag : ∀ e ∈ st.prog, e.1.tag = .H21 ∨ e.1.tag = .H22 ∨ e.1.tag = .H23
  src : ∀ e ∈ st.prog, e.1.tag = .H23 → C.admissible (e.2.setWidth _) = true → SfSrc st c e

theorem sf_lookup_filter {m} (p : Query × BitVec m → Bool) (hp : ∀ q a b, p (q, a) = p (q, b)) (l : Cache m) (q) :
    (l.filter p).lookup q = if p (q, 0) then l.lookup q else none := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨x, a⟩ := e
    rw [List.filter_cons]
    by_cases h : q = x
    · subst h
      rw [hp q a 0]
      split
      · simp
      · rename_i k; rw [ih, ite_eq_right k]
    · split <;> simp only [lookup_cons_ne h, ih]

theorem sf_mem_eff {m} {E c : Cache m} {q a} :
    (q, a) ∈ eff E c ↔ E.lookup q = some a ∨ ((q, a) ∈ c ∧ E.lookup q = none) := by
  simp only [eff, List.mem_append, List.mem_filter, beq_iff_eq, Option.isNone_iff_eq_none]
  exact or_congr_left ⟨fun h => h.2, fun h => ⟨mem_of_lookup h, h⟩⟩

theorem sf_walk (hP : ParamsOK C.P) {iv uh} {δ : C.Chal} {n n' : List C.Key}
    (ho : C.openingOk δ n = true) (ho' : C.openingOk δ n' = true) (hl : n.length = n'.length)
    (hne : n ≠ n')
    (hc : ∀ i j, i < C.P.tau → j < C.P.N i → j ≠ C.idx δ i →
      C.leafAt uh iv (C.openedKeys iv δ n) i j = C.leafAt uh iv (C.openedKeys iv δ n') i j) :
    ∃ t ∈ C.tweaked, C.secondPreimage iv δ (C.openedKeys iv δ n') t
        ((C.openedKeys iv δ n).getD t.1 0) = true := by
  apply Classical.byContradiction
  intro hA
  have key : ∀ t ∈ C.tweaked, C.hidden δ t.1 = false →
      C.prg ((C.openedKeys iv δ n).getD t.1 0) iv t.2 (2 * C.P.lam) =
        C.prg ((C.openedKeys iv δ n').getD t.1 0) iv t.2 (2 * C.P.lam) →
      (C.openedKeys iv δ n).getD t.1 0 = (C.openedKeys iv δ n').getD t.1 0 := fun t ht hh e =>
    Classical.byContradiction fun hk => hA ⟨t, ht, by simp only [secondPreimage, hh, e]; simpa using hk⟩
  have all : ∀ s β, β + s = 2 * C.P.L - 1 → 0 < s → C.hidden δ β = false →
      (C.openedKeys iv δ n).getD β 0 = (C.openedKeys iv δ n').getD β 0 := by
    intro s
    induction s using Nat.strongRecOn with
    | _ s ih =>
    intro β hs h0 hh
    by_cases hβ : β < C.P.L - 1
    · have hi := hidden_internal δ hβ
      rw [hh] at hi
      have hi := Bool.or_eq_false_iff.1 hi.symm
      have c1 := ih (s - (β + 1)) (by omega) (2 * β + 1) (by omega) (by omega) hi.1
      have c2 := ih (s - (β + 2)) (by omega) (2 * β + 2) (by omega) (by omega) hi.2
      have p1 : (2 * β + 1 - 1) / 2 = β := by omega
      have p2 : (2 * β + 2 - 1) / 2 = β := by omega
      rw [openedKeys_child iv δ n (by omega) (by omega) (by rw [p1]; exact hh),
        openedKeys_child iv δ n' (by omega) (by omega) (by rw [p1]; exact hh)] at c1
      rw [openedKeys_child iv δ n (by omega) (by omega) (by rw [p2]; exact hh),
        openedKeys_child iv δ n' (by omega) (by omega) (by rw [p2]; exact hh)] at c2
      unfold childKey at c1 c2
      rw [p1, ite_eq_left (by omega)] at c1
      rw [p2, ite_eq_right (by omega)] at c2
      refine key (β, β) (List.mem_append_left _ (List.mem_map.2 ⟨β, List.mem_range.2 hβ, rfl⟩)) hh
        (bv_ext fun j hj => ?_)
      by_cases hjl : j < C.P.lam
      · simpa [BitVec.getLsbD_extractLsb', hjl] using congrArg (·.getLsbD j) c1
      · have := congrArg (·.getLsbD (j - C.P.lam)) c2
        have a2 : j - C.P.lam < C.P.lam := by omega
        have a3 : C.P.lam + (j - C.P.lam) = j := by omega
        simpa only [BitVec.getLsbD_extractLsb', a2, a3, decide_true, Bool.true_and] using this
    · obtain ⟨i, j, hi, hj, rfl⟩ := suf_pos_surj hP (β := β) (by omega) (by omega)
      have hne : j ≠ C.idx δ i := fun e => by
        rw [(hidden_pos_iff hP δ hi hj).2 e] at hh; cases hh
      have hcc := hc i j hi hj hne
      exact key (C.P.pos i j, i + C.P.L - 1) (List.mem_append_right _ (List.mem_flatMap.2
        ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩)) hh
        (suf_leaf_prg (congrArg (·.2) hcc) fun _ => congrArg (·.1) hcc)
  apply hne
  have hn : (C.revealed δ).length ≤ n.length := by
    simp only [openingOk, Bool.and_eq_true, decide_eq_true_eq] at ho; exact ho.1
  refine openingOk_ext δ ho ho' hl (List.ext_getElem (by simp [hl]) fun t h1 h2 => ?_)
  have ht : t < (C.revealed δ).length := by simp at h1; omega
  have hm := (mem_revealed δ _).1 (List.getElem_mem ht)
  have := all (2 * C.P.L - 1 - (C.revealed δ)[t]) _ (by omega) (by omega) hm.2.2.1
  rw [openedKeys_revealed iv δ n ht (by omega), openedKeys_revealed iv δ n' ht (by omega)] at this
  simpa using this

theorem sf_openingOk {c : Cache C.P.M} {pk msg σ} (h : evalIn c (C.verify pk msg σ) = some true) :
    C.openingOk (σ.ch3.setWidth _) σ.nodes.toList = true := by
  unfold verify at h
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · simp at h
  simp only [evalIn_bind_eq_some] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · simp at h
  · rename_i k; simpa using k

end Ctx
end Faest
