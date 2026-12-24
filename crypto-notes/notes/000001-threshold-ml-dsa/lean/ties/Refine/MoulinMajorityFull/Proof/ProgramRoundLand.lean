import Refine.MoulinMajorityFull.Proof.CircuitCalls
import Refine.MoulinMajorityFull.Proof.ProgramDep
import Refine.MoulinMajorityFull.Proof.ProgramNodeLanes
import Refine.MoulinMajorityFull.Proof.ProgramNodeMap
import Refine.MoulinMajorityFull.Proof.ProgramRoundBoard
open Moulin moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)
open Refine.MoulinMajorityFull.Prog.Node (PointIs Fills)

theorem pointIs_unique {c : program.Program} {w : ℕ} {a b : Fp} (ha : PointIs c w a) (hb : PointIs c w b) : a = b := by
  obtain ⟨x, hx, -, rfl⟩ := ha
  obtain ⟨y, hy, -, rfl⟩ := hb
  rw [hx] at hy; cases hy; rfl
theorem pointIs_of_eq {c c' : program.Program} {w : ℕ} {a : Fp} (e : (pts c')[w]? = (pts c)[w]?) (h : PointIs c w a) :
    PointIs c' w a := by
  obtain ⟨x, hx, h1, h2⟩ := h
  exact ⟨x, e.trans hx, h1, h2⟩
theorem land_path (m : Prog) (s : List Fp) (v : ℕ → Fp) :
    (m.land s).path v = m.path (fun i => if i < s.length then s.getD i 0 else v (i - s.length)) := by
  funext i
  simp only [Prog.path, Prog.land, List.length_append]
  by_cases h1 : i < m.values.length
  · rw [if_pos (by omega), if_pos h1, List.getD_append _ _ _ _ h1]
  · rw [if_neg h1]
    by_cases h2 : i < m.values.length + s.length
    · rw [if_pos h2, if_pos (by omega), List.getD_append_right _ _ _ _ (by omega)]
    · rw [if_neg h2, if_neg (by omega)]; congr 1; omega

def Landing (c : program.Program) (m m' : Prog) (l : List program.Node) : Prop :=
  (pts c).length = m.wires ∧ ∀ w < m.wires,
    ((∀ n ∈ l, ¬ (n.out.val ≤ w ∧ w < n.out.val + n.len.val)) → ∀ v, PointIs c w (m.val (m'.path v) w)) ∧
    ((∃ n ∈ l, n.out.val ≤ w ∧ w < n.out.val + n.len.val) → PointIs c w 0)

theorem landing_input {d : program.Program} {m m' : Prog} {n : program.Node} {rest : List program.Node}
    (hL : Landing d m m' (n :: rest)) (hsort : ∀ n' ∈ rest, n.out.val + n.len.val ≤ n'.out.val) {w : ℕ}
    (hw : w < n.out.val) (hw' : w < m.wires) (v : ℕ → Fp) : PointIs d w (m.val (m'.path v) w) := by
  refine (hL.2 w hw').1 (fun n' hn' ⟨a, b⟩ => ?_) v
  rcases List.mem_cons.1 hn' with e | e
  · subst e; omega
  · have := hsort n' e; omega
theorem landing_same {d : program.Program} {m m' : Prog} {n : program.Node} {rest : List program.Node}
    (hL : Landing d m m' (n :: rest)) (hsort : ∀ n' ∈ rest, n.out.val + n.len.val ≤ n'.out.val) {w : ℕ}
    (hw : w < n.out.val) (hw' : w < m.wires) (v v' : ℕ → Fp) : m.val (m'.path v) w = m.val (m'.path v') w :=
  pointIs_unique (landing_input hL hsort hw hw' v) (landing_input hL hsort hw hw' v')

theorem landing_fill {d d' : program.Program} {m m' : Prog} {n : program.Node} {rest : List program.Node}
    (hL : Landing d m m' (n :: rest)) (hsort : ∀ n' ∈ rest, n.out.val + n.len.val ≤ n'.out.val) {g : ℕ → Fp}
    (hF : Fills d d' n.out.val n.len.val g) (hg : ∀ i < n.len.val, ∀ v, g i = m.val (m'.path v) (n.out.val + i)) :
    Landing d' m m' rest ∧ ∃ P, d' = { d with points := P } := by
  obtain ⟨P, rfl, hlen, hsame, hnew⟩ := hF
  refine ⟨⟨by simp only [pts] at hlen ⊢; rw [hlen]; exact hL.1, fun w hw => ?_⟩, P, rfl⟩
  by_cases hin : n.out.val ≤ w ∧ w < n.out.val + n.len.val
  · refine ⟨fun _ v => ?_, fun ⟨n', hn', a, b⟩ => ?_⟩
    · have := hnew (w - n.out.val) (by omega)
      rw [Nat.add_sub_cancel' hin.1, hg _ (by omega) v, Nat.add_sub_cancel' hin.1] at this
      exact this
    · have := hsort n' hn'; omega
  · have e : (pts { d with points := P })[w]? = (pts d)[w]? := hsame w (by omega)
    refine ⟨fun hr v => pointIs_of_eq e ((hL.2 w hw).1 (fun n' hn' => ?_) v), fun ⟨n', hn', hr⟩ =>
      pointIs_of_eq e ((hL.2 w hw).2 ⟨n', List.mem_cons_of_mem _ hn', hr⟩)⟩
    rcases List.mem_cons.1 hn' with e' | e'
    · subst e'; exact hin
    · exact hr n' e'

structure Alike (d c : program.Program) : Prop where
  (terms : d.terms = c.terms) (inputs : d.inputs = c.inputs) (maps : d.maps = c.maps) (lists : d.lists = c.lists)
  (bounds : d.bounds = c.bounds) (kept : d.kept = c.kept) (follows : d.follows = c.follows)
theorem Alike.isW {d c : program.Program} (hA : Alike d c) {w : program.Wires} {v : Wv} (h : IsW c w v) : IsW d w v := by
  have e1 : top d = top c := by funext j; simp [top, hA.bounds]
  simp only [IsW, e1, hA.bounds, hA.lists] at h ⊢
  exact h

theorem land_terms {c d : program.Program} {m : Prog} {s : List Fp} (h : Is c m) (hd : m.follows = false) (hA : Alike d c)
    {n : program.Node} {rest : List program.Node} (hn : NodeIs c m n) (hk : n.kind.val = 0)
    (hsort : ∀ n' ∈ rest, n.out.val + n.len.val ≤ n'.out.val) (hL : Landing d m (m.land s) (n :: rest)) :
    d.evaluate n ⦃ d' => Landing d' m (m.land s) rest ∧ ∃ P, d' = { d with points := P } ⦄ := by
  obtain ⟨h0, h1, h2, hk'⟩ := hn
  rcases hk' with ⟨_, hlen1, hfc, hz, hval⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · have hf : d.follows.val = 0 := by rw [hA.follows, h.follows, hd]; rfl
    have hnt : nodeTerms d n = nodeTerms c n := by simp [nodeTerms, hA.terms]
    let v0 : ℕ → Fp := fun _ => 0
    refine spec_mono (Node.evaluate_terms_spec d n (fun w => m.val ((m.land s).path v0) w) hf hk
      (by rw [hA.terms]; exact hfc) (by rw [hL.1]; omega) ?_) ?_
    · intro z hz'
      rw [hnt] at hz'
      obtain ⟨a, b⟩ := hz z hz'
      exact ⟨a, b, landing_input hL hsort a (by omega) v0⟩
    · intro d' hF
      have hF' : Fills d d' n.out.val n.len.val fun _ =>
          ((nodeTerms d n).map fun z => (termOf z).2 * m.val ((m.land s).path v0) (termOf z).1).sum := by
        rw [hlen1]; exact hF
      refine landing_fill hL hsort hF' fun i hi v => ?_
      have i0 : i = 0 := by omega
      subst i0
      rw [Nat.add_zero, hval ((m.land s).path v), hnt]
      refine congrArg List.sum (List.map_congr_left fun z hz' => ?_)
      simp only [termOf]
      rw [landing_same hL hsort (hz z hz').1 (lt_of_lt_of_le (hz z hz').1 (by omega)) v0 v]
  · omega
  · omega

theorem land_lanes {c d : program.Program} {m : Prog} {s : List Fp} (h : Is c m) (hd : m.follows = false) (hA : Alike d c)
    (hV : d.values.val.map fpOf = m.values ++ s) (hVc : ∀ x ∈ d.values.val, FpOk x) (hpre : m.PreLand s)
    {n : program.Node} {rest : List program.Node} (hn : NodeIs c m n) (hk : n.kind.val = 1)
    (hsort : ∀ n' ∈ rest, n.out.val + n.len.val ≤ n'.out.val) (hL : Landing d m (m.land s) (n :: rest)) :
    d.evaluate n ⦃ d' => Landing d' m (m.land s) rest ∧ ∃ P, d' = { d with points := P } ⦄ := by
  obtain ⟨h0, h1, h2, hk'⟩ := hn
  rcases hk' with ⟨e, _⟩ | ⟨_, hfc, l, hl, hz, hval⟩ | ⟨e, _⟩
  · omega
  · have hf : d.follows.val = 0 := by rw [hA.follows, h.follows, hd]; rfl
    have hni : nodeInputs d n = nodeInputs c n := by simp [nodeInputs, hA.inputs]
    have hlists : d.lists.val.map (·.val) = m.lists := by rw [hA.lists]; exact h.lists
    have hpl : m.values.length + s.length = m.count := hpre
    have hvl : d.values.val.length = m.count := by
      have := congrArg List.length hV; simp only [List.length_map, List.length_append] at this; omega
    let v0 : ℕ → Fp := fun _ => 0
    have hys : ∀ j < d.values.val.length, (m.land s).path v0 j = fpOf d.values.val[j]! := by
      intro j hj
      have e1 : (m.land s).values = d.values.val.map fpOf := by rw [hV]; rfl
      have hj' : j < (d.values.val.map fpOf).length := by simpa using hj
      simp only [Prog.path, e1, if_pos hj', List.getD_eq_getElem _ _ hj', List.getElem_map]
      congr 1
      exact (getElem!_pos d.values.val j hj).symm
    refine spec_mono (Node.evaluate_lanes_spec d n (fun w => m.val ((m.land s).path v0) w) ((m.land s).path v0) l hf hk
      (by rw [hA.inputs]; exact hfc) (by rw [hL.1]; omega) ?_ hys ?_ ?_ hVc ?_) ?_
    · rw [hni]; exact hl.imp fun _ _ ⟨a, b⟩ => ⟨hA.isW a, b⟩
    · intro z hz'
      obtain ⟨a1, a2, a3, a4⟩ := hz z hz'
      refine ⟨a1.ge, fun i hi => ?_, fun e he => by rw [hvl]; exact a3 e (a1 ▸ he), fun s' f e => ?_⟩
      · rw [hlists]; exact ⟨a2 i hi, landing_input hL hsort (a2 i hi) (lt_of_lt_of_le (a2 i hi) (by omega)) v0⟩
      · have := a4 s' f e hd; have hkl := congrArg List.length h.kept.1
        simp only [List.length_map] at hkl; rw [hA.kept]; omega
    · rw [hA.kept]; exact h.kept.2
    · intro i hi; exact ⟨0, (hL.2 _ (by omega)).2 ⟨n, List.mem_cons_self, by omega, by omega⟩⟩
    · rintro d' ⟨a, ha, hF⟩
      refine landing_fill hL hsort hF fun i hi v => ?_
      have a0 : a i = 0 := pointIs_unique (ha i hi) ((hL.2 _ (by omega)).2 ⟨n, List.mem_cons_self, by omega, by omega⟩)
      rw [a0, zero_add, hval ((m.land s).path v) i hi]
      have hkm : d.kept.val.map fpOf = m.kept := by rw [hA.kept]; exact h.kept.1
      rw [hkm, hlists]
      refine congrArg List.sum (List.map_congr_left fun z hz' => ?_)
      obtain ⟨a1, a2, a3, a4⟩ := hz z hz'
      congr 1
      · refine lane_congr (k := z.1.len) (fun e he j hj => ?_) (a1 ▸ hi)
        have := a3 e he
        simp only [Prog.path, Prog.land, List.length_append]
        rw [if_pos (by omega), if_pos (by omega)]
      · exact landing_same hL hsort (a2 i hi) (lt_of_lt_of_le (a2 i hi) (by omega)) v0 v
  · omega

theorem land_map {c d : program.Program} {m : Prog} {s : List Fp} (h : Is c m) (hd : m.follows = false) (hA : Alike d c)
    {n : program.Node} {rest : List program.Node} (hn : NodeIs c m n) (hk : n.kind.val = 2)
    (hsort : ∀ n' ∈ rest, n.out.val + n.len.val ≤ n'.out.val) (hL : Landing d m (m.land s) (n :: rest)) :
    d.evaluate n ⦃ d' => Landing d' m (m.land s) rest ∧ ∃ P, d' = { d with points := P } ⦄ := by
  obtain ⟨h0, h1, h2, hk'⟩ := hn
  rcases hk' with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, z, p, v, hz, hm, hv, hvl, hw, hval⟩
  · omega
  · omega
  · have hf : d.follows.val = 0 := by rw [hA.follows, h.follows, hd]; rfl
    have hlists : d.lists.val.map (·.val) = m.lists := by rw [hA.lists]; exact h.lists
    let v0 : ℕ → Fp := fun _ => 0
    refine spec_mono (Node.evaluate_map_spec d n (fun w => m.val ((m.land s).path v0) w) z p v hf hk
      (by rw [hA.inputs]; exact hz) (by rw [hA.maps]; exact hm) (hA.isW hv) hvl.ge (by rw [hL.1]; omega) ?_) ?_
    · intro i hi
      rw [hlists]
      exact ⟨hw i hi, landing_input hL hsort (hw i hi) (lt_of_lt_of_le (hw i hi) (by omega)) v0⟩
    · intro d' hF
      rw [hlists] at hF
      refine landing_fill hL hsort hF fun i hi v' => ?_
      rw [hval _ i hi]
      exact apply_congr (mapOf p)
        (fun j hj => landing_same hL hsort (hw j hj) (lt_of_lt_of_le (hw j hj) (by omega)) v0 v') hi

theorem land_node {c d : program.Program} {m : Prog} {s : List Fp} (h : Is c m) (hd : m.follows = false) (hA : Alike d c)
    (hV : d.values.val.map fpOf = m.values ++ s) (hVc : ∀ x ∈ d.values.val, FpOk x) (hpre : m.PreLand s)
    {n : program.Node} {rest : List program.Node} (hn : NodeIs c m n)
    (hsort : ∀ n' ∈ rest, n.out.val + n.len.val ≤ n'.out.val) (hL : Landing d m (m.land s) (n :: rest)) :
    d.evaluate n ⦃ d' => Landing d' m (m.land s) rest ∧ ∃ P, d' = { d with points := P } ⦄ := by
  have hk : n.kind.val = 0 ∨ n.kind.val = 1 ∨ n.kind.val = 2 := by
    obtain ⟨-, -, -, k⟩ := hn
    rcases k with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  rcases hk with e | e | e
  · exact land_terms h hd hA hn e hsort hL
  · exact land_lanes h hd hA hV hVc hpre hn e hsort hL
  · exact land_map h hd hA hn e hsort hL

end Refine.MoulinMajorityFull.Prog.Round
