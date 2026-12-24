import Selection.Proof.Mqom.Law
import Selection.Spec.Mqom.Ideal
/-! The hidden calls determine the session, and are determined by it. -/
namespace Selection.Mqom
open Faest
variable {P : Params} (f : Fns P)

/-- The output of the call with input `u`; `β` is the block that both parts of the stream are masked with. -/
def Role.output (s : Session P) (e : Fin P.tau) (θw θv β u : K) : Role → K
  | node h => s.z[e].getD h 0 + psi u + if s.i[e].getLsbD h then 0 else u
  | com₀ => s.c[e].1 + psi u
  | com₁ => s.c[e].2 + psi u
  | base => β
  | w => β + θw
  | v => β + θv

/-- Key, input and output of each hidden call, if `δ` is the first block of the key. -/
def hiddenCalls (δ : K) (s : Session P) (θw θv β : Vector K P.tau) :
    List (Selection.Call 128 128) := (slots P).map fun (e, r) =>
  let u := δ + above s.z[e] r.height
  ⟨(r.key P s.salt e).val, u.val, (r.output s e θw[e] θv[e] β[e] u).val⟩

/-- The first node of depth 1 in each tree. -/
def roots (δ : K) (s : Session P) : Vector K P.tau := .ofFn fun e =>
  s.z[e].getD (P.ell - 1) 0 + if s.i[e].getLsbD (P.ell - 1) then 0 else δ

def cipher (k u : K) : K := f (.enc k u)

def Holds (l : List (Selection.Call 128 128)) : Prop := ∀ t ∈ l, cipher f ⟨t.key⟩ ⟨t.inp⟩ = ⟨t.out⟩

theorem psi_add (a b : K) : psi (a + b) = psi a + psi b := GF.ext (by
  apply bv_ext; intro i hi
  simp only [psi, GF.val_add, BitVec.getLsbD_xor, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split <;> grind)
theorem psi_psi (a : K) : psi (psi a) = psi a + a := GF.ext (by
  apply bv_ext; intro i hi
  simp only [psi, GF.val_add, BitVec.getLsbD_xor, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h, show ¬64 + i < 64 by omega]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega])

theorem above_succ (z : Vector K P.ell) {h : Nat} (hh : h < P.ell) : above z h = z.getD h 0 + above z (h + 1) := by
  rw [above, List.drop_eq_getElem_cons (by simpa using hh), List.sum_cons]; simp [Vector.getD, hh, above]
theorem above_top (z : Vector K P.ell) : above z P.ell = 0 := by rw [above, List.drop_of_length_le (by simp)]; rfl

theorem mem_slots (e : Fin P.tau) {r : Role} (hr : r ∈ roles P) : (e, r) ∈ slots P := by simp [slots, hr]
theorem node_mem {h : Nat} (hh : h + 1 < P.ell) : Role.node h ∈ roles P := by simp [roles]; omega

variable {f} {δ : K} {s : Session P} {θw θv β : Vector K P.tau}

theorem Holds.at (H : Holds f (hiddenCalls δ s θw θv β)) (e : Fin P.tau) {r : Role} (hr : r ∈ roles P) :
    cipher f (r.key P s.salt e) (δ + above s.z[e] r.height) =
      r.output s e θw[e] θv[e] β[e] (δ + above s.z[e] r.height) :=
  H _ (List.mem_map.2 ⟨(e, r), mem_slots e hr, rfl⟩)

theorem ev_dm (k u : K) : ev f (dm k u) = cipher f k u + psi u := rfl

theorem grown_hidden (H : Holds f (hiddenCalls δ s θw θv β)) (e : Fin P.tau) {d : Nat} (hd : d < P.ell) :
    grown f (nodeKey P s.salt e) d (δ + above s.z[e] d) =
      (opened f (nodeKey P s.salt e) s.i[e].toNat (s.z[e].getD · 0) d).map (·.getD (δ + above s.z[e] 0)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h1 := H.at e (node_mem hd)
    have h2 := above_succ s.z[e] (show d < P.ell by omega)
    have h3 : grown f (nodeKey P s.salt e) (d + 1) (δ + above s.z[e] (d + 1)) =
        let c := ev f (dm (nodeKey P s.salt e (d + 1)) (δ + above s.z[e] (d + 1)))
        .node (grown f (nodeKey P s.salt e) d c) (grown f (nodeKey P s.salt e) d (c + (δ + above s.z[e] (d + 1)))) := by
      simp only [grown, expand, ev_bind, ev_pure]
    simp only [Role.key, Role.height, Role.output, BitVec.getLsbD] at h1
    rw [h3, ev_dm, h1, opened_succ]
    split <;> simp only [Tree.map, Tree.map_map, Option.getD_some, Tree.map_id', ← ih (by omega), h2] <;>
      congr 2 <;> grind

theorem correlated_hidden (H : Holds f (hiddenCalls δ s θw θv β)) (e : Fin P.tau) :
    ev f (correlated (nodeKey P s.salt e) P.ell δ (roots δ s)[e]) =
      (opened f (nodeKey P s.salt e) s.i[e].toNat (s.z[e].getD · 0) P.ell).map (·.getD (δ + above s.z[e] 0)) := by
  have hp := ell_pos (P := P)
  have h1 := grown_hidden H e (show P.ell - 1 < P.ell by omega)
  have h2 := above_succ s.z[e] (show P.ell - 1 < P.ell by omega)
  rw [show P.ell - 1 + 1 = P.ell by omega, above_top] at h2
  have key (n d : Nat) (hn : n = d + 1) (k : Nat → K) (i : Nat) (z : Nat → K) (a : K)
      (h : grown f k d (δ + (z d + 0)) = (opened f k i z d).map (·.getD a)) :
      ev f (correlated k n δ (z d + if i.testBit d then 0 else δ)) = (opened f k i z n).map (·.getD a) := by
    subst hn
    have : ∀ ρ, ev f (correlated k (d + 1) δ ρ) = .node (grown f k d ρ) (grown f k d (ρ + δ)) := by
      simp [correlated, grown]
    rw [this, opened_succ]
    split <;> simp only [Tree.map, Tree.map_map, Option.getD_some, Tree.map_id', ← h] <;> congr 2 <;> grind
  rw [h2] at h1
  have := key P.ell (P.ell - 1) (by omega) _ _ (s.z[e].getD · 0) _ h1
  rw [← this]
  congr 2
  simp only [roots, Fin.getElem_fin, Vector.getElem_ofFn, BitVec.getLsbD]

theorem leaf_hidden (H : Holds f (hiddenCalls δ s θw θv β)) (e : Fin P.tau) :
    ev f (leaf s.salt e (δ + above s.z[e] 0)) = ⟨δ + above s.z[e] 0, s.c[e], θw[e], θv[e]⟩ := by
  have h0 := H.at e (r := .com₀) (by simp [roles])
  have h1 := H.at e (r := .com₁) (by simp [roles])
  have h2 := H.at e (r := .base) (by simp [roles])
  have h3 := H.at e (r := .w) (by simp [roles])
  have h4 := H.at e (r := .v) (by simp [roles])
  simp only [Role.key, Role.height, Role.output] at h0 h1 h2 h3 h4
  have he (k u : K) : ev f (enc k u) = cipher f k u := rfl
  simp only [leaf, ev_bind, ev_pure, ev_dm, he, h0, h1, h2, h3, h4]
  congr 1
  · ext : 1 <;> grind
  · grind
  · grind

/-- If the hidden calls hold, the signer computes the values of the transcript. -/
theorem preFrom_hidden (pk) {w : Vector K 2} (H : Holds f (hiddenCalls w[0] s θw θv β)) :
    ev f (preFrom pk w s.salt (roots w[0] s)) = ev f (preWith pk w s.salt s.i s.z s.c θw θv) := by
  simp only [preFrom, preWith, allLeaves, ev_bind, ev_tabulate, ev_mapM]
  congr 3; funext e
  rw [correlated_hidden H, ev_leavesWith, Tree.map_map]
  congr 1; funext u
  cases u
  · exact leaf_hidden H e
  · rfl

/-- The roots and the cipher determine the transcript. -/
theorem hidden_unique {z' c' θw' θv' β'} (H : Holds f (hiddenCalls δ s θw θv β))
    (H' : Holds f (hiddenCalls δ ⟨s.salt, s.i, z', c'⟩ θw' θv' β')) (hr : roots δ s = roots δ ⟨s.salt, s.i, z', c'⟩) :
    s.z = z' ∧ s.c = c' ∧ θw = θw' ∧ θv = θv' ∧ β = β' := by
  have hp := ell_pos (P := P)
  have hz (e : Fin P.tau) (j : Nat) : ∀ h, h + j + 1 = P.ell →
      s.z[e].getD h 0 = z'[e].getD h 0 ∧ above s.z[e] h = above z'[e] h := by
    induction j with
    | zero =>
      intro h hh
      have := congrArg (·[e]) hr
      simp only [roots, Fin.getElem_fin, Vector.getElem_ofFn, show P.ell - 1 = h by omega] at this
      have e1 : s.z[e].getD h 0 = z'[e].getD h 0 := by simp only [Fin.getElem_fin]; grind
      refine ⟨e1, ?_⟩
      rw [above_succ _ (by omega), above_succ z'[e] (by omega), e1, show h + 1 = P.ell by omega, above_top, above_top]
    | succ j ih =>
      intro h hh
      have h1 := H.at e (node_mem (show h + 1 < P.ell by omega))
      have h2 := H'.at e (node_mem (show h + 1 < P.ell by omega))
      simp only [Role.key, Role.height, Role.output, (ih (h + 1) (by omega)).2] at h1 h2
      have e1 : s.z[e].getD h 0 = z'[e].getD h 0 := by grind
      exact ⟨e1, by rw [above_succ _ (by omega), above_succ z'[e] (by omega), e1, (ih (h + 1) (by omega)).2]⟩
  have e1 : s.z = z' := by
    ext e he h hh : 2
    simpa [Vector.getD, hh] using (hz ⟨e, he⟩ (P.ell - h - 1) h (by omega)).1
  subst e1
  have A (e : Fin P.tau) (r) (hr : r ∈ roles P) := (H.at e hr).symm.trans (H'.at e hr)
  have B (e : Fin P.tau) : s.c[e] = c'[e] ∧ θw[e] = θw'[e] ∧ θv[e] = θv'[e] ∧ β[e] = β'[e] := by
    have h0 := A e .com₀ (by simp [roles])
    have h1 := A e .com₁ (by simp [roles])
    have h2 := A e .base (by simp [roles])
    have h3 := A e .w (by simp [roles])
    have h4 := A e .v (by simp [roles])
    simp only [Role.output] at h0 h1 h2 h3 h4
    refine ⟨Prod.ext ?_ ?_, ?_, ?_, h2⟩ <;> grind
  exact ⟨rfl, Vector.ext fun e he => (B ⟨e, he⟩).1, Vector.ext fun e he => (B ⟨e, he⟩).2.1,
    Vector.ext fun e he => (B ⟨e, he⟩).2.2.1, Vector.ext fun e he => (B ⟨e, he⟩).2.2.2⟩

theorem length_slots : (slots P).length = P.tau * (P.ell + 4) := by
  have := ell_pos (P := P)
  rw [slots, length_flatMap_const _ _ (P.ell + 4) (by simp [roles]; omega)]; simp

end Selection.Mqom
