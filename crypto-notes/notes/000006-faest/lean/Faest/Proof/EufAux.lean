import Faest.Proof.Events
import Faest.Proof.Encode
import Faest.Proof.ProbAtMost
import Faest.Proof.SimInv
import Faest.Proof.Params
/-! Deterministic facts used in the final assembly. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx}

theorem keyGen_valid {S : Sig} :
    All (fun kp : C.Key × PK C.P => C.validKey kp.2 kp.1 = true) (C.keyGen (S := S)) := by
  intro t hi x
  have ht := t.isLt
  simp only [pure_bind', all_pure, validKey, BEq.rfl, Bool.and_true, BitVec.getLsbD_ofNat]
  generalize (BitVec.ofNat (C.P.lam - 2) hi.val).toNat = a
  have h0 : (4 * a + t.val).testBit 0 = decide (t.val % 2 = 1) := by
    rw [Nat.testBit_zero]; congr 1; apply propext; omega
  have h1 : (4 * a + t.val).testBit 1 = decide (t.val / 2 % 2 = 1) := by
    rw [Nat.testBit_succ, Nat.testBit_zero]; congr 1; apply propext; omega
  rw [h0, h1]
  have : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
  rcases this with e | e | e <;> simp [e]

theorem wp_keyGen (c : Cache C.P.M) (f) :
    wp (C.keyGen (S := C.O)) c f = (C.keyGen (S := Sig.empty)).expect fun kp => f (kp, c) := rfl

theorem evalIn_hash {c : Cache C.P.M} {t inp n} {v : BitVec n} :
    evalIn c (C.hash t inp n) = some v ↔ ∃ a, c.lookup ⟨t, inp⟩ = some a ∧ a.setWidth n = v := by
  unfold hash
  rw [evalIn_bind_eq_some]
  have : evalIn c (ask (S := C.O) ⟨t, inp⟩) = c.lookup ⟨t, inp⟩ := evalIn_ask c _
  simp [this]

theorem noCoin_uhash (iv) : NoCoin (C.uhash iv) := by
  unfold uhash; split
  · trivial
  · exact noCoin_hash _ _ _

theorem noCoin_reopen (pk msg σ) : NoCoin (C.reopen pk msg σ) :=
  (noCoin_hash _ _ _).bind fun _ => (noCoin_hash _ _ _).bind fun _ => (noCoin_uhash _).bind fun _ => trivial

theorem reopen_no_h5 (pk msg σ) : (C.reopen pk msg σ).AtMost (fun q : Query => q.tag = .H5) 0 := by
  unfold reopen uhash hash ask
  cases C.P.em <;> simp [AtMost]

theorem evalIn_reopen {c : Cache C.P.M} {pk msg σ o} (h : evalIn c (C.reopen pk msg σ) = some o) :
    ∃ uh, evalIn c (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) = some o.1 ∧
      evalIn c (C.hash .H4 (C.zH4 σ.ivpre o.1) 128) = some o.2.1 ∧ evalIn c (C.uhash o.2.1) = some uh ∧
      o.2.2 = C.leaves uh o.2.1 (C.openedKeys o.2.1 (σ.ch3.setWidth _) σ.nodes.toList) := by
  unfold reopen at h
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq] at h
  obtain ⟨mu, h1, iv, h2, uh, h3, rfl⟩ := h
  exact ⟨uh, h1, h2, h3, rfl⟩

/-- The key that the inverter outputs. -/
def invOut (pk : PK C.P) (r : C.SimOut) (o : C.Mu × BitVec 128 × List (List (C.Key × C.Com))) : C.Key :=
  let d : C.Key := r.1.2.1.d.setWidth _
  let labels := C.labels (C.verifierCols (r.1.2.1.ch3.setWidth _) r.1.2.1.c (C.streams o.2.1 o.2.2))
  let ms := ⟨o.2.1, labels.map (· ^^^ d)⟩ :: r.2.recs.map (·.masks)
  ((d :: C.candidates r.2.log ms).find? (C.validKey pk)).getD (.allOnes _)

theorem find_valid {pk : PK C.P} {l : List C.Key} {k d} (hk : k ∈ l) (hv : C.validKey pk k = true) :
    C.validKey pk ((l.find? (C.validKey pk)).getD d) = true := by
  cases h : l.find? (C.validKey pk) with
  | none => exact absurd hv (List.find?_eq_none.1 h k hk)
  | some a => exact List.find?_some h

theorem invOut_of_cand {pk r o k} (hv : C.validKey pk k = true)
    (hk : k ∈ C.candidates r.2.log (r.2.recs.map (·.masks))) : C.validKey pk (C.invOut pk r o) = true :=
  find_valid (List.mem_cons_of_mem _
    (candidates_mono (List.Subset.refl _) (List.subset_cons_self _ _) hk)) hv

theorem invOut_of_extracts (hP : ParamsOK C.P) {pk} {r : C.SimOut} {o} {c : Cache C.P.M}
    (he : evalIn c (C.reopen pk r.1.1 r.1.2.1) = some o)
    (hlog : ∀ e ∈ c, e.1.tag = .H5 → e.1 ∈ r.2.log) (h : C.Extracts c pk r.1.1 r.1.2.1) :
    C.validKey pk (C.invOut pk r o) = true := by
  rcases h with h | ⟨mu, iv, lv, h1, e, X, a, he', hm, hv⟩
  · exact find_valid List.mem_cons_self h
  · rw [he] at h1
    obtain rfl := Option.some.inj h1
    refine find_valid (List.mem_cons_of_mem _ ?_) hv
    have hl := hlog _ hm rfl
    have := mem_candidates_H5 (C := C) (log := r.2.log) (lab := X) (e := e)
      (m := ⟨iv, (C.labels (C.verifierCols (r.1.2.1.ch3.setWidth _) r.1.2.1.c
        (C.streams iv lv))).map (· ^^^ r.1.2.1.d.setWidth _)⟩)
      (ms := _ :: r.2.recs.map (·.masks)) (Nat.lt_trans he' hP.nmult_lt) List.mem_cons_self hl
    have hlen : e < (C.labels (C.verifierCols (r.1.2.1.ch3.setWidth _) r.1.2.1.c
        (C.streams iv lv))).length := by simpa [labels] using he'
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
      Option.map_some, Option.getD_some] at this ⊢
    exact this

theorem ambH0_of_amb (hem : C.P.em = false) {c pk msg σ} (h : C.Amb c pk msg σ) : C.AmbH0 c := by
  obtain ⟨mu, iv, uh, -, -, h3, i, j, hi, -, -, r', h⟩ := h
  simp only [uhash, hem, Bool.false_eq_true, ite_false] at h3
  obtain ⟨a, ha, rfl⟩ := evalIn_hash.1 h3
  exact ⟨iv, a, mem_of_lookup ha, i, hi, _, r', h⟩

/-- The list that `injAdv` outputs. -/
def injList (σ : Signature C.P) (lv : List (List (C.Key × C.Com))) : List (Nat × C.Com) :=
  lv.zipIdx.flatMap fun (l, i) => (l.eraseIdx (C.idx (σ.ch3.setWidth _) i)).map fun sc => (i, sc.2)

def InjWin (iv : BitVec 128) (l : List (Nat × C.Com)) : Prop :=
  l.length ≤ C.P.L ∧ ∃ iy ∈ l, iy.1 < C.P.tau ∧ ∃ r r' : C.Key, r ≠ r' ∧
    C.prg r iv (iy.1 + C.P.L - 1) C.P.ncom = iy.2 ∧ C.prg r' iv (iy.1 + C.P.L - 1) C.P.ncom = iy.2

theorem length_flatMap_le {α β γ : Type} (l : List α) (f : α → List β) (g : α → List γ)
    (h : ∀ a, (f a).length ≤ (g a).length) : (l.flatMap f).length ≤ (l.flatMap g).length := by
  induction l with
  | nil => simp
  | cons a l ih => have := h a; simp only [List.flatMap_cons, List.length_append]; omega

theorem injList_length (hP : ParamsOK C.P) (σ uh iv k) :
    (C.injList σ (C.leaves uh iv k)).length ≤ C.P.L := by
  refine Nat.le_trans (length_flatMap_le _ _ (fun x => x.1) fun x => ?_) ?_
  · simp only [List.length_map, List.length_eraseIdx]; split <;> omega
  · have : ((C.leaves uh iv k).zipIdx.flatMap fun x => x.1) = (C.leaves uh iv k).flatten := by
      rw [← List.flatMap_id', ← List.flatMap_map Prod.fst (fun x => x), List.zipIdx_map_fst]
    rw [this, List.length_flatten, ← Params.sum_N hP]
    simp [leaves, Function.comp_def]

theorem injWin_of_amb (hP : ParamsOK C.P) (hem : C.P.em = true) {c pk msg σ o} (he : evalIn c (C.reopen pk msg σ) = some o)
    (h : C.Amb c pk msg σ) : C.InjWin o.2.1 (C.injList σ o.2.2) := by
  obtain ⟨uh', e1, e2, e3, e4⟩ := evalIn_reopen he
  obtain ⟨mu, iv, uh, h1, h2, h3, i, j, hi, hj, hne, r', hc, hs⟩ := h
  rw [e1] at h1; obtain rfl := Option.some.inj h1
  rw [e2] at h2; obtain rfl := Option.some.inj h2
  rw [e3] at h3; obtain rfl := Option.some.inj h3
  generalize C.openedKeys o.2.1 (σ.ch3.setWidth _) σ.nodes.toList = keys at *
  refine ⟨e4 ▸ injList_length hP _ _ _ _, (i, (C.leafCommit uh' o.2.1 i (keys.getD (C.P.pos i j) 0)).2), ?_, hi, r',
    keys.getD (C.P.pos i j) 0, ?_, ?_, ?_⟩
  · rw [e4]
    refine List.mem_flatMap.2 ⟨((List.range (C.P.N i)).map fun j =>
      C.leafCommit uh' o.2.1 i (keys.getD (C.P.pos i j) 0), i), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]; simp [leaves, hi]
    · refine List.mem_map.2 ⟨_, List.mem_eraseIdx_iff_getElem.2 ⟨j, by simpa using hj, hne, rfl⟩, ?_⟩
      simp
  · simpa [leafCommit, hem] using hs
  · simpa [leafCommit, hem] using hc
  · simp [leafCommit, hem]

end Ctx
end Faest
