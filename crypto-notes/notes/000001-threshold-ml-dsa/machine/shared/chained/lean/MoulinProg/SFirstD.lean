import MoulinProg.SFirstC
/-! The call first in the specification, in the terms of the bytes of the reply. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Classical
variable (o : Ops) (U : Setup) (P : SP) (inp : Bytes)
noncomputable section

def ridOf : Y := pubH o (.rid P.hd P.name (tab (U.par P.hd).places.length fun k => yAt inp (64 * k)))
def rcOf : List Y := tab (U.par P.hd).places.length fun k => yAt inp (64 * (U.par P.hd).places.length + 1088 * P.cts.length + 64 * k)
def th1 : Y := pubH o (.first (ridOf o U P inp) (tab (U.par P.hd).places.length fun k => yAt inp (64 * k)) (rcOf U P inp))
def cxOf : Nat ⊕ Y := if P.hd.kind = .keygen then .inl P.hd.desc else .inr (pubH o (.task P.hd P.name))
def gotOf (k : Nat) : Bytes := cut inp (64 * (U.par P.hd).places.length + 1088 * k) 1088
def newKey (x : Place × Bytes × Bytes) (g : Bytes) : Bytes :=
  pairKey o x.2.2 (bytesOf (K.dec P.dk g)) P.i x.1 (cxOf o P) (if P.i < x.1 then x.2.1 else g) (if P.i < x.1 then g else x.2.1)
def newPk (j : Place) : Bytes :=
  (((P.cts.map fun x => (x.1, newKey o P x (gotOf U P inp ((P.cts.map (·.1)).idxOf x.1)))).find? fun x => x.1 = j).map (·.2)).getD (P.pk j)
def newRk (j : Place) : Bytes := derive o (newPk o U P inp j) (.run (ridOf o U P inp) (lo P.i j) (hi P.i j))
def joinOf : Join := ⟨fun _ => true, fetch o (U.par P.hd) P.i (ridOf o U P inp) (newPk o U P inp)
  ((partners (U.par P.hd) P.i).map fun j => (j, newRk o U P inp j)), P.share⟩
def FirstOk : Prop := yAt inp (64 * (U.par P.hd).places.length + 1088 * P.cts.length + 64 * (U.par P.hd).places.idxOf P.i) =
    (o.ro (.key [] (.rcpt (.cts (tab P.cts.length (gotOf U P inp))) []))).y ∧ yAt inp (64 * (U.par P.hd).places.idxOf P.i) = P.nonce
def seedsOf : List Bytes := (if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then List.range (nPairs (U.par P.hd)) else []).map
  fun c => derive o P.sv (.seed (th1 o U P inp) P.i c)
def hashesOf : List Bytes := (List.range (nSeeds (U.par P.hd) P.i)).map
    (fun c => (o.ro (.key (derive o P.sv (.seed (th1 o U P inp) P.i c)) (.seedHash P.nonce P.i c))).take 192) ++
  (if P.hd.kind = .batch then partners (U.par P.hd) P.i else []).map
    fun j => (o.ro (.key (newRk o U P inp j) (.rkHash (ridOf o U P inp) (lo P.i j) (hi P.i j)))).take 192
def afterFirst (t : RunSt) : SP := { P with
  pk := newPk o U P inp, rk := (partners (U.par P.hd) P.i).map fun j => (j, newRk o U P inp j), seeds := seedsOf o U P inp
  rid := some (ridOf o U P inp), rc := rcOf U P inp, th := th1 o U P inp, round := 2, t := t }
variable {o U P inp}

theorem newPk_at (nd : (P.cts.map (·.1)).Nodup) {n : Nat} {x} (h : P.cts[n]? = some x) : newPk o U P inp x.1 = newKey o P x (gotOf U P inp n) := by
  have e : (P.cts.map (·.1)).idxOf x.1 = n := by
    obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h
    have := nd.idxOf_getElem n (by simpa using hn)
    simpa using this
  rw [newPk, find_place nd (List.mem_of_getElem? h) fun x => newKey o P x (gotOf U P inp ((P.cts.map (·.1)).idxOf x.1)), e]; rfl
theorem newPk_off {j : Place} (h : j ∉ P.cts.map (·.1)) : newPk o U P inp j = P.pk j := by
  rw [newPk, find_none h]; rfl
theorem seeds_hashes (c : Prop) [Decidable c] (n : Nat) (f : Nat → Bytes) (g : Bytes → Nat → Bytes) :
    ((if c then List.range n else []).map f).zipIdx.map (fun x => g x.1 x.2) = (List.range (if c then n else 0)).map fun k => g (f k) k := by
  split
  · apply List.ext_getElem <;> simp
  · rfl
theorem first_call (msg : Bytes) (hd : P.dead = false) (hr : P.rid = none) (ht : P.t = .init) (me : P.i ∈ (U.par P.hd).places)
    (n1 : (U.par P.hd).places.Nodup) (n2 : (P.cts.map (·.1)).Nodup) :
    (inp.length ≠ 128 * (U.par P.hd).places.length + 1088 * P.cts.length ∨ ¬ FirstOk o U P inp → call o U P .first inp msg = refuse P) ∧
    (inp.length = 128 * (U.par P.hd).places.length + 1088 * P.cts.length → FirstOk o U P inp → ∃ t : RunSt,
      t.tr P.i = [] ∧ t.join P.i = some (joinOf o U P inp) ∧ t.dead P.i = false ∧ call o U P .first inp msg =
      (.msg ((U.par P.hd).send (view (alone (U.par P.hd) P.i).C P.ω P.i (joinOf o U P inp)) P.share P.i []) [] (hashesOf o U P inp),
        afterFirst o U P inp t, none)) := by
  have ix := List.idxOf_lt_length_of_mem me
  have e1 := map_idx n1 fun k => yAt inp (64 * k)
  have e2 : (P.cts.map fun x => cut inp (64 * (U.par P.hd).places.length + 1088 * (P.cts.map (·.1)).idxOf x.1) 1088) =
      tab P.cts.length (gotOf U P inp) := by
    have := map_idx n2 (gotOf U P inp)
    rw [List.map_map, List.length_map] at this
    exact this
  have e3 : (rcOf U P inp).length = (U.par P.hd).places.length ∧ (rcOf U P inp)[(U.par P.hd).places.idxOf P.i]? =
      some (yAt inp (64 * (U.par P.hd).places.length + 1088 * P.cts.length + 64 * (U.par P.hd).places.idxOf P.i)) := by
    simp [rcOf, tab, ix]
  have c : inp.length = 128 * (U.par P.hd).places.length + 1088 * P.cts.length → call o U P .first inp msg =
      Spec.first o U P (fun j => yAt inp (64 * (U.par P.hd).places.idxOf j))
        (fun j => cut inp (64 * (U.par P.hd).places.length + 1088 * (P.cts.map (·.1)).idxOf j) 1088) (rcOf U P inp) := fun l => by
    simp only [call, hd, hr, l, Option.isSome_none, Bool.false_eq_true, if_false, ne_eq, not_true]; rfl
  refine ⟨fun h => ?_, fun l p => ?_⟩
  · by_cases l : inp.length = 128 * (U.par P.hd).places.length + 1088 * P.cts.length
    · have p := h.resolve_left fun x => x l
      rw [c l, Spec.first]
      refine if_pos fun k => p ⟨?_, k.2.2⟩
      have := k.2.1
      rw [e3.2, e2] at this
      exact Option.some.inj this
    · simp only [call, hd, hr, Option.isSome_none, Bool.false_eq_true, if_false, ne_eq, l, not_false_eq_true, if_true]
  · obtain ⟨a, b1, b2, b3⟩ := joined me P.ω (joinOf o U P inp)
    refine ⟨_, b1, b2, b3, ?_⟩
    rw [c l, Spec.first, if_neg (not_not_intro ⟨e3.1, by rw [e3.2, e2, p.1], p.2⟩)]
    simp only [e1, ht]
    show (match ((alone (U.par P.hd) P.i).step P.ω .init (.join P.i (joinOf o U P inp))).1 with | .msg m => _ | _ => _) = _
    rw [a]
    refine congrArg (fun h => (RAns.msg _ [] h, _, none)) ?_
    refine congr (congrArg _ (seeds_hashes _ _ _ fun k c => (o.ro (.key k (.seedHash P.nonce P.i c))).take 192)) ?_
    split
    · rw [List.map_map]; rfl
    · rfl
end
end Threshold.JPf
