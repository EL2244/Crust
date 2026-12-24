import Gyre.Async.Quantum.Proof.Hashed.TurnBase
set_option linter.unusedSectionVars false
namespace Gyre.Async.Hashed.Turn
open Gyre.Async Gyre.Async.Ctx Function
open Gyre.Async.Rename (withCalls)
open Gyre.Async.Rename.DA (live_joined)
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {O : Opn P A} {c c' : Ctx K A P} {D : Digs P A} {x : Proc P A} {way : Way A} {au au' : P → Signed P A → Bool}
theorem mapM_on {β γ : Type} (g : ℕ → β → γ) {f : ℕ → Option β} {f' : ℕ → Option γ} (js : List ℕ)
    (h : ∀ j ∈ js, f' j = (f j).map (g j)) : (js.mapM fun j => (f' j).map fun z => (j, z)) =
      (js.mapM fun j => (f j).map fun z => (j, z)).map (List.map fun z => (z.1, g z.1 z.2)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mapM_cons, ih fun k hk => h k (List.mem_cons_of_mem _ hk), h j List.mem_cons_self]
    cases f j with
    | none => rfl
    | some a => cases (js.mapM fun j => (f j).map fun z => (j, z)) <;> rfl
theorem lookup_on {β γ : Type} (g : ℕ → β → γ) (zs : List (ℕ × β)) (j : ℕ) :
    (zs.map fun z => (z.1, g z.1 z.2)).lookup j = (zs.lookup j).map (g j) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, List.lookup, ih]
    split
    · rename_i h
      rw [eq_of_beq h]; rfl
    · rfl
theorem stands_mem {s st run j} {y : Proof P A} (h : stands .none x s st run j = some y) : .proofHeld s st run j y ∈ x.mem := by
  obtain ⟨z, hz, e⟩ := List.exists_of_findSome?_eq_some (Option.eq_some_of_filter_eq_some h)
  cases z <;> simp at e
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := e
  exact hz
theorem hashes_get {s : Sid P A} {k : ℕ} (hs : List (List A × ℕ)) (st j) (h : 1 ≤ k) :
    (O.hashes s st j hs)[k - 1]? = hs[k - 1]?.map (O.V s st j k) := by
  simp only [Opn.hashes, List.getElem?_mapIdx, Nat.sub_add_cancel h]
variable (R : O.Rel c c') (T : Reads O c c' au au' x) (X : Positioned x) (S : Sound c D O)
include R T X
theorem mulSend_turn {s st salts} (B : Fit c x way D O (.arith (.mulSend s st salts))) :
    c'.actMulSend .none (O.proc x) s st salts = (mulSend D c x s st salts).map (O.res x.party) := by
  have hB := B.vec
  have off (g : Flag) : Faults.none g = false := rfl
  simp only [actMulSend, mulSend, vecs, T.live, T.gate, off, Bool.false_eq_true, if_false, T.fell, T.provedIn, T.openedAt,
    Bool.false_or] at hB ⊢
  cases hy : c.live x s with
  | none => rfl
  | some y =>
  cases hp : c.gate .none x s st 2 with
  | none => rfl
  | some pub =>
  simp only [hy, hp, Option.bind_some, Option.map_some] at hB ⊢
  refine when_map Iff.rfl fun hq => ?_
  simp only [if_pos hq, Option.isSome_some, Option.filter_some, if_true, Option.bind_some, Option.getD_some,
    List.forall_mem_map] at hB
  have hd : (O.pub pub).deals = pub.deals.map O.sts := rfl
  have e1 : c'.colsOn .none s (O.pub pub) st y.1 (c'.myPt (O.proc x) s) = c.colsOn .none s pub st y.1 (c.myPt x s) := by
    simp only [colsOn, hd, T.shapes, T.stepVals, T.wires, mulCols_eq R]
  have e2 : c'.masksOn .none s (O.pub pub) st y.1 (c'.myPt (O.proc x) s) = c.masksOn .none s pub st y.1 (c.myPt x s) := by
    simp only [masksOn, hd, T.shapes, T.wires, mulMasks_eq R]
  simp only [e1, e2, T.stepVals, T.wires, mkProof]
  generalize c.colsOn .none s pub st y.1 (c.myPt x s) = cols at *
  generalize c.masksOn .none s pub st y.1 (c.myPt x s) = ms at *
  have e3 : (s.positions.map fun k => (vecFor cols ms k, salts.getD (k - 1) 0)) = O.hashes s st y.1
      (s.positions.map fun k => (([] : List A), D.vec s st y.1 k (vecFor cols ms k, salts.getD (k - 1) 0))) := by
    refine List.ext_getElem (by simp [Opn.hashes]) fun n h1 _ => ?_
    have h3 : n < s.positions.length := by simpa using h1
    have h4 : s.positions[n] = n + 1 := by simp [Sid.positions, Nat.add_comm]
    simp only [Opn.hashes, List.getElem_map, List.getElem_mapIdx, ← h4]
    exact (hB _ (List.getElem_mem h3) (by simp [vecFor])).symm
  simp only [e3, hd, R.weight, R.mulMasked, T.shapes]
  simp only [Opn.res, List.map_cons, List.map_nil, apply_ite (List.map (O.fact x.party)), List.map_append,
    toAll_fact (X s y (live_joined hy))]
  rfl

omit X
include S
theorem takeVec_turn {s st k ds n j} (hk : 1 ≤ k) (bare : ∀ y, .proofHeld s st 2 j y ∈ x.mem → ∀ e ∈ y.hashes, e.1 = [])
    (hv : ∀ st' xs salt, x.frame s j (12, some st, 2, 0) = some (.mulVec st' xs salt) → xs ≠ [] →
      O.V s st j k ([], D.vec s st j k (xs, salt)) = (xs, salt)) :
    c'.takeVec .none (O.proc x) s st k (ds.map O.sts) n j =
      (takeVec D c x s st k ds n j).map fun z => (O.pf s st 2 j z.1, z.2) := by
  have off (g : Flag) : Faults.none g = false := rfl
  simp only [Ctx.takeVec, takeVec, T.frame, T.stands, off, Bool.false_or]
  cases hp : x.frame s j (12, some st, 2, 0) with
  | none => rfl
  | some p =>
  cases p <;> try rfl
  rename_i st' xs salt
  cases hs : stands .none x s st 2 j with
  | none => rfl
  | some pf =>
  have e : (O.pf s st 2 j pf).hashes = O.hashes s st j pf.hashes ∧ (O.pf s st 2 j pf).ts = pf.ts := ⟨rfl, rfl⟩
  simp only [Option.map_some, Option.bind_some, Opn.pay, e.1, e.2, R.weight, hashes_get _ _ _ hk]
  refine when_map ?_ fun _ => rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_left fun _ => and_congr_right fun hl => ⟨fun h => ?_, fun h => by
    rw [h, Option.map_some, hv _ _ _ hp fun e => by simp [e] at hl]⟩
  obtain ⟨⟨v, d⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  obtain rfl : v = [] := bare pf (stands_mem hs) _ (List.mem_of_getElem? h1)
  rw [h1, S.vec _ _ _ _ _ _ _ (fun e => by simp [e] at hl) h2]

include X
theorem mulKing_turn {s st js n} (B : Fit c x way D O (.arith (.mulKing s st js n)))
    (hs : ∀ s y, x.joinedAt s = some y → 1 ≤ y.1) :
    c'.actMulKing .none (O.proc x) s st js n = (mulKing D c x s st js n).map (O.res x.party) := by
  have hB := B.vec
  have off (g : Flag) : Faults.none g = false := rfl
  simp only [actMulKing, mulKing, vecs, T.live, T.mulOn, T.king, I_eq R, off, Bool.false_or, quorum, Bool.false_eq_true,
    if_false] at hB ⊢
  cases hy : c.live x s with
  | none => rfl
  | some y =>
  cases c.mulOn .none x s st 2 with
  | none => rfl
  | some pub =>
  by_cases hn : js.length = 2 * s.f + 1
  swap
  · simp [hn]
  simp only [hy, Option.map_some, Option.getD_some, List.take_of_length_le hn.le] at hB
  have hd : (O.pub pub).deals = pub.deals.map O.sts := rfl
  simp only [Option.bind_some, Option.map_some, hd]
  rw [mapM_on (fun j (z : Proof P A × List A) => (O.pf s st 2 j z.1, z.2)) js fun j hj =>
    takeVec_turn R T S (hs s y (live_joined hy)) (B.bare s st j) fun st' xs salt h =>
      hB (s, st, j, y.1, xs, salt) (List.mem_filterMap.2 ⟨j, hj, by rw [h]; rfl⟩)]
  generalize (List.mapM _ js : Option (List (ℕ × Proof P A × List A))) = o
  cases o with
  | none => rfl
  | some zs =>
  simp only [Option.bind_some, Option.map_some, lookup_on (fun j (z : Proof P A × List A) => (O.pf s st 2 j z.1, z.2)),
    Option.map_map, comp_def]
  refine when_map Iff.rfl fun _ => ?_
  simp only [Opn.res, List.map_cons, List.map_nil, List.map_append, List.map_map, comp_def,
    toAll_fact (X s y (live_joined hy))]
  rfl

omit R T X S in
theorem refused {F b} (g : ¬ guard c x way D b) : act D c F au x way b = none := by
  have of : ∀ {b}, (∀ z ∈ tested c x b, valid D c way z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.h z.2.2.2.2) → stubs x b = [] →
      (∀ s i H, b ≠ .deal (.good s i H)) → (∀ s n i l, b = .deal (.forward s n i l) →
        ∃ z ∈ tested c x b, ∃ y ∈ c.live x s, z.2.2.2.2.h = y.1) → guard c x way D b := fun {b} h1 h2 h3 h4 => by
    refine ⟨h1, by simp [h2], fun z hz => ?_, h4, fun s i H _ _ _ _ e => absurd e (h3 s i H)⟩
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      rw [h2, List.append_nil] at hw
      exact (valid_spec (h1 w hw)).2.2.2.1
    · split at hz
      · exact absurd rfl (h3 _ _ _)
      · cases hz
  by_contra hn
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hn
  rcases b with a | a | _ | _ | _ | _ | _ | _
  case deal =>
    cases a
    case good s i H =>
      simp only [act, dealing, Option.bind_eq_some_iff] at hr
      obtain ⟨y, hy, p, hp, hr⟩ := hr
      cases p <;> try cases hr
      simp only [Option.ite_none_right_eq_some, pass, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨⟨h0, -⟩, -⟩, ⟨⟨⟨⟨⟨⟨⟨h1, -⟩, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hr
      refine g ⟨nofun, nofun, fun z hz => ?_, nofun, fun _ _ _ _ _ _ _ e hy' hp' => ?_⟩
      · obtain rfl : z = (s, i, H, y.1) := by simpa [summed, tested, stubs, hy] using hz
        exact h2
      · cases e
        cases hy.symm.trans hy'
        cases hp.symm.trans hp'
        exact ⟨h0, h1⟩
    case forward s n i l =>
      simp only [act, dealing, Option.bind_eq_some_iff] at hr
      obtain ⟨y, hy, H, hH, p, hp, hr⟩ := hr
      cases p <;> try cases hr
      obtain ⟨lf, hf, -⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hf
      have e : tested c x (.deal (.forward s n i l)) = [(s, i, H, l, lf)] := by simp [tested, hH, hp, h1]
      refine g (of (fun z hz => ?_) rfl nofun fun _ _ _ _ e' => ?_)
      · obtain rfl := List.mem_singleton.1 (e ▸ hz)
        exact valid_h h2 ▸ h2
      · cases e'
        exact ⟨_, e ▸ List.mem_singleton_self _, y, hy, valid_h h2⟩
    case rebuild s n i js =>
      simp only [act, dealing, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
        List.all_eq_true] at hr
      obtain ⟨y, hy, H, hH, q, -, hr, -⟩ := hr
      refine g (of (fun z hz => ?_) rfl nofun nofun)
      simp only [tested, hy, hH, Option.bind_some, Option.map_some, Option.getD_some] at hz
      obtain ⟨lf, hl, rfl⟩ := List.mem_map.1 hz
      exact hr.1.2.2 lf (List.mem_of_mem_take hl)
    case confirm s n i l =>
      simp only [act, dealing, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
        List.all_eq_true] at hr
      obtain ⟨y, -, H, hH, q, -, zs, hp, hr, -⟩ := hr
      have e : stubs x (.deal (.confirm s n i l)) = (zs.take (s.f + 1)).map (s, i, H, l, ·) := by simp [stubs, hH, hp]
      refine g ⟨nofun, fun z hz => ?_, fun z hz => ?_, nofun, nofun⟩
      · obtain ⟨lf, hl, rfl⟩ := List.mem_map.1 (e ▸ hz)
        exact hr.1.2.1.2 lf (List.mem_of_mem_take hl)
      · simp only [summed, tested, e, List.nil_append, List.append_nil, List.map_map, List.mem_map] at hz
        obtain ⟨lf, -, rfl⟩ := hz
        exact hr.1.2.2
    case relay s n i l js =>
      simp only [act, dealing, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
        List.all_eq_true] at hr
      obtain ⟨y, -, H, hH, q, -, hr, -⟩ := hr
      refine g (of (fun z hz => ?_) rfl nofun nofun)
      simp only [tested, hH, Option.map_some, Option.getD_some, List.mem_filterMap, Option.bind_eq_some_iff] at hz
      obtain ⟨h, hh, p, hp, hz⟩ := hz
      cases p <;> cases hz
      have k := hr.1.2 h (List.mem_of_mem_take hh)
      simp only [helpFrom, hp, Option.bind_some, Option.isSome_ite, Bool.and_eq_true] at k
      exact valid_h k.1 ▸ k.1
    all_goals exact g (of nofun rfl nofun nofun)
  all_goals exact g (of nofun rfl nofun nofun)
end Gyre.Async.Hashed.Turn
