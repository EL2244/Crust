import MoulinProg.SOutcome
import MoulinProg.SFrame
/-! Facts for the contract of j_run. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
variable {o : Ops} {W : Num → Com} {U : Setup} {P : SP} {R : Par} {i : Place}

theorem plain_tags (m : Msg) (tags : List (Place × Bytes)) (keys : List Bytes) :
    plain (m, tags) keys = plain (m, []) keys ++ tags.flatMap fun g => g.2.map (· % 256) := by
  simp only [plain, encM, List.flatMap_nil, List.append_nil, List.append_assoc]
theorem mem_first (me : i ∈ R.places) (n : Nat) : i ∈ span R 0 n ↔ R.places.idxOf i < n := by
  rw [span, List.drop_zero]
  show i ∈ R.places.take n ↔ _
  generalize R.places = l at me
  induction l generalizing n with
  | nil => cases me
  | cons a l ih => cases n <;> grind
theorem tags_cases {li : Vec} {n : Nat} (h : IsLst (U.par P.hd) n li) (me : P.i ∈ (U.par P.hd).places) (th : Y) (m : Msg) :
    (2 ≤ rd li 0 ∧ (U.par P.hd).places.idxOf P.i < rd li 1 → ∃ nm, encTn nm = [rd li 0 - 2] ∧ TnOk nm ∧ tagsOut o U P th n m =
      mkTags o P th (((span (U.par P.hd) (rd li 2) (rd li 3)).filter (· ≠ P.i)).map fun j => (nm, j, m.ent))) ∧
    (¬ (2 ≤ rd li 0 ∧ (U.par P.hd).places.idxOf P.i < rd li 1) → tagsOut o U P th n m = []) := by
  have g := h.2.2.2.2
  unfold tagsOut
  rcases e : (U.par P.hd).lst n with _ | ⟨_ | nm, snd, rcv, len⟩
  · rw [e] at g; exact ⟨fun a => by have := g.1; omega, fun _ => rfl⟩
  · rw [e] at g; exact ⟨fun a => by have : rd li 0 = 1 := g.2.2.1; omega, fun _ => rfl⟩
  · rw [e] at g
    obtain ⟨g1, g2, ⟨g3, g4, g5⟩, -⟩ := g
    dsimp only at g1 g2 ⊢
    rw [g1, g2]
    exact ⟨fun a => ⟨nm, g4, g5, if_pos ((mem_first me _).2 a.2)⟩, fun a => if_neg fun b => a ⟨g3, (mem_first me _).1 b⟩⟩
theorem kind_is_one {hd : Vec} (h : Params R i hd) : rd hd 1 = 1 ↔ R.kind = .keygen := by
  rw [h.par.1, kindOf]
  cases R.kind
  · simp
  · by_cases c : R.kap = 0 <;> simp [c]
  · simp
theorem seed_zero (adm : Adm W U P) (k : P.hd.kind = .keygen) : (Lang.zeros 32).toList = rhoBytes (keyOr P).ρ := by
  rw [keyOr, (adm.unnamed k).2]
  decide +kernel
theorem seed_key {kt : Vec} (adm : Adm W U P) (k : P.hd.kind ≠ .keygen) (h : ∀ k, P.hd.kh = some k → kt.toList = keyBytes k) :
    (slice kt 0 32).toList = rhoBytes (keyOr P).ρ := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (adm.named k).2
  rw [toList_slice_zero, h x e, keyOr, e, keyBytes, Key.pk_eq, List.append_assoc]
  exact List.take_left' (by simp [rhoBytes, tab])
theorem stop_keygen (k : R.kind = .keygen) : R.stop i = 22 := by
  have p : ¬ R.pk := fun c => by rw [Par.pk, k] at c; cases c.1
  rw [Par.stop, if_neg (by rw [k]; nofun), if_neg fun c => p c.1, Par.k, if_neg p, Par.lens, if_neg (by rw [k]; nofun), List.length_map]
  rfl
theorem keeps_at (adm : Adm W U P) (k : (U.par P.hd).keeps P.i) :
    P.i ∈ (P.at U).G ∧ (P.hd.kind ≠ .reshare → P.i ∈ (U.par P.hd).S) ∧ ∀ j ∈ (P.at U).G, j ∈ (U.par P.hd).places := by
  have me := List.mem_append.1 adm.me
  have s : P.hd.kind ≠ .reshare → P.i ∈ (U.par P.hd).S := fun r => by
    by_cases p : (U.par P.hd).pk
    · exact Classical.byContradiction fun c => k.2 ⟨p, c⟩
    · rw [adm.ok.N_nil r p] at me; exact me.resolve_right List.not_mem_nil
  refine ⟨?_, s, fun j hj => ?_⟩
  · show P.i ∈ if P.hd.kind = .reshare then _ else _
    split
    · next r => exact me.resolve_left (k.1.resolve_left fun c => c r)
    · next r => exact s r
  · have : j ∈ if P.hd.kind = .reshare then (U.par P.hd).N else (U.par P.hd).S := hj
    split at this
    · exact List.mem_append_right _ this
    · exact List.mem_append_left _ this
theorem priv_of {rid : Y} {v : View} {key : E2E.Vec} {hd ks : Vec} (adm : Adm W U P) (b : P.hd.kind = .batch)
    (hi : P.i ∈ (U.par P.hd).S) (keys : Keys o (U.par P.hd) P.i rid v.s key hd ks)
    (pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → pkAt ks j = P.pk j) (tr : List Reply) (hz : P.out = (U.par P.hd).out v P.i tr) : Priv o U P rid := by
  have kb : (U.par P.hd).kind = .batch := b
  have late : ∀ j ∈ (U.par P.hd).S, ∀ m, (P.i < j → v.s.p .late P.i j m = lateOf o P rid .late P.i j m) ∧
      (j < P.i → v.s.p .late j P.i m = lateOf o P rid .late j P.i m) := fun j hj m => by
    refine ⟨fun c => ?_, fun c => ?_⟩
    · have ne : j ≠ P.i := fun e => by rw [e] at c; exact Fin.lt_irrefl _ c
      have := (keys.late hi j hj ne m).1
      rw [lo, RO.hi, if_pos c, if_pos c, pk j (List.mem_append_left _ hj) ne] at this
      rw [this, lateOf, if_pos rfl]
    · have ne : j ≠ P.i := fun e => by rw [e] at c; exact Fin.lt_irrefl _ c
      have nc : ¬ P.i < j := fun d => Nat.lt_asymm c d
      have := (keys.late hi j hj ne m).1
      rw [lo, RO.hi, if_neg nc, if_neg nc, pk j (List.mem_append_left _ hj) ne] at this
      rw [this, lateOf, if_neg ne]
  have e : ∀ n, pv ≤ n → P.out.p n = privAt v.s.p (U.par P.hd).S P.i n := fun n hn => by
    have nx : (U.par P.hd).inX n = false := by
      unfold Par.inX; rw [decide_eq_false_iff_not]; unfold pv at hn; unfold xb nPh; omega
    have x1 : ¬ n < 2816 := by unfold pv at hn; omega
    have x2 : xb ≤ n := by unfold pv at hn; unfold xb; omega
    have q : ((U.par P.hd).priv v P.i).p n = privAt v.s.p (U.par P.hd).S P.i n := if_pos kb
    rw [← q]
    rw [hz]
    unfold Par.out
    rw [kb]
    dsimp only [Sec.add]
    unfold Par.outP; dsimp only; rw [if_neg x1, if_pos x2, nx, if_neg nofun]; grind
  have row : ∀ j ∈ (U.par P.hd).S, j ≠ P.i → ∀ a b, rowAt v.s.p P.i j a b = rowAt (lateOf o P rid) P.i j a b ∧
      rowAt v.s.p j P.i a b = rowAt (lateOf o P rid) j P.i a b := fun j hj ne a b => by
    unfold rowAt
    by_cases c : P.i < j
    · have d : ¬ j < P.i := fun d => Nat.lt_asymm c d
      rw [if_pos c, if_pos c, if_neg d, if_neg d]
      exact ⟨(late j hj _).1 c, (late j hj _).1 c⟩
    · have d : j < P.i := Nat.lt_of_le_of_ne (Nat.not_lt.1 c) fun z => ne (Fin.ext z)
      rw [if_neg c, if_neg c, if_pos d, if_pos d]
      exact ⟨(late j hj _).2 d, (late j hj _).2 d⟩
  have kq : ∀ m, keyAmong v.s.p (U.par P.hd).S P.i m = keyAmong (lateOf o P rid) (U.par P.hd).S P.i m := fun m => by
    unfold keyAmong
    refine lsum_congr fun j hj => ?_
    split
    · next c => exact (late j hj _).1 c
    · split
      · next c => exact (late j hj _).2 c
      · rfl
  intro n hn
  rw [e n hn]
  unfold privAt
  dsimp only
  rw [kq]
  generalize (Fin.ofNat 256 ((n - pd) % 8192 / 60) : Place) = j
  by_cases c : n - pd < 524288 ∧ j ∈ (U.par P.hd).S ∧ j ≠ P.i
  · rw [(row j c.2.1 c.2.2 _ _).1, (row j c.2.1 c.2.2 _ _).2]
  · rw [if_neg c, if_neg c]
/-- The contract of the engine on the reply y. -/
theorem next_run (T : Tied O o) {rid : Y} {J : Join} {y : Got} {rc : Nat} (px sx res hd ks seed inp ix : Vec) (adm : Adm W U P)
    (h : Hdr (U.par P.hd) P.i (eng.ep (U.par P.hd)) (eng.es (U.par P.hd)) (eng.mx (U.par P.hd)) hd px sx) (keys : Keys o (U.par P.hd) P.i rid (viewOf o U P rid J y).s P.share hd ks)
    (st : eng.St o (U.par P.hd) P.i (viewOf o U P rid J y).s P.share (keyOr P) (P.t.tr P.i) px sx) (hl : (P.t.tr P.i).length < (U.par P.hd).stop P.i ∧ rd hd 9 = (P.t.tr P.i).length + 2)
    (loc : Located (runPlan (U.par P.hd) P.i (P.t.tr P.i).length rc) y inp ix) (hr : res.size = 4 ∧ rd res 0 ≤ 40000)
    (seeds : P.seeds = (if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then List.range (nPairs (U.par P.hd)) else []).map (seedAt ks))
    (hs : seed.toList = rhoBytes (keyOr P).ρ) :
    j_enext.Does O [] [px, sx, res, hd, ks, seed, inp, ix] fun r out =>
      Hdr (U.par P.hd) P.i (eng.ep (U.par P.hd)) (eng.es (U.par P.hd)) (eng.mx (U.par P.hd)) hd (out 0) (out 1) ∧ r ≤ 2 ∧ (r = 0 ↔ ¬ (U.par P.hd).Form P.i (P.t.tr P.i).length (innerOf o U P rid y)) ∧
      (r = 2 ↔ (U.par P.hd).Form P.i (P.t.tr P.i).length (innerOf o U P rid y) ∧ (U.par P.hd).test ((P.t.tr P.i).map (·.com)) (innerOf o U P rid y).com) ∧
      (r = 2 → eng.St o (U.par P.hd) P.i (viewOf o U P rid J y).s P.share (keyOr P) ((P.t.tr P.i) ++ [(innerOf o U P rid y)]) (out 0) (out 1) ∧
        if (P.t.tr P.i).length + 1 = (U.par P.hd).stop P.i ∧ (U.par P.hd).keeps P.i then
          OutAt (U.par P.hd) ((U.par P.hd).out (viewOf o U P rid J y) P.i ((P.t.tr P.i) ++ [(innerOf o U P rid y)])) (out 1) ∧ Kept o (U.par P.hd) (keyOr P) (((P.t.tr P.i) ++ [(innerOf o U P rid y)]).map (·.com)) (out 0)
        else Wrote { ((U.par P.hd).send (viewOf o U P rid J y) P.share P.i ((P.t.tr P.i) ++ [(innerOf o U P rid y)])) with seeds := [] }
          (if ((U.par P.hd).send (viewOf o U P rid J y) P.share P.i ((P.t.tr P.i) ++ [(innerOf o U P rid y)])).seeds = [] then [] else (audOf (U.par P.hd) (((P.t.tr P.i) ++ [(innerOf o U P rid y)]).map (·.com))).map fun c => P.seeds.getD c [])
          (rd res 0) (eng.mx (U.par P.hd)) hd (out 1) (out 2) ∧ rd (out 2) 1 < 2 ^ 25 - 2 ^ 19) := by
  have N := eng.next_spec O o T (U.par P.hd) P.i rid (viewOf o U P rid J y) P.share (keyOr P) (P.t.tr P.i) y rc (innerOf o U P rid y).com (innerOf o U P rid y).prv.ok px sx res hd ks seed inp ix
    trivial h keys st hl.1 hl.2 loc hr.1 hr.2 hs rfl rfl
    (by show innerWord o _ P rid _ y.1.x.com.word = _; cases y.1.x.com.word <;> rfl) fun h0 => view_dithers o U P rid J y adm.ok h0 seeds
  have e : (if ((U.par P.hd).send (viewOf o U P rid J y) P.share P.i ((P.t.tr P.i) ++ [(innerOf o U P rid y)])).seeds = [] then [] else (audOf (U.par P.hd) (((P.t.tr P.i) ++ [(innerOf o U P rid y)]).map (·.com))).map fun c => P.seeds.getD c []) =
      if ((U.par P.hd).send (viewOf o U P rid J y) P.share P.i ((P.t.tr P.i) ++ [(innerOf o U P rid y)])).seeds = [] then [] else (audOf (U.par P.hd) (((P.t.tr P.i) ++ [(innerOf o U P rid y)]).map (·.com))).map (seedAt ks) := by
    split
    · rfl
    · next c => exact audited_seeds U P adm.ok seeds c
  rw [e, ← List.length_singleton (a := (innerOf o U P rid y)), ← List.length_append]
  exact N
end Threshold.JPf
