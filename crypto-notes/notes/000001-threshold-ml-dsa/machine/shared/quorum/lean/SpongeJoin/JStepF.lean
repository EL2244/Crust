import Moulin.JStepF
import SpongeJoin.JStepE
/-! What depends on ML-KEM or on the pad in Moulin/JStepF, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
variable [Kit]
variable {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {Ω : Pt → Big} {Rep : Option SP → Lang.Store → Prop} {w : World Lang.Store}
  {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim} {p : Id} {e : Entry} {other : Num} {inp : Bytes}

/-- The task that a start accepts meets the tests of the model. -/
theorem st_admit (h : Rel (setup W hW) E W Ω Rep w s t b gs fs u) (hon : Honest W p) (bi : IsBytes inp) {file : Option File} {x : E2E.Head × Option Y}
    {bd : Nat} (ht : taskOf e p.2 p.1 other (W p.1) (W other) file inp bd = some x)
    (f1 : ∀ y, file = some y → (fs.filter (·.1 = p)).find? (fun v => bytesOf v.2.name = inp.take 64) = some (p, y))
    (f2 : file.isSome ↔ e = .batch ∨ e = .leave) (f3 : e = .keygen ∨ e = .join → Whole W w p.1) (f4 : e = .leave ∨ e = .join → Whole W w other)
    (f5 : e = .join → ∃ v ∈ fs, bytesOf v.2.name = inp.take 64) :
    RAdmit (setup W hW) t (party p) x.1 x.2 ∧ (x.1.kind ≠ .reshare → x.1.newDesc = x.1.desc) ∧ (x.1.kind ≠ .keygen → x.1.kh.isSome ∧ x.2.isSome) ∧
    (x.1.kind = .reshare ∧ (party p).1 = x.1.newDesc ↔ e = .join) ∧
    (match (if x.1.kind = .keygen then none else rloads t (party p) x.1 x.2), file with
      | none, none => True
      | some d, some y => DiskBox (setup W hW) b (party p) d y
      | _, _ => False) ∧
    ∀ j ∈ keyPlaces ((setup W hW).par x.1) (if e = .join then newId (party p).2 else oldId (party p).2), ∃ q : Id, q.2 < (W q.1).N ∧
      partyAt x.1 j = party q ∧ (((setup W hW).par x.1).C j = true ↔ ¬ Honest W q) ∧ ∀ z, w.ek q = some (keyAt e (ekD w z p.1) (ekD w z other) j) := by
  have some_ek : ∀ {d : Num} {j : Nat} (z : Bytes), (w.ek (d, j)).isSome → w.ek (d, j) = some (ekD w z d j) := fun z a => by
    unfold ekD; cases q : w.ek _ <;> rw [q] at a <;> first | rfl | cases a
  have loads : ∀ y (hd : E2E.Head), file = some y → hd.desc = p.1.val → (party p).2 ∈ hd.S → hd.kh = some y.key →
      ∃ d, rloads t (party p) hd (some y.name) = some d ∧ DiskBox (setup W hW) b (party p) d y := fun y hd a a1 a2 a3 => by
    have nm := List.find?_some (f1 y a)
    replace nm := of_decide_eq_true nm
    unfold rloads
    rw [if_pos ⟨a1.symm, a2⟩]
    exact st_find_zip (R := fun d (v : Id × File) => DiskBox (setup W hW) b (party p) d v.2) (y := (p, y))
      (fun d v r k => decide_eq_true (by rw [← r.same.1, Option.some.inj (of_decide_eq_true k).1]; exact nm))
      (fun d r => decide_eq_true ⟨congrArg some r.same.1, a3.trans (congrArg some r.same.2.1.symm)⟩) (h.disk p hon).1 (h.disk p hon).2 (f1 y a)
  have old : ∀ (i : Fin 128), (oldId i).val % 128 = i.val ∧ ¬ 128 ≤ (oldId i).val := fun i => ⟨Nat.mod_eq_of_lt i.isLt, Nat.not_le.2 i.isLt⟩
  have new : ∀ (i : Fin 128), (newId i).val % 128 = i.val ∧ 128 ≤ (newId i).val := fun i => by have := i.isLt; simp only [newId]; omega
  cases e <;> simp only [taskOf, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, reduceCtorEq] at ht
  · obtain ⟨-, ht⟩ := ht
    cases ht
    have nf : file = none := by cases file <;> simp_all
    have sm : toFin (List.range (W p.1).N) = ((setup W hW).com p.1.val).parties := by
      refine (List.map_inj_right fun _ _ => Fin.ext).1 ?_
      rw [toFin_val fun i x => Nat.lt_of_lt_of_le (List.mem_range.1 x) (hW _).2.2.2.1, st_com_at]
      exact (parties_val ⟨_, Nat.lt_succ_of_le (hW p.1).2.2.2.1⟩).symm
    refine ⟨⟨?_, fun i a => ?_, ?_, rfl, sm, rfl, rfl, rfl⟩, fun _ => rfl, by simp, by simp, by rw [nf]; simp, fun j a => ?_⟩
    · show (toFin _).Pairwise _
      rw [sm]; unfold Cmt.parties; exact (List.pairwise_lt_finRange 128).filter _
    · rw [st_com_at]; exact st_mem_parties (sm ▸ a)
    · have l : (toFin (List.range (W p.1).N)).length = (W p.1).N := by rw [toFin, List.length_map, List.length_range]
      rw [st_com_at]
      have z := Nat.le_trans (hW p.1).2.2.1 (Nat.le_of_eq l.symm)
      exact ⟨Nat.le_trans (Nat.le_max_right ..) z, Nat.le_trans (Nat.le_max_left ..) z, nofun⟩
    · obtain ⟨i, a1, rfl⟩ := List.mem_map.1 (List.mem_filter.1 a).1
      have lt : i.val < (W p.1).N := st_mem_parties (sm ▸ a1)
      exact ⟨(p.1, i.val), lt, (st_at_old (hW := hW) rfl lt).1, (st_at_old rfl lt).2, fun z => by
        rw [keyAt, if_pos (by simp [(old i).2]), (old i).1]; exact some_ek z (f3 (.inl rfl) _ lt)⟩
  · obtain ⟨y, rfl, ⟨c1, c2, -, c4, c5, c6, c8, c9⟩, ht⟩ := ht
    cases ht
    unfold Com.least at c8
    obtain ⟨d, d1, d2⟩ := loads y ⟨.batch, _, _, toFin (setOf inp), _, some y.key, _, _⟩ rfl rfl (List.mem_map_of_mem c2) rfl
    have sf := st_set_fit (hW _) c1 p.1.val
    refine ⟨⟨sf.1, st_com_at (hW := hW) p.1 ▸ sf.2.1, ?_, by rw [d1]; rfl, c4, fun k => by dsimp only at k; omega, fun k => ?_⟩, fun _ => rfl,
      fun _ => ⟨rfl, rfl⟩, by simp, by rw [if_neg nofun, d1]; exact d2, nofun⟩
    · rw [st_com_at]
      refine ⟨sf.2.2.1, sf.2.2.2, fun _ => ?_⟩
      unfold E2E.Head.W
      dsimp only
      rw [if_pos ⟨rfl, by omega⟩, List.length_take, toFin, List.length_map]
      simp only [cmtOf]
      omega
    rw [st_com_at, toFin, List.length_map]
    simp only [Cmt.f, cmtOf, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (show 0 < 2 by decide)]; omega
  · obtain ⟨y, rfl, ⟨c1, c2, -, -, -, c6, -⟩, ht⟩ := ht
    cases ht
    obtain ⟨d, d1, d2⟩ := loads y ⟨.reshare, 0, _, toFin (setOf inp), other, some y.key, 0, bd⟩ rfl rfl (List.mem_map_of_mem c2) rfl
    have sf := st_set_fit (hW _) c1 p.1.val
    refine ⟨⟨sf.1, st_com_at (hW := hW) p.1 ▸ sf.2.1, by rw [st_com_at]; exact ⟨sf.2.2.1, sf.2.2.2, nofun⟩, rfl, c6, .inl (by rw [d1]; rfl)⟩, fun a => absurd rfl a,
      fun _ => ⟨rfl, rfl⟩, by simp [party]; omega, by rw [if_neg nofun, d1]; exact d2, fun j a => ?_⟩
    have me : oldId (party p).2 ∈ ((setup W hW).par ⟨.reshare, 0, p.1, toFin (setOf inp), other, some y.key, 0, bd⟩).S :=
      List.mem_map_of_mem (List.mem_map_of_mem c2)
    rw [if_neg nofun, keyPlaces] at a
    simp only [Setup.par] at a me
    rw [if_pos me, if_pos trivial] at a
    obtain ⟨i, a1, rfl⟩ := List.mem_map.1 a
    have lt := st_mem_parties a1
    exact ⟨(other, i.val), lt, (st_at_new (hW := hW) rfl lt).1, (st_at_new rfl lt).2, fun z => by
      rw [keyAt, if_neg (by simp), (new i).1]; exact some_ek z (f4 (.inl rfl) _ lt)⟩
  · obtain ⟨k, -, ⟨c1, -, -, -, c6⟩, ht⟩ := ht
    cases ht
    have nf : file = none := by cases file <;> simp_all
    have sf := st_set_fit (hW _) c1 other.val
    obtain ⟨v, v1, v2⟩ := f5 rfl
    have nl : rloads t (party p) ⟨.reshare, 0, other, toFin (setOf inp), p.1, some k, 0, bd⟩ (some (yAt inp 0)) = none :=
      if_neg fun a => by have := a.1; simp only [party] at this; omega
    refine ⟨⟨sf.1, st_com_at (hW := hW) other ▸ sf.2.1, by rw [st_com_at]; exact ⟨sf.2.2.1, sf.2.2.2, nofun⟩, rfl, c6, .inr ⟨rfl, party v.1, ?_⟩⟩, fun a => absurd rfl a,
      fun _ => ⟨rfl, rfl⟩, by simp [party], by rw [if_neg nofun, nl, nf]; trivial, fun j a => ?_⟩
    · obtain ⟨k1, k2⟩ := h.disk v.1 (h.files.2 v v1).1
      obtain ⟨n, n1⟩ := List.getElem?_of_mem (List.mem_filter.2 ⟨v1, decide_eq_true rfl⟩ : v ∈ fs.filter (·.1 = v.1))
      have n2 := List.getElem?_eq_getElem (k1 ▸ st_lt_of_get n1 : n < (t.disk (party v.1)).length)
      have r := k2 (_, v) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨n2, n1⟩))
      exact ⟨_, List.mem_of_getElem? n2, congrArg some (r.same.1.trans (bytesOf_inj (v2.trans
        (bytes_yAt bi (Nat.le_trans (by decide) (c1.long (hW _)))).symm)))⟩
    · have me : newId (party p).2 ∉ ((setup W hW).par ⟨.reshare, 0, other, toFin (setOf inp), p.1, some k, 0, bd⟩).S := fun a => by
        obtain ⟨i, -, a⟩ := List.mem_map.1 a
        exact (old i).2 (a ▸ (new _).2)
      rw [if_pos rfl, keyPlaces] at a
      simp only [Setup.par] at a me
      rw [if_neg me] at a
      rcases List.mem_append.1 (List.mem_filter.1 a).1 with a | a
      · obtain ⟨i, a1, rfl⟩ := List.mem_map.1 a
        have lt : i.val < (W other).N := sf.2.1 i a1
        exact ⟨(other, i.val), lt, (st_at_old (hW := hW) rfl lt).1, (st_at_old rfl lt).2, fun z => by
          rw [keyAt, if_neg (by simp [(old i).2]), (old i).1]; exact some_ek z (f4 (.inr rfl) _ lt)⟩
      · obtain ⟨i, a1, rfl⟩ := List.mem_map.1 a
        have lt := st_mem_parties a1
        exact ⟨(p.1, i.val), lt, (st_at_new (hW := hW) rfl lt).1, (st_at_new rfl lt).2, fun z => by
          rw [keyAt, if_pos (by simp [(new i).2]), (new i).1]; exact some_ek z (f3 (.inr rfl) _ lt)⟩
end Threshold.Moulin.Ora
