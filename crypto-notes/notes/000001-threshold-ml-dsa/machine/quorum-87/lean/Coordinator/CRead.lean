import Coordinator.CCost
import Coordinator.CForm
/-! From the bytes of a plaint to its case. -/
namespace Threshold.Moulin.Out.C
open Skel E2E E2E.RO Fields Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {u : Lim} {w : World Lang.Store} {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)}
  {R : Option SP → Lang.Store → Prop} {p : Plaint} {c : Case} {o : Ops}

def Headed (W : Num → Com) (p : Plaint) : Prop := p.file.length = 8813 ∧ cut p.file.nat 8800 12 = head W p.d
theorem rd_enc {st : Claim} (h : ClaimOk st) (m : Small st.ty) (r : Bytes) : 229 ≤ (encClaim st).length ∧ (encClaim st ++ r)[65]? = some st.i.val ∧
    (encClaim st ++ r)[66]? = some st.j.val ∧ cut (encClaim st ++ r) 1 64 = bytesOf st.name := by
  have e : encClaim st ++ r = 5 :: (bytesOf st.name ++ st.i.val :: st.j.val :: (st.fp ++ encTy st.ty ++ st.tau ++ r)) := by
    simp only [encClaim, List.cons_append, List.nil_append, List.append_assoc]
  obtain ⟨a, b, -⟩ := read_at (nm := st.name) (l := st.i.val) st.j.val (st.fp ++ encTy st.ty ++ st.tau ++ r)
  have l := (JPf.Reads.facts (s := (encClaim st).toArray) ⟨h, m, rfl⟩).2.2.1.1
  rw [e]
  exact ⟨l, a, b, List.take_left' (length_bytesOf _)⟩
theorem rd_len (x : Octets) : x.nat.length = x.length := List.length_map _
theorem rd_head (g : Headed W p) : p.file.nat[8809]? = some (192 + (W p.d).f) ∧ p.file.nat[8810]? = some (W p.d).N := by
  have k : ∀ n, n < 12 → p.file.nat[8800 + n]? = (head W p.d)[n]? := fun n hn => by
    rw [← g.2, cut, List.getElem?_take, if_pos hn, List.getElem?_drop]
  exact ⟨k 9 (by decide), k 10 (by decide)⟩
theorem rd_name (g : p.file.length = 8813) : p.name = bytesOf (yAt p.file.nat 0) := (bytes_yAt (st_isBytes_nat _) (by rw [rd_len]; omega)).symm
theorem rd_some {z : Bytes} {st : Claim} (h : claimRead z = some st) : ClaimOk st ∧ Small st.ty ∧ encClaim st = z := JPf.reads_some (s := z.toArray) h
theorem reads_facts (h : c.Reads p.inp.nat p.file.nat) : p.name = bytesOf c.name ∧ yAt p.file.nat 0 = c.name ∧ p.i = c.i ∧ (p.inp.length = 1 ↔ c.st = none) ∧
    (c.st = none → p.j = 128) ∧ (∀ st, c.st = some st → p.j = st.j.val ∧ p.st = encClaim st ∧ cut p.st 1 64 = p.name) ∧
    13 :: p.first = (({ step := 1, out := fun _ => true } : DisputeCoord).dial c c.i).2 ∧ (Headed W p → c.f = (W p.d).f ∧ c.N = (W p.d).N) := by
  obtain ⟨a1, a2, a3, a4, -, -, r⟩ := h
  have n : p.name = bytesOf c.name := a2
  have l := rd_len p.inp
  have hd : Headed W p → c.f = (W p.d).f ∧ c.N = (W p.d).N := fun g =>
    ⟨Nat.add_left_cancel (Option.some.inj (a3.symm.trans (rd_head g).1)), Option.some.inj (a4.symm.trans (rd_head g).2)⟩
  refine ⟨n, bytesOf_inj ((rd_name ((rd_len _).symm.trans a1)).symm.trans n), ?_⟩
  cases e : c.st with
  | none =>
    rw [e] at r
    have o : p.inp.length = 1 := by rw [← l, r.1]; rfl
    have i : p.i = c.i := by rw [Plaint.i, if_pos o, r.1]; rfl
    refine ⟨i, iff_of_true o rfl, fun _ => by rw [Plaint.j, r.1]; rfl, nofun, ?_, hd⟩
    simp only [Plaint.first, DisputeCoord.dial, e, n, i, if_pos o, not_true, if_false, Nat.reduceEqDiff, List.cons_append]
  | some st =>
    rw [e] at r
    obtain ⟨r1, r2, -, r4, r5, -, -, r8, r9⟩ := r
    obtain ⟨k1, k2, k3, -⟩ := rd_enc r1 r2 c.tk
    have o : ¬ p.inp.length = 1 := by rw [← l, r8, List.length_append]; omega
    have i : p.i = c.i := by rw [Plaint.i, if_neg o, r8, List.getD_eq_getElem?_getD, k2, r5]; rfl
    have s : p.st = encClaim st := by
      rw [Plaint.st, ← r9, ← l, r8, List.length_append, Nat.add_sub_cancel, List.take_left' rfl]
    refine ⟨i, iff_of_false o nofun, nofun, fun _ z => ?_, ?_, hd⟩
    · cases z
      have k := (rd_enc r1 r2 []).2.2.2
      rw [List.append_nil, r4] at k
      exact ⟨by rw [Plaint.j, r8, List.getD_eq_getElem?_getD, k3]; rfl, s, by rw [s, k, n]⟩
    · simp only [Plaint.first, DisputeCoord.dial, e, n, i, if_neg o, r8, not_true, if_false, if_true, Nat.reduceEqDiff, List.cons_append]
/-- What a show on the claim in z tells. -/
def Shown (o : Ops) (W : Num → Com) (fs : List (Id × File)) (d : Num) (z : Bytes) : Prop := 65 ≤ z.length → ∃ st y, ClaimOk st ∧ Small st.ty ∧ encClaim st = z ∧ st.Form ∧
  st.i.val < (W d).N ∧ st.j.val < (W d).N ∧ st.j ≠ st.i ∧ fileAt fs (d, st.j.val) (bytesOf st.name) = some y ∧ Fits o (y.pk st.i) st
theorem Shown.at {d st} (h : Shown o W fs d (encClaim st)) (a : ClaimOk st) (m : Small st.ty) :
    ∃ y, fileAt fs (d, st.j.val) (bytesOf st.name) = some y ∧ Fits o (y.pk st.i) st := by
  obtain ⟨st', y, b, -, e, -, -, -, -, k⟩ := h (by have := (rd_enc a m []).1; omega)
  cases encClaim_inj b a e
  exact ⟨y, k⟩
/-- An answer with bytes comes from a stored share, on a call that reads. -/
theorem rd_ans (h : Rel (setup W hW) E W Ω R w s t b gs fs u) {d : Num} {l k : Nat} {nm : Y} {r : Bytes}
    (ne : ansAt o W fs (d, l) (bytesOf nm ++ l :: k :: r) ≠ []) : ∃ x y, fileAt fs (d, l) (bytesOf nm) = some x ∧ x.name = nm ∧ l < (W d).N ∧
      hearRead (W d) l (bytesOf nm ++ l :: k :: r) = some y ∧ disputeCall o (cmtOf (W d) d) d (pl l) x y ≠ .quiet := by
  have f : fileAt fs (d, l) (bytesOf nm ++ l :: k :: r) = fileAt fs (d, l) (bytesOf nm) := by
    unfold fileAt
    rw [List.take_left' (length_bytesOf _), List.take_of_length_le (Nat.le_of_eq (length_bytesOf _))]
  rw [ansAt, f] at ne
  cases e : fileAt fs (d, l) (bytesOf nm) with
  | none => rw [e] at ne; exact absurd rfl ne
  | some x =>
    have lt : l < (W d).N := (fileAt_ok h e).1.1
    have N : (W d).N ≤ 128 := (hW d).2.2.2.1
    rw [e, Option.elim, hear_at (by omega) k r rfl] at ne
    cases z : hearRead (W d) l (bytesOf nm ++ l :: k :: r) with
    | none => rw [z] at ne; exact absurd rfl ne
    | some y => rw [z] at ne; exact ⟨x, y, rfl, (cr_loads h e).1, lt, rfl, fun q => ne (congrArg outOf q)⟩
theorem rd_stream (O : Lang.Oracle) (d x n) : IsBytes (Lang.stream O d x n) := fun v hv => by
  obtain ⟨j, -, m⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hv)
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 m
  exact Fin.isLt _
theorem shows_gives (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (h : Rel (setup W hW) E W Ω R w s t b gs fs u)
    (d : Num) {z : Bytes} (bz : IsBytes z) : ∃ v, Gives (oracleOf Ω E pad) (shows code W w d z) v ∧ (v = true → Shown (opsOf Ω E) W fs d z) := by
  have key : ∀ y : Bytes, y.length = 32 → IsBytes y → ∃ v, Gives (oracleOf Ω E pad) ((hearAt code W w (d, z.getD 66 0)
      (cut z 1 64 ++ [z.getD 66 0, 3] ++ z ++ (List.range (W d).N).flatMap fun _ => y)).bind fun a => .ret (decide (a.1 ≠ []))) v ∧
      (v = true → Shown (opsOf Ω E) W fs d z) := fun y l1 b1 => by
    have bj : z.getD 66 0 < 256 := by
      rw [List.getD_eq_getElem?_getD]
      cases e : z[66]? with
      | none => decide
      | some v => exact bz v (List.mem_of_getElem? e)
    have bn : IsBytes (z.drop 1) := fun v hv => bz v (List.mem_of_mem_drop hv)
    refine ⟨_, (hearAt_gives hR hE hp h _ fun v hv => ?_).1.bind rfl, fun v l => ?_⟩
    · simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with ((hv | rfl | rfl) | hv) | ⟨_, -, hv⟩
      · exact bn v (List.mem_of_mem_take hv)
      · exact bj
      · decide
      · exact bz v hv
      · exact b1 v hv
    have ne := of_dec v
    generalize z.getD 66 0 = j at ne
    rw [cut, ← bytes_yAt bn (by rw [List.length_drop]; omega), List.append_assoc, List.append_assoc] at ne
    obtain ⟨x, q, f, en, lt, rd, an⟩ := rd_ans h ne
    obtain ⟨r1, r2, r3⟩ := read_at (nm := yAt (z.drop 1) 0) (l := j) 3 (z ++ (List.range (W d).N).flatMap fun _ => y)
    have ln : (z ++ (List.range (W d).N).flatMap fun _ => y).length - 32 * (W d).N = z.length := by
      rw [List.length_append, length_flat (n := 32) fun _ _ => l1, List.length_range]; omega
    replace rd : hearRead (W d) j (bytesOf (yAt (z.drop 1) 0) ++ j :: 3 :: (z ++ (List.range (W d).N).flatMap fun _ => y)) = some q := rd
    simp only [hearRead, r1, r2, r3, ne_eq, not_true, if_false, ln, List.take_left'] at rd
    obtain ⟨st, e, rfl⟩ := Option.map_eq_some_iff.1 rd
    have N : (W d).N ≤ 128 := (hW d).2.2.2.1
    have k := Classical.byContradiction fun n => an (if_neg n)
    have m := (JPf.mem_fellows (cm := cmtOf (W d) d) N).1 k.1.2.2.1
    have ej : st.j.val = j := by rw [k.1.2.1, pl_val (by omega)]
    obtain ⟨a1, a2, a3⟩ := rd_some e
    exact ⟨st, x, a1, a2, a3, k.1.2.2.2, m.1, ej ▸ lt, fun c => m.2 (c.symm.trans k.1.2.1), by rw [ej, k.1.1, en]; exact f, k.2.2⟩
  obtain ⟨v, g, k⟩ := key _ (Lang.length_stream ..) (rd_stream _ _ _ _)
  exact ⟨v, (Lang.hash_gives ..).bind ((Lang.hash_gives ..).bind ((Lang.hash_gives ..).bind g)), k⟩
theorem rd_row (hW : ∀ d, (W d).Fit) (g : Headed W p) (o : p.inp.length = 1) (lt : p.i < (W p.d).N) : ∃ c : Case, c.Reads p.inp.nat p.file.nat := by
  refine ⟨⟨_, _, _, p.i, none, []⟩, (rd_len _).trans g.1, rd_name g.1, (rd_head g).1, (rd_head g).2, (hW _).2.2.2.1, lt, ?_, rfl⟩
  obtain ⟨a, e⟩ := List.length_eq_one_iff.1 ((rd_len _).trans o)
  show _ = [p.i]
  rw [Plaint.i, if_pos o, e]; rfl
theorem rd_claim (hW : ∀ d, (W d).Fit) (g : Headed W p) {st : Claim} (a : ClaimOk st) (m : Small st.ty) (e : encClaim st = p.st) (f : st.Form)
    (n : st.name = yAt p.file.nat 0) (i : st.i.val < (W p.d).N) (j : st.j.val < (W p.d).N) (ne : st.j ≠ st.i) :
    ∃ c : Case, c.Reads p.inp.nat p.file.nat := by
  refine ⟨⟨_, _, _, st.i.val, some st, p.inp.nat.drop (p.inp.length - if p.inp.nat[131]? = some 3 then 32 else 0)⟩, (rd_len _).trans g.1, rd_name g.1,
    (rd_head g).1, (rd_head g).2, (hW _).2.2.2.1, i, a, m, f, n, rfl, j, ne, by rw [e]; exact (List.take_append_drop ..).symm, ?_⟩
  have l := (rd_enc a m []).1
  rw [e, Plaint.st, List.length_take, rd_len] at l
  show (List.drop ..).length = _
  rw [List.length_drop, rd_len]
  omega
/-- A case stands if i answers its first call, if j would show, or if a party denies the row. -/
theorem case_of (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (g : Headed W p) (k : ansAt o W fs (p.d, p.i) p.first ≠ [] ∨
    (Shown o W fs p.d p.st ∧ cut p.inp.nat 1 64 = p.name) ∨ p.inp.length = 1 ∧ ∃ l dg, ansAt o W fs (p.d, l) (p.ask W dg l) = [0]) :
    ∃ c : Case, c.Reads p.inp.nat p.file.nat := by
  have N : (W p.d).N ≤ 128 := (hW _).2.2.2.1
  have n := rd_name g.1
  rcases k with k | ⟨k, e⟩ | ⟨o, l, dg, k⟩
  · rw [Plaint.first, n] at k
    by_cases o : p.inp.length = 1
    · rw [if_pos o] at k
      obtain ⟨_, _, -, -, lt, -⟩ := rd_ans h k
      exact rd_row hW g o lt
    rw [if_neg o] at k
    obtain ⟨x, q, -, en, lt, rd, an⟩ := rd_ans h k
    obtain ⟨r1, r2, r3⟩ := read_at (nm := yAt p.file.nat 0) (l := p.i) 1 p.inp.nat
    have z : p.inp.nat.getD 131 0 = 3 ↔ p.inp.nat[131]? = some 3 := by
      rw [List.getD_eq_getElem?_getD]; cases p.inp.nat[131]? <;> simp
    simp only [hearRead, r1, r2, r3, ne_eq, not_true, if_false, z, rd_len] at rd
    obtain ⟨st, e, rfl⟩ := Option.map_eq_some_iff.1 rd
    have k := (Classical.byContradiction fun n => an (if_neg n)).1
    have m := (JPf.mem_fellows (cm := cmtOf (W p.d) p.d) N).1 k.2.2.1
    obtain ⟨a1, a2, a3⟩ := rd_some e
    exact rd_claim hW g a1 a2 a3 k.2.2.2 (k.1.trans en) (by rw [k.2.1, pl_val (by omega)]; exact lt) m.1 (k.2.1 ▸ m.2)
  · have l := congrArg List.length (e.trans n)
    rw [cut, List.length_take, List.length_drop, rd_len, length_bytesOf] at l
    obtain ⟨st, -, a1, a2, a3, a4, a5, a6, a7, -⟩ := k (by
      rw [Plaint.st, List.length_take, rd_len]
      split
      · next c => have := (List.getElem?_eq_some_iff.1 c).1; rw [rd_len] at this; omega
      · omega)
    refine rd_claim hW g a1 a2 a3 a4 (bytesOf_inj ?_) a5 a6 a7
    rw [← n, ← e, ← (rd_enc a1 a2 (p.inp.nat.drop (p.inp.length - if p.inp.nat[131]? = some 3 then 32 else 0))).2.2.2, a3, Plaint.st, List.take_append_drop]
  · rw [Plaint.ask, n, List.append_assoc, List.append_assoc] at k
    generalize dg ++ cut _ _ _ = r at k
    obtain ⟨x, q, -, -, -, rd, an⟩ := rd_ans (k := 2) (r := p.i :: l :: r) h fun z => nomatch k.symm.trans z
    obtain ⟨r1, r2, r3⟩ := read_at (nm := yAt p.file.nat 0) (l := l) 2 (p.i :: l :: r)
    simp only [hearRead, r1, r2, r3, ne_eq, not_true, if_false] at rd
    split at rd
    case isFalse => cases rd
    cases rd
    have m := ((JPf.mem_fellows (cm := cmtOf (W p.d) p.d) N).1 (Classical.byContradiction fun n => an (if_pos n)).1).1
    have bi : p.i < 256 := by
      obtain ⟨a, e⟩ := List.length_eq_one_iff.1 o
      rw [Plaint.i, if_pos o, e]; exact a.isLt
    exact rd_row hW g o (Nat.mod_eq_of_lt bi ▸ m)
end Threshold.Moulin.Out.C
