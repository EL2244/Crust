import Refine.RangeKeys.Proof.SoundJoin
/-! # Deal and Check in the run -/
noncomputable section
namespace Refine.RangeKeys.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Code Bridge Classical Function
open Refine.Nilas (label first)
variable {grp : shape.Group} {s : State trio} {l : Fin 4} {d : ℕ → Dealing} {z : ℕ → Dealt} {r : ℕ → Bytes}

/-- The digest of the header of dealer i. -/
def hd (i : ℕ) : Bytes := 1 :: Fin.ofNat 256 i :: zeros 62
theorem le_one (i : ℕ) : le 1 i = [Fin.ofNat 256 i] := by simp [le]
theorem at64 (i : ℕ) (x : Bytes) : (zeros 64 ++ le 1 i ++ x)[64]! = Fin.ofNat 256 i := by
  rw [List.append_assoc, append_get!, zeros_len, if_neg (by omega), le_one]; rfl
theorem header_Q {sid} (i : ℕ) (x : Bytes) : headerDig (Q sid) (zeros 64) i x = hd i := by
  rw [headerDig, dig_Q "range-keys/header", digOf, if_pos rfl, at64]; rfl
def d0 : Bytes := 3 :: 0 :: zeros 62
def p0 : Bytes := 4 :: 0 :: zeros 62
def r0 : Bytes := 6 :: 0 :: zeros 62
def plan0 : Bytes := zeros 4416 ++ ([1, 2, 2, 1, 2] ++ zeros 32)
def mu0 : Bytes := take 64 (0 : Out)
def head (r : ℕ → Bytes) (i : ℕ) : String × Bytes := ("range-keys/header", zeros 64 ++ le 1 i ++ (r i).take g0.headerLen)
/-- All strings that the parties hash for their decisions. -/
def strings (r : ℕ → Bytes) : List (String × Bytes) := [head r 1, head r 2, head r 3, ("range-keys/digests", zeros 128),
  ("range-keys/deal", zeros 64 ++ (zeros 32 ++ [1, 2]) ++ (hd 1 ++ hd 2)), ("range-keys/plan", d0 ++ plan0),
  ("range-keys/group", zeros 128), ("range-keys/request", p0 ++ mu0 ++ zeros 1732)]
theorem spread (r : ℕ → Bytes) : Spread (strings r) := fun e he e' he' h => by
  have dg : ∀ c x, (dig loud c x).take 2 = [markOf (label c), if label c = label "range-keys/header" then x[64]! else 0] :=
    fun c x => by rw [dig, loud_first _ _ 62]; rfl
  refine List.inj_on_of_nodup_map (f := fun e : String × Bytes => (dig loud e.1 e.2).take 2) ?_ he he' (congrArg (List.take 2) h)
  simp only [strings, head, List.map_cons, List.map_nil, dg, if_true, at64]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  decide
theorem head_mem {i : ℕ} (h : i = 1 ∨ i = 2 ∨ i = 3) : head r i ∈ strings r := by rcases h with rfl | rfl | rfl <;> simp [strings]

/-- The dealings of the three honest parties. -/
def All (d : ℕ → Dealing) (z : ℕ → Dealt) (r : ℕ → Bytes) : Prop := ∀ i, i = 1 ∨ i = 2 ∨ i = 3 → Made i (d i) (z i) (r i)
theorem among (hl : l ≠ 3) : l.val + 1 = 1 ∨ l.val + 1 = 2 ∨ l.val + 1 = 3 := by rcases three hl with rfl | rfl | rfl <;> simp
def shown (d : ℕ → Dealing) (r : ℕ → Bytes) (i m : ℕ) : Bytes := shownTo (Q (zeros 64)) g0 (joined0 i) (d i) (r i) m
/-- The notes of dealer i hold what it sent. -/
def Sent' (d : ℕ → Dealing) (r : ℕ → Bytes) (i : ℕ) (t : Notes) : Prop :=
  ∀ m, ∃ k ∈ t.links m, k.sid = zeros 64 ∧ k.shown = shown d r i m ∧ k.secret = (d i).keys[m - 1]!.2

theorem deals (hw : Wide) (hg : GroupIs grp g0) (A : All d z r) (hl : l ≠ 3) (b : Base (strings r) s)
    (G : ∀ j ≠ 3, Keyed (s.notes κ0 j)) (hx : X s l = .joined (joined0 (l.val + 1))) : ∃ s', Leads grp s s' ∧ Base (strings r) s' ∧
      (X s' l = .dealt (z (l.val + 1)) ∧ Keyed (s'.notes κ0 l) ∧ Sent' d r (l.val + 1) (s'.notes κ0 l)) ∧ Aside l s s' := by
  have M := A _ (among hl)
  obtain ⟨req, hv⟩ := slice_of hw (dealReq (l.val + 1)) (by rw [dealReq, List.length_append, zeros_len]; simp [flags])
  have sid : (Local.joined (joined0 (l.val + 1))).sid = zeros 64 := rfl
  have dg : (z (l.val + 1)).held.digests[l.val + 1 - 1]! = zeros 128 := by
    rw [M.close, ← M.cms]; exact (get_set! _ _ _ _ (by rw [List.length_replicate]; exact l.isLt)).trans (if_pos rfl)
  obtain ⟨r', s', a1, a2, a3, a4, a5, -⟩ := advance hw hg (spread r) b hl (c := .deal req) trivial nofun nofun hx
    (y := .dealt (z (l.val + 1))) (r := some (.ok (r (l.val + 1))))
    (by simp only [Ask.call, step, seed0, lasting0, rnd0, hv, sid, M.deal, next])
    (fun P hP j hj hm => by
      rw [hv, admit0 hl] at hP; cases hP
      rw [hv, keyFor0 hl hm, G j fun e => hj (Finset.mem_singleton.2 e)])
    (by
      simp only [noteAfter, Notes.after, Notes.add, List.cons_append, List.nil_append, List.cons_subset]
      exact ⟨head_mem (among hl), dg ▸ (by simp [strings]), b.fine l⟩)
    (fun m k hk => by
      simp only [noteAfter, Notes.after, Notes.add, hv, sid, M.of, Option.map_some, Option.mem_def, Option.some.injEq] at hk
      subst hk; exact ⟨M.nil _, streams_nil _ _⟩)
  refine ⟨s', .one a1, a2, ⟨a3, a4 ▸ G l hl, fun m => ?_⟩, a5⟩
  simp only [a4, noteAfter, Notes.after, Notes.add, hv, sid, M.of, Option.map_some]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-! ## Check -/

def piece (d : ℕ → Dealing) (r : ℕ → Bytes) (m i : ℕ) : Bytes := if i = m ∨ i = 4 then [] else shown d r i m
def checkReq (d : ℕ → Dealing) (r : ℕ → Bytes) (m : ℕ) : Bytes :=
  flags m ++ (piece d r m 1 ++ piece d r m 2 ++ piece d r m 3 ++ piece d r m 4)
theorem closed (A : All d z r) {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) : (z m).session.group = g0.mark ∧ (z m).session.shape = one ∧
    (z m).session.sid = zeros 64 ∧ (z m).session.links.me = m ∧ (z m).session.terms = ⟨0, 0, []⟩ ∧ (z m).keys = zeros 256 ∧
    (∀ i < 4, (z m).once[i]! = zeros 64) ∧ (z m).held.points[m - 1]! ≠ [] ∧ (z m).held.digests[m - 1]! = zeros 128 ∧
    (z m).held.headers[m - 1]! = hd m := by
  have M := A m hm
  have lt : ∀ {α : Type} (x : α), m - 1 < (List.replicate g0.n x).length := fun x => by rw [List.length_replicate, n0]; omega
  rw [M.close]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun i hi => ?_, ?_, ?_, ?_⟩
  · simp only [Joined.close, joined0]
    rw [show i = i + 1 - 1 from rfl, Group.parties, upto_get _ (Nat.succ_pos i) (show i + 1 ≤ g0.n from hi)]
    split
    · exact cut_zeros (by omega)
    · rfl
  · exact fun e => absurd (congrArg List.length (((get_set! _ _ _ _ (lt [])).trans (if_pos rfl)).symm.trans e)) (by rw [pointsAt, blend_length, M.rows]; exact Nat.succ_ne_zero _)
  · exact ((get_set! _ _ _ _ (lt [])).trans (if_pos rfl)).trans M.cms
  · exact ((get_set! _ _ _ _ (lt _)).trans (if_pos rfl)).trans (header_Q ..)
theorem flags_iff (A : All d z r) {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) {i : ℕ} (h1 : 1 ≤ i) (h4 : i ≤ 4) :
    (z m).Flags (checkReq d r m) i ↔ ¬ (i = m ∨ i = 4) := by
  rw [Dealt.Flags, (closed A hm).2.2.2.1, checkReq, append_get!, if_pos (by simp [flags]; omega)]
  interval_cases i <;> rcases hm with rfl | rfl | rfl <;> simp [flags]
theorem piece_length (A : All d z r) {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) {i : ℕ} (h1 : 1 ≤ i) (h4 : i ≤ 4) : (piece d r m i).length =
    if (z m).Flags (checkReq d r m) i then shownLen g0 (z m).session.shape i (z m).session.links.me else 0 := by
  rw [piece, (closed A hm).2.1, (closed A hm).2.2.2.1]
  by_cases c : i = m ∨ i = 4
  · rw [if_pos c, if_neg fun f => (flags_iff A hm h1 h4).1 f c]; rfl
  · rw [if_neg c, if_pos ((flags_iff A hm h1 h4).2 c)]
    exact ((A i (by omega)).keys m (mem_rest.2 ⟨hm, by omega⟩)).2.2
theorem places (A : All d z r) {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) :
    (z m).place g0 (checkReq d r m) (g0.n + 1) = (checkReq d r m).length ∧
      ∀ i, i = 1 ∨ i = 2 ∨ i = 3 → i ≠ m → shownIn g0 (z m) (checkReq d r m) i = shown d r i m := by
  have pl := fun i h1 h4 => (piece_length A hm (i := i) h1 h4).symm
  have nx : ∀ i, 1 ≤ i → i ≤ 4 → (z m).place g0 (checkReq d r m) (i + 1) = (z m).place g0 (checkReq d r m) i + (piece d r m i).length :=
    fun i h1 h4 => by simp only [Dealt.place, Finset.sum_Ico_succ_top h1, add_assoc, pl i h1 h4]
  have p1 : (z m).place g0 (checkReq d r m) 1 = 4 := by simp [Dealt.place, n0]
  have p2 := nx 1 (by omega) (by omega); have p3 := nx 2 (by omega) (by omega)
  have p4 := nx 3 (by omega) (by omega); have p5 := nx 4 (by omega) (by omega)
  have fl : (flags m).length = 4 := rfl
  refine ⟨by rw [n0, p5, p4, p3, p2, p1, checkReq]; simp only [List.length_append, fl]; omega, fun i hi ne => ?_⟩
  have e : piece d r m i = shown d r i m := if_neg (by omega)
  have len := pl i (by omega) (by omega)
  rw [if_pos ((flags_iff A hm (by omega) (by omega)).2 (by omega))] at len
  rw [shownIn, len, ← e]
  rcases hi with rfl | rfl | rfl
  · rw [p1, checkReq, List.append_assoc, List.append_assoc, ← List.append_assoc]; exact cut_append _ _ _ fl rfl
  · rw [p2, p1, checkReq, List.append_assoc (_ ++ _), ← List.append_assoc, ← List.append_assoc (flags m)]
    exact cut_append _ _ _ (by rw [List.length_append, fl]) rfl
  · rw [p3, p2, p1, checkReq, ← List.append_assoc, ← List.append_assoc]
    exact cut_append _ _ _ (by simp only [List.length_append, fl]; omega) rfl
theorem verdicts0 (hg : g0.Ok) (A : All d z r) {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) {i : ℕ} (h1 : 1 ≤ i) (h4 : i ≤ 4) :
    if i = m ∨ i = 4 then (z m).verdicts (Q (zeros 64)) g0 (checkReq d r m) i = .missing else
      ∃ v k, v ≠ [] ∧ (z m).verdicts (Q (zeros 64)) g0 (checkReq d r m) i = .good v k (zeros 128) (hd i) := by
  split <;> rename_i c
  · exact if_neg fun f => (flags_iff A hm h1 h4).1 f c
  have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have M := A i hi
  obtain ⟨c1, c2, c3, c4, -, c6, c7, -⟩ := closed A hm
  obtain ⟨k1, k2, -⟩ := M.keys m (mem_rest.2 ⟨hm, by omega⟩)
  have := passes (Q (zeros 64)) g0 (joined0 i) _ _ _ _ _ _ hg fits0 (mem_upto.2 ⟨h1, h4⟩) M.deal _ M.of (z m)
  simp only [c4, show (joined0 i).me = i from rfl, show (joined0 i).sid = zeros 64 from rfl, k1, k2, header_Q, M.cms] at this
  refine ⟨_, _, fun e => absurd (congrArg List.length e) (by rw [pointsAt, blend_length, M.rows]; exact Nat.succ_ne_zero _),
    (if_pos ((flags_iff A hm h1 h4).2 c)).trans ((congrArg _ ((places A hm).2 i hi (by omega))).trans (this (mem_upto.2 ⟨by omega, by
      rw [n0]; omega⟩) c3 c2 (zeros_len _) M.size ⟨(c7 _ (by omega)).trans (dig_Q0 ..).symm, verify_Q ?_⟩ ?_ rfl))⟩
  · rw [List.length_drop, cut_length]; omega
  · rw [c6]; exact cut_zeros (by omega)

/-- What the later steps need of a session: the group, the shape, the name, and that the other honest parties are heard. -/
def Fine (me : ℕ) (x : Session) : Prop := x.group = g0.mark ∧ x.shape = one ∧ x.sid = zeros 64 ∧ x.links.me = me ∧
  x.terms = ⟨0, 0, []⟩ ∧ ∀ j < 3, j + 1 ≠ me → x.links.heard[j]! = true
/-- The holdings from the dealers 1 and 2. -/
def Kept (h : Holdings) : Prop := ∀ i < 2, h.points[i]! ≠ [] ∧ h.digests[i]! = zeros 128 ∧ h.headers[i]! = hd (i + 1)
theorem checks (hw : Wide) (hg : GroupIs grp g0) (A : All d z r) (hl : l ≠ 3) (b : Base (strings r) s)
    (G : ∀ j : Fin 4, j ≠ 3 → Sent' d r (j.val + 1) (s.notes κ0 j)) (hx : X s l = .dealt (z (l.val + 1))) :
    ∃ s', Leads grp s s' ∧ Base (strings r) s' ∧ ((∃ x, X s' l = .checked x ∧ Fine (l.val + 1) x.session ∧ Kept x.held) ∧
      Sent' d r (l.val + 1) (s'.notes κ0 l)) ∧ Aside l s s' := by
  have hm := among hl
  set m := l.val + 1
  obtain ⟨c1, c2, c3, c4, c5, -, -, c8, c9, c10⟩ := closed A hm
  have V := fun i => verdicts0 hg.ok A hm (i := i)
  obtain ⟨req, hv⟩ := slice_of hw (checkReq d r m) (by
    have := fun i h1 h4 => piece_length A hm (i := i) h1 h4
    have bd : ∀ i, 1 ≤ i → i ≤ 4 → (piece d r m i).length ≤ 2 ^ 30 := fun i h1 h4 => by
      rw [this i h1 h4, c2]
      have := shownLen_le hg.ok fits0 i (z m).session.links.me
      split <;> omega
    have := bd 1; have := bd 2; have := bd 3; have := bd 4
    have fl : (flags m).length = 4 := rfl
    simp only [checkReq, List.length_append, fl]; omega)
  have sid : (Local.dealt (z m)).sid = zeros 64 := c3
  have ck : (z m).check (Q (zeros 64)) g0 (checkReq d r m) = .ok ((z m).settle g0 ((z m).verdicts (Q (zeros 64)) g0 (checkReq d r m))) := by
    rw [Dealt.check, show (z m).session.on g0 = .ok () from if_pos c1]
    exact if_neg (not_or.2 ⟨not_not.2 (flagged _ _), fun h => h (places A hm).1⟩)
  obtain ⟨r', s', a1, a2, a3, a4, a5, -⟩ := advance hw hg (spread r) b hl (c := .check req) trivial nofun nofun hx
    (y := .checked ((z m).settle g0 ((z m).verdicts (Q (zeros 64)) g0 (checkReq d r m))).1)
    (r := some (.ok ((z m).settle g0 ((z m).verdicts (Q (zeros 64)) g0 (checkReq d r m))).2))
    (by simp only [Ask.call, step, hv, sid, ck, next])
    (fun i hi ne => by
      have hi : i ≠ 3 := fun e => hi (Finset.mem_singleton.2 e)
      have im : i.val + 1 ≠ m := fun e => by
        have := V (i.val + 1) (by omega) i.isLt
        rw [if_pos (.inl e)] at this; exact ne (by rw [hv, sid]; exact this)
      obtain ⟨k, k0, k1, k2, k3⟩ := G i hi m
      refine ⟨k, k0, c3.trans k1.symm, by rw [hv, k2]; exact (places A hm).2 _ (among hi) im, ?_⟩
      rw [k3, ((A _ (among hi)).keys m (mem_rest.2 ⟨hm, im.symm⟩)).1]; rfl)
    (by
      simp only [noteAfter, Notes.after, Notes.add, List.append_subset, hv, sid]
      refine ⟨fun e he => ?_, b.fine l⟩
      obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
      obtain ⟨h1, h4⟩ := mem_upto.1 hi
      have := V i h1 h4
      split at this
      · rw [this] at he; cases he
      obtain ⟨v, k, -, e'⟩ := this
      have hi : i = 1 ∨ i = 2 ∨ i = 3 := by rw [n0] at h4; omega
      rw [e', (places A hm).2 i hi (by omega), c3, shown, shownTo, List.take_append_of_le_length (by
        have := ((A i hi).size); rw [List.length_take]; simp only [joined0, bodyAt, cmsAt] at this ⊢; omega), List.take_take,
        min_eq_left (by simp only [joined0, bodyAt, cmsAt]; omega)] at he
      rcases List.mem_pair.1 he with rfl | rfl
      · exact head_mem hi
      · simp [strings])
    (b.calm l)
  refine ⟨s', .one a1, a2, ⟨⟨_, a3, ⟨c1, c2, c3, c4, c5, fun j hj ne => ?_⟩, fun i hi => ?_⟩, a4 ▸ G l hl⟩, a5⟩
  · have := V (j + 1) (by omega) (by omega)
    rw [if_neg (by omega)] at this
    obtain ⟨v, k, -, e⟩ := this
    simp only [Dealt.settle, withGood_get (g := g0) _ _ _ (show j < g0.n by rw [n0]; omega), e]
  · have := V (i + 1) (by omega) (by omega)
    simp only [Dealt.settle, withGood_get (g := g0) _ _ _ (show i < g0.n by rw [n0]; omega)]
    split at this
    · obtain e : i = m - 1 := by omega
      rw [this, e]; exact ⟨c8, c9, c10.trans (by rw [Nat.sub_add_cancel (by omega)])⟩
    · obtain ⟨v, k, ne, e⟩ := this
      rw [e]; exact ⟨ne, rfl, rfl⟩

end Refine.RangeKeys.Witness
