import MoulinProg.SOpen
import MoulinProg.SAdm
/-! The task of a batch. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
namespace Bat

theorem band {p q : Prop} [Decidable p] [Decidable q] : bit p &&& bit q = bit (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [bit, *]
theorem and_one_bit {p : Prop} [Decidable p] : bit p &&& 1 = bit p := by by_cases p <;> simp [bit, *]
/-- The tests of a batch task. -/
def BatchIs (c : Moulin.Com) (me : Nat) (l : Bytes) : Prop :=
  SetOk c l ∧ me ∈ setOf l ∧ l.drop (68 + (setOf l).length) = [] ∧ l.getD 64 0 = 32 ∧
    1 ≤ l.getD 65 0 ∧ 2 * (c.f + l.getD 65 0 - 1) + 1 ≤ (setOf l).length ∧ c.least ≤ l.getD 66 0 ∧ l.getD 66 0 ≤ (setOf l).length
def batchHead (d : Nat) (y : File) (l : Bytes) : E2E.Head :=
  ⟨.batch, l.getD 64 0, d, toFin (setOf l), d, some y.key, l.getD 65 0, l.getD 66 0⟩
theorem taskOf_batch (me d d' : Nat) (c c' : Moulin.Com) (y : File) (l : Bytes) (w : Nat) : taskOf .batch me d d' c c' (some y) l w =
    if BatchIs c me l then some (batchHead d y l, some y.name) else none := by
  by_cases e : BatchIs c me l
  · rw [if_pos e]; exact if_pos e
  · rw [if_neg e]; exact if_neg e

theorem BatchIs.task {c : Moulin.Com} {me : Nat} {l : Bytes} (b : BatchIs c me l) (bl : IsBytes l) (d : Num) {y : File} (hy : y.key.t.length = 2048) :
    TaskOk (batchHead d y l) := by
  have by' : ∀ n, l.getD n 0 < 256 := fun n => by rw [← rd_toArray]; exact Bnd.toArray (by decide) bl n
  exact ⟨by' _, by' _, by' _, d.isLt, d.isLt, lt_of_eq_of_lt (List.length_map _) (b.1.2.2.2 ▸ by' _), fun k e => by cases e; exact hy⟩
/-- The process of an admitted batch. -/
theorem batch_opening {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d : Num} {i : Fin 128} {y : File} {l : Bytes} (bl : IsBytes l) (hi : i.val < (W d).N)
    (hy : FileOk W (d, i) y) (c : BatchIs (W d) i l) {P : SP} (hp : P.p = (d.val, i)) (ht : P.hd = batchHead d y l) (hn : P.name = some y.name)
    (he : P.i = oldId i) (hs : P.i ∈ ((setup W h).par P.hd).S → P.share = y.share) :
    Adm W (setup W h) P ∧ ((setup W h).par P.hd).places.map (·.val) = setOf l ∧ ((setup W h).par P.hd).f = (W d).f ∧
    ((setup W h).par P.hd).f' = (W d).f ∧ ((setup W h).par P.hd).S.length = l.getD 66 0 ∧
    ((setup W h).par P.hd).N.length = l.getD 67 0 - ((setup W h).par P.hd).S.length ∧
    ∀ j ∈ ((setup W h).par P.hd).places, j ≠ P.i → ∃ j' : Fin 128, j = oldId j' ∧ j'.val < (W d).N ∧ j' ≠ i := by
  have tko := c.task bl d hy.key
  obtain ⟨⟨s1, s2, s3, s4⟩, me, _, k, c1, c2, c3, c4⟩ := c
  obtain ⟨f1, f2, f3, f4, _⟩ := h d
  unfold Com.least at s3 c3 f3
  obtain ⟨g1, g2, g3⟩ := setup_f h d
  have g4 := setup_t h d
  have kp : l.getD 65 0 ≠ 0 := by omega
  have lt : ∀ x ∈ setOf l, x < 128 := fun x hx => Nat.lt_of_lt_of_le (s2 x hx) f4
  have ln : (toFin (setOf l)).length = (setOf l).length := List.length_map _
  have sl := sorted_len s1 s2
  have eW : (batchHead d y l).W.length = l.getD 66 0 := by
    rw [show (batchHead d y l).W = (toFin (setOf l)).take (l.getD 66 0) from if_pos ⟨rfl, kp⟩, List.length_take]; omega
  have H : PA.HeadOk (setup W h) P.hd := by
    rw [ht]
    refine ⟨toFin_sorted s1 lt, fun j hj => g2 ▸ s2 _ ((mem_toFin lt).1 hj), ?_, nofun, fun _ => ⟨k, kp, fun _ => ?_⟩, nofun⟩
    · exact ⟨show ((setup W h).com d).T ≤ (toFin (setOf l)).length by omega, show ((setup W h).com d).t ≤ (toFin (setOf l)).length by omega,
        fun _ => show ((setup W h).com d).T ≤ (batchHead d y l).W.length ∧ ((setup W h).com d).t ≤ (batchHead d y l).W.length by omega⟩
    · show 1 ≤ l.getD 65 0 ∧ 2 * (((setup W h).com d).f + l.getD 65 0 - 1) + 1 ≤ (toFin (setOf l)).length ∧ ((setup W h).com d).T ≤ l.getD 66 0 ∧
        l.getD 66 0 ≤ (toFin (setOf l)).length
      omega
  have nr : P.hd.kind ≠ .reshare := by rw [ht]; exact nofun
  have pl := PA.places_old (setup W h) nr
  have lS := length_S (setup W h) P.hd
  have lW : P.hd.W.length = l.getD 66 0 := ht ▸ eW
  refine ⟨adm_of h hp hi H ?_ (.inl ⟨nr, by rw [ht]; rfl, by rw [ht]; rfl, by rw [ht]; exact (mem_toFin lt).2 me, he⟩)
    (fun _ => ⟨by rw [hn]; rfl, by rw [ht]; rfl⟩) (fun e => by rw [ht] at e; cases e) fun _ m => hs m ▸ hy.share, ?_, ?_, ?_, lS.1.trans lW, ?_, fun j hj ne => ?_⟩
  · rw [ht]; exact tko
  · rw [places_val, if_neg nr, List.append_nil, ht]; exact toFin_val lt
  · rw [ht]; exact g1
  · rw [ht]; exact g1
  · rw [lS.2, if_neg nr, lS.1, ← s4, ← ln, ht]; rfl
  · rw [pl, ht] at hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
    exact ⟨a, rfl, s2 _ ((mem_toFin lt).1 ha), fun e => ne (by rw [e, he])⟩

theorem batch_tail {o : Ops} {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d d' : Num} {i : Fin 128} {seed hedge : Bytes}
    {ek ek' : Nat → Bytes} {y : File} {x : Bytes × Bytes} {inp msg priv coins hd tk : Vec}
    (g : Given W d d' i .batch seed hedge ek ek' (some y) x inp.toList coins.toList) (c : BatchIs (W d) i inp.toList) (bm : Bnd msg 256)
    (m0 : Has msg 0 (ek i)) (mk : (slice msg 1632 8736).toList = keyBytes y.key) (bv : Bnd priv 256)
    (hv : priv.toList = secretOf (Kem.keyGen seed).2 hedge ++ fileSec W (d, i) y) (sh : hd.size = 608) (bh : Bnd hd 256)
    (p1 : rd hd 1 = 4 ∧ rd hd 2 = i.val ∧ rd hd 3 = (W d).f ∧ rd hd 4 = (W d).f ∧ rd hd 5 = rd inp 64 ∧ rd hd 6 = rd inp 65 ∧
      rd hd 7 = rd inp 66 ∧ rd hd 8 = rd inp 67 - rd inp 66 ∧
      rd hd 9 = 1 ∧ rd hd 10 = (setOf inp.toList).idxOf i.val)
    (p2 : rd hd 11 = 0 ∧ rd hd 12 = 0) (p3 : Has hd 16 (setOf inp.toList)) (p4 : Has hd 336 (Moulin.head W (Fin.ofNat _ d.val) ++ [i.val]))
    (tk1 : tk.toList = encTask (batchHead d y inp.toList) (some y.name)) (tk2 : tk.size ≤ 6464) {r : RAns K × SP}
    (hr : r = hello o (setup W h) (d, i) (batchHead d y inp.toList) (some y.name) (num (coins.toList.drop 64)) (yAt coins.toList 0)
      (Kem.keyGen seed).1 (Kem.keyGen seed).2 hedge (keyAt .batch ek ek') (some y)) :
    r.2.i = oldId i ∧ Opening W (setup W h) r.2 seed hedge (keyAt .batch ek ek') (some y) hd (slice msg 1632 8736) tk msg priv 0 0 := by
  have hy := (g.hf y rfl).1
  have gd : ∀ n, inp.toList.getD n 0 = rd inp n := fun _ => getD_toList
  have e1 : r.2.p = (d.val, i) := by rw [hr]; rfl
  have e2 : r.2.hd = batchHead d y inp.toList := by rw [hr]; rfl
  have e3 : r.2.name = some y.name := by rw [hr]; rfl
  have nw : decide ((batchHead d y inp.toList).kind = .reshare ∧ (d.val, i).1 = (batchHead d y inp.toList).newDesc) = false :=
    decide_eq_false fun z => nomatch z.1
  have e4 : r.2.i = oldId i := by rw [hr]; simp only [hello, nw]; rfl
  have e5 : r.2.i ∈ ((setup W h).par r.2.hd).S → r.2.share = y.share := fun m => by
    rw [e4, e2] at m; rw [hr]; simp only [hello, nw]; exact if_pos m
  obtain ⟨ad, q1, q2, q3, q4, q5, q6⟩ := batch_opening h g.bi g.hi hy c e1 e2 e3 e4 e5
  have kp : keyPlaces ((setup W h).par r.2.hd) r.2.i = [] := by rw [e2]; rfl
  have kl := (keyBytes_bytes y.key).2.1 hy.key
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := p1
  rw [gd] at q4
  rw [q4, gd] at q5
  refine ⟨e4, ad, ⟨ad.me, sh, bh, ⟨?_, by rw [a2, e4]; rfl, a3.trans q2.symm, a4.trans q3.symm, by rw [a5, e2, ← gd]; rfl, by rw [a6, e2, ← gd]; rfl,
    a7.trans q4.symm, a8.trans q5.symm, by rw [a10, idxOf_val, q1, e4]; rfl⟩, q1.symm ▸ p3⟩, ⟨a9, p2⟩, by rw [e1]; exact p4,
    ⟨by rw [← length_toList', mk, kl], bm.slice, fun k e => by rw [e2] at e; cases e; exact mk⟩,
    ⟨by rw [e2, e3]; exact tk1, tk2, Pf.bnd_of_bytes tk1 (encTask_bytes (e2 ▸ ad.task) _)⟩, ⟨g.hs, g.hh⟩,
    ⟨bm, g.he ▸ m0, by decide, by decide, by rw [kp]; exact nofun⟩, ⟨bv, some y, by rw [e1]; exact hv, .inl rfl⟩,
    fun z e => by cases e; rw [e1]; exact hy, fun j hj ne _ => ⟨rfl, ?_⟩, fun _ _ => rfl⟩
  · rw [a1, e2]
    show _ = if inp.toList.getD 65 0 = 0 then 2 else 4
    have := c.2.2.2.2.1
    rw [if_neg (by omega)]
  · obtain ⟨j', b1, b2, b3⟩ := q6 j hj ne
    exact ⟨j', b1, by rw [e1, show (d.val, i).1 = d.val from rfl, comAt_val]; exact b2, by rw [e1]; exact b3⟩

end Bat
end Threshold.JPf
