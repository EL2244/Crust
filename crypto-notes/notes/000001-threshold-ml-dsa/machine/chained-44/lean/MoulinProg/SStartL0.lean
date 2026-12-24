import MoulinProg.SOpen
import MoulinProg.SAdm
/-! The task of a resharing at an old party. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
/-- The tests of the task. -/
def LeaveIs (c : Moulin.Com) (me d d' : Nat) (y : File) (l : Bytes) : Prop :=
  SetOk c l ∧ me ∈ Moulin.setOf l ∧ l.getD 64 0 = 0 ∧ l.getD 65 0 = 0 ∧ l.getD 66 0 = 0 ∧ d < d' ∧
    l.drop (68 + (Moulin.setOf l).length) = y.key.pk ++ encQ y.key.t
def leaveHead (w d d' : Nat) (y : File) (l : Bytes) : E2E.Head := ⟨.reshare, 0, d, toFin (Moulin.setOf l), d', some y.key, 0, w⟩
theorem taskOf_leave (me d d' : Nat) (c c' : Moulin.Com) (y : File) (l : Bytes) (w : Nat) : taskOf .leave me d d' c c' (some y) l w =
    if LeaveIs c me d d' y l then some (leaveHead w d d' y l, some y.name) else none := by
  by_cases e : LeaveIs c me d d' y l
  · rw [if_pos e]; exact if_pos e
  · rw [if_neg e]; exact if_neg e
theorem leave_ok (d d' : Num) {w : Nat} (wl : w < 2 ^ 512) {y : File} {l : Bytes} (hk : y.key.t.length = 1024) (hl : (Moulin.setOf l).length < 256) : TaskOk (leaveHead w d d' y l) :=
  ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, wl, d.isLt, d'.isLt, lt_of_eq_of_lt (List.length_map _) hl, fun k e => by cases e; exact hk⟩
theorem leave_and {p q : Prop} {i : Decidable p} {j : Decidable q} : @bit p i &&& @bit q j = bit (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]
theorem leave_zero {p : Prop} {i : Decidable p} : @bit p i = 0 ↔ ¬ p := bit_eq_zero

theorem leave_tail {o : Ops} {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d d' : Num} {i : Fin 128} {seed hedge : Bytes}
    {ek ek' : Nat → Bytes} {y : File} {x : Bytes × Bytes} {inp msg priv coins hd tk : Vec} {w : Nat} (wl : w < 2 ^ 512)
    (g : Given W d d' i .leave seed hedge ek ek' (some y) x inp.toList coins.toList) (c : LeaveIs (W d) i d d' y inp.toList) (bm : Bnd msg 256)
    (m0 : Has msg 0 (ek i)) (mk : (slice msg 1248 4384).toList = keyBytes y.key) (mr : ∀ j, j < (W d').N → Has msg (5644 + 11 + 1184 * j) (ek' j))
    (bv : Bnd priv 256) (hv : priv.toList = secretOf (Kem.keyGen seed).2 hedge ++ fileSec W (d, i) y) (sh : hd.size = 608) (bh : Bnd hd 256)
    (p1 : rd hd 1 = 3 ∧ rd hd 2 = i.val ∧ rd hd 3 = (W d).f ∧ rd hd 4 = (W d').f ∧ rd hd 5 = 0 ∧ rd hd 6 = 0 ∧ rd hd 7 = (Moulin.setOf inp.toList).length ∧
      rd hd 8 = (W d').N ∧ rd hd 9 = 1 ∧ rd hd 10 = (Moulin.setOf inp.toList ++ (List.range (W d').N).map (128 + ·)).idxOf i.val)
    (p2 : rd hd 11 = 0 ∧ rd hd 12 = 0) (p3 : Has hd 16 (Moulin.setOf inp.toList ++ (List.range (W d').N).map (128 + ·)))
    (p4 : Has hd 336 (Moulin.head W (Fin.ofNat _ d.val) ++ [i.val]))
    (tk1 : tk.toList = encTask (leaveHead w d d' y inp.toList) (some y.name)) (tk2 : tk.size ≤ 3392) {r : RAns K × SP}
    (hr : r = hello o (setup W h) (d, i) (leaveHead w d d' y inp.toList) (some y.name) (num (coins.toList.drop 64)) (yAt coins.toList 0)
      (Kem.keyGen seed).1 (Kem.keyGen seed).2 hedge (keyAt .leave ek ek') (some y)) :
    r.2.i = oldId i ∧ Opening W (setup W h) r.2 seed hedge (keyAt .leave ek ek') (some y) hd (slice msg 1248 4384) tk msg priv 0 5655 := by
  have hy := (g.hf y rfl).1
  obtain ⟨⟨s1, s2, s3, s4⟩, me, -, -, -, dd, -⟩ := c
  obtain ⟨f1, f2, f3, f4, _⟩ := h d
  obtain ⟨_, _, _, f4', _⟩ := h d'
  obtain ⟨g1, g2, g3⟩ := setup_f h d
  obtain ⟨g1', g2', -⟩ := setup_f h d'
  have lt : ∀ x ∈ Moulin.setOf inp.toList, x < 128 := fun x hx => Nat.lt_of_lt_of_le (s2 x hx) f4
  have ln : (toFin (Moulin.setOf inp.toList)).length = (Moulin.setOf inp.toList).length := List.length_map _
  have sl := sorted_len s1 s2
  have e1 : r.2.p = (d.val, i) := by rw [hr]; rfl
  have e2 : r.2.hd = leaveHead w d d' y inp.toList := by rw [hr]; rfl
  have e3 : r.2.name = some y.name := by rw [hr]; rfl
  have nw : decide ((leaveHead w d d' y inp.toList).kind = .reshare ∧ (d.val, i).1 = (leaveHead w d d' y inp.toList).newDesc) = false :=
    decide_eq_false fun z => Nat.ne_of_lt dd z.2
  have e4 : r.2.i = oldId i := by rw [hr]; simp only [hello, nw]; rfl
  have e5 : r.2.i ∈ ((setup W h).par r.2.hd).S → r.2.share = y.share := fun m => by
    rw [e4, e2] at m; rw [hr]; simp only [hello, nw]; exact if_pos m
  generalize r.2 = P at *
  have kr : P.hd.kind = .reshare := by rw [e2]; rfl
  have H : PA.HeadOk (setup W h) P.hd := by
    rw [e2]
    refine ⟨toFin_sorted s1 lt, fun j hj => g2 ▸ s2 _ ((mem_toFin lt).1 hj), ?_, nofun, nofun, fun _ => Nat.ne_of_lt dd⟩
    show ((setup W h).com d).T ≤ (toFin (Moulin.setOf inp.toList)).length; omega
  have ok : TaskOk P.hd := e2 ▸ leave_ok d d' wl hy.key (by omega)
  have ad := adm_of h e1 g.hi H ok (.inr (.inl ⟨kr, by rw [e2]; rfl, by rw [e2]; exact (mem_toFin lt).2 me, e4⟩))
    (fun _ => ⟨by rw [e3]; rfl, by rw [e2]; rfl⟩) (fun e => by rw [kr] at e; cases e) fun _ m => e5 m ▸ hy.share
  have eS : ((setup W h).par P.hd).S = (toFin (Moulin.setOf inp.toList)).map oldId := by rw [e2]; rfl
  have eN : ((setup W h).par P.hd).N = ((setup W h).com d').parties.map newId := by rw [e2]; rfl
  have mS : P.i ∈ ((setup W h).par P.hd).S := by rw [eS, e4]; exact mem_old.2 ((mem_toFin lt).2 me)
  have kp : keyPlaces ((setup W h).par P.hd) P.i = ((setup W h).par P.hd).N := by
    unfold keyPlaces; rw [show ((setup W h).par P.hd).kind = .reshare from kr]; exact if_pos mS
  have q1 : ((setup W h).par P.hd).places.map (·.val) = Moulin.setOf inp.toList ++ (List.range (W d').N).map (128 + ·) := by
    rw [places_val, if_pos kr, e2, ← g2']; exact congrArg (· ++ _) (toFin_val lt)
  have lS := length_S (setup W h) P.hd
  have kl := (keyBytes_bytes y.key).2.1 hy.key
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := p1
  refine ⟨e4, ad, ⟨ad.me, sh, bh, ⟨by rw [a1, e2]; rfl, by rw [a2, e4]; rfl, by rw [a3, ← g1, e2]; rfl, by rw [a4, ← g1', e2]; rfl, by rw [a5, e2]; rfl,
    by rw [a6, e2]; rfl, by rw [a7, eS, List.length_map, ln], by rw [a8, lS.2, if_pos kr, ← g2', e2]; rfl, by rw [a10, idxOf_val, q1, e4]; rfl⟩, q1.symm ▸ p3⟩,
    ⟨a9, p2⟩, by rw [e1]; exact p4, ⟨by rw [← length_toList', mk, kl], bm.slice, fun k e => by rw [e2] at e; cases e; exact mk⟩,
    ⟨by rw [e2, e3]; exact tk1, tk2, Pf.bnd_of_bytes tk1 (encTask_bytes (e2 ▸ ok) _)⟩, ⟨g.hs, g.hh⟩,
    ⟨bm, g.he ▸ m0, by decide, by decide, fun j hj => ?_⟩, ⟨bv, some y, by rw [e1]; exact hv, .inl rfl⟩,
    fun z e => by cases e; rw [e1]; exact hy, fun j hj ne nk => ⟨rfl, ?_⟩, fun _ _ => rfl⟩
  · rw [kp, eN] at hj
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
    have lj : j'.val < (W d').N := by rw [← g2']; simpa [Cmt.parties] using hj'
    have v : (newId j').val = 128 + j'.val := rfl
    have ka : keyAt .leave ek ek' (newId j') = ek' j'.val := by
      rw [keyAt, if_neg fun z => z.2 rfl, v, show (128 + j'.val) % 128 = j'.val by omega]
    rw [ka, ekOff, v, if_pos (by omega), Nat.add_sub_cancel_left]
    exact ⟨(g.h2 _ lj).1, mr _ lj⟩
  · rw [kp] at nk
    have := (List.mem_append.1 hj).resolve_right nk
    rw [eS] at this
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 this
    exact ⟨a, rfl, by rw [e1, show (d.val, i).1 = d.val from rfl, comAt_val]; exact s2 _ ((mem_toFin lt).1 ha),
      by rw [e1]; exact fun e => ne (by rw [e, e4])⟩
end Threshold.JPf
