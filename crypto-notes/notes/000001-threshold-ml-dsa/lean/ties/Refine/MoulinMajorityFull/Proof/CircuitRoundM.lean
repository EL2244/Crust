import Refine.MoulinMajorityFull.Proof.CircuitCalls
import Refine.MoulinMajorityFull.Proof.CircuitRound
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Prog
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Program
variable {pts : Bool → ℕ → Fp} {ys : Ys} {m m' : Prog} {n : ℕ}

def missing : ℕ := 2 ^ 32 - 1
def joined (m : Prog) : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) × Prog
  | x :: _ :: l, b =>
    let s := m.sum [(x.1, 1), (b, 1)]
    let r := s.2.joined l (b + joinSize l)
    ((s.1, if l = [] then missing else b + 1) :: r.1, r.2)
  | l, _ => (l, m)
def joinedAll (m : Prog) : List (List (ℕ × ℕ)) → ℕ → List (List (ℕ × ℕ)) × Prog
  | [], _ => ([], m)
  | l :: L, b => let s := m.joined l b; let r := s.2.joinedAll L (b + (facs l).length); (s.1 :: r.1, r.2)
def multiply (m : Prog) (z : List (ℕ × ℕ)) : ℕ × Prog :=
  let x := m.list (z.map (·.1)); let y := x.2.list (z.map (·.2)); (m.wires, (y.2.times x.1 y.1).2)
def round (m : Prog) (L : List (List (ℕ × ℕ))) : List (List (ℕ × ℕ)) × Prog :=
  let z := L.flatMap facs
  if z = [] then (L, m) else (m.multiply z).2.joinedAll L (m.multiply z).1

theorem joined_adds : ∀ (l : List (ℕ × ℕ)) {m : Prog} (_ : m.Fine pts) (b : ℕ), Adds pts m (m.joined l b).2 (l.length / 2)
  | [], _, h, _ => h.adds _
  | [_], _, h, _ => h.adds _
  | x :: _ :: l, m, h, b => by
    have a := sum_adds h [(x.1, 1), (b, 1)]
    exact (a.trans (joined_adds l a.fine _)).mono (by simp only [List.length_cons]; omega)
theorem joined_length : ∀ (l : List (ℕ × ℕ)) (m : Prog) (b : ℕ), (m.joined l b).1.length = (l.length + 1) / 2
  | [], _, _ => rfl
  | [_], _, _ => by simp [joined]
  | _ :: _ :: l, _, _ => by simp only [joined, List.length_cons, joined_length l]; omega
theorem joined_seg : ∀ (l : List (ℕ × ℕ)) {m : Prog} (_ : m.Fine pts) {b : ℕ} {k r : List (Fp × Fp)} (_ : m.SegAt ys l k)
    (_ : ∀ i < (facs l).length, b + i < m.wires ∧ m.val ys (b + i) = (r.getD i 0).2),
    (m.joined l b).2.SegAt ys (m.joined l b).1 (joinV k r)
  | [], _, _, _, _, _, h, _ => by rw [show _ = [] from h]; rfl
  | [_], _, _, _, _, _, ⟨x, _, e, a, c, h⟩, _ => by
    subst e; obtain rfl : _ = [] := h; exact ⟨x, [], rfl, a, c, rfl⟩
  | x :: _ :: l, m, f, b, _, r, ⟨u, _, e, a, _, _, k, e', _, _, h⟩, p => by
    subst e e'
    have s := sum_adds f [(x.1, 1), (b, 1)]
    have t := joined_adds l s.fine (b + joinSize l)
    have v := (sum_val m [(x.1, 1), (b, 1)]).grows t.grows
    have j : joinSize k = joinSize l := by simp only [joinSize, ← List.length_eq_zero_iff, h.length]
    rw [facs_cons] at p
    have p0 := p 0 (by unfold joinSize; split <;> omega)
    refine ⟨_, _, rfl, ⟨v.1, (v.2 ys).trans (by simpa [a.2] using p0.2)⟩, fun c => ?_, ?_⟩
    · have c : l ≠ [] := by rintro rfl; exact c rfl
      have p1 := p 1 (by simp [joinSize, c]; omega)
      have g := s.grows.trans t.grows
      dsimp only
      rw [if_neg c, j, joinSize, if_neg c]
      exact ⟨p1.1.trans_le g.wires.1, ((g.old _ p1.1).2 ys).trans (p1.2.trans (by simp))⟩
    · refine joined_seg l s.fine (h.grows s.grows) fun i hi => ?_
      have q := p (joinSize l + i) (by omega)
      rw [← add_assoc] at q
      exact ⟨q.1.trans_le s.grows.wires.1, ((s.grows.old _ q.1).2 ys).trans (q.2.trans (by simp [j]))⟩
theorem joinedAll_adds : ∀ (L : List (List (ℕ × ℕ))) {m : Prog} (_ : m.Fine pts) (b : ℕ),
    Adds pts m (m.joinedAll L b).2 (L.map (·.length / 2)).sum
  | [], _, h, _ => h.adds _
  | l :: L, _, h, b => by
    have a := joined_adds l h b
    exact a.trans (joinedAll_adds L a.fine _)
theorem joinedAll_length : ∀ (L : List (List (ℕ × ℕ))) (m : Prog) (b : ℕ),
    (m.joinedAll L b).1.map (·.length) = L.map fun l => (l.length + 1) / 2
  | [], _, _ => rfl
  | l :: L, _, _ => by simp only [joinedAll, List.map_cons, joined_length, joinedAll_length L]
def SegsAt (m : Prog) (ys : Ys) (L : List (List (ℕ × ℕ))) (K : List (List (Fp × Fp))) : Prop := List.Forall₂ (m.SegAt ys) L K
def SegsFree (m : Prog) (L : List (List (ℕ × ℕ))) : Prop := ∀ l ∈ L, m.SegFree l
theorem SegsAt.grows {L K} (h : m.SegsAt ys L K) (g : m.Grows m' n) : m'.SegsAt ys L K := h.imp fun _ _ h => h.grows g
theorem SegsFree.grows {L} (h : m.SegsFree L) (g : m.Grows m' n) : m'.SegsFree L := fun l hl => (h l hl).grows g
theorem SegsAt.land {L K} (h : m.SegsAt ys L K) (s : List Fp) : (m.land s).SegsAt ys L K ∧ (m.land s).SegsFree L := by
  refine ⟨h.imp fun _ _ h => (h.land s).1, ?_⟩
  induction h with
  | nil => exact fun _ h => nomatch h
  | cons a _ ih => exact List.forall_mem_cons.2 ⟨(a.land s).2, ih⟩
theorem SegsAt.facs {L K} (h : m.SegsAt ys L K) : (L.flatMap MoulinMajority.facs).map (fun z => (m.val ys z.1, m.val ys z.2)) = K.flatMap MoulinMajority.facs := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.flatMap_cons, List.map_append, a.facs, ih, List.flatMap_cons]
theorem joinedAll_seg : ∀ (L : List (List (ℕ × ℕ))) {m : Prog} (_ : m.Fine pts) {b : ℕ} {K} {r : List (Fp × Fp)} (_ : m.SegsAt ys L K)
    (_ : ∀ i < (L.flatMap facs).length, b + i < m.wires ∧ m.val ys (b + i) = (r.getD i 0).2),
    (m.joinedAll L b).2.SegsAt ys (m.joinedAll L b).1 (roundAll K r)
  | [], _, _, _, _, _, .nil, _ => .nil
  | l :: L, m, f, b, k :: _, r, .cons h H, p => by
    have s := joined_adds l f b
    have e : (facs k).length = (facs l).length := by rw [facs_length, facs_length, h.length]
    rw [List.flatMap_cons, List.length_append] at p
    refine .cons ((joined_seg l f h fun i hi => ?_).grows (joinedAll_adds L s.fine _).grows)
      (joinedAll_seg L s.fine (SegsAt.grows H s.grows) fun i hi => ?_)
    · have q := p i (by omega)
      exact ⟨q.1, q.2.trans (by simp [e, hi])⟩
    · have q := p ((facs l).length + i) (by omega)
      rw [← add_assoc] at q
      exact ⟨q.1.trans_le s.grows.wires.1, ((s.grows.old _ q.1).2 ys).trans (q.2.trans (by simp [e]))⟩
theorem joinAll_none : ∀ (K : List (List (Fp × Fp))), K.flatMap facs = [] → roundAll K [] = K
  | [], _ => rfl
  | k :: K, h => by
    rw [List.flatMap_cons, List.append_eq_nil_iff] at h
    rw [roundAll, List.drop_nil, joinAll_none K h.2]
    match k, h.1 with
    | [], _ => rfl
    | [_], _ => rfl
    | _ :: _ :: _, h => simp [facs] at h
def roundSize (L : List (List (ℕ × ℕ))) : ℕ := (L.map fun l => joinCount l.length).sum
theorem roundSize_eq (L : List (List (ℕ × ℕ))) : (L.flatMap facs).length = roundSize L := by
  simp [roundSize, List.length_flatMap, facs_length]
def Takes (m m' : Prog) (n : ℕ) : Prop := m'.taken false = m.taken false + n ∧ m'.taken true = m.taken true ∧ m'.count = m.count + n ∧
  m'.products = m.products + n
def Spare (m : Prog) (n : ℕ) : Prop := m.count + n < 2 ^ 31 ∧ m.products + n < 2 ^ 32
theorem Quiet.products (q : m.Quiet m') : m'.products = m.products := by rw [Prog.products, q.1, Prog.products]
theorem Spare.quiet (h : m.Spare n) (q : m.Quiet m') : m'.Spare n := by rwa [Spare, q.count, q.products]
theorem Spare.mono {k : ℕ} (h : m.Spare n) (e : k ≤ n) : m.Spare k := ⟨by have := h.1; omega, by have := h.2; omega⟩
theorem Takes.before {m'' : Prog} (h : m'.Takes m'' n) (q : m.Quiet m') : m.Takes m'' n := by
  rwa [Takes, q.2, q.count, q.products] at h
theorem Takes.after {m'' : Prog} (h : m.Takes m' n) (q : m'.Quiet m'') : m.Takes m'' n := by
  rwa [Takes, q.2, q.count, q.products]
theorem Spare.after {k : ℕ} (h : m.Spare (n + k)) (t : m.Takes m' n) : m'.Spare k := by
  rwa [Spare, t.2.2.1, t.2.2.2, add_assoc, add_assoc]
theorem times_takes (m : Prog) (x y : Wv) : m.Takes (m.times x y).2 x.len := by
  by_cases e : x.len = 0 <;> simp [Takes, times, masked, take, showLess, unmasked, lanes, node, claim, count, products, Wv.run, e,
    Function.comp_def, Nat.div_self, Nat.pos_of_ne_zero]
theorem times_first (n : ℕ) (x y : ℕ → Fp) : (mulShared n x y).first = (List.range n).map fun i => product (x i, y i) := rfl
theorem times_base (m : Prog) (x y : Wv) : (m.times x y).1 = Wv.run m.wires x.len := rfl
theorem multiply_calls {z : List (ℕ × ℕ)} (f : m.Fine pts) (made : ∀ x ∈ z, x.1 < m.wires ∧ x.2 < m.wires) (t : m.PreTake false z.length) :
    m.Grows (m.multiply z).2 (4 * z.length) ∧ (m.multiply z).2.Fine pts ∧ m.Takes (m.multiply z).2 z.length ∧ ∀ ys,
      let c := (z.map fun x => (m.val ys x.1, m.val ys x.2)).map product
      Boards pts ys m (m.multiply z).2 c ∧ ∀ i < z.length, (m.multiply z).1 + i < (m.multiply z).2.wires ∧
        (m.multiply z).2.val ys ((m.multiply z).1 + i) = ((reply pts ys m c).getD i 0).2 := by
  have a1 := list_adds f (z.map (·.1))
  have a2 := list_adds a1.fine (z.map (·.2))
  have hx : (m.list (z.map (·.1))).2.Has _ z.length fun ys i => m.val ys (z.getD i 0).1 :=
    list_has (by simp) fun i hi => by simpa [Val, hi] using (made _ (List.getElem_mem hi)).1
  have hy : ((m.list (z.map (·.1))).2.list (z.map (·.2))).2.Has _ z.length fun ys i => m.val ys (z.getD i 0).2 :=
    list_has (by simp) fun i hi => by simpa [Val, hi, list] using (made _ (List.getElem_mem hi)).2
  obtain ⟨g3, f3, h3, s3⟩ := times_calls a2.fine (n := z.length) t (hx.grows a2.grows) hy
  have tk := times_takes ((m.list (z.map (·.1))).2.list (z.map (·.2))).2 (m.list (z.map (·.1))).1 ((m.list (z.map (·.1))).2.list (z.map (·.2))).1
  rw [hx.len] at tk
  refine ⟨((a1.grows.trans a2.grows).trans g3).mono (by simp; omega), f3, tk, fun ys => ⟨?_, fun i hi => ?_⟩⟩
  · have := ((a1.trans a2).boards f ys).trans (steps_one.1 (s3 ys)).2.1
    rw [List.nil_append, times_first] at this
    have e : (List.range z.length).map (fun i => product (m.val ys (z.getD i 0).1, m.val ys (z.getD i 0).2)) =
        (z.map fun x => (m.val ys x.1, m.val ys x.2)).map product :=
      List.ext_getElem (by simp) fun i h1 _ => by simp [show i < z.length by simpa using h1]
    exact e ▸ this
  · have q := h3.val i hi
    rw [times_base, get_run] at q
    refine ⟨q.1, (q.2 ys).trans ?_⟩
    rw [reply, masks_same (o := some false) (by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; rfl)]
    simp [below, hi, list, count]
theorem round_calls {L} {K : Ys → List (List (Fp × Fp))} (f : m.Fine pts) (h : ∀ ys, m.SegsAt ys L (K ys)) (w : m.SegsFree L)
    (t : m.PreTake false (roundSize L)) :
    m.Grows (m.round L).2 (4 * roundSize L + (L.map (·.length / 2)).sum) ∧ (m.round L).2.Fine pts ∧ m.Takes (m.round L).2 (roundSize L) ∧
    (m.round L).1.map (·.length) = L.map (fun l => (l.length + 1) / 2) ∧
    ∃ K' : Ys → List (List (Fp × Fp)), ∀ ys, (m.round L).2.SegsAt ys (m.round L).1 (K' ys) ∧
      ∀ n, Steps pts ys m (m.round L).2 ((K ys).map (mergeRounds (n + 1))) ((K' ys).map (mergeRounds n)) := by
  unfold round
  have hn := roundSize_eq L
  set z := L.flatMap facs with hz
  have val (ys) := (h ys).facs
  dsimp only
  split
  · next e =>
    have k0 (ys) : (K ys).flatMap facs = [] := by rw [← val, ← hz, e]; rfl
    refine ⟨.refl .., f, ⟨by rw [← hn, e]; rfl, rfl, by rw [← hn, e]; rfl, by rw [← hn, e]; rfl⟩, List.map_congr_left fun l hl => ?_, K, fun ys => ⟨h ys, fun n => ?_⟩⟩
    · have : facs l = [] := List.flatMap_eq_nil_iff.1 e l hl
      match l, this with
      | [], _ => rfl
      | [_], _ => simp
      | _ :: _ :: _, h => simp [facs] at h
    · have := Boards.rounds (L := K ys) (by rw [k0]; exact (f.adds 0).boards f ys) n
      rwa [k0, show reply pts ys m (List.map product []) = [] from rfl, joinAll_none _ (k0 ys)] at this
  · obtain ⟨g3, f3, tk, h3⟩ := multiply_calls (z := z) f (fun x hx => by
      obtain ⟨l, hl, hm⟩ := List.mem_flatMap.1 hx
      exact ⟨((w l hl).facs _ hm).1.1, ((w l hl).facs _ hm).2.1⟩) (hn ▸ t)
    rw [hn] at g3 tk
    have a4 := joinedAll_adds L f3 (m.multiply z).1
    have bd (ys) : Boards pts ys m ((m.multiply z).2.joinedAll L (m.multiply z).1).2 (((K ys).flatMap facs).map product) := by
      simpa only [List.append_nil, ← val] using (h3 ys).1.trans (a4.boards f3 ys)
    exact ⟨g3.trans a4.grows, a4.fine, tk.after a4.quiet, joinedAll_length .., _,
      fun ys => ⟨joinedAll_seg L f3 (SegsAt.grows (h ys) g3) (val ys ▸ (h3 ys).2), (bd ys).rounds⟩⟩
end Refine.MoulinMajorityFull.Prog
