import Refine.MoulinMajorityFull.Proof.CircuitRoundM
open Refine.MoulinMajorityFull Moulin
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Program
variable {α β : Type}

def setsOf (stage : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let part (a : ℕ) := (List.range 128).filter fun x => 0 < x ∧ x &&& a = x
  stage.flatMap fun s => (part s.1).product (part s.2)
def union (s : ℕ × ℕ) : ℕ := s.1 ||| s.2
def joinEnd (S : List (ℕ × ℕ)) (m p : ℕ → α) (x : ℕ) : α := (S.findIdx? fun s => union s = x).elim (m x) p
def Num.single (x : Num Fp) (s : ℕ) : Fp := if s = 0 then 1 else if s = 6 then x.pairs 19 else if s = 24 then x.pairs 20
  else if s = 96 then x.pairs 21 else x.bits (37 + s.log2)
def hotEnd (m : ℕ → Fp) (j : ℕ) : Fp := ∑ s ∈ range 128 with s &&& j = j, (-1 : Fp) ^ Nonce.pop (s ^^^ j) 7 • m s
def stage1 : List (ℕ × ℕ) := [(96, 24), (6, 1)]
def stage2 : List (ℕ × ℕ) := [(120, 7)]
def hotAfter (m : ℕ → Fp) : Program Fp (ℕ → Fp) := monomials stage2 m >>= fun m => pure (hotEnd m)
theorem hot_eq (x : Num Fp) : x.oneHot = (monomials stage1 x.single >>= monomials stage2) >>= fun m => pure (hotEnd m) := rfl
theorem join_eq (s : List (ℕ × ℕ)) (m : ℕ → Fp) : monomials s m = mulShared (setsOf s).length (fun i => m ((setsOf s).getD i 0).1)
    (fun i => m ((setsOf s).getD i 0).2) >>= fun p => pure (joinEnd (setsOf s) m p) := by
  unfold monomials joinEnd setsOf union; congr!
theorem join_facts (s : List (ℕ × ℕ)) (m : ℕ → Fp) : (monomials s m).Flies ∧
    (monomials s m).first = ((setsOf s).map fun z => (m z.1, m z.2)).map product ∧
    ∀ r, (monomials s m).next r = done (joinEnd (setsOf s) m fun i => (r.getD i 0).2) := by
  rw [join_eq]
  refine ⟨trivial, ?_, fun _ => rfl⟩
  refine (Prog.times_first ..).trans (List.ext_getElem (by simp) fun i h _ => ?_)
  simp [show i < (setsOf s).length by simpa using h]
def made0 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 6, 24, 96]
def made1 : List ℕ := made0 ++ (setsOf stage1).map union
def made2 : List ℕ := made1 ++ (setsOf stage2).map union
def Reads (D : List ℕ) (S : List (ℕ × ℕ)) : Prop :=
  (∀ z ∈ S, z.1 ∈ D ∧ z.2 ∈ D ∧ z.1 < 128 ∧ z.2 < 128 ∧ union z < 128 ∧ union z ≠ 0) ∧ (S.map union).Nodup
theorem reads1 : Reads made0 (setsOf stage1) ∧ (setsOf stage1).length = 12 := by
  unfold Reads; decide +kernel
theorem reads2 : Reads made1 (setsOf stage2) ∧ (setsOf stage2).length = 105 := by
  unfold Reads; decide +kernel
theorem made_all : ∀ x < 128, 0 < x → x ∈ made2 := by decide +kernel
theorem joinEnd_cases {S : List (ℕ × ℕ)} (x : ℕ) : (∃ i, ∃ h : i < S.length, union S[i] = x ∧ ∀ {α : Type} (m p : ℕ → α), joinEnd S m p x = p i) ∨
    x ∉ S.map union ∧ ∀ {α : Type} (m p : ℕ → α), joinEnd S m p x = m x := by
  unfold joinEnd
  cases e : S.findIdx? fun s => union s = x with
  | none => exact .inr ⟨by simpa using e, fun _ _ => rfl⟩
  | some i =>
    obtain ⟨h, a, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
    exact .inl ⟨i, h, by simpa using a, fun _ _ => rfl⟩

namespace Tie.Prog
variable {pts : Bool → ℕ → Fp} {ys : Ys} {m m' : Prog} {n : ℕ}
theorem _root_.Refine.MoulinMajorityFull.Prog.Steps.bind_all {l l' : List (Program Fp α)} (h : Prog.Steps pts ys m m' l l') (e : ∀ p ∈ l, p.Flies) (f : α → Program Fp β) :
    Prog.Steps pts ys m m' (l.map (· >>= f)) (l'.map (· >>= f)) := by
  have a : (l.map (· >>= f)).flatMap Program.first = l.flatMap Program.first := by
    rw [List.flatMap_map]; exact List.flatMap_congr fun p hp => ((e p hp).bind f).2.1
  refine ⟨fun p hp => ?_, a ▸ h.2.1, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ((e q hq).bind f).1.live
  · rw [a, h.2.2]
    generalize Prog.reply pts ys m _ = r
    clear a h
    induction l generalizing r with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨-, b, c⟩ := (e p (.head _)).bind f
      simp only [List.map_cons, nexts, b, c, ih fun q hq => e q (.tail _ hq)]
def _root_.Refine.MoulinMajorityFull.Prog.Sets (m : Prog) (w : ℕ → ℕ) (D : List ℕ) (s : Ys → ℕ → Fp) : Prop := (∀ ys, s ys 0 = 1) ∧ ∀ x ∈ D, m.Val (w x) (s · x)
def _root_.Refine.MoulinMajorityFull.Prog.SetsFree (m : Prog) (w : ℕ → ℕ) (D : List ℕ) : Prop := ∀ x ∈ D, m.wait (w x) = false
variable {w : ℕ → ℕ} {D : List ℕ} {s : Ys → ℕ → Fp}
theorem _root_.Refine.MoulinMajorityFull.Prog.Sets.grows (h : m.Sets w D s) (g : m.Grows m' n) : m'.Sets w D s := ⟨h.1, fun x hx => (h.2 x hx).grows g⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.SetsFree.grows (f : m.SetsFree w D) (h : m.Sets w D s) (g : m.Grows m' n) : m'.SetsFree w D :=
  fun x hx => (g.old _ (h.2 x hx).1).1.trans (f x hx)
theorem _root_.Refine.MoulinMajorityFull.Prog.Sets.land (h : m.Sets w D s) (v : List Fp) : (m.land v).Sets w D s ∧ (m.land v).SetsFree w D := ⟨h, fun _ _ => rfl⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Sets.congr {w' : ℕ → ℕ} (h : m.Sets w D s) (e : ∀ x ∈ D, w' x = w x) : m.Sets w' D s := ⟨h.1, fun x hx => e x hx ▸ h.2 x hx⟩
def _root_.Refine.MoulinMajorityFull.Prog.joinFacs (S : List (ℕ × ℕ)) (w : ℕ → ℕ) : List (ℕ × ℕ) := S.map fun z => (w z.1, w z.2)
theorem _root_.Refine.MoulinMajorityFull.Prog.Sets.after {S} {p : Ys → ℕ → Fp} {b : ℕ} (h : m.Sets w D s) (r : Reads D S) (v : ∀ i < S.length, m.Val (b + i) (p · i)) :
    m.Sets (joinEnd S w (b + ·)) (D ++ S.map union) fun ys => joinEnd S (s ys) (p ys) := by
  refine ⟨fun ys => ?_, fun x hx => ?_⟩
  · rcases joinEnd_cases (S := S) 0 with ⟨i, hi, e, -⟩ | ⟨-, e⟩
    · exact absurd e (r.1 _ (List.getElem_mem hi)).2.2.2.2.2
    · exact (e ..).trans (h.1 ys)
  · rcases joinEnd_cases (S := S) x with ⟨i, hi, -, e⟩ | ⟨a, e⟩ <;> simp only [e]
    · exact v i hi
    · exact h.2 x ((List.mem_append.1 hx).resolve_right a)
theorem _root_.Refine.MoulinMajorityFull.Prog.joins_calls {st} {w : ℕ → ℕ → ℕ} {s : ℕ → Ys → ℕ → Fp} (f : m.Fine pts) (h : ∀ c < 2, m.Sets (w c) D (s c))
    (r : Reads D (setsOf st)) (t : m.PreTake false (2 * (setsOf st).length)) :
    let q := m.multiply (Prog.joinFacs (setsOf st) (w 0) ++ Prog.joinFacs (setsOf st) (w 1))
    m.Grows q.2 (8 * (setsOf st).length) ∧ q.2.Fine pts ∧ m.Takes q.2 (2 * (setsOf st).length) ∧ ∃ s' : ℕ → Ys → ℕ → Fp,
      (∀ c < 2, q.2.Sets (joinEnd (setsOf st) (w c) (q.1 + (setsOf st).length * c + ·)) (D ++ (setsOf st).map union) (s' c)) ∧
      ∀ ys, Prog.Steps pts ys m q.2 [monomials st (s 0 ys), monomials st (s 1 ys)] [done (s' 0 ys), done (s' 1 ys)] := by
  intro q
  set S := setsOf st with hS
  set z := Prog.joinFacs S (w 0) ++ Prog.joinFacs S (w 1) with hz
  have n : z.length = 2 * S.length := by simp [hz, Prog.joinFacs]; omega
  have made (c) (hc : c < 2) : ∀ x ∈ Prog.joinFacs S (w c), x.1 < m.wires ∧ x.2 < m.wires := by
    simp only [Prog.joinFacs, List.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨((h c hc).2 _ (r.1 y hy).1).1, ((h c hc).2 _ (r.1 y hy).2.1).1⟩
  have vals (c) (hc : c < 2) (ys) : (Prog.joinFacs S (w c)).map (fun x => (m.val ys x.1, m.val ys x.2)) = S.map fun y => (s c ys y.1, s c ys y.2) := by
    rw [Prog.joinFacs, List.map_map]
    exact List.map_congr_left fun y hy => Prod.ext (((h c hc).2 _ (r.1 y hy).1).2 ys) (((h c hc).2 _ (r.1 y hy).2.1).2 ys)
  obtain ⟨g, f', tk, v⟩ := Prog.multiply_calls (z := z) f
    (fun x hx => (List.mem_append.1 hx).elim (made 0 (by omega) x) (made 1 (by omega) x)) (n ▸ t)
  let R (ys) := Prog.reply pts ys m ((z.map fun x => (m.val ys x.1, m.val ys x.2)).map product)
  refine ⟨g.mono (by omega), f', n ▸ tk, fun c ys => joinEnd S (s c ys) fun i => ((((R ys).drop (S.length * c)).take S.length).getD i 0).2,
    fun c hc => ((h c hc).grows g).after r fun i hi => ?_, fun ys => ?_⟩
  · have : S.length * c + i < z.length := by have : c = 0 ∨ c = 1 := by omega
                                             rcases this with rfl | rfl <;> omega
    rw [add_assoc]
    exact ⟨((v 0).2 _ this).1, fun ys => ((v ys).2 _ this).2.trans (by simp [R, hi])⟩
  · obtain ⟨a0, b0, c0⟩ := join_facts st (s 0 ys)
    obtain ⟨a1, b1, c1⟩ := join_facts st (s 1 ys)
    have e : [monomials st (s 0 ys), monomials st (s 1 ys)].flatMap Program.first = (z.map fun x => (m.val ys x.1, m.val ys x.2)).map product := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, b0, b1, hz, List.map_append, vals 0 (by omega), vals 1 (by omega), ← hS]
    refine ⟨by simp [a0.live, a1.live], e ▸ (v ys).1, ?_⟩
    simp only [e, nexts, b0, b1, c0, c1, List.length_map, mul_zero, mul_one, List.drop_zero, ← hS, R]
theorem _root_.Refine.MoulinMajorityFull.Prog.Steps.hot1 {x y : Num Fp} {a b : ℕ → Fp} (h : Prog.Steps pts ys m m' [monomials stage1 x.single, monomials stage1 y.single] [done a, done b]) :
    Prog.Steps pts ys m m' [x.oneHot, y.oneHot] [hotAfter a, hotAfter b] :=
  (h.bind_all (by simp [(join_facts ..).1]) (monomials stage2)).bind_all (by simp [((join_facts ..).1.bind _).1]) fun m => pure (hotEnd m)
theorem _root_.Refine.MoulinMajorityFull.Prog.Steps.hot2 {x y a b : ℕ → Fp} (h : Prog.Steps pts ys m m' [monomials stage2 x, monomials stage2 y] [done a, done b]) :
    Prog.Steps pts ys m m' [hotAfter x, hotAfter y] [done (hotEnd a), done (hotEnd b)] :=
  h.bind_all (by simp [(join_facts ..).1]) fun m => pure (hotEnd m)
theorem _root_.Refine.MoulinMajorityFull.Prog.hot_calls (f : m.Fine pts) (h : m.Sets w made2 s) (e : m.SetsFree w made2) {l : List ℕ} (hl : l.length = 128)
    (l0 : l.getD 0 0 = m.one) (hw : ∀ x < 128, 0 < x → l.getD x 0 = w x) :
    let p := (m.list l).2.map (m.list l).1 .oneHot
    (m.list l).2.Made (m.list l).1 ∧ Prog.Adds pts m p.2 256 ∧ p.2.Has (p.1.slice 0 120) 120 (fun ys => hotEnd (s ys)) ∧ ¬ p.2.Waits (p.1.slice 0 120) := by
  intro p
  have a := Prog.list_adds f l
  have v (i) (hi : i < 128) : m.Val (l.getD i 0) (s · i) ∧ m.wait (l.getD i 0) = false := by
    rcases Nat.eq_zero_or_pos i with rfl | p
    · exact l0 ▸ ⟨f.val_one.congr fun ys => (h.1 ys).symm, (f.dealt _ le_rfl).1⟩
    · exact hw i hi p ▸ ⟨h.2 i (made_all i hi p), e i (made_all i hi p)⟩
  have hx := Prog.list_has hl fun i hi => (v i hi).1
  have r : ¬ (m.list l).2.Waits (m.list l).1 := Prog.list_ready fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simpa [hi] using (v i (hl ▸ hi)).2
  have hp := Prog.map_has hx .oneHot
  refine ⟨hx.made, (a.trans (Prog.map_adds a.fine hx.len _)).mono (by omega), (hp.slice (by omega) (by omega)).congr fun ys i hi => ?_,
    Prog.ready_slice (Prog.map_ready r _) (hp.len ▸ by omega)⟩
  have : i < 128 := by omega
  simp [after, Mapping.apply, Mapping.size, Mapping.whole, this, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, hotEnd]
end Tie.Prog
end MoulinMajority
