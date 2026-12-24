import Shamir.Protocol.CoupleDefs
import Shamir.Protocol.Place
/-! The facts about paths that the change of variables uses. -/
namespace Faest.Shamir.Cpl
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan)
open List (finRange range)
open Paths
variable {n : Nat} {G : Committee n} {R : Full G} {C : Choice n} {P : Program} {D : Nat}

theorem fresh_defined {inputs a e} (h : e ∈ freshWires inputs a) : ∃ w, e.1 = .wire w ∧ Defined inputs a w := by
  induction a using Three.Paths.snoc_induction with
  | nil =>
    obtain ⟨⟨a, b⟩, m, rfl⟩ := List.mem_map.1 h
    exact ⟨_, rfl, by simpa [inputBits, Defined] using m⟩
  | snoc a i ih =>
    have old (x : e ∈ freshWires inputs a) : ∃ w, e.1 = .wire w ∧ Defined inputs (a ++ [i]) w :=
      (ih x).imp fun _ y => ⟨y.1, Three.Val.defined_mono y.2⟩
    rw [freshWires, List.foldl_append] at h
    cases i with
    | coin j =>
      rcases List.mem_append.1 h with h | h
      · exact old h
      · cases List.mem_singleton.1 h; exact ⟨_, rfl, by simp [Defined]⟩
    | mask m A =>
      rcases List.mem_append.1 h with h | h
      · exact old h
      · cases List.mem_singleton.1 h; exact ⟨_, rfl, A, by simp⟩
    | layer ps =>
      rcases List.mem_append.1 h with h | h
      · exact old h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
        have := List.mem_filter.1 hp
        exact ⟨_, rfl, p, by simp [products, Instr.products, this.1], rfl, by simpa using this.2⟩
    | _ => cases h

theorem slots_nodup (p : Plan) (s) : (p.slots s).Nodup := by
  have sq (l : List Nat) (h : l.Nodup) : (Three.square l).Nodup :=
    nodup_flatMap_of h (fun a => nodup_map_of_inj h fun _ _ e => (Prod.mk.inj e).2) (by grind)
  cases s with
  | zero => exact List.filter_sublist.nodup (sq _ List.nodup_range)
  | succ j => exact List.filter_sublist.nodup (sq _ List.nodup_range')

theorem mem_needs {q p m it} : it ∈ needs q p m ↔ (m % 2 = 0 ∧ ∃ k, k < p.tossed (m / 2) ∧ it = .toss q (m / 2) k) ∨
    m % 2 = 1 ∧ ((∃ slot ∈ p.slots (m / 2), it = .reshared q (m / 2) slot) ∨ m / 2 = p.folds.length ∧ ∃ l, l < 2 * p.length ∧ it = .part q l) := by
  unfold needs
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · simp [h, eq_comm]
  · by_cases e : m / 2 = p.folds.length <;> simp [h, e, eq_comm]

theorem needs_nodup (q p m) : (needs q p m).Nodup := by
  unfold needs
  split
  · exact nodup_map_of_inj List.nodup_range (by grind)
  · refine List.nodup_append.2 ⟨nodup_map_of_inj (slots_nodup ..) (by grind), ?_, ?_⟩
    · split
      · exact nodup_map_of_inj List.nodup_range (by grind)
      · exact List.nodup_nil
    · split <;> grind

theorem taken_of (g : R.Good C P D) {a b m r it} (br : R.branch C = a ++ .check :: b) (hm : m < last C.settings a)
    (l : takeAt C.settings P.inputs a m < r) (h : it ∈ needs a.length (C.settings.plan a) m) : Taken R r it :=
  ⟨_, _, _, l, (g.checkAt br).take m hm, List.mem_map_of_mem (f := fun it => (it, C.settings.taken a it)) h⟩

theorem same_instr {a a' b b' : List Instr} {i i'} (e : R.branch C = a ++ i :: b) (e' : R.branch C = a' ++ i' :: b') (l : a.length = a'.length) :
    a = a' := (split_unique (e.symm.trans e') l).1

theorem verify_place (g : R.Good C P D) {r q p ps x} (e : (R.op r).core = .verify q p ps x) : ∃ a b, R.branch C = a ++ .check :: b ∧
    q = a.length ∧ p = C.settings.plan a ∧ ps = unchecked a ∧ x = C.settings.parts a (last C.settings a) ∧
    (r = verifyAt C.settings P.inputs a ∧ R.op r = .verify q p ps x ∨ x = true ∧ r = start C.settings P.inputs a (last C.settings a) + 1) := by
  generalize o : R.op r = op at e
  cases op with
  | spread op =>
    obtain rfl : op = _ := e
    obtain ⟨a, i, b, br, ⟨s, -, -, -, -, z⟩ | ⟨rfl, w, rfl, z⟩ | ⟨_, -, -, -, z⟩⟩ := g.place o <;> cases z
    exact ⟨a, b, br, rfl, rfl, rfl, w.symm, .inr ⟨rfl, rfl⟩⟩
  | verify =>
    cases e
    obtain ⟨a, b, br, y, rfl, rfl, rfl, rfl⟩ := g.place o
    exact ⟨a, b, br, rfl, rfl, rfl, rfl, .inl ⟨y, rfl⟩⟩
  | _ => cases e

theorem first_verify (g : R.Good C P D) {a b} (br : R.branch C = a ++ .check :: b) :
    (R.op (start C.settings P.inputs a (last C.settings a) + 1)).core =
      .verify a.length (C.settings.plan a) (unchecked a) (C.settings.parts a (last C.settings a)) := by
  have c := g.checkAt br
  cases w : C.settings.parts a (last C.settings a)
  · have := c.verify
    rw [verifyAt, w] at this
    rw [Full.op, show opAt R.path (_ + 1) = _ from this]; rfl
  · rw [Full.op, c.spreadVerify w]; rfl

theorem isVerify_place (g : R.Good C P D) {q m} (h : IsVerify R.path q m) :
    ∃ a b, R.branch C = a ++ .check :: b ∧ q = a.length ∧ m = start C.settings P.inputs a (last C.settings a) := by
  obtain ⟨cm, p, ps, x, e⟩ := h
  obtain ⟨a, b, br, rfl, -, -, w, ⟨y, -⟩ | ⟨-, y⟩⟩ := verify_place g e
  · refine ⟨a, b, br, rfl, ?_⟩
    unfold verifyAt at y
    cases z : C.settings.parts a (last C.settings a)
    · simp only [z, two] at y; simpa using y
    · have := (g.checkAt br).spreadVerify z
      simp only [z, two, ite_true] at y
      rw [show start C.settings P.inputs a (last C.settings a) + 1 = m by omega, cm] at this
      cases this
  · exact ⟨a, b, br, rfl, by omega⟩

theorem take_place (g : R.Good C P D) {t l e} (o : R.op t = .take l) (h : e ∈ l) : ∃ a b m, R.branch C = a ++ .check :: b ∧
    t = takeAt C.settings P.inputs a m ∧ l = takenAt C.settings a m ∧ e.1 ∈ needs a.length (C.settings.plan a) m := by
  obtain ⟨a, b, m, br, -, rfl, rfl⟩ := g.place o (by rintro ⟨⟩; cases h)
  obtain ⟨it, x, rfl⟩ := List.mem_map.1 h
  exact ⟨a, b, m, br, rfl, rfl, x⟩

theorem shapeStep : ShapeStep := by
  intro n G R C P D g
  refine ⟨fun r l u e o he => ?_, fun r c s mono fresh o => ?_, ?_, fun r c s o => ?_, fun r q p s x o k hk => ?_, fun r q p ps s o => ?_, ?_,
    fun r q p ps x o => ?_, fun q m m' h h' => ?_, fun t l o => ?_, fun t t' l l' it id id' o o' h h' => ?_⟩
  · obtain ⟨a, i, b, m, -, -, -, ⟨j, -, -, rfl⟩ | ⟨x, A, -, -, rfl⟩ | ⟨extra, c, rfl⟩⟩ := g.place o
    · exact .inl ⟨j, rfl⟩
    · exact .inr (.inl ⟨x, A, rfl⟩)
    · refine .inr (.inr ?_)
      rcases List.mem_append.1 he with he | he
      · obtain ⟨id, -, rfl⟩ := c.stock he; exact ⟨rfl, .inl ⟨id, rfl⟩⟩
      · obtain ⟨it, hi, rfl⟩ := List.mem_map.1 he
        refine ⟨rfl, .inr ?_⟩
        rcases List.mem_cons.1 hi with rfl | hi
        · exact .inl ⟨_, rfl⟩
        · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi; exact .inr ⟨_, _, rfl⟩
  · obtain ⟨a, i, b, m, extra, br, ce, rfl, rfl, rfl, rfl, rfl⟩ := g.place o
    have c := g.certAt br ce
    refine ⟨_, _, _, rfl, c.draw, c.gamma, by simp [certDraw], fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · unfold freshAt at he; split at he
      · obtain ⟨w, x, d⟩ := fresh_defined he
        have := pos_le_start C.settings P.inputs a m
        exact .inr ⟨w, a, i :: b, x, br, by unfold pos at this; omega, d⟩
      · cases he
    · obtain ⟨id, -, x⟩ := ce.stock he
      exact .inl ⟨List.mem_append_left _ he, id, by rw [x]⟩
  · rintro c r r' ⟨_, _, _, o⟩ ⟨_, _, _, o'⟩
    obtain ⟨a, i, b, m, _, br, -, y, rfl, -⟩ := g.place (op := .certify ..) o
    obtain ⟨a', i', b', m', _, br', -, y', z, -⟩ := g.place (op := .certify ..) o'
    obtain ⟨z₁, rfl⟩ := Prod.mk.inj z
    obtain rfl := same_instr br br' z₁
    omega
  · obtain ⟨a, i, b, m, extra, br, ce, rfl, rfl, rfl⟩ := g.place o
    exact ⟨_, _, _, by omega, (g.certAt br ce).draw, fun k hk => by simp [certDraw, hk]⟩
  · have need (a : List Instr) (h : k < (C.settings.plan a).tossed s) : Item.toss a.length s k ∈ needs a.length (C.settings.plan a) (2 * s) :=
      mem_needs.2 (.inl ⟨by omega, k, by rwa [show 2 * s / 2 = s by omega], by rw [show 2 * s / 2 = s by omega]⟩)
    generalize e : R.op r = op at o
    cases op with
    | spread op =>
      obtain rfl : op = _ := o
      obtain ⟨a, i, b, br, ⟨s', rfl, l, -, rfl, z⟩ | ⟨-, -, -, z⟩ | ⟨_, -, -, -, z⟩⟩ := g.place e <;> cases z
      exact taken_of g br (m := 2 * s) (by unfold last; omega) (by omega) (need a hk)
    | toss =>
      cases o
      obtain ⟨a, b, br, rfl, rfl, rfl, l, -⟩ := g.place e
      exact taken_of g br (m := 2 * s) (by unfold last; omega) (take_lt_main ..) (need a hk)
    | _ => cases o
  · obtain ⟨a, b, br, rfl, rfl, rfl, rfl, l⟩ := g.place o
    have h2 : (2 * s + 1) / 2 = s := by omega
    have lt := take_lt_main C.settings P.inputs a (2 * s + 1)
    have := pos_le_start C.settings P.inputs a (2 * s + 1)
    have := start_le_take C.settings P.inputs a (2 * s + 1)
    refine ⟨l, ⟨a, ⟨b, br⟩, by unfold pos at *; omega, g.plan br, rfl⟩, fun slot hs => ?_, fun e k hk => ?_⟩
    · exact taken_of g br (by unfold last; omega) lt (mem_needs.2 (.inr ⟨by omega, .inl ⟨slot, by rwa [h2], by rw [h2]⟩⟩))
    · exact taken_of g br (by unfold last; omega) lt (mem_needs.2 (.inr ⟨by omega, .inr ⟨by omega, k, hk, rfl⟩⟩))
  · rintro q s r r' ⟨_, _, o⟩ ⟨_, _, o'⟩
    obtain ⟨a, b, br, rfl, rfl, -⟩ := g.place (op := .reshare ..) o
    obtain ⟨a', b', br', rfl, z, -⟩ := g.place (op := .reshare ..) o'
    rw [same_instr br br' z]
  · obtain ⟨a, b, br, rfl, rfl, rfl, rfl, hr⟩ := verify_place g o
    have c := g.checkAt br
    have ge : start C.settings P.inputs a (last C.settings a) < r := by unfold verifyAt at hr; omega
    have := pos_le_start C.settings P.inputs a (last C.settings a)
    have ml {m} (h : m < last C.settings a) := main_lt_start C.settings P.inputs a h
    refine ⟨⟨a, ⟨b, br⟩, by unfold pos at *; omega, g.plan br, rfl⟩, fun k hk => ?_, _, c.compare, first_verify g br, ?_,
      fun t p' s b' e => ?_, _, _, c.toss 0 (by omega)⟩
    · have hm : 2 * (C.settings.plan a).folds.length + 1 < last C.settings a := by unfold last; omega
      have := ml hm
      have := take_lt_main C.settings P.inputs a (2 * (C.settings.plan a).folds.length + 1)
      exact taken_of g br hm (by omega) (mem_needs.2 (.inr ⟨by omega, .inr ⟨by omega, k, hk, rfl⟩⟩))
    · rcases hr with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · unfold verifyAt
        cases w : C.settings.parts a (last C.settings a)
        · exact .inl rfl
        · exact .inr ⟨rfl, _, c.spreadVerify w⟩
      · exact .inl rfl
    · obtain ⟨a', b'', br', rfl, z, rfl, l, -⟩ := g.place e
      obtain rfl := same_instr br br' z
      exact ml (by unfold last; omega)
  · obtain ⟨a, b, br, rfl, rfl⟩ := isVerify_place g h
    obtain ⟨a', b', br', z, rfl⟩ := isVerify_place g h'
    rw [same_instr br br' z]
  · refine ⟨?_, fun e he => ?_⟩
    · cases l with
      | nil => exact List.nodup_nil
      | cons e l =>
        obtain ⟨a, b, m, -, -, x, -⟩ := take_place g o List.mem_cons_self
        rw [x, takenAt, List.map_map]
        simpa [Function.comp_def] using needs_nodup ..
    · obtain ⟨a, b, m, -, -, -, x⟩ := take_place g o he
      rcases mem_needs.1 x with ⟨-, _, -, y⟩ | ⟨-, ⟨_, -, y⟩ | ⟨-, _, -, y⟩⟩ <;> rw [y] <;> trivial
  · obtain ⟨a, b, m, br, rfl, -, x⟩ := take_place g o h
    obtain ⟨a', b', m', br', rfl, -, x'⟩ := take_place g o' h'
    have key : a.length = a'.length ∧ (a = a' → m = m') := by
      rcases mem_needs.1 x with ⟨u, _, -, y⟩ | ⟨u, ⟨_, -, y⟩ | ⟨v, _, -, y⟩⟩ <;>
        rcases mem_needs.1 x' with ⟨u', _, -, y'⟩ | ⟨u', ⟨_, -, y'⟩ | ⟨v', _, -, y'⟩⟩ <;>
        (simp only at y y'; rw [y] at y'; simp only [Item.toss.injEq, Item.reshared.injEq, Item.part.injEq, reduceCtorEq] at y') <;>
        exact ⟨y'.1, fun e => by subst e; omega⟩
    obtain rfl := same_instr br br' key.1
    rw [key.2 rfl]

end Faest.Shamir.Cpl
