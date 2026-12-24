import Graupel.Adaptive.Keygen.Proof.ManyRounds.Moves
/-! # Many key generations on real messages: all moves keep the relation -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo Coins Body lawD Quiet scene)
open Graupel.Keygen.Program (rules)
open Net (Seat Base Far World Heard Cells Linked Opens Transports named heard settled string task ahead code settle_eq party_inj)
open Rounds (Joint Pot Toss Fronts Same tested read_step reveal_step hash_same read_own)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n Q : ℕ} {h : Seat N}
  {s : Crs (Far N h)} {u u' : Rounds.Front J} {τ : Net.Tosses N} {W : Moulin.Engine.World (Far N h)} {ps : List ℕ} {b : Bool} {z z' : Pot J h}
  (hN : N ≤ 128) (e : Fronts h u u' τ W b z) {K : List ℕ → Prop} (new : K ps)
  {C : Finset Party}

theorem both_read (x : Option Echo) (ns d y) : Both loads c n Q (Link loads c n Q s { W with passed := ps } b z) (fun a a' p p' => a = a' ∧ ∃ z',
    (Same z z' ∧ (x.filter Opens).elim (a = some ((0, 0, 1, 0), ())) fun k => ∀ v, z.done (ns, k) = some (d, v) → a = none ∨ a = some v) ∧
      Link loads c n Q s { W with passed := ps } b z' p p')
    ((x.filter Opens).elim (pure (some ((0, 0, 1, 0), ()))) fun k => (own T J F (string s)).toss (.read (ns, k) d y))
    ((x.filter Opens).elim (pure (some ((0, 0, 1, 0), ()))) fun k => (far T J loads F c Q h (string s)).toss (.read (ns, k) d y)) := by
  generalize Option.filter _ x = o
  rcases o with _ | k
  · exact .pure fun _ _ p => ⟨rfl, z, ⟨⟨rfl, rfl⟩, rfl⟩, p⟩
  · exact (both_toss (s := s) (.read (ns, k) d y) nofun).mono (fun _ _ => id) fun _ _ _ _ ⟨p, z', m, q⟩ =>
      ⟨p, z', read_step (P := J.plan {h}) m, q⟩
theorem keeps_test (x : Option Echo) (l j d y t) : Keeps (n := n) (Q := Q) (Link loads c n Q s { W with passed := ps } b z)
    (x.elim (pure True) fun k => tested (own T J F (string s)).tag C l j k d y t)
    (x.elim (pure True) fun k => tested (far T J loads F c Q h (string s)).tag C l j k d y t) := by
  cases x
  exacts [.pure fun _ _ p => ⟨rfl, p⟩, keeps_tested _ _ _ _ _ _ _]
include e new in
theorem reply_other {j} (q : j ≠ h) (i r held t names) : Both loads c n Q (Link loads c n Q s { W with passed := ps } b z) (After loads c n Q K s)
    (Rounds.moves n (own T J F (string s)) C (.reply j i r held t names) u) (Rounds.moves n (far T J loads F c Q h (string s)) C (.reply j i r held t names) u') := by
  simp only [Rounds.moves, e.lines]
  rw [(e.net.others j q).1]
  generalize Option.bind _ _ = o
  rcases o with _ | ⟨a, x, ns⟩
  · exact stay e new _
  simp only [Option.elim_some]
  by_cases l : j.party ∈ C ∨ r.aux j ≠ (u.lines j i).listed
  · simp only [if_pos l]; exact stay e new _
  simp only [if_neg l]
  refine (keeps_test _ _ _ _ _ _).bind fun _ _ => .cases ?_
  rintro rfl
  rename_i ok
  by_cases f : ¬ ok
  · simp only [if_pos f]; exact stay e new _
  simp only [if_neg f]
  refine (both_read _ _ _ _).bind fun y _ => .cases fun f => ?_
  subst f
  refine .some fun z' => .cases fun f => ?_
  have same := f.1
  have e' := e.pot (e.tidy.same same)
  rcases y with _ | y
  · exact stay e' new _
  simp only [Option.elim_some, own, far, if_pos q]
  exact (settle_other e.net q _ _ _).bind fun _ _ => .cases fun o => emit_other e' new q o _ _ _ _
include hN e new
theorem reply_own (safe : h.party ∉ C) (i r held t names) : Both loads c n Q (Link loads c n Q s { W with passed := ps } b z) (After loads c n Q K s)
    (Rounds.moves n (own T J F (string s)) C (.reply h i r held t names) u) (Rounds.moves n (far T J loads F c Q h (string s)) C (.reply h i r held t names) u') := by
  simp only [Rounds.moves, e.lines]
  rcases run : (u.world.runs h)[i]? with _ | a
  · rw [List.getElem?_eq_none_iff.2 (e.net.len.1 ▸ List.getElem?_eq_none_iff.1 run)]
    exact stay e new _
  obtain ⟨a', p, run', far', twin⟩ := e.net.each i a run
  have same := twin.echo
  simp only [run', Option.bind_some]
  rcases wait : a.wait with _ | ⟨x, k⟩ <;> rcases wait' : a'.wait with _ | ⟨x', k'⟩ <;> rw [wait, wait'] at same <;> cases same
  · simp only [Option.bind_none, Option.elim_none]; exact stay e new _
  rcases q : (u.lines h i).nonces with _ | ns
  · simp only [Option.bind_some, Option.map_none, Option.elim_none]; exact stay e new _
  simp only [Option.bind_some, Option.map_some, Option.elim_some, twin.dg, safe, false_or]
  by_cases l : r.aux h ≠ (u.lines h i).listed
  · simp only [if_pos l]; exact stay e new _
  simp only [if_neg l]
  refine (keeps_test _ _ _ _ _ _).bind fun _ _ => .cases ?_
  rintro rfl
  rename_i ok
  by_cases f : ¬ ok
  · simp only [if_pos f]; exact stay e new _
  simp only [if_neg f]
  rw [twin.dg]
  refine (both_read _ _ _ _).bind fun y _ => .cases fun f => ?_
  subst f
  refine .some fun z' => .cases fun f => ?_
  have same := f.1
  have e' := e.pot (e.tidy.same same)
  rcases y with _ | y
  · exact stay e' new _
  have coin := read_own hN e run (twin.live _ k wait).1 q f.2
  simp only [Option.elim_some, coin]
  exact goes_own hN e' new run wait { r with nonces := if a.dg = [] then ns else r.nonces } held q (l := ⟨_, some ns, _, _⟩) rfl
    (fun g => ⟨if_pos g, not_not.1 l⟩) twin.dg _
theorem start_both (tr : Transports) (j) : Both loads c n Q (Link loads c n Q s { W with passed := ps } b z) (After loads c n Q K s)
    (Rounds.moves n (own T J F (string s)) C (.start j) u) (Rounds.moves n (far T J loads F c Q h (string s)) C (.start j) u') := by
  simp only [Rounds.moves, e.net.length, e.lines]
  split_ifs with l
  · exact stay e new _
  by_cases q : j = h
  · subst q; exact start_own hN e new tr (by omega)
  simp only [own, far, if_pos q]
  refine .map ((settle_other (e.net.fresh_other q) q _ _ _).mono (fun _ _ => id) fun r r' _ _ ⟨o, k⟩ => ⟨congrArg Option.isSome o.1, τ, _, _, _, _, ?_, new, k⟩)
  exact o.1 ▸ e.other q ⟨o.1, o.2.1, o.2.2.1.trans (update_of_ne (Ne.symm q) ..), o.2.2.2.1.trans (update_of_ne (Ne.symm q) ..), o.2.2.2.2⟩ _ _
omit hN in
theorem begin_both (j i ns) : Both loads c n Q (Link loads c n Q s { W with passed := ps } b z) (After loads c n Q K s)
    (Rounds.moves n (own T J F (string s)) C (.begin j i ns) u) (Rounds.moves n (far T J loads F c Q h (string s)) C (.begin j i ns) u') := by
  have plain {k} {z : Pot J h} (s' j' d y) (f : (.commit (ns, k) j : Toss J) = .reveal s' j' d) : z.vowed (s', j') ≠ some (y, none) := nomatch f
  simp only [Rounds.moves, e.net.length, e.lines]
  split_ifs with l
  · exact stay e new _
  refine (both_toss (s := s) (.commit (ns, .one) j) plain).bind fun a _ => .cases fun f => ?_
  subst f
  refine .some fun z₁ => .cases fun m₁ => (both_toss (s := s) (.commit (ns, .two) j) plain).bind fun a₂ _ => .cases fun f => ?_
  subst f
  refine .some fun z₂ => .cases fun m₂ => (both_toss (s := s) (.commit (ns, .three) j) plain).bind fun a₃ _ => .cases fun f => ?_
  subst f
  refine .some fun z₃ => .cases fun m₃ => .pure fun _ _ k => ⟨rfl, τ, W, _, _, _, ?_, new, k⟩
  simp only [not_or, not_not, not_le, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, Bool.not_eq_true] at l
  by_cases q : j = h
  · subst q
    refine ⟨by simp only [Rounds.Front.put, e.lines], e.went, e.net, e.kept, ?_, e.gone⟩
    simpa only [Rounds.Front.put, update_self] using e.tidy.begin l.2.1 l.2.2.1 l.2.2.2 _ m₁ m₂ m₃ rfl rfl
  · exact (e.pot (((e.tidy.commit q m₁).commit q m₂).commit q m₃)).other q (r := (none, u.world)) (r' := (none, u'.world))
      ⟨rfl, e.net, rfl, rfl, fun _ _ => Iff.rfl⟩ _ _
theorem moves_both (tr : Transports) (safe : h.party ∉ C) (x) (late : ∀ y, x ≠ .late y) (pass : ∀ j i t, x ≠ .pass j i t) :
    Both loads c n Q (Link loads c n Q s { W with passed := ps } b z) (After loads c n Q K s)
      (Rounds.moves n (own T J F (string s)) C x u) (Rounds.moves n (far T J loads F c Q h (string s)) C x u') := by
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | x | j | ⟨x, j⟩
  · exact (late _ rfl).elim
  · exact start_both hN e new tr _
  · exact begin_both e new _ _ _
  · by_cases q : j = h
    exacts [by subst q; exact reply_own hN e new safe _ _ _ _ _, reply_other e new q _ _ _ _ _]
  · exact (pass _ _ _ rfl).elim
  · refine .map ((both_toss (s := s) (.G x) nofun).mono (fun _ _ => id) fun _ _ _ _ ⟨p, z', m, k⟩ => ⟨p, _, _, _, _, _, e.pot (e.tidy.same ?_), new, k⟩)
    cases x <;> exact hash_same (P := J.plan {h}) m
  · simp only [Rounds.moves]
    split_ifs
    exacts [.map ((keeps_tag x).mono (fun _ _ => id) fun _ _ _ _ k => ⟨congrArg some k.1, _, _, _, _, _, e, new, k.2⟩), stay e new _]
  · refine .pure fun _ _ k => ⟨ite_congr rfl (fun m => ?_) fun _ => rfl, _, _, _, _, _, e, new, k⟩
    exact (e.net.others j fun q => safe (q ▸ m)).2.symm
  · simp only [Rounds.moves]
    split_ifs with l
    swap
    · exact stay e new _
    have q : j ≠ h := fun q => safe (q ▸ l)
    refine .map ((both_toss (s := s) (.reveal x j []) fun _ _ _ y f => by cases f; exact e.tidy.others _ _ y q).mono (fun _ _ => id) ?_)
    rintro _ _ _ _ ⟨rfl, z', m, k⟩
    exact ⟨rfl, _, _, _, _, _, e, new, (show z' = z from reveal_step (P := J.plan {h}) (fun y => e.tidy.others _ _ y q) m) ▸ k⟩
end Graupel.Adaptive.Keygen.ManyRounds
