import Graupel.Adaptive.Keygen.Proof.Rounds.Moves
/-! # All rounds on real messages: all moves keep the relation -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo Coins Body lawD Quiet scene)
open Graupel.Keygen.Program (rules)
open Net (Seat Base Far World Heard Cells Linked Opens Transports named heard settled string task ahead code settle_eq party_inj)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N}
  {s : Crs (Far N h)} {u u' : Front J} {τ : Net.Tosses N} {W : Moulin.Engine.World (Far N h)} {ps : List ℕ} {b : Bool} {z z' : Pot J h}
  (hN : N ≤ 128) (e : Fronts h u u' τ W b z) (new : b = false → ps = [])
  {C : Finset Party}

theorem both_read (x : Option Echo) (ns d y) : Both loads c n (Link loads c n s { W with passed := ps } b z) (fun a a' p p' => a = a' ∧ ∃ z',
    (Same z z' ∧ (x.filter Opens).elim (a = some ((0, 0, 1, 0), ())) fun k => ∀ v, z.done (ns, k) = some (d, v) → a = none ∨ a = some v) ∧
      Link loads c n s { W with passed := ps } b z' p p')
    ((x.filter Opens).elim (pure (some ((0, 0, 1, 0), ()))) fun k => (own T J F (string s)).toss (.read (ns, k) d y))
    ((x.filter Opens).elim (pure (some ((0, 0, 1, 0), ()))) fun k => (far T J loads F c h (string s)).toss (.read (ns, k) d y)) := by
  generalize Option.filter _ x = o
  rcases o with _ | k
  · exact .pure fun _ _ p => ⟨rfl, z, ⟨⟨rfl, rfl⟩, rfl⟩, p⟩
  · exact (both_toss (s := s) (.read (ns, k) d y) nofun).mono (fun _ _ => id) fun _ _ _ _ ⟨p, z', m, q⟩ =>
      ⟨p, z', read_step (P := J.plan {h}) m, q⟩
theorem keeps_test (x : Option Echo) (l j d y t) : Keeps (n := n) (Link loads c n s { W with passed := ps } b z)
    (x.elim (pure True) fun k => tested (own T J F (string s)).tag C l j k d y t)
    (x.elim (pure True) fun k => tested (far T J loads F c h (string s)).tag C l j k d y t) := by
  cases x
  exacts [.pure fun _ _ p => ⟨rfl, p⟩, keeps_tested _ _ _ _ _ _ _]
include e new in
theorem reply_other {j} (q : j ≠ h) (i r held t names) : Both loads c n (Link loads c n s { W with passed := ps } b z) (After loads c n s)
    (moves n (own T J F (string s)) C (.reply j i r held t names) u) (moves n (far T J loads F c h (string s)) C (.reply j i r held t names) u') := by
  simp only [moves, e.lines]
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
include hN e in
theorem read_own {i : ℕ} {a : Net.Run N} {x : Option Echo} {ns} {y : Coins (Base N) × Unit} (run : (u.world.runs h)[i]? = some a)
    (tags : ∀ k ∈ x, Opens k ∧ (h, k, a.dg) ∈ u.world.tags) (q : (u.lines h i).nonces = some ns)
    (value : (x.filter Opens).elim (some y = some ((0, 0, 1, 0), ())) fun k => ∀ v, z.done (ns, k) = some (a.dg, v) → some y = none ∨ some y = some v) :
    y.1 = (x.filter Opens).elim (0, 0, 1, 0) fun k => Net.coins (W.coin k (named N h a.dg)) := by
  rcases f : x.filter Opens with _ | m <;> rw [f] at value <;> try rw [f]
  · cases value; rfl
  obtain ⟨rfl, o⟩ : x = some m ∧ Opens m := by simpa using Option.mem_filter_iff.1 f
  have tag := (tags m rfl).2
  have last := List.getLast?_eq_some_getLast (e.net.tagged _ _ tag).1
  obtain ⟨v, t₁, t₂⟩ := e.tidy.done m a.dg _ tag o last
  rw [Option.some.inj ((e.tidy.named i a _ run last).symm.trans q)] at t₂
  obtain rfl : y = (v, ()) := Option.some.inj ((value _ t₂).resolve_left nofun)
  exact Option.some.inj (t₁.symm.trans (e.net.coin hN o tag))
include hN e new
theorem reply_own (safe : h.party ∉ C) (i r held t names) : Both loads c n (Link loads c n s { W with passed := ps } b z) (After loads c n s)
    (moves n (own T J F (string s)) C (.reply h i r held t names) u) (moves n (far T J loads F c h (string s)) C (.reply h i r held t names) u') := by
  simp only [moves, e.lines]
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
theorem pass_both (j i t) : Both loads c n (Link loads c n s { W with passed := ps } b z) (After loads c n s)
    (moves n (own T J F (string s)) C (.pass j i t) u) (moves n (far T J loads F c h (string s)) C (.pass j i t) u') := by
  simp only [moves, e.lines, e.went]
  by_cases q : j = h
  swap
  · rw [(e.net.others j q).1]
    generalize Option.bind _ _ = o
    rcases o with _ | ⟨a, k⟩
    · exact stay e new _
    simp only [Option.elim_some]
    split_ifs
    · exact stay e new _
    refine (keeps_tested _ _ _ _ _ _ _).bind fun _ _ => .cases ?_
    rintro rfl
    split_ifs
    swap
    · exact stay e new _
    have ne : j.party ≠ h.party := fun f => q (party_inj hN f)
    simp only [own, far, if_pos q]
    exact .map ((keeps_later _ fun y f => ne (Wire.Call.seat.inj f).1).mono (fun _ _ => id) fun _ _ _ _ k => ⟨rfl, _, _, _, _, _,
      ⟨rfl, rfl, e.net, e.kept, e.tidy, e.gone.trans (congrArg _ (update_of_ne ne.symm ..).symm)⟩, new, k.2⟩)
  subst q
  rcases run : (u.world.runs j)[i]? with _ | a
  · rw [List.getElem?_eq_none_iff.2 (e.net.len.1 ▸ List.getElem?_eq_none_iff.1 run)]
    exact stay e new _
  obtain ⟨a', p, run', -, twin⟩ := e.net.each i a run
  obtain ⟨same, tag⟩ := e.kept i a a' run run'
  simp only [run', Option.bind_some]
  rcases kept : a.kept with _ | k <;> rcases kept' : a'.kept with _ | k' <;> rw [kept, kept'] at same <;> cases same
  · exact stay e new _
  simp only [Option.map_some, Option.elim_some, twin.dg]
  split_ifs with l
  · exact stay e new _
  refine (keeps_tested _ _ _ _ _ _ _).bind fun _ _ => .cases ?_
  rintro rfl
  split_ifs
  swap
  · exact stay e new _
  exact pass_own hN e new run kept (tag (by rw [kept]; rfl)) (fun f => l (.inr f)) _
theorem start_both (tr : Transports) (j) : Both loads c n (Link loads c n s { W with passed := ps } b z) (After loads c n s)
    (moves n (own T J F (string s)) C (.start j) u) (moves n (far T J loads F c h (string s)) C (.start j) u') := by
  simp only [moves, e.net.length, e.lines]
  split_ifs with l
  · exact stay e new _
  by_cases q : j = h
  · subst q; exact start_own hN e new tr (by omega)
  simp only [own, far, if_pos q]
  refine .map ((settle_other (e.net.fresh_other q) q _ _ _).mono (fun _ _ => id) fun r r' _ _ ⟨o, k⟩ => ⟨congrArg Option.isSome o.1, τ, _, _, _, _, ?_, new, k⟩)
  exact o.1 ▸ e.other q ⟨o.1, o.2.1, o.2.2.1.trans (update_of_ne (Ne.symm q) ..), o.2.2.2.1.trans (update_of_ne (Ne.symm q) ..), o.2.2.2.2⟩ _ _
omit hN in
theorem begin_both (j i ns) : Both loads c n (Link loads c n s { W with passed := ps } b z) (After loads c n s)
    (moves n (own T J F (string s)) C (.begin j i ns) u) (moves n (far T J loads F c h (string s)) C (.begin j i ns) u') := by
  have plain {k} {z : Pot J h} (s' j' d y) (f : (.commit (ns, k) j : Toss J) = .reveal s' j' d) : z.vowed (s', j') ≠ some (y, none) := nomatch f
  simp only [moves, e.net.length, e.lines]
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
    refine ⟨by simp only [Front.put, e.lines], e.went, e.net, e.kept, ?_, e.gone⟩
    simpa only [Front.put, update_self] using e.tidy.begin l.2.1 l.2.2.1 l.2.2.2 _ m₁ m₂ m₃ rfl rfl
  · exact (e.pot (((e.tidy.commit q m₁).commit q m₂).commit q m₃)).other q (r := (none, u.world)) (r' := (none, u'.world))
      ⟨rfl, e.net, rfl, rfl, fun _ _ => Iff.rfl⟩ _ _
theorem moves_both (tr : Transports) (safe : h.party ∉ C) (x) :
    Both loads c n (Link loads c n s { W with passed := ps } b z) (After loads c n s)
      (moves n (own T J F (string s)) C x u) (moves n (far T J loads F c h (string s)) C x u') := by
  have later (x : Wire.Call J.late T N F) (ne : ∀ y, x ≠ .seat h.party y) : Both loads c n (Link loads c n s { W with passed := ps } b z)
      (After loads c n s) ((·, u) <$> (own T J F (string s)).later x) ((·, u') <$> (far T J loads F c h (string s)).later x) :=
    .map ((keeps_later x ne).mono (fun _ _ => id) fun _ _ _ _ k => ⟨k.1, _, _, _, _, _, e, new, k.2⟩)
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | x | j | ⟨x, j⟩
  · rcases x with x | x | x | ⟨i, ⟨_, _, _, keys⟩ | ⟨p, y, t⟩⟩ | x | x | _
    rotate_left 3
    · simp only [moves, e.went]
      generalize u.went _ = o
      cases o
      exacts [stay e new _, later (.order ..) nofun]
    exacts [later (.order i (.reply p y t)) nofun, later (.fall x) nofun, later (.look x) nofun, stay e new _, later (.move x) nofun,
      later (.stream x) nofun, later (.hash x) nofun]
  · exact start_both hN e new tr _
  · exact begin_both e new _ _ _
  · by_cases q : j = h
    exacts [by subst q; exact reply_own hN e new safe _ _ _ _ _, reply_other e new q _ _ _ _ _]
  · exact pass_both hN e new _ _ _
  · refine .map ((both_toss (s := s) (.G x) nofun).mono (fun _ _ => id) fun _ _ _ _ ⟨p, z', m, k⟩ => ⟨p, _, _, _, _, _, e.pot (e.tidy.same ?_), new, k⟩)
    cases x <;> exact hash_same (P := J.plan {h}) m
  · simp only [moves]
    split_ifs
    exacts [.map ((keeps_tag x).mono (fun _ _ => id) fun _ _ _ _ k => ⟨congrArg some k.1, _, _, _, _, _, e, new, k.2⟩), stay e new _]
  · refine .pure fun _ _ k => ⟨ite_congr rfl (fun m => ?_) fun _ => rfl, _, _, _, _, _, e, new, k⟩
    exact (e.net.others j fun q => safe (q ▸ m)).2.symm
  · simp only [moves]
    split_ifs with l
    swap
    · exact stay e new _
    have q : j ≠ h := fun q => safe (q ▸ l)
    refine .map ((both_toss (s := s) (.reveal x j []) fun _ _ _ y f => by cases f; exact e.tidy.others _ _ y q).mono (fun _ _ => id) ?_)
    rintro _ _ _ _ ⟨rfl, z', m, k⟩
    exact ⟨rfl, _, _, _, _, _, e, new, (show z' = z from reveal_step (P := J.plan {h}) (fun y => e.tidy.others _ _ y q) m) ▸ k⟩
end Graupel.Adaptive.Keygen.Rounds
