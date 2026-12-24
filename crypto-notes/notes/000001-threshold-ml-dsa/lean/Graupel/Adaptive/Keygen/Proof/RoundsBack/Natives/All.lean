import Graupel.Adaptive.Keygen.Proof.RoundsBack.Natives.Moves
/-! # Part (b) on real messages: all moves but the pass of h keep the relation -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Native
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo Coins Body lawD Quiet scene)
open Graupel.Keygen.Links (Hosting)
open Graupel.Keygen.Program (rules)
open Net (Seat Base Far World Heard Cells Opens named heard settled string task party_inj)
open Net.Exact (Linked Noted ahead state)
open NetBack (settle_eq)
open Rounds (Line Pot Tidy Toss Same emit tags watched echo moves read_step reveal_step hash_same)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Rounds.Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {h : Seat N} {σ : Type}
  {lo : Hosting (Asked.Ans (Λ := J.late) (T := T) (N := N) (F := F)) σ} {C : Finset Party} {s : Crs (Far N h)} {π : Trapdoor (Far N h)}
  {u u' : Rounds.Front J} {τ : Net.Tosses N} {W : Moulin.Engine.World (Far N h)} {ps : List ℕ} {b : Bool} {z z' : Pot J h} {f : Firsts N} {w₀ : World N}
  (hN : N ≤ 128) (e : Fronts s π u u' τ W b z (f h)) (new : b = false → ps = [])

theorem both_read (x : Option Echo) (ns d y) : Both loads c lo s π C (Link s π { W with passed := ps } z f) (fun a a' p p' => a = a' ∧ ∃ z',
    (Same z z' ∧ (x.filter Opens).elim (a = some ((0, 0, 1, 0), ())) fun k => ∀ v, z.done (ns, k) = some (d, v) → a = none ∨ a = some v) ∧
      Link s π { W with passed := ps } z' f p p')
    ((x.filter Opens).elim (pure (some ((0, 0, 1, 0), ()))) fun k => (near T F J (string s) w₀).toss (.read (ns, k) d y))
    ((x.filter Opens).elim (pure (some ((0, 0, 1, 0), ()))) fun k => (far T loads F c J h (string s)).toss (.read (ns, k) d y)) := by
  generalize Option.filter _ x = o
  rcases o with _ | k
  · exact .pure fun _ _ p => ⟨rfl, z, ⟨⟨rfl, rfl⟩, rfl⟩, p⟩
  · exact (both_toss (.read (ns, k) d y) nofun).mono (fun _ _ => id) fun _ _ _ _ ⟨p, z', m, q⟩ =>
      ⟨p, z', read_step (P := J.plan {h}) m, q⟩
theorem keeps_test (x : Option Echo) (l j d y t) : Keeps (lo := lo) (s := s) (π := π) (C := C) (Link s π { W with passed := ps } z f)
    (x.elim (pure True) fun k => Rounds.tested (near T F J (string s) w₀).tag C l j k d y t)
    (x.elim (pure True) fun k => Rounds.tested (far T loads F c J h (string s)).tag C l j k d y t) := by
  cases x
  exacts [.pure fun _ _ p => ⟨rfl, p⟩, keeps_tested _ _ _ _ _ _ _]
include e new in
theorem reply_other {j} (q : j ≠ h) (i r held t names) : Both loads c lo s π C (Link s π { W with passed := ps } z f) (After s π b)
    (moves 1 (near T F J (string s) w₀) C (.reply j i r held t names) u) (moves 1 (far T loads F c J h (string s)) C (.reply j i r held t names) u') := by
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
  by_cases f₀ : ¬ ok
  · simp only [if_pos f₀]; exact stay e new _
  simp only [if_neg f₀]
  refine (both_read _ _ _ _).bind fun y _ => .cases fun f₀ => ?_
  subst f₀
  refine .some fun z' => .cases fun f₀ => ?_
  have same := f₀.1
  have e' := e.pot (e.tidy.same same)
  rcases y with _ | y
  · exact stay e' new _
  simp only [Option.elim_some, near, far, if_pos q]
  exact (settle_other e.net q _ _ _).bind fun _ _ => .cases fun o => emit_other e' new q o rfl _ _ _ _
include hN e in
theorem read_own {i : ℕ} {a : Net.Run N} {x : Option Echo} {ns} {y : Coins (Base N) × Unit} (run : (u.world.runs h)[i]? = some a)
    (tags : ∀ k ∈ x, Opens k ∧ (h, k, a.dg) ∈ u.world.tags) (q : (u.lines h i).nonces = some ns)
    (value : (x.filter Opens).elim (some y = some ((0, 0, 1, 0), ())) fun k => ∀ v, z.done (ns, k) = some (a.dg, v) → some y = none ∨ some y = some v) :
    y.1 = (x.filter Opens).elim (0, 0, 1, 0) fun k => Net.coins (W.coin k (named N h a.dg)) := by
  rcases f₀ : x.filter Opens with _ | m <;> rw [f₀] at value <;> try rw [f₀]
  · cases value; rfl
  obtain ⟨rfl, o⟩ : x = some m ∧ Opens m := by simpa using Option.mem_filter_iff.1 f₀
  have tag := (tags m rfl).2
  have last := List.getLast?_eq_some_getLast (e.net.tagged _ _ tag).1
  obtain ⟨v, t₁, t₂⟩ := e.tidy.done m a.dg _ tag o last
  rw [Option.some.inj ((e.tidy.named i a _ run last).symm.trans q)] at t₂
  obtain rfl : y = (v, ()) := Option.some.inj ((value _ t₂).resolve_left nofun)
  exact Option.some.inj (t₁.symm.trans (e.net.coin hN o tag))
include hN e new
theorem reply_own (safe : h.party ∉ C) (i r held t names) : Both loads c lo s π C (Link s π { W with passed := ps } z f) (After s π b)
    (moves 1 (near T F J (string s) w₀) C (.reply h i r held t names) u) (moves 1 (far T loads F c J h (string s)) C (.reply h i r held t names) u') := by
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
  by_cases f₀ : ¬ ok
  · simp only [if_pos f₀]; exact stay e new _
  simp only [if_neg f₀]
  rw [twin.dg]
  refine (both_read _ _ _ _).bind fun y _ => .cases fun f₀ => ?_
  subst f₀
  refine .some fun z' => .cases fun f₀ => ?_
  have same := f₀.1
  have e' := e.pot (e.tidy.same same)
  rcases y with _ | y
  · exact stay e' new _
  have coin := read_own hN e run (twin.live _ k wait).1 q f₀.2
  simp only [Option.elim_some, coin]
  exact goes_own hN e' new run wait { r with nonces := if a.dg = [] then ns else r.nonces } held q (l := ⟨_, some ns, _, _⟩) rfl
    (fun g => ⟨if_pos g, not_not.1 l⟩) twin.dg _
omit hN e new in
theorem law_record (y) (g v) (t : σ) : lawWith (lower lo s π C) (call (R := Calls.Ans T F J) (.inr (.inr (.inr y)))) ((z, g, f, v), t) =
    .pure ((), (z, g, f, NetBack.total (string s) π (· = h) y.1 f C y.2), t) := by
  simp only [lawWith_call, under, porch, lawWith_pure, PMF.pure_map]
theorem pass_other {j} (q : j ≠ h) (i t) : Both loads c lo s π C (Link s π { W with passed := ps } z f) (After s π b)
    (moves 1 (near T F J (string s) w₀) C (.pass j i t) u) (moves 1 (far T loads F c J h (string s)) C (.pass j i t) u') := by
  simp only [moves, e.lines, e.went]
  rw [(e.net.others j q).1]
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
  simp only [near, far, Rounds.far, if_pos q]
  refine .map ?_
  rintro _ _ ⟨g, v, t, rfl, rfl⟩
  rw [lawWith_seq, law_record, PMF.pure_bind]
  exact (keeps_later _ (fun y f => ne (Wire.Call.seat.inj f).1) _ _ ⟨g, _, t, rfl, rfl⟩).mono (fun _ _ k => .inr ⟨rfl, _, _, _, _, _,
    ⟨rfl, rfl, e.net, e.kept, e.tidy, e.gone.trans (congrArg _ (update_of_ne ne.symm ..).symm), e.one, e.noted, e.ended⟩, new, k.2⟩) le_rfl le_rfl
theorem start_both (j) : Both loads c lo s π C (Link s π { W with passed := ps } z f) (After s π b)
    (moves 1 (near T F J (string s) w₀) C (.start j) u) (moves 1 (far T loads F c J h (string s)) C (.start j) u') := by
  simp only [moves, e.net.length, e.lines]
  split_ifs with l
  · exact stay e new _
  by_cases q : j = h
  · subst q; exact start_own hN e new (by omega)
  refine .map ?_
  rintro _ _ ⟨g, v, t, rfl, rfl⟩
  have := settle_other (loads := loads) (c := c) (lo := lo) (C := C) (s := s) (π := π) (P := fun x x' => x = ((z, g, f, v), t) ∧
    x' = (z, g, state s π { W with passed := ps } t)) (e.net.fresh_other q) q (u.world.runs j).length [] (NetBack.entire j (string s)) _ _ ⟨rfl, rfl⟩
  rw [lawWith_sample, ← NetBack.begin_eq, PMF.map_comp, ← PMF.map_id (lawWith _ _ _)] at this
  simp only [far, if_pos q, NetBack.begin_eq]
  rw [law_begin, ← PMF.map_id (lawWith _ _ _)]
  refine Coupled.map (this.of_map.mono ?_ le_rfl le_rfl)
  rintro r ⟨r', _⟩ ⟨o, -, rfl⟩
  refine .inr ⟨congrArg Option.isSome o.1, τ, _, _, _, _, ?_, new, g, v, t, rfl, rfl⟩
  rw [update_of_ne (Ne.symm q)]
  exact o.1 ▸ e.other q ⟨o.1, o.2.1, o.2.2.1.trans (update_of_ne (Ne.symm q) ..), o.2.2.2.1.trans (update_of_ne (Ne.symm q) ..), o.2.2.2.2⟩ _ _
omit hN in
theorem begin_both (j i ns) : Both loads c lo s π C (Link s π { W with passed := ps } z f) (After s π b)
    (moves 1 (near T F J (string s) w₀) C (.begin j i ns) u) (moves 1 (far T loads F c J h (string s)) C (.begin j i ns) u') := by
  have plain {k} {z : Pot J h} (s' j' d y) (f : (.commit (ns, k) j : Toss J) = .reveal s' j' d) : z.vowed (s', j') ≠ some (y, none) := nomatch f
  simp only [moves, e.net.length, e.lines]
  split_ifs with l
  · exact stay e new _
  refine (both_toss (.commit (ns, .one) j) plain).bind fun a _ => .cases fun f₀ => ?_
  subst f₀
  refine .some fun z₁ => .cases fun m₁ => (both_toss (.commit (ns, .two) j) plain).bind fun a₂ _ => .cases fun f₀ => ?_
  subst f₀
  refine .some fun z₂ => .cases fun m₂ => (both_toss (.commit (ns, .three) j) plain).bind fun a₃ _ => .cases fun f₀ => ?_
  subst f₀
  refine .some fun z₃ => .cases fun m₃ => .pure fun _ _ k => .inr ⟨rfl, τ, W, _, _, _, ?_, new, k⟩
  simp only [not_or, not_not, not_le, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, Bool.not_eq_true] at l
  by_cases q : j = h
  · subst q
    refine ⟨by simp only [Rounds.Front.put, e.lines], e.went, e.net, e.kept, ?_, e.gone, e.one, e.noted, e.ended⟩
    simpa only [Rounds.Front.put, update_self] using e.tidy.begin l.2.1 l.2.2.1 l.2.2.2 _ m₁ m₂ m₃ rfl rfl
  · exact (e.pot (((e.tidy.commit q m₁).commit q m₂).commit q m₃)).other q (r := (none, u.world)) (r' := (none, u'.world))
      ⟨rfl, e.net, rfl, rfl, fun _ _ => Iff.rfl⟩ _ _
theorem moves_both (safe : h.party ∉ C) (x) (other : ∀ i t, x ≠ .pass h i t) :
    Both loads c lo s π C (Link s π { W with passed := ps } z f) (After s π b)
      (moves 1 (near T F J (string s) w₀) C x u) (moves 1 (far T loads F c J h (string s)) C x u') := by
  have later (x : Wire.Call J.late T N F) (ne : ∀ y, x ≠ .seat h.party y) : Both loads c lo s π C (Link s π { W with passed := ps } z f)
      (After s π b) ((·, u) <$> (near T F J (string s) w₀).later x) ((·, u') <$> (far T loads F c J h (string s)).later x) :=
    .map ((keeps_later x ne).mono (fun _ _ => id) fun _ _ _ _ k => .inr ⟨congrArg (·, u) k.1.1 ▸ rfl, _, _, _, _, _, e, new, k.2⟩)
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | x | j | ⟨x, j⟩
  · rcases x with x | x | x | ⟨i, ⟨_, _, _, keys⟩ | ⟨p, y, t⟩⟩ | x | x | _
    rotate_left 3
    · simp only [moves, e.went]
      generalize u.went _ = o
      cases o
      exacts [stay e new _, later (.order ..) nofun]
    exacts [later (.order i (.reply p y t)) nofun, later (.fall x) nofun, later (.look x) nofun, stay e new _, later (.move x) nofun,
      later (.stream x) nofun, later (.hash x) nofun]
  · exact start_both hN e new _
  · exact begin_both e new _ _ _
  · by_cases q : j = h
    exacts [by subst q; exact reply_own hN e new safe _ _ _ _ _, reply_other e new q _ _ _ _ _]
  · exact pass_other hN e new (fun q => other i t (q ▸ rfl)) _ _
  · refine .map ((both_toss (.G x) nofun).mono (fun _ _ => id) fun _ _ _ _ ⟨p, z', m, k⟩ => .inr ⟨p, _, _, _, _, _, e.pot (e.tidy.same ?_), new, k⟩)
    cases x <;> exact hash_same (P := J.plan {h}) m
  · simp only [moves]
    split_ifs
    exacts [.map ((keeps_tag x).mono (fun _ _ => id) fun _ _ _ _ k => .inr ⟨congrArg some k.1, _, _, _, _, _, e, new, k.2⟩), stay e new _]
  · refine .pure fun _ _ k => .inr ⟨ite_congr rfl (fun m => ?_) fun _ => rfl, _, _, _, _, _, e, new, k⟩
    exact (e.net.others j fun q => safe (q ▸ m)).2.symm
  · simp only [moves]
    split_ifs with l
    swap
    · exact stay e new _
    have q : j ≠ h := fun q => safe (q ▸ l)
    refine .map ((both_toss (.reveal x j []) fun _ _ _ y f => by cases f; exact e.tidy.others _ _ y q).mono (fun _ _ => id) ?_)
    rintro _ _ _ _ ⟨rfl, z', m, k⟩
    exact .inr ⟨rfl, _, _, _, _, _, e, new, (show z' = z from reveal_step (P := J.plan {h}) (fun y => e.tidy.others _ _ y q) m) ▸ k⟩
end Graupel.Adaptive.Keygen.RoundsBack.Native
