import Refine.ChainLocked.Proof.Sound.Parts
/-! # Three votes give a list or a notarization of form 1 -/
noncomputable section
namespace Refine.ChainLocked
open Common Rust Spec Classical
open _root_.Consensus (Suite Proposal)
open Refine.Chain (SignedBy)
open Refine.Freshet Refine.Freshet.Spec Refine.Freshet.Progress Refine.Maps
open Refine.RangeKeys.Spec (zeros cut)

namespace Forming
/-- Keys that bind nothing. -/
def open' : Suite := ⟨fun _ _ => .replicate 48 0, 0, pure ([], []), fun _ _ => pure none, fun _ _ _ => true⟩
def scope : Scope :=
  ⟨.replicate 4 ⟨.replicate 48 0, []⟩, .replicate 48 0, 0, ⟨⟨4⟩, ⟨zeros 64, Spec.note (.replicate 48 0) 0, 1, 1, 1, []⟩, none, none⟩, [], true⟩
def block : Proposal := ⟨0, 1, 0, []⟩
theorem covers : scope.Covers block.epoch block.view := ⟨rfl, rfl⟩
def M : Bytes := message scope.d block
theorem signed (b σ : Bytes) {i : ℕ} (h : i < 4) : SignedBy open' scope.K scope.d b i σ :=
  ⟨⟨.replicate 48 0, []⟩, by rw [scope, List.getElem?_replicate, if_pos h], rfl⟩
theorem three (σ : Bytes) : (quorumList [some σ, some σ, some σ, none]).isSome := by simp [quorumList, _root_.Consensus.quorum, _root_.Consensus.faults]
theorem none' : quorumList [none, none, none, none] = none := by simp [quorumList, _root_.Consensus.quorum, _root_.Consensus.faults]
variable [Lock] (O : Oracles)
def start : Env := ⟨⟨fun _ => none, []⟩, [], false, 0⟩
def filled (k : Bool) (votes : List (ℕ × Held)) : Gather := (votes.foldl (fun (a : List ℕ × Gather) v =>
  let b := a.2.add scope k v.1 v.2; (if b.1 then a.1 ++ [v.1] else a.1, b.2)) ([], .new O scope M)).2
theorem make_out (w : Work) (o k) : w.env.out ⊆ (w.make open' O scope 1 o [] k).env.out := by
  unfold Work.make
  split
  · exact fun _ h => h
  refine List.subset_append_of_subset_left _ ?_
  split
  · exact fun _ h => h
  cases k
  · simp only [Bool.false_eq_true, if_false, Work.salted]
    split
    · exact fun _ h => h
    · split <;> exact fun _ h => h
  · simp only [if_true, Work.signed]
    split
    · split <;> exact fun _ h => h
    · exact fun _ h => h
/-- The first call hands over what the two steps on the filled gather make. -/
theorem held (k votes) (h : (filled O k votes).message = M) :
    ([Call.hold block k votes].foldl (Call.run open' O scope fun _ => []) (.new 4, start)).2.out =
      ((Work.make open' O scope ⟨filled O k votes, [0, 0, 0, 0], start⟩ 1 [1, 2, 3, 4] [] false).make open' O scope 1 [1, 2, 3, 4] []
        true).env.out := by
  have a : (State.new 4).admit O scope 1 M = some (⟨[(1, [.new O scope M])], [0, 0, 0, 0]⟩, .new O scope M) := by
    simp [State.admit, State.new, State.find, State.held, Maps.put, Maps.below, above]
  have b : State.write ⟨[(1, [.new O scope M])], [0, 0, 0, 0]⟩ 1 (filled O k votes) = ⟨[(1, [filled O k votes])], [0, 0, 0, 0]⟩ := by
    simp [State.write, State.held, look_cons, Maps.put, Maps.below, above, h, Gather.new]
  have c : State.find ⟨[(1, [filled O k votes])], [0, 0, 0, 0]⟩ 1 M = some (filled O k votes) := by
    simp [State.find, State.held, look_cons, h]
  have d : order [0, 0, 0, 0] = [1, 2, 3, 4] := List.mergeSort_of_pairwise (by decide)
  show ((State.new 4).hold open' O scope start block [] k votes).2.2.out = _
  rw [State.hold, show (block.view : ℕ) = 1 from rfl, show message scope.d block = M from rfl, a]
  show (State.form open' O scope (State.write _ 1 (filled O k votes)) start 1 M []).2.out = _
  rw [b, State.form, c, show Option.filter _ (some (filled O k votes)) = some (filled O k votes) from rfl]
  dsimp only
  rw [d]
  split <;> rfl

def plains : List (ℕ × Held) := [0, 1, 2].map (·, .plain (zeros 3309))
theorem plains_fair (k : Bool) : (Call.hold block k plains).Fair open' O scope := fun v hv => ⟨[], by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
  have : SignedBy open' scope.K scope.d (body block k) i (zeros 3309) := signed _ _ (by simp at hi; omega)
  simp [Scope.test, Spec.plain, unsigned, Spec.form, content, this]⟩
theorem plains_kind (k j : Bool) : (filled O k plains).kind j =
    ⟨if j = k then [some (zeros 3309), some (zeros 3309), some (zeros 3309), none] else [none, none, none, none], none, none⟩ := by
  cases k <;> cases j <;> simp [filled, plains, Gather.add, Gather.set, Gather.new, scope, List.replicate]

/-- The vote of party i with the row zero. -/
def zeroRow (i : ℕ) : Bytes := check O (digest O scope.tab M) 0 i 0 ++ zeros 16 ++ encs [0, 0] ++ zeros 40
def ballot (i : ℕ) : Ballot := ⟨check O (digest O scope.tab M) 0 i 0, zeros 16, [0, 0], zeros 40⟩
def rows : List (ℕ × Held) := [0, 1, 2].map fun i => (i, .row (zeros 3309) (zeroRow O (i + 1)))
theorem check_len (i : ℕ) : (check O (digest O scope.tab M) 0 i 0).length = 32 := List.length_ofFn
theorem row_len (i : ℕ) : (zeroRow O i).length = 140 := by simp [zeroRow, check_len, zeros]
theorem rows_fair : (Call.hold block false (rows O)).Fair open' O scope := fun v hv => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
  have l : (zeros 3309).length = 3309 := List.length_replicate
  refine ⟨1 :: (zeros 3309 ++ zeroRow O (i + 1)), ?_⟩
  have c : content (1 :: (zeros 3309 ++ zeroRow O (i + 1))) (3309 + scope.s.firstLen) = some (zeros 3309 ++ zeroRow O (i + 1)) := by
    rw [content, List.tail_cons, List.length_append, l, row_len, if_pos (by decide), show 3309 + scope.s.firstLen - (3309 + 140) = 0 from rfl]
    exact congrArg some (List.append_nil _)
  rw [Scope.test, if_pos ⟨rfl, rfl⟩, c, Option.filter_some, if_pos (decide_eq_true (signed _ _ (by simp at hi; omega))),
    Option.map_some, List.take_left' l, List.drop_left' l]
def tally : Tally := ⟨0, digest O scope.tab M, [some (ballot O 1), some (ballot O 2), some (ballot O 3), none], [], [], 0⟩
theorem rows_filled : filled O false (rows O) = { Gather.new O scope M with
    rows := ⟨scope.tab, tally O⟩, signed := [some (zeros 3309), some (zeros 3309), some (zeros 3309), none] } := by
  have read (i : ℕ) : readBallot scope.s 0 (zeroRow O i) = .ok (ballot O i) := by
    have := readBallot_parts (s := scope.s) (lock := 0) (check_len O i) (sp := zeros 16) List.length_replicate (row := [0, 0]) (show 2 = 2 from rfl)
      (tags := zeros 40) List.length_replicate []
    rwa [List.append_nil] at this
  have n : scope.s.n = 4 := rfl
  have fl : scope.s.firstLen = 140 := rfl
  simp [filled, rows, Gather.add, Gather.new, Rows.add, Rows.new, Tally.add, Tally.new, Tally.Has, Tally.ballot, row_len, read, n, fl,
    List.replicate, bind, Except.bind, pure, Except.pure, tally]
theorem opens : ∃ head y, Rows.open O scope.s ⟨scope.tab, tally O⟩ [1, 2, 3, 4] = (some (head, [1, 2, 3]), y) := by
  have g : (tally O).guess scope.s [1, 2, 3] = [0, 0] := by
    simp [Tally.guess, show scope.s.f = 1 from rfl, List.range_succ, Tally.ballot, tally, ballot, carry, Finset.sum_range_succ,
      Refine.RangeKeys.Spec.lagrange, Refine.RangeKeys.Spec.points]
  have v (i : ℕ) : valueAt ([0, 0] : List F) i = 0 := by simp [valueAt, Finset.sum_range_succ]
  have ps : scope.s.parties = [1, 2, 3, 4] := rfl
  have pick (p : ℕ → Prop) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : ¬ p 4) : scope.s.parties.filter p = [1, 2, 3] := by
    simp [ps, h1, h2, h3, h4]
  have passes (u n) : scope.s.parties.filter (Tally.Passes O { tally O with opened := u, tests := n } · [0, 0]) = [1, 2, 3] :=
    pick _ ⟨_, rfl, by rw [v]; rfl⟩ ⟨_, rfl, by rw [v]; rfl⟩ ⟨_, rfl, by rw [v]; rfl⟩ nofun
  have o : (tally O).open O scope.s [1, 2, 3, 4] = { tally O with opened := [0, 0], tests := 1 } := by
    have f : firstOf (tally O).Has scope.s.t [1, 2, 3, 4] = [1, 2, 3] := by
      simp [firstOf, show scope.s.t = 3 from rfl, Tally.Has, Tally.ballot, tally]
    rw [Tally.open, f, if_neg (by rw [Tally.present, pick (tally O).Has rfl rfl rfl nofun]; simp [tally]; decide), if_pos ⟨rfl, rfl⟩, if_pos, g]
    · rfl
    · rw [Tally.Keeps, g]; exact (congrArg List.length (passes [] 0)).ge
  have fits : scope.s.parties.filter (Tally.Fits O { tally O with opened := [0, 0], tests := 1 }) = [1, 2, 3] :=
    (List.filter_congr fun i _ => by simp [Tally.Fits]).trans (passes [0, 0] 1)
  exact ⟨_, _, by rw [Rows.open, o, if_neg nofun, fits]; rfl⟩
end Forming
open Forming

theorem formsAll : FormsAll := fun O => by
  refine ⟨open', scope, ⟨⟨by decide, by decide⟩, rfl, List.length_replicate, nofun⟩, rfl, fun st hst => ?_⟩
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (three (zeros 3309))
  have same (k) : (filled O k plains).message = M := by cases k <;> rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl
  · refine ⟨[.hold block false plains], List.forall_mem_singleton.2 ⟨plains_fair O false, _, _, _, rfl, covers⟩, 0 :: 0 :: l, ?_, rfl⟩
    refine (held O false plains (same _)).symm ▸ make_out O _ _ _ ?_
    simp [Work.make, plains_kind, hl, Cert.bytes, start]
  · refine ⟨[.hold block true plains], List.forall_mem_singleton.2 ⟨plains_fair O true, _, _, _, rfl, covers⟩, 2 :: 0 :: l, ?_, rfl⟩
    refine (held O true plains (same _)).symm ▸ ?_
    have shut : (filled O true plains).rows.open O scope.s [1, 2, 3, 4] = (none, (filled O true plains).rows) := by
      have : (filled O true plains).rows.tally.open O scope.s [1, 2, 3, 4] = (filled O true plains).rows.tally := by
        rw [Tally.open, if_pos (.inr (by
          simp [filled, plains, Gather.add, Gather.set, Gather.new, Rows.new, Tally.new, Tally.present, Tally.Has, Tally.ballot,
            show scope.s.parties = [1, 2, 3, 4] from rfl, show scope.s.t = 3 from rfl, show scope.s.n = 4 from rfl, List.replicate]))]
      rw [Rows.open, this]; rfl
    simp [Work.make, Work.salted, shut, Gather.set, plains_kind, hl, none', Cert.bytes, start]
  · obtain ⟨head, y, e⟩ := opens O
    obtain ⟨-, c, read, -⟩ := open_reads (M := M) List.length_replicate rfl rfl (.inl rfl) e
    refine ⟨[.hold block false (rows O)], List.forall_mem_singleton.2 ⟨rows_fair O, _, _, _, rfl, covers⟩, 0 :: (Cert.salted l (head.drop 64)).bytes, ?_, rfl⟩
    refine (held O false (rows O) (by rw [rows_filled]; rfl)).symm ▸ make_out O _ _ _ ?_
    have fixed (g : Gather) (a : g.message = M) (b : g.signed = [some (zeros 3309), some (zeros 3309), some (zeros 3309), none]) :
        g.fixed open' O scope head [1, 2, 3] = some c.accept := by
      rw [Gather.fixed, a, toOption_eq.2 read, Option.filter_some, if_pos, Option.map_some]
      refine decide_eq_true fun i hi => ?_
      have : i = 1 ∨ i = 2 := by simpa using (show i ∈ [1, 2] from hi)
      exact ⟨zeros 3309, by rcases this with rfl | rfl <;> simp [b], signed _ _ (by omega)⟩
    rw [rows_filled]
    simp only [Work.make, Gather.new, show scope.s.n = 4 from rfl, List.replicate, none', Work.salted, e, Option.isSome_none,
      Bool.false_eq_true, if_false]
    rw [fixed _ rfl rfl]
    simp [Gather.chosen, hl, start]

end Refine.ChainLocked
