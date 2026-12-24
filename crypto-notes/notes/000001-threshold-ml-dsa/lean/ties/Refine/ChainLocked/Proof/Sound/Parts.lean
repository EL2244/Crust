import Refine.ChainLocked.Proof.Base
import Refine.Freshet.Proof.Progress.Lists
import Refine.Freshet.Proof.Progress.Verify
/-! # Parts of the proof that all that a node forms passes: messages, lists and heads -/
noncomputable section
namespace Refine.ChainLocked
open Common Rust Spec Classical
open _root_.Consensus (Suite Proposal Digest quorum)
open Refine.Chain (Listed SignedBy encodeList)
open Refine.Freshet Refine.Freshet.Spec Refine.Freshet.Progress
open Refine.RangeKeys.Spec (cut)

theorem be_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : be n a = be n b) : a = b := by
  have := congrArg (fun x => number x.reverse) h
  simp only [be, List.reverse_reverse, number_le] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem message_inj {d : Digest} {p r : Proposal} (h : message d p = message d r) : p = r := by
  simp only [message, Spec.note, List.append_assoc] at h
  obtain ⟨e1, h⟩ := List.append_inj h (by simp)
  obtain ⟨-, h⟩ := List.append_inj h rfl
  obtain ⟨-, h⟩ := List.append_inj h rfl
  obtain ⟨e2, h⟩ := List.append_inj h (by simp)
  obtain ⟨e3, e4⟩ := List.append_inj h (by simp)
  have b (x y : _root_.Consensus.U64) (e : be 8 x.val = be 8 y.val) : x = y := Fin.ext (be_inj x.2 y.2 e)
  cases p; cases r
  simp only [Proposal.mk.injEq]
  exact ⟨b _ _ e2, b _ _ e1, b _ _ e3, e4⟩

/-- The list of a quorum names members at whose places its signatures stand. -/
theorem quorumList_listed {l : List (Option Bytes)} {x : Bytes} (hn : l.length ≤ 1024) (long : ∀ σ, some σ ∈ l → σ.length = 3309)
    (h : quorumList l = some x) : ∃ c, Listed l.length (quorum l.length) x c ∧ ∀ y ∈ c, l[y.1]? = some (some y.2) := by
  simp only [quorumList] at h
  split_ifs at h with many
  generalize hc : (l.zipIdx.filterMap fun x => x.1.map (x.2, ·)) = c at h many
  have at' : ∀ y ∈ c, l[y.1]? = some (some y.2) := fun y hy => by
    obtain ⟨z, hz, e⟩ := List.mem_filterMap.1 (hc ▸ hy)
    obtain ⟨σ, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [← e1]; exact List.mem_zipIdx_iff_getElem?.1 hz
  have rises : c.Pairwise (·.1 < ·.1) := by
    rw [← hc]
    refine List.Pairwise.filterMap (R := fun a b => a.2 < b.2) _ (fun a b hab y hy z hz => ?_) ?_
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hy
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hz
      exact hab
    · have : (l.zipIdx.map (·.2)).Pairwise (· < ·) := by rw [List.zipIdx_map_snd]; exact List.pairwise_lt_range' 1
      exact List.pairwise_map.1 this
  refine ⟨_, ⟨hn, List.length_take_of_le many, rises.sublist (List.take_sublist ..), fun y hy => ?_, (Option.some.inj h).symm⟩,
    fun y hy => at' y (List.mem_of_mem_take hy)⟩
  have := at' y (List.mem_of_mem_take hy)
  exact ⟨(List.getElem?_eq_some_iff.1 this).1, long _ (List.mem_of_getElem? this)⟩

variable [Lock] {S : Suite} {O : Oracles} {C : Scope}
theorem toOption_eq {ε α} {x : Except ε α} {a} : x.toOption = some a ↔ x = .ok a := by cases x <;> simp [Except.toOption]
theorem opened_iff {M l poly : Bytes} {y} : C.opened S O M l poly = some y ↔ ∃ c, readClaim O C.s M (C.tab ++ poly) = .ok c ∧
    (∃ who, Listed C.s.n C.s.t l who ∧ ∀ x ∈ who, SignedBy S C.K C.d (c.body O (x.1 + 1)) x.1 x.2) ∧ y = (C.tab ++ poly, c.accept) := by
  simp only [Scope.opened, Option.map_eq_some_iff, Option.filter_eq_some_iff, toOption_eq, decide_eq_true_eq]
  exact ⟨fun ⟨c, ⟨a, b⟩, e⟩ => ⟨c, a, b, e.symm⟩, fun ⟨c, a, b, e⟩ => ⟨c, ⟨a, b⟩, e.symm⟩⟩
theorem readClaim_parts {s : Setting} {M head : Bytes} {c} (h : readClaim O s M head = .ok c) :
    c.message = M ∧ c.salt.length = 48 := by
  simp only [readClaim] at h
  split_ifs at h
  cases e : readElems head 64 (s.f + 1) <;> simp only [e, bind, Except.bind, pure, Except.pure] at h <;> cases h
  exact ⟨rfl, List.length_ofFn⟩
theorem opened_parts {M l poly : Bytes} {y} (h : C.opened S O M l poly = some y) :
    y.1 = C.tab ++ poly ∧ y.2.message = M ∧ y.2.salt.length = 48 := by
  obtain ⟨c, e, -, rfl⟩ := opened_iff.1 h
  exact ⟨rfl, readClaim_parts e⟩

/-- What opened rows give: the head reads as a claim, and each named voter has a ballot whose check is that of the claim. -/
theorem open_reads {s : Setting} {x y : Rows} {M head : Bytes} {order who : List ℕ} (ht : x.tab.length = 64) (hl : x.tally.lock = 0)
    (hd : x.tally.dig = digest O x.tab M) (h0 : Refine.Freshet.Settled O s x.tally) (h : x.open O s order = (some (head, who), y)) :
    head = x.tab ++ head.drop 64 ∧ ∃ c, readClaim O s M head = .ok c ∧
      ∀ i ∈ who, 1 ≤ i ∧ ∃ b ∈ x.tally.ballot i, c.body O i = statement x.tab b.check M := by
  have h := congrArg Prod.fst h
  simp only [Rows.open] at h
  split_ifs at h with ne
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨wide, -⟩ := (open_settled h0 order).resolve_left ne
  obtain ⟨e1, e2, e3⟩ := open_keeps (O := O) (s := s) x.tally order
  generalize x.tally.open O s order = z at *
  have elems : readElems (x.tab ++ encs z.opened) 64 (s.f + 1) = .ok z.opened :=
    readElems_ok.2 ⟨wide, by rw [cut, List.drop_left' ht, List.take_of_length_le (by rw [encs_length, wide])]⟩
  refine ⟨by rw [List.drop_left' ht], ⟨x.tab, x.tally.dig, z.opened, salt O x.tally.dig z.opened, M⟩, ?_, fun i hi => ?_⟩
  · rw [readClaim, if_neg (not_not.2 (by rw [List.length_append, ht, encs_length, wide]; rfl)), elems]
    simp only [bind, Except.bind, pure, Except.pure, List.take_left' ht, ← hd]
  · obtain ⟨hp, hf⟩ := List.mem_filter.1 (List.mem_of_mem_take hi)
    obtain ⟨-, b, hb, c⟩ := of_decide_eq_true hf
    refine ⟨(mem_parties.1 hp).1, b, by rwa [Tally.ballot, ← e3], ?_⟩
    rw [Claim.body, ← hl, ← e1, ← e2, ← c]

/-- A new ballot leaves the others, and is read from the head of the vote. -/
theorem add_parts {s : Setting} {x y : Rows} {i : ℕ} {v : Bytes} (hl : x.tally.lock = 0) (hn : x.tally.ballots.length = s.n)
    (h : x.add s (i + 1) v = .ok y) : i < s.n ∧ x.tally.ballot (i + 1) = none ∧ ∃ b : Ballot, b.check = v.take 32 ∧
      y = { x with tally := { x.tally with ballots := x.tally.ballots.set i (some b) } } := by
  simp only [Rows.add, Tally.add] at h
  split_ifs at h with a b c <;> try cases h
  cases e : readBallot s x.tally.lock v <;> simp only [e, bind, Except.bind, pure, Except.pure] at h <;> cases h
  rename_i b'
  refine ⟨by omega, by simpa [Tally.Has] using c, b', ?_, rfl⟩
  simp only [readBallot, hl, if_true] at e
  cases f : readElems v (32 + 16) (s.f + 1) <;> simp only [f, bind, Except.bind, pure, Except.pure] at e <;> cases e
  rfl

end Refine.ChainLocked
