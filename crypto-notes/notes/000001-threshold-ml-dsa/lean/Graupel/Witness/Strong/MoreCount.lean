import Graupel.Witness.Strong.MoreLog
import Graupel.Witness.Strong.MoreSpec
import Graupel.Witness.Strong.Tie
/-! # Graupel: without a collision of the hash, each answered attempt has one mark at most -/
noncomputable section
namespace Graupel.Control.More
open Classical Finset Function Common Common.Threshold
open Graupel.Mirror (marksVal eventVal pickVal)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {g : (z : Oracle) → z.Ans} {w : Log (scheme F T N)}
  {c : Conf F T N} {l : Seen E} {h : Threshold.Holding types} {msg μ m m' : Bytes} {y : Digest × Attempt}
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood

variable (g w h msg μ) in
/-- An answer of step W2 shows m as the hash that the answered attempt y picked. -/
def Marks (m : Bytes) (y : Digest × Attempt) : Prop := ∃ (i : Party) (q : Request types), ∃ run o z n I x p,
  Event.step (S := scheme F T N) i run (.inr (Input.openers o)) (Output.valueShares z) n ∈ w.events ∧
  w.Started i run (.sign q) ∧ q.aux = .inr (y.1, I) ∧ bodiesOf F T N w i y.1 = some x ∧ q.share = h ∧ q.msg = msg ∧
  AnsweredOn F T N w q o y.2 ∧ (pickVal g w.pub.A μ q.signers y.1 x o y.2).join = some p ∧ m = List.ofFn p.1
theorem marks_of_mem (u : m ∈ (w.events.map (eventVal F T N g w h msg μ)).flatten) : ∃ y, Marks g w h msg μ m y := by
  obtain ⟨_, a₀, b⟩ := List.mem_flatten.1 u
  obtain ⟨e, ev, rfl⟩ := List.mem_map.1 a₀
  unfold eventVal at b
  split at b
  swap; · cases b
  next i run o z n =>
  cases k : requestOf F T N w i run <;> rw [k] at b
  · cases b
  next r =>
  obtain ⟨q, rid⟩ := r
  cases k' : bodiesOf F T N w i rid <;> simp only [k', Option.elim] at b
  · cases b
  obtain ⟨a, -, b⟩ := List.mem_filterMap.1 b
  split_ifs at b with v
  swap; · cases b
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 b
  obtain ⟨e, ev', u⟩ := List.exists_of_findSome?_eq_some k
  split at u
  swap; · cases u
  split_ifs at u with same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨⟨_, I⟩, aux, e⟩ := Option.map_eq_some_iff.1 u
  cases e
  exact ⟨(_, a), _, _, _, o, z, n, I, _, p, ev, ⟨_, _, ev'⟩, Sum.getRight?_eq_some_iff.1 aux, k', v.1, v.2.1, v.2.2, hp, rfl⟩
variable (tied : Tied c l) (named : Named c)
include tied named
/-- What the log holds of a party that answered step W2 on the request q. -/
theorem signer {i run q x z n rid I} (ev : Event.step (S := scheme F T N) i run x (Output.valueShares z) n ∈ c.log.events)
    (began : c.log.Started i run (.sign q)) (aux : q.aux = .inr (rid, I)) :
    i ∈ q.signers ∧ (∀ h, (model F T N).Honest c.log h i) ∧ ∃ t, q.signers = t.signers ∧ Binds F l rid t := by
  obtain ⟨⟨q', v, k, k', n', a⟩, -⟩ := tied.second _ _ _ _ _ ev
  cases named.once _ _ _ _ began ⟨_, _, a⟩
  obtain ⟨_, b, mem⟩ := named.noted i run v ⟨_, _, _, a, (tied.clean _ _ _ _ _ a).2 ▸ .head _⟩
  cases named.once _ _ _ _ began b
  obtain ⟨_, t, _, _, _, _, e, aux', d, bound, -⟩ := tied.first _ _ _ _ _ _ _ a
  cases e; cases aux.symm.trans aux'
  exact ⟨mem, fun _ => ⟨⟨i, rfl, trivial⟩, fun ⟨_, e, bad, _⟩ => (tied.clean _ _ _ _ _ a).1 ((e : _ = i) ▸ bad)⟩, t, d, bound⟩
/-- What the log holds of a party that finished the request q. -/
theorem finisher {i q view o v' rid I} (u : Finished F T N c.log (view, o, v') i q) (aux : q.aux = .inr (rid, I)) :
    ∃ run z b μ, Opened c.log i run q view ∧ (∀ a, (v' a).isSome → a ∈ I) ∧
      Event.step (S := scheme F T N) i run (.inr (Input.openers o)) (Output.valueShares z) [] ∈ c.log.events ∧
      bodiesOf F T N c.log i rid = some b ∧ .bodies rid b ∈ l ∧ .request (F.hash (.bodies rid b)) I μ ∈ l ∧
      view = F.hash (.request (F.hash (.bodies rid b)) I μ) := by
  obtain ⟨-, run, z, _, began, ⟨x, out, n, a, m⟩, second, third⟩ := u
  obtain rfl := (tied.clean _ _ _ _ _ a).2
  cases out <;> simp only [notes, List.not_mem_nil, List.mem_singleton, Note.release.injEq] at m
  subst m
  obtain ⟨_, _, _, _, b, μ, rfl, aux', -, -, a₁, a₂, a₃, a₄, -⟩ := tied.first _ _ _ _ _ _ _ a
  cases named.once _ _ _ _ began ⟨_, _, a⟩
  cases aux.symm.trans aux'
  obtain ⟨_, _, _, _, ⟨_, _, _, a'⟩, aux', held⟩ := tied.third _ _ _ _ _ third
  cases named.once _ _ _ _ began ⟨_, _, a'⟩
  cases aux.symm.trans aux'
  exact ⟨run, z, b, μ, ⟨_, _, _, a⟩, held, second, a₁, a₂, a₃, a₄⟩
theorem Marks.unique (apart : Apart F l) (u : Marks g c.log h msg μ m y) (u' : Marks g c.log h msg μ m' y) : m = m' := by
  obtain ⟨i, q, run, o, z, n, I, x, p, ev, began, aux, bodies, -, -, ⟨view, v, live, -, all⟩, pick, rfl⟩ := u
  obtain ⟨i', q', run', o', z', n', I', x', p', ev', began', aux', bodies', -, -, ⟨view', v', live', -, all'⟩, pick', rfl⟩ := u'
  obtain ⟨mem, good, t, e, bound⟩ := signer tied named ev began aux
  obtain ⟨mem', good', t', e', bound'⟩ := signer tied named ev' began' aux'
  obtain rfl := bound.unique apart bound'
  obtain ⟨_, _, b, _, -, -, -, a₁, a₂, a₃, a₄⟩ := finisher tied named (all i mem (good _)) aux
  obtain ⟨ρ, _, b', _, first, held, second, b₁, b₂, b₃, b₄⟩ := finisher tied named (all i' (e ▸ e' ▸ mem') (good' _)) aux
  obtain ⟨ρ', _, _, _, first', held', second', -⟩ := finisher tied named (all' i' mem' (good' _)) aux'
  obtain rfl := tied.alone _ _ _ _ _ _ _ _ _ _ _ first first' aux aux' (held _ live) (held' _ live')
  cases (tied.second _ _ _ _ _ second).2.2 _ _ _ second'
  cases bodies.symm.trans a₁
  cases bodies'.symm.trans b₁
  cases apart _ a₂ _ b₂ (HashInput.request.inj (apart _ a₃ _ b₃ (a₄.symm.trans b₄))).1
  rw [e, ← e', pick'] at pick
  cases pick; rfl
/-- A list of signatures with different marked hashes is no longer than the count of answered attempts. -/
theorem length_le (apart : Apart F l) {L : List Sig} (nd : L.Nodup) (marked : ∀ s ∈ L, s.ct ∈ marksVal F T N g c.log h msg)
    (one : ∀ s ∈ L, ∀ s' ∈ L, s'.ct = s.ct → s' = s) : L.length ≤ answered F T N c.log h msg := by
  choose! f hf using fun s u => marks_of_mem (marked s u)
  rw [← List.toFinset_card_of_nodup nd, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn f (fun s u => ?_) (fun s u s' u' e => ?_) (Set.toFinite _)
  · obtain ⟨_, q, _, o, _, _, I, _, _, -, -, aux, -, a, b, ⟨view, v', live, enough, all⟩, -⟩ := hf s (by simpa using u)
    exact ⟨(view, o, v'), q, I, a, b, aux, live, a ▸ enough, a ▸ all⟩
  · have u : s ∈ L := by simpa using u
    have u' : s' ∈ L := by simpa using u'
    exact one _ u' _ u ((hf s u).unique tied named apart (e ▸ hf s' u'))
/-- A longer list holds a pair that meets one of the two goals, and pairOf finds one. -/
theorem pair_wins (apart : Apart F l) {L : List Sig} (nd : L.Nodup) (long : answered F T N c.log h msg < L.length) :
    let m := marksVal F T N g c.log h msg; let y := pairOf m (h, msg, L)
    y.1.sig ∈ L ∧ y.2 ∈ L ∧ (y.1.sig.ct ∉ m ∨ y.2.ct = y.1.sig.ct ∧ y.2 ≠ y.1.sig) := by
  intro m y
  cases e : (L ×ˢ L).find? fun p => p.1.ct ∉ m ∨ p.2.ct = p.1.ct ∧ p.2 ≠ p.1 with
  | some p =>
    have a : y.1.sig = p.1 ∧ y.2 = p.2 := by simp only [y, pairOf, e, Option.getD_some, and_self]
    have found := List.find?_some e
    rw [a.1, a.2]
    exact and_assoc.1 ⟨List.mem_product.1 (List.mem_of_find?_eq_some e), of_decide_eq_true found⟩
  | none =>
    have no s u s' u' z := List.find?_eq_none.1 e (s, s') (List.mem_product.2 ⟨u, u'⟩) (decide_eq_true z)
    exact (long.not_ge (length_le tied named apart nd (fun s u => not_not.1 fun z => no s u s u (.inl z))
      fun s u s' u' z => not_not.1 fun ne => no s u s' u' (.inr ⟨z, ne⟩))).elim
end Graupel.Control.More
