import MoulinHelped.Proof.CallWalkGather
import MoulinHelped.Proof.CallWireRun
import MoulinHelped.Proof.LinkKeepStep
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
variable {G : Setup} {β : Type} {k : Kit G} {g : Fix'} {z z' : St G} {l l' : Link G} {e : ℕ} {n : ℕ × ℕ} {s : Outgoing G OutputShares}

def Counts (l : Link G) (e : ℕ) (n : ℕ × ℕ) : Prop := (l.attempts = 0 ∧ l.fast = false ∧ e = l.n ∧ 17 ≤ e ∧ n = (2816, 0)) ∨
  (l.attempts ≠ 0 ∧ l.fast = false ∧ e + l.start = l.n ∧ e ≤ 5 ∧ n = (0, 1536 * l.attempts))
theorem Counts.like (h : Counts l e n) (u : Like l l') : Counts l' e n := by
  unfold Counts; rw [u.tries, u.n, u.start, u.short]; exact h
theorem fields_kind (b : Batch l.task) (k0 : l.task.slots = 0) (h : Counts l e n) (he : e ≤ 5 ∨ e = 17 ∨ e = 18) :
    ((e = 1 ∨ e = 17) ∧ ∃ name y, l.fields = [.batched name y] ∧ span y = n) ∨
    (¬ (e = 1 ∨ e = 17) ∧ e ≠ 5 ∧ ∃ name f, l.fields = [.echo name l.task.partyList l.task.partyList f []]) ∨
    (e = 5 ∧ ∃ f, l.fields = [.toCoordinator l.task.partyList f]) := by
  obtain ⟨S, key, ⟨K, k, w, T⟩, ht⟩ := b.form
  obtain rfl : k = 0 := by rwa [ht] at k0
  rcases h with ⟨h1, -, rfl, h3, rfl⟩ | ⟨h1, hs, h2, h3, rfl⟩
  · rw [Link.fields, if_pos h1]
    obtain h | h : l.n = 17 ∨ l.n = 18 := by omega
    · exact .inl ⟨.inr h, _, _, by rw [h, ht]; rfl, rfl⟩
    · exact .inr (.inl ⟨by omega, by omega, _, _, by rw [h, ht]; rfl⟩)
  · rw [Link.fields, if_neg h1, hs, if_neg (by decide), show l.n - l.start = e by omega]
    interval_cases e
    exacts [.inr (.inl ⟨by omega, by omega, _, _, rfl⟩), .inl ⟨by omega, _, _, rfl, rfl⟩, .inr (.inl ⟨by omega, by omega, _, _, rfl⟩),
      .inr (.inl ⟨by omega, by omega, _, _, rfl⟩), .inr (.inl ⟨by omega, by omega, _, _, rfl⟩), .inr (.inr ⟨rfl, _, rfl⟩)]
theorem fields_like (u : Like l l') (h : Counts l e n) (live : l'.live = l.live) (taken : e = 5 → l'.taken = l.taken) :
    l'.fields = l.fields := by
  rw [Link.fields, Link.fields, u.t, u.n, u.tries, u.start, live, u.short]
  rcases h with ⟨h1, -⟩ | ⟨h1, hs, h2, h3, -⟩
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1, hs, if_neg (by decide), if_neg (by decide), show l.n - l.start = e by omega]
    interval_cases e
    iterate 5 rfl
    rw [taken rfl]
def lively (l : Link G) (s : Outgoing G OutputShares) : Link G := { l with live := liveAt s l.live }
theorem lively_like (l : Link G) (s : Outgoing G OutputShares) : Like l (lively l s) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Like.symm (h : Like l l') : Like l' l :=
  ⟨h.t.symm, h.parts.symm, h.rid.symm, h.dg.symm, h.nu.symm, h.audited.symm, h.n.symm, h.start.symm, h.tries.symm, h.short.symm⟩
theorem gather_congr (h : l'.task = l.task) (v o x) : gather l' v o x = gather l v o x := by unfold gather; rw [h]
def wordsOf (l : Link G) (w : Party G → Option Bytes) (j : Party G) : Parts G := ((w j).bind (parts l j)).getD []
abbrev Fits (l : Link G) (j : Party G) (d : Bytes) : Prop := (parts l j d).isSome
def pointsAt (s : Outgoing G OutputShares) (l : Link G) (M : Party G → Parts G) (j : Party G) : Vals :=
  if s.spread ∨ s.echo = ∅ then (M j).toCoordinator else (M j).values fun f => some (f.entry l.task j)
theorem pointsAt_eq (s : Outgoing G OutputShares) (M) : pointsAt s l M = pointsOf l M (s.spread ∨ s.echo = ∅) :=
  funext fun _ => by by_cases h : s.spread ∨ s.echo = ∅ <;> simp only [pointsAt, pointsOf, h, if_true, if_false]
def flown (S : List (Party G)) (k : Broadcast G → (Party G → Vals) → PostCommit G β) (s : Outgoing G OutputShares) (l : Link G) (w : Party G → Option Bytes) (c : Party G → ℕ)
    (due : Option Vals) : Coordinator G (Finding G ⊕ Option β × Link G × (Party G → ℕ)) :=
  let M := wordsOf l w; let points := pointsAt s l M
  let names := l.task.partyList.filter fun j => ∃ d ∈ due, points j ≠ codeword l.task.f d (G.point j)
  if (sortMessages l w (Fits l) S).Nonempty then pure (.inl (sortMessages l w (Fits l) S)) else
  if names ≠ [] then pure (.inl { blamed := names }) else
  (if s.lists ∨ s.echo = ∅ then fit G.point l.task.parties l.task.f points else some 0).elim (pure (.inl { misfit := points })) fun f =>
    if s.echo = ∅ then pure (.inr (none, l, c)) else let v := formReply l M []
    taking l v >>= fun y => coordAfterCommit S (k y.2.1 (if s.spread then fun j => codeword l.task.f (points j) (G.point l.party) else y.2.1.list))
      { y.1 with taken := (List.range l.live).countP fun n => (f 0 n).1 = 1 } v (fun j => .reply (c j) v.common (v.own j))
      false false c (if s.spread then f 0 else none)
theorem elim_of {γ : Type} {δ : Type 1} {o o' : Option γ} {a y : δ} {f : γ → δ} (h : o = o') (u : o'.elim a f = y) : o.elim a f = y := h ▸ u
variable {S : List (Party G)}
theorem late_fly (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G β) (v x new opens c due) :
    coordAfterCommit S (.send s k) l v x new opens c due = gather l v opens x >>= fun y => flown S k s (lively l s) y.1 (if new then y.2 else c) due := by
  obtain ⟨body, echo, lists, spread, step⟩ := s
  cases step
  all_goals
    rw [coordAfterCommit]
    refine congrArg₂ (fun (p : Coordinator G _) f => p >>= f) (gather_congr rfl ..) (funext fun ⟨w, at'⟩ => ?_)
    unfold flown
    refine if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_)
    split
    all_goals rename_i h; symm
    · refine elim_of h ?_; rfl
    · refine elim_of (Option.eq_none_iff_forall_ne_some.2 h) ?_; rfl
def lastReply (S : List (Party G)) (b : Option β) (l : Link G) (v : View G) (x : Party G → ByteMove G) (c : Party G → ℕ) :
    Coordinator G (Finding G ⊕ Option β × Link G × (Party G → ℕ)) := gather l v false x >>= fun y =>
  let z : Finding G := if b.isSome then sortMessages { l with task := l.task.among (l.task.parties \ l.task.signers) } y.1 (Fits l) S else {}
  let f : Finding G := { z with disputes := (sortMessages l y.1 (fun _ _ => True) S).disputes }
  pure (if f.Nonempty then .inl f else .inr (b, l, c))
theorem late_done (b : β) (v x new opens c due) : coordAfterCommit S (.done b) l v x new opens c due = lastReply S (some b) l v x c := by
  rw [coordAfterCommit]; rfl
theorem late_fail (v x new opens c due) : coordAfterCommit S (.fail : PostCommit G β) l v x new opens c due = lastReply S none l v x c := by
  rw [coordAfterCommit] <;> first | rfl | nofun
theorem fitted_words {w} (h : ¬ (sortMessages l w (Fits l) S).Nonempty) : Fitted l (wordsOf l w) := fun j => by
  unfold wordsOf
  by_cases hj : j ∈ l.task.parties
  · obtain ⟨d, e, -, u⟩ := taken_none h hj
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 u
    exact .inl ⟨d, by simp [e, hp]⟩
  · rcases e : (w j).bind (parts l j) with _ | p
    · exact .inr ⟨hj, rfl⟩
    · obtain ⟨d, -, u⟩ := Option.bind_eq_some_iff.1 e
      exact .inl ⟨d, u⟩
theorem entry_cut (hz : Good k g z) {c e : ℕ} {name f a} (at' : z.1.links[c]? = some l) (op : l.isOpen) (he : l.runBelow = .inr e)
    (ha : (lt z.2).runs[e]? = some a) (hj : l.party ∈ l.task.parties)
    (hf : l.fields = [.echo name l.task.partyList l.task.partyList f []]) (hs : l.fast = false) :
    cut (Form.span f) (l.last.entry l.party) = l.last.entry l.party := by
  have r := (hz.1.2 l (List.mem_of_getElem? at')).2
  rw [he] at r
  obtain ⟨a', ha', -, -, dg, -, -, tidy, -, w⟩ := r
  cases ha.symm.trans ha'
  have w := w op
  rw [hs] at w
  obtain ⟨m', f', live, -, w2, w3, w4, w5⟩ := w
  have sh := w5.1 l.taken
  have len := (digest_len dg).1
  rw [w4, show (if l.attempts = 0 then a.transcript.past.length else a.transcript.past.length - 1) = l.n by split_ifs at len ⊢ <;> omega,
    ← fields_eq, hf] at sh
  have := sh.2.2 _ l.party tidy (mem_olds.2 hj)
  rw [← w3, sh.2.1] at this
  simpa [Field.entry] using this.symm
end MoulinHelped.ByteBlame.Road
