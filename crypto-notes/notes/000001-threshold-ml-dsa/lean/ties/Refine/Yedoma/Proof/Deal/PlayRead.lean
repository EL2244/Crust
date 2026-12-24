import Refine.Yedoma.Proof.Deal.Steps
/-! # The code follows the reads of words and of their sums -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open Refine.SeedEngine (Words64)
variable [X : Engine]

/-- A piece only reads, has the lanes of its run, and holds residues. -/
theorem piece_iff {D : Dealing} {long values : Bool} {x : Lanes} {r : X.Run} {a : List ℕ × X.Run} (h : D.piece long values x r = some a) :
    a.2 = r ∧ a.1.length = x.2.2 ∧ (∀ y ∈ a.1, y < modulusOf long) ∧ ∃ h : x.1 < D.entries.length,
      (D.entries[x.1].source = none ∧ a.1 = .replicate x.2.2 0 ∨ ∃ w l, D.entries[x.1].source = some w ∧ deal.read r w values = ok l ∧
        (l.val = [] ∧ a.1 = .replicate x.2.2 0 ∨
          l.val ≠ [] ∧ x.2.1 + x.2.2 ≤ l.val.length ∧ a.1 = nats ((l.val.drop x.2.1).take x.2.2))) := by
  have pos : 0 < modulusOf long := by cases long <;> simp [modulusOf, Common.q]
  simp only [Dealing.piece, run_bind, run_entry, run_need, run_pure] at h
  obtain ⟨e, s, ⟨hi, he⟩, all, t, h1, u, t', ⟨h2, h3⟩, h4⟩ := h
  cases he; cases h3; cases h4
  cases hs : D.entries[x.1].source with
  | none =>
    rw [hs] at h1; cases h1
    exact ⟨rfl, by simp, by simp [pos], hi, .inl ⟨hs, by simp⟩⟩
  | some w =>
    rw [hs] at h1
    obtain ⟨l, e, -, small, h⟩ := read_iff.1 h1
    cases h
    by_cases c : l.val = []
    · exact ⟨rfl, by simp [c, nats], by simp [c, nats, pos], hi, .inr ⟨w, l, hs, e, .inl ⟨c, by simp [c, nats]⟩⟩⟩
    · have c' : nats l.val ≠ [] := by simpa [nats] using c
      have h2 : x.2.1 + x.2.2 ≤ l.val.length := by simpa [c'] using h2
      refine ⟨rfl, by simp [c']; omega, fun y hy => ?_, hi, .inr ⟨w, l, hs, e, .inr ⟨c, h2, by simp [c, nats]⟩⟩⟩
      simp only [c', if_false] at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take hy))
      exact small z hz

/-- What word gives: the run is unchanged, and the list has one residue for each lane. -/
theorem word_iff {D : Dealing} {L : Lines} {w : ℕ} {values : Bool} {r : X.Run} {a : List ℕ × X.Run} (h : D.word L w values r = some a) :
    a.2 = r ∧ L.count < lanes ∧ a.1.length = L.count ∧ (∀ y ∈ a.1, y < modulusOf L.long) ∧ ∃ h : w < L.words.length,
      (L.words[w].map (·.2.2)).sum = L.count ∧ ∃ m, L.words[w].mapM (D.piece L.long values) r = some (m, r) ∧ a.1 = m.flatten := by
  simp only [Dealing.word, run_bind, run_entry, run_need, run_map] at h
  obtain ⟨e, s, ⟨hi, he⟩, u, t, ⟨⟨h1, h2⟩, h3⟩, m, t', h4, h5⟩ := h
  cases he; cases h3; cases h5
  obtain ⟨rfl, all⟩ := mapM_reads (fun c a t e => (piece_iff e).1) h4
  refine ⟨rfl, h2, ?_, fun y hy => ?_, hi, h1, m, h4, rfl⟩
  · rw [← h1, List.length_flatten]
    congr 1
    clear h4 h1
    generalize L.words[w] = l at all
    induction all with
    | nil => rfl
    | cons e _ ih => simp [ih, show _ = _ from (piece_iff e).2.1]
  · obtain ⟨p, hp, hy⟩ := List.mem_flatten.1 hy
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hp
    exact (piece_iff (List.Forall₂.get all (all.length_eq ▸ hi') hi')).2.2.1 y hy

omit X in
theorem sum_take_le (l : List ℕ) (i : ℕ) (h : i < l.length) : (l.take i).sum + l[i] ≤ l.sum := by
  rw [← List.sum_take_succ l i h, ← List.sum_take_add_sum_drop l (i + 1)]; omega

theorem word_follows (d : deal.Dealing) (D : Dealing) (h : IsDealing d D) (r : X.Run) (l : deal.Lines) (w : Usize) (values : Bool) :
    Tells (deal.Dealing.word d r l w values) (D.word (.of l) w.val values r) (secret · = ·.1) := by
  intro a run
  obtain ⟨-, small, -, -, hw, sum, m, run', ea⟩ := word_iff run
  have big := lanes_le
  have hw' : w.val < l.words.val.length := by simpa [Lines.of] using hw
  have ew : (Lines.of l).words[w.val] = triples (l.words.val[w.val]).val := by simp [Lines.of, triples]
  rw [ew] at sum run'
  have ee := (entries_eq h).1
  unfold deal.Dealing.word deal.Dealing.word_loop
  step with count_spec l (by omega) as ⟨n, hn⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 n rfl as ⟨v, hv, _⟩
  step as ⟨out, ho⟩
  step as ⟨runs, hr⟩
  rw [← hr] at sum run'
  refine map_follows _ _ (triples runs.val) (fun (s : Secrets × Usize) y t => t = r ∧ s.2.val = y.flatten.length ∧
    s.2.val = (((triples runs.val).map (·.2.2)).take y.length).sum ∧ secret s.1 = y.flatten ++ .replicate (n.val - s.2.val) 0) _ _ _
    (by simp [triples]) run' ⟨rfl, rfl, by simp, by simp [secret, ho, hv, nats]⟩ ?_ ?_
  · rintro i it it' ⟨o, k⟩ y t z u hi e hy ⟨rfl, h1, h2, h3⟩ step'
    obtain ⟨rfl, lz, -, he, cases⟩ := piece_iff step'
    have hi' : i.val < runs.val.length := by simpa [triples] using hi
    have le := sum_take_le ((triples runs.val).map (·.2.2)) i.val (by simpa using hi)
    have next := List.sum_take_succ ((triples runs.val).map (·.2.2)) i.val (by simpa using hi)
    simp only [List.getElem_map] at le next
    dsimp only at h1 h2 h3 lz cases
    rw [hy] at h2
    have ex : (triples runs.val)[i.val] = ((runs.val[i.val]).1.val, (runs.val[i.val]).2.1.val, (runs.val[i.val]).2.2.val) := by simp [triples]
    simp only [ex] at lz he cases le next
    have lo : o.val.val.length = n.val := by
      have := congrArg List.length h3
      simp only [secret, nats_length, List.length_append, List.length_replicate] at this; omega
    simp only [deal.Dealing.word_loop.body, e, bind_tc_ok]
    step as ⟨runs', hr'⟩
    obtain rfl : runs' = runs := by rw [hr, hr']
    step as ⟨en, from', len, hx⟩
    simp only [← hx] at lz he cases le next
    have he' : en.val < d.entries.val.length := by simpa [ee] using he
    step as ⟨ent, hent⟩
    have es : D.entries[en.val].source = ent.source := by simp [ee, hent, Entry.of]
    rw [es] at cases
    have zeros : z = .replicate len.val 0 → secret o = (y ++ [z]).flatten ++ .replicate (n.val - (k.val + len.val)) 0 := fun ez => by
      rw [h3, ez, List.flatten_append, List.flatten_singleton, List.append_assoc, List.replicate_append_replicate]
      congr 2; omega
    have fin : ∀ o' : Secrets, secret o' = (y ++ [z]).flatten ++ .replicate (n.val - (k.val + len.val)) 0 →
        (do let at1 ← k + len; ok (cont (it', o', at1)) : Result (ControlFlow _ Secrets)) ⦃ x => ∃ x', x = cont (it', x') ∧
          x'.2.val = (y ++ [z]).flatten.length ∧ x'.2.val = (((triples runs'.val).map (·.2.2)).take (y ++ [z]).length).sum ∧
          secret x'.1 = (y ++ [z]).flatten ++ .replicate (n.val - x'.2.val) 0 ⦄ := fun o' ho' => by
      step as ⟨k', hk'⟩
      exact ⟨_, rfl, by simp [hk', h1, lz], by rw [List.length_append, hy, List.length_singleton, next, hk', h2], by rw [hk']; exact ho'⟩
    rcases cases with ⟨hs, ez⟩ | ⟨s, all, hs, er, ⟨em, ez⟩ | ⟨em, fits, ez⟩⟩
    · simp only [hs, bind_tc_ok]
      exact fin o (zeros ez)
    · simp only [hs, er, bind_tc_ok, bind_assoc]
      step as ⟨b, hb⟩
      have : b = true := by simp [hb, em]
      simp only [this, if_true, bind_tc_ok]
      exact fin o (zeros ez)
    · simp only [hs, er, bind_tc_ok, bind_assoc]
      step as ⟨b, hb⟩
      have : b = false := by
        cases b
        · rfl
        · exact (em (List.length_eq_zero_iff.1 (by simpa using hb))).elim
      simp only [this, Bool.false_eq_true, if_false, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      have := all.property
      step as ⟨p, hp⟩
      step as ⟨sl, b0, b1, b2⟩
      obtain ⟨sl, back⟩ := sl
      dsimp only at b0 b1 b2 ⊢
      refine spec_bind (Pₘ := fun x : Secrets => secret x = (y ++ [z]).flatten ++ .replicate (n.val - (k.val + len.val)) 0) ?_ fin
      step as ⟨p', hp'⟩
      step as ⟨src, s1, s2⟩
      have : sl.length = src.length := by omega
      step as ⟨cp, hcp⟩
      have ez' : nats src.val = z := by rw [ez, s1, hp', List.slice, Nat.add_sub_cancel_left]
      have ls : src.val.length = len.val := by rw [← lz, ← ez', nats_length]
      have pre : (nats o.val.val).take k.val = y.flatten := by
        have := congrArg (List.take k.val) h3
        rwa [List.take_left' h1.symm] at this
      have post : (nats o.val.val).drop (k.val + len.val) = .replicate (n.val - (k.val + len.val)) 0 := by
        have := congrArg (List.drop (k.val + len.val)) h3
        rw [← List.drop_drop (l := _ ++ _), List.drop_left' h1.symm, List.drop_replicate] at this
        rw [secret] at this; rw [this]; congr 1; omega
      show nats (back cp).val = _
      rw [b2, hcp, show (o.val.setSlice! k.val src.val).val = o.val.val.setSlice! k.val src.val from Slice.setSlice!_val _ _ _, List.setSlice!, ls, show min len.val (o.val.val.length - k.val) = len.val by omega,
        List.take_of_length_le ls.le, List.flatten_append, List.flatten_singleton, ← pre, ← post, ← ez']
      simp [nats]
  · rintro it it' ⟨o, k⟩ e ⟨-, h1, h2, h3⟩
    simp only [deal.Dealing.word_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨o, rfl, ?_⟩
    have len := mapM_length run'
    dsimp only at h2 h3
    rw [len, List.take_of_length_le (by simp), sum] at h2
    rw [h3, ea, h2, hn]; simp

theorem mixed_follows (d : deal.Dealing) (D : Dealing) (h : IsDealing d D) (r : X.Run) (l : deal.Lines) :
    Tells (deal.Dealing.mixed d r l) (D.mixed (.of l) r) (secret · = ·.1) := by
  intro a run
  simp only [Dealing.mixed, run_bind, run_need, run_pure] at run
  obtain ⟨all, t, run, u, t', ⟨⟨h1, h2⟩, h3⟩, h4⟩ := run
  cases h3; cases h4
  obtain ⟨rfl, each⟩ := mapM_reads (fun c a t e => (word_iff e).1) run
  have len : (Lines.of l).words.length = l.words.val.length := by simp [Lines.of]
  have loop : deal.Dealing.mixed_loop ⟨0#usize, l.words.len⟩ d t l.long l.groups l.each l.pools l.words (alloc.vec.Vec.new _) ⦃ v =>
      secrets v.val = all ⦄ := by
    unfold deal.Dealing.mixed_loop
    refine map_follows _ _ (List.range (Lines.of l).words.length) (fun (v : alloc.vec.Vec Secrets) y s => s = t ∧ secrets v.val = y) _ _ _
      (by simp [len]) run ⟨rfl, rfl⟩ ?_ ?_
    · rintro i it it' v y s z u hi e hy ⟨rfl, hv⟩ step'
      simp only [List.getElem_range] at step'
      simp only [deal.Dealing.mixed_loop.body, e, bind_tc_ok]
      step with word_follows d D h s l i false _ step' as ⟨x, hx⟩
      have : v.val.length < Usize.max := by
        have := congrArg List.length hv
        have := l.words.property
        simp only [secrets, List.length_map, List.length_range] at *; omega
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, (word_iff step').1, by simp [secrets, hv', ← hv, hx]⟩
    · rintro it it' v e ⟨-, hv⟩
      simp only [deal.Dealing.mixed_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨v, rfl, hv⟩
  have pos : 0 < D.code.words := by cases D.code <;> simp [Code.words]
  have facts : ∀ x ∈ all, (Lines.of l).count < lanes ∧ x.length = (Lines.of l).count ∧ ∀ y ∈ x, y < modulusOf l.long := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := word_iff (List.Forall₂.get each (each.length_eq ▸ hi) hi)
    exact ⟨this.2.1, this.2.2.1, this.2.2.2.1⟩
  have la : all.length = D.code.words := by rw [← h1, ← each.length_eq]; simp
  have small := (facts all[0] (List.getElem_mem _)).1
  unfold deal.Dealing.mixed
  step with loop as ⟨v, hv⟩
  obtain ⟨m, em, hm⟩ : ∃ m : U32, (if l.long then ok mldsa.ring.Q else ok seed_engine.fp.MOD) = ok m ∧ m.val = modulusOf l.long := by
    cases l.long
    · exact ⟨_, rfl, by simp [seed_engine.fp.MOD, modulusOf]⟩
    · exact ⟨_, rfl, by simp [mldsa.ring.Q, modulusOf, Common.q]⟩
  simp only [em, bind_tc_ok]
  have bound : 0 < m.val ∧ m.val < 2 ^ 30 := by rw [hm]; cases l.long <;> simp [modulusOf, Common.q]
  step with Proof.mixes d.code D.code h.1 h.2.1 (alloc.vec.Vec.deref v) m (Lines.of l).count bound.1 bound.2 small
    (by rw [← h2]; exact Dvd.intro_left _ rfl) (by simpa [← hv, secrets] using la) (fun x hx => by
      have := facts (secret x) (by rw [← hv]; exact List.mem_map_of_mem (by simpa using hx))
      exact ⟨by simpa [secret] using this.2.1, fun a ha => hm ▸ this.2.2 _ (List.mem_map_of_mem ha)⟩) as ⟨o, ho⟩
  step as ⟨z, hz⟩
  rw [secret, hz, ho, hm, ← hv]
  simp only [deref_val]; rfl

end Refine.Yedoma.Deal
