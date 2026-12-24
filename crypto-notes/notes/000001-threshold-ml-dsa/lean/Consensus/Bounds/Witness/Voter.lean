import Consensus.Bounds.Proof.Restore
/-! # A chain of four that is live in both senses, and safe as long as no disk is restored -/
noncomputable section
namespace Consensus.Bounds.Witness
open Classical Finset
set_option linter.unusedSimpArgs false

/-- A party votes once at each height and notes the vote on its disk. An input names the height, the block, a collector
and the time. A collector that has heard three votes sends a certificate. A message is (certificate?, height, block). -/
abbrev voter : Code (Fin 4) where
  Memory := Finset (Fin 4 × ℕ × Bool)
  Disk := ℕ → Option Bool
  Input := ℕ × Bool × Fin 4 × ℕ
  Message := Bool × ℕ × Bool
  boot _ _ := ∅
  step p s
    | .inl (h, b, c, _) =>
      if s.2 h = none then ((s.1, Function.update s.2 h (some b)), [(c, false, h, b)]) else (s, [])
    | .inr (q, false, h, b) =>
      ((insert (q, h, b) s.1, s.2),
        if 3 ≤ #{x | (x, h, b) ∈ insert (q, h, b) s.1} then [(p, true, h, b)] else [])
    | .inr (_, true, _) => (s, [])
  clock i := i.2.2.2
abbrev ledger : Ledger voter where
  Block := Bool
  Request := Unit
  shows m h b := m = (true, h, b)
  holds b _ := b = true
def start : World voter := ⟨fun _ => (∅, fun _ => none), fun _ => ∅, ∅⟩

def round (a b c : Fin 4) (h : ℕ) (x : Bool) (t : ℕ) : List (Event voter) :=
  [.input a (h, x, a, t), .input b (h, x, a, t), .input c (h, x, a, t),
    .deliver a a (false, h, x), .deliver b a (false, h, x), .deliver c a (false, h, x)]

theorem round_works {a b c : Fin 4} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (h : ℕ) (x : Bool) (t : ℕ)
    (w : World voter) (hw : w.state = start.state) :
    w.Runs (round a b c h x t) ∧ Final ledger (w.after (round a b c h x t)) h x := by
  have three : 3 ≤ #({y | y = c ∨ y = b ∨ y = a} : Finset (Fin 4)) := by
    have : ({y | y = c ∨ y = b ∨ y = a} : Finset (Fin 4)) = {c, b, a} := by ext; simp
    rw [this, card_eq_three.2 ⟨c, b, a, bc.symm, ac.symm, ab.symm, rfl⟩]
  refine ⟨?_, (a, a, true, h, x), ?_, rfl⟩
  · simp [round, World.Runs, World.Enabled, World.next, World.move, voter, hw, start, ab, ac, bc, ab.symm, ac.symm,
      bc.symm]
  · simp [round, World.next, World.move, voter, hw, start, ab, ac, bc, ab.symm, ac.symm, bc.symm, three]

theorem round_plain {a b c : Fin 4} {A : Finset (Fin 4)} (hA : A = {a, b, c}) (h x t) :
    PlainOn A (round a b c h x t) := by
  simp [PlainOn, round, Event.Plain, Event.party, hA]

theorem round_times (a b c : Fin 4) (h x t) : times (round a b c h x t) = [t, t, t] := rfl

theorem round_forward (a b c : Fin 4) (h x t) : Forward (round a b c h x t) := by simp [Forward, round_times]

theorem live_beside_silent : LiveBesideSilent ledger start 1 () := by
  intro Z hZ
  obtain ⟨a, b, c, ab, ac, bc, e⟩ := card_eq_three.1 (show #Zᶜ = 3 by simp [card_compl, hZ])
  obtain ⟨r1, r2⟩ := round_works ab ac bc 0 true 0 start rfl
  exact ⟨_, 0, true, round_plain (by convert e) _ _ _, r1, round_forward _ _ _ _ _ _, r2, rfl⟩

theorem live_after_restart : LiveAfterRestart ledger start 1 1 () := by
  intro S Z _ hS hZ h wait
  obtain ⟨a, b, c, ab, ac, bc, e⟩ := card_eq_three.1 (show #Zᶜ = 3 by simp [card_compl]; omega)
  obtain ⟨s, rfl⟩ := card_eq_one.1 hS
  obtain ⟨r1, r2⟩ := round_works ab ac bc h false wait (start.next (.restart s))
    (by funext p; by_cases hp : p = s <;> simp [World.next, World.move, start, voter, hp])
  refine ⟨[], round a b c h false wait, false, by simp [PlainOn], round_plain (by convert e) _ _ _, ?_, ?_,
    by simp [round_times], ?_, by simp [ledger]⟩
  · simpa [World.Runs, World.Enabled] using r1
  · simpa [Forward, times] using round_forward a b c h false wait
  · simpa using r2

/-- What holds in each world of a run in which only the parties of B are rewound. -/
structure Sound (B : Finset (Fin 4)) (w : World voter) : Prop where
  heard : ∀ p, ∀ s ∈ w.copies p, ∀ q h b, (q, h, b) ∈ s.1 →
    ∃ c, (q, c, false, h, b) ∈ w.sent
  noted : ∀ p ∉ B, ∀ c h b, (p, c, false, h, b) ∈ w.sent → (w.state p).2 h = some b
  cert : ∀ p c h b, (p, c, true, h, b) ∈ w.sent → 3 ≤ #{q | ∃ c, (q, c, false, h, b) ∈ w.sent}

theorem sound_move {B : Finset (Fin 4)} {w : World voter} (h : Sound B w) (p : Fin 4) (r)
    (h1 : ∀ q k b, (q, k, b) ∈ r.1.1 → ∃ c, (q, c, false, k, b) ∈ w.sent)
    (h2 : p ∉ B → ∀ c k b, (p, c, false, k, b) ∈ w.sent ∨ (c, false, k, b) ∈ r.2 → r.1.2 k = some b)
    (h3 : ∀ c k b, (c, true, k, b) ∈ r.2 → 3 ≤ #{q | ∃ c, (q, c, false, k, b) ∈ w.sent}) :
    Sound B (w.move p r) := by
  have up : w.sent ⊆ (w.move p r).sent := Set.subset_union_left
  have grow : ∀ k b, #{q | ∃ c, (q, c, false, k, b) ∈ w.sent} ≤ #{q | ∃ c, (q, c, false, k, b) ∈ (w.move p r).sent} :=
    fun k b => card_le_card fun q hq => by
      simp only [mem_filter, mem_univ, true_and] at hq ⊢
      exact hq.imp fun c hc => up hc
  refine ⟨fun q s hs x k b hx => ?_, fun q hq c k b hs => ?_, fun q c k b hs => ?_⟩
  · by_cases e : q = p
    · subst e
      rcases hs with rfl | hs
      · exact (h1 x k b (by simpa [World.move] using hx)).imp fun c hc => up hc
      · exact (h.heard q s (by simpa [World.move] using hs) x k b hx).imp fun c hc => up hc
    · exact (h.heard q s (by simpa [World.copies, World.move, e] using hs) x k b hx).imp fun c hc => up hc
  · by_cases e : q = p
    · subst e
      simpa [World.move] using h2 hq c k b (by simpa [World.move] using hs)
    · simpa [World.move, e] using h.noted q hq c k b (by simpa [World.move, e] using hs)
  · rcases hs with hs | hs
    · exact (h.cert q c k b hs).trans (grow k b)
    · exact (h3 c k b hs.2).trans (grow k b)

theorem sound_next {B : Finset (Fin 4)} {w : World voter} (h : Sound B w) (e : Event voter) (he : w.Enabled e)
    (ok : e.Plain ∨ ∃ p ∈ B, ∃ s, e = .rewind p s) : Sound B (w.next e) := by
  have now := fun p => h.heard p _ (Set.mem_insert _ _)
  rcases ok with ok | ⟨p, hp, s, rfl⟩
  · cases e with
    | input p i =>
      obtain ⟨k, b, c, t⟩ := i
      by_cases hk : (w.state p).2 k = none
      · refine sound_move h p _ (by simpa [voter, hk] using now p) (fun hp c' k' b' hs => ?_) (by simp [voter, hk])
        simp only [voter, hk, if_true, List.mem_singleton, Prod.mk.injEq, true_and] at hs ⊢
        rcases hs with hs | ⟨-, rfl, rfl⟩
        · have := h.noted p hp c' k' b' hs
          have ne : k' ≠ k := fun e => by simp [e, hk] at this
          simpa [ne] using this
        · simp
      · refine sound_move h p _ (by simpa [voter, hk] using now p) (fun hp c' k' b' hs => ?_) (by simp [voter, hk])
        simpa [voter, hk] using h.noted p hp c' k' b' (by simpa [voter, hk] using hs)
    | deliver q p m =>
      obtain ⟨_ | _, k, b⟩ := m
      · have h1 : ∀ x k' b', (x, k', b') ∈ insert (q, k, b) (w.state p).1 →
            ∃ c, (x, c, false, k', b') ∈ w.sent := by
          intro x k' b' hx
          rcases mem_insert.1 hx with e | hx
          · cases e; exact ⟨p, he⟩
          · exact now p x k' b' hx
        refine sound_move h p _ h1 (fun hp c' k' b' hs => ?_) (fun c' k' b' hs => ?_)
        · refine h.noted p hp c' k' b' (hs.resolve_right ?_)
          simp only [voter]; split_ifs <;> simp
        · simp only [voter] at hs
          split_ifs at hs with h3
          · simp only [List.mem_singleton, Prod.mk.injEq, true_and] at hs
            obtain ⟨-, rfl, rfl⟩ := hs
            refine h3.trans (card_le_card fun x hx => ?_)
            simp only [mem_filter, mem_univ, true_and] at hx ⊢
            exact h1 x _ _ hx
          · simp at hs
      · exact sound_move h p _ (now p) (fun hp c' k' b' hs => h.noted p hp c' k' b' (by simpa [voter] using hs))
          (by simp [voter])
    | _ => exact ok.elim
  · exact sound_move h p _ (h.heard p s he) (fun hn => (hn hp).elim) (by simp)

theorem sound_after {B : Finset (Fin 4)} : ∀ (es : List (Event voter)) (w : World voter), Sound B w → w.Runs es →
    (∀ e ∈ es, e.Plain ∨ ∃ p ∈ B, ∃ s, e = .rewind p s) → Sound B (w.after es)
  | [], _, h, _, _ => h
  | e :: es, _, h, hr, ok =>
    sound_after es _ (sound_next h e hr.1 (ok e (by simp))) hr.2 fun e' he => ok e' (by simp [he])

theorem safe_without_restore : SafeUnderRestore ledger start 1 0 := by
  intro B S es hB hS hr _ ok h b b' ⟨⟨p, c, m⟩, hm, e⟩ ⟨⟨p', c', m'⟩, hm', e'⟩
  obtain rfl := card_eq_zero.1 hS
  cases e; cases e'
  have s := sound_after es start ⟨by simp [start, World.copies], by simp [start], by simp [start]⟩ hr
    fun e he => by simpa using ok e he
  have c1 := s.cert p c h b hm
  have c2 := s.cert p' c' h b' hm'
  set V : Finset (Fin 4) := {q | ∃ c, (q, c, false, h, b) ∈ (start.after es).sent}
  set V' : Finset (Fin 4) := {q | ∃ c, (q, c, false, h, b') ∈ (start.after es).sent}
  have : #B < #(V ∩ V') := by
    have := card_union_add_card_inter V V'
    have := card_le_univ (V ∪ V')
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨q, hq, hn⟩ := exists_mem_notMem_of_card_lt_card this
  simp only [V, V', mem_inter, mem_filter, mem_univ, true_and] at hq
  obtain ⟨⟨x, hx⟩, y, hy⟩ := hq
  exact Option.some.inj ((s.noted q hn x h b hx).symm.trans (s.noted q hn y h b' hy))

/-- The run that forks, at the chain of four: party 3 is rewound, party 0 is restored, and the steps of the code are those
of two honest rounds. -/
theorem restore_forks : ∃ es, start.Runs es ∧ Forward es ∧
    (∀ e ∈ es, e.Plain ∨ (∃ s, e = .rewind 3 s) ∨ ∃ d, e = .restore 0 d) ∧
    (plains es).Perm (round 0 1 3 0 true 0 ++ round 0 2 3 0 false 0) ∧
    Final ledger (start.after es) 0 true ∧ Final ledger (start.after es) 0 false := by
  obtain ⟨r1, m, hm, hs⟩ := round_works (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide) 0 true 0 start rfl
  obtain ⟨r2, m', hm', hs'⟩ := round_works (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide) 0 false 0
    (start.next (.restart 0)) (by funext p; by_cases hp : p = 0 <;> simp [World.next, World.move, start, voter, hp])
  obtain ⟨es, e1, e2, e3, e4, -, e5⟩ := restoreRun_holds _ voter start {0} {1} {2} (round 0 1 3 0 true 0) []
    (round 0 2 3 0 false 0) (round_plain (by ext p; fin_cases p <;> simp) _ _ _) r1 (round_forward _ _ _ _ _ _)
    (by simp [PlainOn]) (round_plain (by ext p; fin_cases p <;> simp) _ _ _)
    (by simpa [World.Runs, World.Enabled] using r2) (by simpa [Forward, times] using round_forward 0 2 3 0 false 0)
    (by simp [round_times])
  refine ⟨es, e1, e2, fun e he => (e3 e he).imp_right (Or.imp ?_ ?_), by simpa using e4, ⟨m, e5 ▸ .inl hm, hs⟩,
    ⟨m', e5 ▸ .inr (by simpa using hm'), hs'⟩⟩
  · rintro ⟨p, hp, s, rfl⟩
    obtain rfl : p = 3 := by fin_cases p <;> simp at hp ⊢
    exact ⟨s, rfl⟩
  · rintro ⟨p, hp, d, rfl⟩
    obtain rfl : p = 0 := by simpa using hp
    exact ⟨d, rfl⟩

/-- The same chain, where a block is a number and votes name its digest, the last bit. -/
abbrev named : Ledger voter where
  Block := ℕ
  Request := Unit
  shows m h b := m = (true, h, b.bodd)
  holds b _ := b.bodd = true

/-- Where two blocks share a digest, safety over all runs fails with no restore and no rewind. -/
theorem shared_digest_forks (f j : ℕ) (hf : f ≤ 4) (hj : j ≤ 4) : ¬ SafeUnderRestore named start f j := by
  intro safe
  obtain ⟨B, -, hB⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 4))) (n := f) (by simpa using hf)
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 4))) (n := j) (by simpa using hj)
  obtain ⟨r, m, hm, hs⟩ := round_works (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) 0 false 0 start rfl
  have : (0 : ℕ) = 2 := safe B S _ hB hS r (round_forward _ _ _ _ _ _) (fun e he => .inl (round_plain rfl _ _ _ e he).1) 0 0 2
    ⟨m, hm, hs⟩ ⟨m, hm, hs⟩
  omega

end Consensus.Bounds.Witness
