import Consensus.Bounds.Proof.Runs
import Consensus.Bounds.Proof.Counts
/-! # Controls: each bound fails, or is met, where its way out says so -/
noncomputable section
namespace Consensus.Bounds.Witness
open Classical Finset
set_option linter.unusedSimpArgs false

/-! ## Erasure ends the long-range attack -/

/-- One party. Its disk says whether it holds the key. On the input true it signs if it can, on false it drops the key. -/
abbrev signer : Code Unit where
  Memory := Unit
  Disk := Bool
  Input := Bool
  Message := Unit
  boot _ _ := ()
  step _ s
    | .inl true => (s, if s.2 then [((), ())] else [])
    | .inl false => (((), false), [])
    | .inr _ => (s, [])
  clock _ := 0
def fresh : World signer := ⟨fun _ => ((), true), fun _ => ∅, ∅⟩
def Keyless (w : World signer) : Prop := (∀ s ∈ w.copies (), s.2 = false) ∧ w.sent = ∅

theorem keyless_move {w : World signer} (h : Keyless w) (s : Unit × Bool) (hs : s.2 = false) :
    Keyless (w.move () (s, [])) := by
  refine ⟨fun t ht => ?_, by simp [World.move, h.2]⟩
  rcases ht with rfl | ht
  · simpa [World.move] using hs
  · exact h.1 t (by simpa [World.move] using ht)

theorem keyless_after : ∀ (es : List (Event signer)) (w : World signer), Keyless w → w.Runs es → Keyless (w.after es)
  | [], _, h, _ => h
  | e :: es, w, h, hr => by
    have now : (w.state ()).2 = false := h.1 _ (Set.mem_insert _ _)
    refine keyless_after es _ ?_ hr.2
    cases e with
    | input p i =>
      cases i
      · exact keyless_move h _ rfl
      · cases p
        simpa [World.next, now] using keyless_move h _ now
    | deliver q p m => exact keyless_move h _ now
    | restart p => exact keyless_move h _ now
    | erase p => exact ⟨fun s hs => by
        rcases hs with rfl | hs
        · exact now
        · simp [World.next] at hs, h.2⟩
    | restore p d => obtain ⟨s, hs, rfl⟩ := hr.1; exact keyless_move h _ (h.1 s hs)
    | rewind p s => exact keyless_move h _ (h.1 s hr.1)

/-- The party can sign from the start. After it has dropped its key and erased, no run sends the signature. -/
theorem erasure_helps : (fresh.after [.input () true]).sent ≠ ∅ ∧
    ∀ es, (fresh.after [.input () false, .erase ()]).Runs es →
      ((fresh.after [.input () false, .erase ()]).after es).sent = ∅ := by
  refine ⟨Set.nonempty_iff_ne_empty.1 ⟨((), (), ()), by simp [World.next, World.move, signer, fresh]⟩, fun es hr => ?_⟩
  refine (keyless_after es _ ⟨fun s hs => ?_, ?_⟩ hr).2
  · rcases hs with rfl | hs
    · simp [World.next, World.move]
    · simp [World.next] at hs
  · simp [World.next, World.move, signer, fresh]

/-- If the input that makes the party sign is not free, as for an approval from outside, the thief does not forge. -/
theorem outside_input_helps (es : List (Event signer)) :
    ¬ Forges (C := signer) ⟨fun _ => false, fun i => i = false⟩ ⟨Unit, Unit, fun _ _ _ => True, fun _ _ => True⟩
      (stolen ⟨fun _ => false, fun i => i = false⟩ fresh {()}) es 0 () := by
  rintro ⟨hp, hf, -, x, hx, -⟩
  have none : ∀ (es : List (Event signer)) (w : World signer), (∀ e ∈ es, e.Plain) →
      (∀ p i, .input p i ∈ es → i = false) → w.sent = ∅ → (w.after es).sent = ∅ := by
    intro es
    induction es with
    | nil => intro w _ _ h; exact h
    | cons e es ih =>
      intro w hp hf h
      refine ih _ (fun e' he => hp e' (by simp [he])) (fun p i he => hf p i (by simp [he])) ?_
      have pe := hp e (by simp)
      cases e with
      | input p i => obtain rfl := hf p i (by simp); simp [World.next, World.move, h]
      | deliver q p m => simp [World.next, World.move, h]
      | _ => exact pe.elim
  rw [none es _ hp hf rfl] at hx
  exact hx

/-- One party whose key is a coin. On the input `some k` it draws the key k, and on `none` it signs with the key that it holds. -/
abbrev tosser : Code Unit where
  Memory := Unit
  Disk := Option Bool
  Input := Option Bool
  Message := Bool
  boot _ _ := ()
  step _ s
    | .inl (some k) => (((), some k), [])
    | .inl none => (s, s.2.toList.map fun k => ((), k))
    | .inr _ => (s, [])
  clock _ := 0
/-- All inputs are free, the party has drawn the key true, and the verifier accepts this key alone. -/
abbrev anyInput : Public tosser := ⟨fun _ => none, fun _ => True⟩
abbrev underTrue : Ledger tosser := ⟨Unit, Unit, fun m _ _ => m = true, fun _ _ => True⟩
def drawn : World tosser := ⟨fun _ => ((), some true), fun _ => ∅, ∅⟩

/-- The run that signs forges from the stolen state, and does not with nothing stolen. With nothing stolen another run forges, which
guesses the coin. -/
theorem theft_counts : Forges anyInput underTrue (stolen anyInput drawn {()}) [.input () none] 0 () ∧
    ¬ Forges anyInput underTrue (stolen anyInput drawn ∅) [.input () none] 0 () ∧
    Forges anyInput underTrue (stolen anyInput drawn ∅) [.input () (some true), .input () none] 0 () := by
  refine ⟨longRangeForges_holds Unit tosser anyInput underTrue drawn {()} ∅ _ 0 () (by simp)
    (by simp [PlainOn, Event.Plain, Event.party]) (fun _ _ _ => trivial) ⟨trivial, trivial⟩
    ⟨((), (), true), by simp [World.after, World.next, World.move, drawn], rfl⟩, ?_,
    by simp [Event.Plain], fun _ _ _ => trivial, ⟨trivial, trivial, trivial⟩,
    ((), (), true), by simp [World.after, World.next, World.move], rfl⟩
  rintro ⟨-, -, -, x, hx, -⟩
  simp [World.after, World.next, World.move, stolen, Public.start, drawn] at hx

/-! ## The counts are met -/

/-- Keys of equal lifetime meet the bound on paths. -/
theorem equal_lifetimes (k : ℕ) (hk : 0 < k) (l : ℝ) :
    let drawn := fun i : ℕ => i * l
    let used := fun i : ℕ => (i + 1) * l
    drawn 0 ≤ 0 ∧ (∀ i, drawn (i + 1) ≤ used i) ∧ k * l ≤ used (k - 1) ∧ ∀ i, used i - drawn i = (k * l - 0) / k := by
  have : (k : ℝ) ≠ 0 := by positivity
  refine ⟨by simp, fun i => by simp, by simp [Nat.cast_sub hk], fun i => ?_⟩
  field_simp; ring

/-- A certificate that lists the signers of each turn always blames rightly. -/
theorem lists_blame (N T a u : ℕ) (ha : a ≤ T) : ∃ blame : Fin u → (Fin u → Quorum N T) → Finset (Fin N),
    (∀ i c, #(blame i c) = a) ∧ ∀ S i, blame i (id S) ⊆ (S i).1 := by
  have : ∀ s : Quorum N T, ∃ B ⊆ s.1, #B = a := fun s => exists_subset_card_eq (s.2.symm ▸ ha)
  choose B hB using this
  exact ⟨fun i c => B (c i), fun i c => (hB _).2, fun S i => (hB _).1⟩

/-! ## Handshakes -/

/-- The prover has its module answer on the point that pick names, and the peer wants the true answer. -/
abbrev toy (n : ℕ) (pick : Fin (n + 1) → Fin (n + 1)) : Handshake where
  Coins := Fin (n + 1)
  Challenge := Fin (n + 1)
  Reply := Option (Fin (n + 1))
  Call := Fin (n + 1)
  Answer := Option (Fin (n + 1))
  challenge := id
  reply c := .ask (pick c) .ret
  accepts ω r := r = some (pick ω)

/-- If the call ignores the challenge, one early call serves for ever. -/
theorem early_call_passes (n : ℕ) : (toy n fun _ => 0).passes (table [(0, some 0)] none) = 1 := by
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [Handshake.passes, pr, toy, Calls.run, table, this]

theorem table_other {X Y : Type} (key : X → Y) (other : Y) (l : List X) (x : X) (hx : x ∉ l) :
    table (l.map fun c => (c, key c)) other x = other := by
  unfold table
  rw [List.find?_eq_none.2]
  · rfl
  · intro e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    simpa using fun h : c = x => hx (h ▸ hc)

/-- If the call is on the challenge, early calls serve their own challenges alone. -/
theorem fresh_call_heals (n : ℕ) (ahead : List (Fin (n + 1))) :
    (toy n id).passes (table (ahead.map fun c => (c, some c)) none) ≤ ahead.length / (n + 1) := by
  unfold Handshake.passes pr
  have hc : (Fintype.card (toy n id).Coins : ℝ) = n + 1 := by simp [toy]
  rw [hc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  refine le_trans (card_le_card (t := ahead.toFinset) fun ω hω => ?_) (List.toFinset_card_le ahead)
  by_contra hn
  have h : table (ahead.map fun c => (c, some c)) none ω = some ω := (@mem_filter _ _ (_) _ _).1 hω |>.2
  rw [table_other some none ahead ω (by simpa using hn)] at h
  simp at h

/-! ## Erasure where keys are drawn from coins -/

/-- One party with a key among n. On the input `some k` it draws the key k, or drops the key that it holds. On the input
`none` it signs, and the message shows which key signed. -/
abbrev drawer (n : ℕ) : Code Unit where
  Memory := Unit
  Disk := Option (Fin n)
  Input := Option (Fin n)
  Message := Fin n
  boot _ _ := ()
  step _ s
    | .inl (some k) => (((), if s.2 = none then some k else none), [])
    | .inl none => (s, s.2.toList.map fun k => ((), k))
    | .inr _ => (s, [])
  clock _ := 0
/-- The verifier accepts what the key k signed. -/
abbrev anchor {n : ℕ} (k : Fin n) : Ledger (drawer n) := ⟨Unit, Unit, fun m _ _ => m = k, fun _ _ => True⟩
def blank (n : ℕ) : World (drawer n) := ⟨fun _ => ((), none), fun _ => ∅, ∅⟩
/-- The party has drawn the key k and dropped it. -/
def dropped {n : ℕ} (k : Fin n) : World (drawer n) :=
  (blank n).after [.input () (some k), .input () (some k)]
/-- The party has also erased its earlier states. -/
def erased {n : ℕ} (k : Fin n) : World (drawer n) := (dropped k).after [.erase ()]

theorem erased_eq {n : ℕ} (k : Fin n) : erased k = blank n := by
  simp only [erased, dropped, blank, after_cons, after_nil, World.next, World.move]
  congr 1
  · funext p; simp
  · funext p; simp
  · simp

/-- Each key that a copy holds or that has signed lies in K. -/
def Among {n : ℕ} (K : Set (Fin n)) (w : World (drawer n)) : Prop :=
  (∀ s ∈ w.copies (), ∀ k, s.2 = some k → k ∈ K) ∧ ∀ x ∈ w.sent, x.2.2 ∈ K

theorem among_move {n : ℕ} {K : Set (Fin n)} {w : World (drawer n)} (h : Among K w) (r)
    (h1 : ∀ k, r.1.2 = some k → k ∈ K) (h2 : ∀ x ∈ r.2, x.2 ∈ K) : Among K (w.move () r) := by
  refine ⟨fun t ht => ?_, fun x hx => hx.elim (h.2 x) fun hx => h2 _ hx.2⟩
  rcases ht with rfl | ht
  · simpa [World.move] using h1
  · exact h.1 t (by simpa [World.move] using ht)

theorem among_after {n : ℕ} {K : Set (Fin n)} : ∀ (es : List (Event (drawer n))) (w : World (drawer n)), Among K w →
    (∀ k, .input () (some k) ∈ es → k ∈ K) → w.Runs es → Among K (w.after es)
  | [], _, h, _, _ => h
  | e :: es, w, h, hK, hr => by
    have now := h.1 _ (Set.mem_insert _ _)
    refine among_after es _ ?_ (fun k hk => hK k (by simp [hk])) hr.2
    cases e with
    | input p i =>
      cases i with
      | none =>
        refine among_move h _ now fun x hx => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact now k (Option.mem_toList.1 hk)
      | some k =>
        refine among_move h _ (fun k' hk => ?_) (by simp)
        simp only at hk
        split_ifs at hk
        cases hk
        exact hK k (by simp)
    | deliver q p m => exact among_move h _ now (by simp)
    | restart p => exact among_move h _ now (by simp)
    | erase p => exact ⟨fun s hs => by
        rcases hs with rfl | hs
        · exact now
        · simp [World.next] at hs, h.2⟩
    | restore p d => obtain ⟨s, hs, rfl⟩ := hr.1; exact among_move h _ (h.1 s hs) (by simp)
    | rewind p s => exact among_move h _ (h.1 s hr.1) (by simp)

/-- With nothing stolen, some run forges under each key: it draws the key again. -/
theorem coins_redraw {n : ℕ} (k : Fin n) :
    ∃ es, Forges ⟨fun _ => none, fun _ => True⟩ (anchor k) (stolen ⟨fun _ => none, fun _ => True⟩ (erased k) ∅) es 0 () :=
  ⟨[.input () (some k), .input () none], by simp [Event.Plain], fun _ _ _ => trivial, ⟨trivial, trivial, trivial⟩,
    ((), (), k), by simp [World.next, World.move, stolen, Public.start], rfl⟩

/-- A thief chooses its run from what is left of the party, and does not see the verifier's key. With no erasure it finds
the dropped key in a copy and forges in two steps. After the erasure the world is the same for all keys, and its run,
rewinds and restores included, forges with chance at most its length over the number of keys. -/
theorem erasure_in_chance (n : ℕ) :
    (∀ k : Fin n, (dropped k).Runs [.rewind () ((), some k), .input () none] ∧
      Final (anchor k) ((dropped k).after [.rewind () ((), some k), .input () none]) 0 ()) ∧
    ∀ thief : World (drawer n) → List (Event (drawer n)),
      pr (fun k : Fin n => (erased k).Runs (thief (erased k)) ∧
        Final (anchor k) ((erased k).after (thief (erased k))) 0 ()) ≤ (thief (blank n)).length / n := by
  refine ⟨fun k => ⟨⟨by simp [World.Enabled, World.copies, dropped, blank, World.next, World.move], trivial, trivial⟩,
    ((), (), k), by simp [World.next, World.move], rfl⟩, fun thief => ?_⟩
  simp only [erased_eq]
  generalize thief (blank n) = es
  unfold pr
  rw [Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  let keys : List (Fin n) := es.filterMap fun | .input _ i => i | _ => none
  refine le_trans (card_le_card (t := keys.toFinset) fun k hk => ?_)
    ((List.toFinset_card_le keys).trans (List.length_filterMap_le _ _))
  obtain ⟨hr, x, hx, e⟩ := (@mem_filter _ _ (_) _ _).1 hk |>.2
  have := (among_after (K := {k | k ∈ keys}) es (blank n) ⟨by simp [blank, World.copies], by simp [blank]⟩
    (fun k hk => List.mem_filterMap.2 ⟨_, hk, rfl⟩) hr).2 x hx
  exact List.mem_toFinset.2 (e ▸ this)

end Consensus.Bounds.Witness
