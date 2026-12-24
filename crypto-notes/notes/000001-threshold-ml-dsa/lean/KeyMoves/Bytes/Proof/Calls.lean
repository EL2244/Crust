import KeyMoves.Bytes.Proof.CallsStr

/-! # Bytes and symbols: the calls of the adversary -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} (X : Case F) (C : Picks (On T)) (i : Bool)
open Case

theorem move_barred {x} (h : Tr.barred x = true) (ev) : X.MoveOk C i (.act x ev) := by
  refine moveOk_none (fun z u m => ?_) fun v => if_neg fun e => by simp [h] at e
  obtain ⟨_, mode, _⟩ := u
  obtain rfl : mode = {} := m
  have w : Wire x := by cases x <;> cases h <;> trivial
  simp only [onBytes, toldB, told, world, if_pos w]
  cases x <;> cases h <;> cases i <;> rfl
theorem move_check (K j w σ) : X.MoveOk C i (.check K j w σ) := by
  refine moveOk_call (c := signed (fun _ => σ) K j w) (ans := fun r => if r = some true then some ([], []) else none)
    (told_call (ans := fun r => if r = some true then some ([], []) else none) fun _ => rfl) (fun _ => rfl) (.note ..)
    (fun v b => .still ?_ _) fun k u s s' tr v e h => ⟨_, .note h.base.fine, fun b e₁ le pub q => ?_⟩
  · unfold Tr.passes; dsimp only
    cases (X.G.com K).line j
    exacts [.pure _, (Still.get _).bind fun _ => .pure _]
  obtain ⟨rfl, q⟩ := q
  obtain ⟨o, sim, a, c⟩ := signed_sim (S := (· = .hash (e₁.book.word X.G w))) (ev := fun _ => σ) (K := K) (j := j) q.kept.word rfl
  refine ⟨(· = .hash (e₁.book.word X.G w)), o, (·.Has (.hash (e₁.book.word X.G w))), fun _ e => e ▸ ⟨pub.salts w, nofun⟩, sim, fun u' n has => ?_⟩
  refine (Says.passes (n := .sig ..) n.fine h.view (fun l => has ?_) fun y m => ((h.base.sigs y (h.signed ▸ m)).imp fun _ a => ⟨a.1, a.2.up n.le⟩)).map fun ok _ _ r => ⟨?_, ?_⟩
  · rw [Option.isSome_iff_ne_none, ne_eq, c]; intro e; simp [e] at l
  · simp only [r.1, a, h.signed, decide_eq_true_eq]
  · rintro _ rfl - ⟨⟩
theorem move_val (s d) : X.MoveOk C i (.val s d) := by
  refine moveOk_call (c := ask (.val (some (.own s), d))) (ans := fun r => r.map fun a => ([a], [])) (told_call fun _ => rfl) (fun _ => rfl) .label
    (fun v b => .still ?_ _) fun k u s₀ s' tr v e h => ⟨_, .label C i h.base.fine, fun b e₁ le pub q => ?_⟩
  · unfold Tr.value; split
    exacts [(Still.read _).map _, (Still.act rfl).map _]
  obtain ⟨rfl, q, g⟩ := q
  have spot : X.Stays u.book (·.spot X.G (some (.own s), d)) (e₁.book.spot X.G (some (.own s), d)) := fun c l f => by
    simp only [Book.spot, ((q.kept.mono (l' := [d]) (by simp)).name c l f :), (under_stays h le pub q g c l f :)]
  refine ⟨(· = .priv (some (.own s), d)), some _, fun b => ∀ σ, e₁.book.spot X.G (some (.own s), d) = .inr σ → b.Has σ,
     fun _ e => e ▸ ⟨trivial, nofun⟩, (val_gives spot fun σ e => spot_priv e).sim', fun u' n has => ?_⟩
  replace has := has rfl
  refine Says.map (Q := fun a _ => a = X.value (e₁.book.spot X.G (some (.own s), d))) ?_ fun _ _ _ r => ⟨by rw [r]; rfl, by rintro _ rfl - ⟨⟩⟩
  unfold Tr.value
  split <;> rename_i e <;> rw [e]
  · cases spot_priv e
    exact (Says.read n.fine (has _ e) trivial nofun).map fun _ _ _ r => by rw [r.1]; rfl
  · simp only [Book.spot] at e
    split at e <;> cases e
    rename_i w no hw
    refine (Says.reading (vals := [X.t (some (e₁.book.under X.G s (e₁.book.name X.G d)), e₁.book.name X.G d)]) rfl fun s₁ o => ?_).map fun _ _ _ r => by rw [r]; rfl
    simp [KeyMoves.step, hw, ← X.G.word_some hw]
    rw [if_pos (o.knows (under_known h pub _))]; rfl
theorem move_weights (d) : X.MoveOk C i (.weights d) := by
  refine moveOk_call (c := ask (.val (some .common, d))) (ans := fun r => r.map fun a => ([a], [])) (told_call fun _ => rfl) (fun _ => rfl) (.note ..)
    (fun v b => .still ?_ _) fun k u s₀ s' tr v e h => ⟨_, .note h.base.fine, fun b e₁ le pub q => ?_⟩
  · unfold Tr.weights; split
    exacts [(Still.act rfl).map _, (Still.read _).map _]
  obtain ⟨rfl, q⟩ := q
  have spot : X.Stays u.book (·.spot X.G (some .common, d)) (e₁.book.spot X.G (some .common, d)) := fun c l f => by
    simp only [Book.spot, (q.kept.name c l f :)]
  refine ⟨(· = .priv (some .common, d)), some _, fun b => ∀ σ, e₁.book.spot X.G (some .common, d) = .inr σ → b.Has σ,
     fun _ e => e ▸ ⟨trivial, nofun⟩, (val_gives spot fun σ e => spot_priv e).sim', fun u' n has => ?_⟩
  replace has := has rfl
  refine Says.map (Q := fun a _ => a = X.value (e₁.book.spot X.G (some .common, d))) ?_ fun _ _ _ r => ⟨by rw [r]; rfl, by rintro _ rfl - ⟨⟩⟩
  unfold Tr.weights
  split <;> rename_i a
  · have f := h.base.fine
    have c := a.choose_spec
    generalize a.choose = y at c
    obtain ⟨w, e⟩ := h.base.wf.word f (f.name_eq.1 ((q.kept.name _ le_rfl f).trans c)).1
    obtain ⟨w', e'⟩ := h.base.wf.word f (y := .chain (X.G.H (.order y.1)) y.2) (by
      cases w <;> simp only [Book.word, reduceCtorEq, Word.weights.injEq] at e; exact (f.name_eq.1 e).1)
    have sound := h.base.sound (.hash (.order y.1)) (by
      cases w' <;> simp only [Book.word, reduceCtorEq, Word.chain.injEq] at e'; exact (f.name_eq.1 e'.1).1)
    refine (Says.reading (vals := [X.t (some .common, e₁.book.name X.G d)]) rfl fun s₁ o => ?_).map fun _ _ _ r => by
      rw [r, Book.spot, if_pos ⟨_, _, c⟩]; rfl
    have : ∀ nc ∈ y.1.salts, F.n ≤ nc.1 ∨ nc.2 < (s₁.place nc.1).count := by rw [o.1]; exact sound
    simp [KeyMoves.step, c]
    rw [if_pos fun a b m => this (a, b) m]; rfl
  · have e : e₁.book.spot X.G (some .common, d) = .inr (.priv (some .common, d)) := if_neg fun ⟨o, v, c⟩ => a ⟨(o, v), c⟩
    exact (Says.read n.fine (has _ e) trivial nofun).map fun _ _ _ r => by rw [r.1, e]; rfl
theorem move_str (o) : X.MoveOk C i (.str o) := by
  cases o
  case own => exact moveOk_none (fun _ _ _ => rfl) fun _ => rfl
  case prf => exact move_prf _ _
  case mac => exact move_mac _ _
  case cell => exact move_cell _ _
  case pad => exact move_pad _ _
  all_goals exact move_plain rfl

end KeyMoves.Bytes
