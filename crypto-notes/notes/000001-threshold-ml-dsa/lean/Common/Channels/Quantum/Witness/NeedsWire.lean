import Common.Channels.Quantum.Witness.NeedsBoard
/-! # The same check on real messages: the three steps of party 0

Shares and pads are bits. Party 0 has no honest peer, so it never reads the stream of an honest pair, and each fact
below holds on every path, whatever answers those streams. -/
noncomputable section
namespace Common.Channels.Quantum.Witness
open Classical Finset Function Common.Threshold Common.Channels.Witness Common.Prog Suite
open scoped ENNReal

/-- One place, shares of one bit, two parties a round and nobody who watches. -/
@[reducible] def bitRounds : Rounds ℕ := { Pl := Unit, Cx := Unit, V := ZMod 2, D := ZMod 2, ctx := id, watchers _ := ∅, N := 2 }
/-- Tags with 64 values, `m + 1` openings and `k + 1` fingerprints. The digest is the view itself, and the PRF is constant. -/
@[reducible] def bitSuite (m k : ℕ) : Suite bitRounds where
  KN := Unit
  W := ZMod 2
  Dig := bitRounds.At × List (Listed (Fin (k + 1)) (ZMod 2) (Fin (m + 1)))
  K := Unit
  Tag := Fin 64
  Rnd := Fin (m + 1)
  Fp := Fin (k + 1)
  keyOf := id
  enc := id
  dec := some
  dec_enc _ := rfl
  digest := id
  F _ _ := (0, 0, default)
/-- The place of the check, with the parties 0 and 1. -/
def at01 : bitRounds.At := ((), {0, 1})
variable {m k : ℕ} {O' β : Type} {RO' : O' → Type} {ora : (x : Empty) → Prog O' RO' Unit} {src : (bitSuite m k).Source O' RO'}
abbrev Wire (ora : (x : Empty) → Prog O' RO' Unit) (src : (bitSuite m k).Source O' RO') := (secret at01).onWire (bitSuite m k) ora src
abbrev GTab (m k : ℕ) := Unit × ℕ × Fin (m + 1) → Option (Fin (k + 1) × ZMod 2)
/-- The entries of `T` stay in `T'`. -/
def Stays (T T' : GTab m k) : Prop := ∀ x y, T x = some y → T' x = some y

theorem leaves_bind {Z α : Type} {V : Z → Type} {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β}
    (hp : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw d k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)
theorem leaves_lookup (T : GTab m k) (x) : Leaves (fun r => r.2 x = some r.1 ∧ Stays T r.2) (lookup T x : Prog O' RO' _) := by
  unfold lookup
  split
  · exact ⟨‹_›, fun _ _ => id⟩
  · refine fun y => ⟨by simp, fun x' y' e => ?_⟩
    have : x' ≠ x := fun c => by simp_all
    simp [this, e]
theorem erase01 {d : DecidableEq ℕ} : @Finset.erase ℕ d at01.2 0 = {1} := by
  ext j; simp only [at01, mem_erase, mem_insert, mem_singleton]; omega
theorem listOf01 {γ : Type} (f : ℕ → γ) : listOf at01.2 f = [f 0, f 1] := by
  rw [listOf, at01, sort_insert _ (by simp) (by simp), sort_singleton]; rfl
theorem sort01 : listOf at01.2 id = [0, 1] := listOf01 id
theorem sort1 {γ : Type} (f : ℕ → γ) : listOf {1} f = [f 1] := by rw [listOf, sort_singleton]; rfl
/-- The code of party 0 on the tables `z`. -/
abbrev runs (p : (bitSuite m k).Code β) (z : (bitSuite m k).Net × src.κ) := p.serve (serve src isOne (some 0)) z
theorem code_link (p : (bitSuite m k).Code β) (z) : ((secret at01).code (bitSuite m k) p).serve ((Wire ora src).link isOne 0) ((), z) =
    (fun r => (r.1, (), r.2)) <$> runs p z := by
  induction p generalizing z with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b z)
  | ask y k ih =>
    show ((fun r => (r.1, (), r.2)) <$> serve src isOne (some 0) y z) >>= _ = _ <$> (serve src isOne (some 0) y z >>= _)
    erw [bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem runs_stream (x z) : runs (src := src) (stream 1 x) z = pure ((0, 0, default), z) := by
  show (ite _ _ _ : Prog O' RO' _).bind _ = _
  rw [if_neg (show ¬ isOne 0 from zero_ne_one), if_pos (show isOne 1 from rfl)]; rfl
theorem runs_tags (l h z) : runs (src := src) (tagsTo 0 l (at01, h) at01.2) z = pure ([default], z) := by
  simp only [tagsTo, erase01, sort_singleton, List.mapM_cons, List.mapM_nil, serve_seq, serve_map, runs_stream, map_pure, pure_bind, serve_pure]
theorem runs_tagged (l h z) : runs (src := src) (tagged 0 l (at01, h) fun _ => default) z = pure (True, z) := by
  simp only [tagged, listOf, erase01, sort_singleton, List.mapM_cons, List.mapM_nil, serve_seq, serve_map, runs_stream, map_pure, pure_bind, serve_pure,
    List.map_cons, List.map_nil]
theorem runs_share (h z) : runs (src := src) (zeroShare 0 (·.2.1) .check (at01, h) at01.2) z = pure (0, z) := by
  simp only [zeroShare, erase01, sort_singleton, List.mapM_cons, List.mapM_nil, serve_seq, serve_map, runs_stream, map_pure, pure_bind, serve_pure]
  rfl
theorem runs_hash (j r z) : Leaves (fun u => u.2.1.G ((), j, r) = some u.1 ∧ Stays z.1.G u.2.1.G) (runs (src := src) (hashG () j r) z) :=
  leaves_bind (P := fun u => u.2.1.G ((), j, r) = some u.1 ∧ Stays z.1.G u.2.1.G)
    (leaves_bind (leaves_lookup z.1.G ((), j, r)) fun _ => id) fun _ => id
theorem runs_then {γ P} {p : (bitSuite m k).Code β} {f : β → (bitSuite m k).Code γ} {z}
    (H : Leaves (fun u => Leaves P (runs (f u.1) u.2)) (runs (src := src) p z)) : Leaves P (runs (p >>= f) z) := by
  rw [runs, serve_seq]; exact leaves_bind H fun _ => id
theorem runs_now {γ P} {p : (bitSuite m k).Code β} {f : β → (bitSuite m k).Code γ} {z b} (e : runs (src := src) p z = pure (b, z))
    (H : Leaves P (runs (f b) z)) : Leaves P (runs (p >>= f) z) := runs_then (by rw [e]; exact H)
theorem leaves_imp {Z α : Type} {V : Z → Type} {P P' : α → Prop} {p : Prog Z V α} (hp : Leaves P p) (h : ∀ a, P a → P' a) :
    Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw d k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)
/-- A step of party 0 is the test of the reply, the answer to its one act, and the messages. -/
theorem leaves_step {P} (x) (g : Config (Wire ora src)) (hc : g.log.Corrupt = isOne) (hx : x.isLeft → ∀ t, ¬ g.log.Started 0 0 t)
    (e : (bitSuite m k).Proof) (y) (he : e = x.elim (fun _ => .none) (·.2)) (hy : y = actOf at01 (fun _ => (g.state 0).1) 0 (x.map id (·.1)))
    (H : Leaves (fun u => Leaves (fun v => ∀ st : ℕ → (Wire ora src).State, (st 0).2 = v.1.2 →
      let out := (verdictOf y (answer u.1.1 e y []).1, v.1.1)
      P (some (out, []), ⟨g.log.add (.step 0 0 x out []), st, (), v.2⟩)) (runs (emitAll (emit 0 0 e) (answer u.1.1 e y []).2 u.1.2) u.2))
      (runs (hear 0 (g.state 0).2 e) g.shared.2)) : Leaves P ((wired (solo at01)).answer (.step 0 0 x) g) := by
  subst he hy
  erw [Model.answer, if_pos ⟨by rw [hc]; exact zero_ne_one, rfl, hx⟩, hc]
  intro c
  show Leaves P (((secret at01).code _ (hear 0 (g.state 0).2 _) >>= _).serve ((Wire ora src).link isOne 0) ((), g.shared.2) >>= _)
  rw [serve_seq, code_link]
  erw [bind_map_left, LawfulMonad.bind_assoc]
  refine leaves_bind H fun u H => ?_
  show Leaves P (((secret at01).code _ (emitAll _ (answer u.1.1 _ _ []).2 u.1.2) >>= _).serve ((Wire ora src).link isOne 0) ((), u.2) >>= _)
  rw [serve_seq, code_link]
  erw [bind_map_left, LawfulMonad.bind_assoc]
  refine leaves_bind H fun v H => H _ ?_
  erw [@update_self _ _ (_)]
theorem emit_one {P} {e} {l : (bitSuite m k).Local} {y z} (H : Leaves (fun v => P (([v.1.1], v.1.2), v.2)) (runs (src := src) (emit 0 0 e l y) z)) :
    Leaves P (runs (emitAll (emit 0 0 e) [y] l) z) := runs_then H
/-- The state of party 0 after its commitment `c` with the opening `r`, and after the list `L`. -/
structure At (g : Config (Wire ora src)) (c : Fin (k + 1) × ZMod 2) (r : Fin (m + 1)) (L : Option (ℕ → Fin (k + 1) × ZMod 2)) : Prop where
  (bad : g.log.Corrupt = isOne) (own : (g.state 0).2.own at01 = some ([], c, r)) (got : (g.state 0).2.got at01 = L)
  (live : ¬ (g.state 0).2.dead at01) (fits : ∃ y, g.shared.2.1.G ((), 0, r) = some y ∧ y.1 = c.1)
theorem corrupt_add {w : Log (Wire ora src)} (h : w.Corrupt = isOne) (i n x o t) : (w.add (.step i n x o t)).Corrupt = isOne :=
  (funext fun _ => propext ⟨fun c => (List.mem_cons.1 c).resolve_left (fun e => by cases e), .tail _⟩).trans h
theorem small {d : DecidableEq ℕ} : #(@Union.union _ (@Finset.instUnion ℕ d) at01.2 (bitRounds.watchers at01.1)) ≤ 2 := by
  simp [at01]
theorem member : bitRounds.Member 0 at01 := ⟨by simp [at01], small⟩
theorem start (g : Config (Wire ora src)) (hc : g.log.Corrupt = isOne) (hs : ∀ t, ¬ g.log.Started 0 0 t) (hl : (g.state 0).2 = .init _) :
    Leaves (fun u => ∃ c r, u.1 = some ((False, [.commitment c [default]]), []) ∧ At u.2 c r none ∧ Stays g.shared.2.1.G u.2.shared.2.1.G)
      ((wired (solo at01)).answer (.step 0 0 (.inl (.other ()))) g) := by
  refine leaves_step _ g hc (fun _ => hs) .none (.commit at01 (g.state 0).1) rfl rfl (emit_one ?_)
  rw [hl]
  erw [emit, if_pos ⟨member, id⟩]
  refine runs_now (runs_share _ _) fun r => runs_now (p := pure r) rfl
    (runs_then (leaves_imp (runs_hash 0 r _) fun u ⟨e, st⟩ => runs_now (runs_tags _ _ _) ?_))
  refine fun s hs => ⟨_, r, rfl, ⟨corrupt_add hc .., ?_, ?_, ?_, u.1, e, rfl⟩, st⟩ <;> erw [hs]
  exacts [@update_self _ _ (_) .., rfl, id]
theorem release {g : Config (Wire ora src)} {c r} (h : At g c r none) (L) (hL : L 0 = c) :
    Leaves (fun u => u.1 = some ((True, [.opening r [default]]), []) ∧ At u.2 c r (some L) ∧ u.2.shared = g.shared)
      ((wired (solo at01)).answer (.step 0 0 (.inr (false, .commitments at01 L fun _ => default))) g) := by
  refine leaves_step _ g h.bad (fun c => by cases c) (.commitments at01 L fun _ => default) (.release at01) rfl rfl ?_
  erw [hear, h.own]
  dsimp only
  erw [if_neg (by simp [h.live, h.got])]
  refine runs_now (runs_tagged _ _ _) ?_
  show Leaves _ (runs (emitAll _ (answer (True ∧ L 0 = c) _ _ []).2 _) _)
  erw [answer, if_pos ⟨⟨trivial, hL⟩, rfl, List.not_mem_nil⟩]
  refine emit_one ?_
  simp only [emit, h.own]
  refine runs_now (runs_tags _ _ _) ?_
  refine fun s hs => ⟨rfl, ⟨corrupt_add h.bad .., ?_, ?_, ?_, h.fits⟩, rfl⟩ <;> erw [hs] <;> simp [Local.after, h.own, h.live, hL]
theorem passes {g : Config (Wire ora src)} {c r L} (h : At g c r (some L)) (hL : L 0 = c) {y₀ y₁ r₁}
    (h₀ : g.shared.2.1.G ((), 0, r) = some y₀) (h₁ : g.shared.2.1.G ((), 1, r₁) = some y₁) (f₁ : y₁.1 = (L 1).1)
    (sum : (c.2 - y₀.2) + ((L 1).2 - y₁.2) = 0) : Leaves (fun u => Passed at01 (plain u.2.log))
      ((wired (solo at01)).answer (.step 0 0 (.inr (true, .openings at01 (fun j => if j = 0 then r else r₁) fun _ => default))) g) := by
  obtain ⟨y, e, f₀⟩ := h.fits
  cases h₀.symm.trans e
  have basis : (g.state 0).2.basis 0 at01 (fun j => if j = 0 then r else r₁) = some ([], L) := by
    rw [Local.basis, if_neg (not_lt.2 small), h.own]; simp [h.got]
  have opens (j r y c) (e : g.shared.2.1.G ((), j, r) = some y) (f : y.1 = c.1) :
      runs (src := src) (opened at01 j c r) g.shared.2 = pure (some (c.2 - y.2), g.shared.2) := by
    show ((_ <$> lookup g.shared.2.1.G ((), j, r) : Prog O' RO' _) >>= _) = _
    simp only [lookup, e]
    show Prog.ret (ite _ _ _, _) = _
    rw [if_pos f]; rfl
  have sort := sort01
  rw [listOf, List.map_id] at sort
  refine leaves_step _ g h.bad (fun c => by cases c) (.openings at01 (fun j => if j = 0 then r else r₁) fun _ => default) (.passes at01)
    rfl rfl ?_
  erw [hear, basis]
  dsimp only
  erw [if_neg h.live, sort, List.mapM_cons, List.mapM_cons]
  refine runs_now (runs_tagged _ _ _) (runs_then (runs_now (opens 0 r y₀ _ h₀ (f₀.trans (congrArg Prod.fst hL).symm))
    (runs_then (runs_now (opens 1 r₁ y₁ _ h₁ f₁) ?_))))
  show Leaves _ (runs (emitAll _ (answer (True ∧ (∀ x ∈ [some ((L 0).2 - y₀.2), some ((L 1).2 - y₁.2)], x.isSome) ∧
    ((L 0).2 - y₀.2) + (((L 1).2 - y₁.2) + 0) = 0) _ _ []).2 _) _)
  erw [answer, if_pos ⟨⟨trivial, by simp, by rw [hL]; exact (congrArg (c.2 - y₀.2 + ·) (add_zero _)).trans sum⟩, rfl⟩]
  generalize runs _ _ = p
  induction p with
  | ret v => exact fun _ _ => ⟨0, [], List.mem_cons_self⟩
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
end Common.Channels.Quantum.Witness
