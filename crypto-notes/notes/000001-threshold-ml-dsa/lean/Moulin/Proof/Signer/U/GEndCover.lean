import Moulin.Proof.Signer.U.GEndQuiet
import MoulinUnaided.Proof.Box.WaveFrame
noncomputable section
namespace Moulin.Proof.FirmUp.End
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Box.KeepWave
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {t : Trio G} {α β : Type}

theorem Tells.onTries {x : Tn → Option α} {f : Tn → α → Boxed β} {S : Tn → α → β → ℕ → Ent → Prop}
    (h : ∀ i y, x i = some y → Tells (S i y) (f i y)) :
    Tells (fun o κ E => ∃ i y z, x i = some y ∧ o i = some z ∧ S i y z κ E) (onAttempts x f) := by
  unfold onAttempts
  refine Tells.map ((Tells.each 8 (S := fun b w κ E => ∃ j, ∃ y z, x (b, j) = some y ∧ w j = some z ∧ S (b, j) y z κ E)
    fun b => Tells.each 4 (S := fun j (r : Option β) κ E => ∃ y z, x (b, j) = some y ∧ r = some z ∧ S (b, j) y z κ E)
      fun j => ?_).mono fun o κ E ⟨b, j, y, z, e, e', s⟩ => ⟨(b, j), y, z, e, e', s⟩)
  cases e : x (b, j) with
  | none => exact Tells.pure _
  | some y => exact Tells.map ((h _ y e).mono fun z κ E s => ⟨y, z, rfl, rfl, s⟩)
theorem Yields.onTries {x : Tn → Option α} {f : Tn → α → Boxed β} {P : Tn → α → β → Prop}
    (h : ∀ i y, x i = some y → Yields (P i y) (f i y)) :
    Yields (fun o => ∀ i z, o i = some z → ∃ y, x i = some y ∧ P i y z) (onAttempts x f) := by
  unfold onAttempts
  refine Yields.map ?_
  suffices ∀ b, Yields (fun v : Fin 4 → Option β => ∀ j z, v j = some z → ∃ y, x (b, j) = some y ∧ P (b, j) y z)
      (each 4 fun j => (x (b, j)).elim (pure none) fun y => some <$> f (b, j) y) by
    suffices e : ∀ (n : ℕ) (g : Fin n → Boxed (Fin 4 → Option β)) (Q : Fin n → (Fin 4 → Option β) → Prop),
        (∀ b, Yields (Q b) (g b)) → Yields (fun w => ∀ b, Q b (w b)) (each n g) from
      (e 8 _ _ this).mono fun w h ⟨b, j⟩ z hz => h b j z hz
    intro n
    induction n with
    | zero => exact fun _ _ _ => Yields.pure fun b => b.elim0
    | succ n ih =>
      intro g Q hg
      exact (hg 0).bind fun a ha => (ih _ (fun b => Q b.succ) fun b => hg b.succ).bind fun v hv =>
        Yields.pure fun b => Fin.cases (by simpa using ha) (fun k => by simpa using hv k) b
  intro b
  suffices e : ∀ (n : ℕ) (g : Fin n → Boxed (Option β)) (Q : Fin n → Option β → Prop),
      (∀ j, Yields (Q j) (g j)) → Yields (fun w => ∀ j, Q j (w j)) (each n g) from
    (e 4 _ (fun j (r : Option β) => ∀ z, r = some z → ∃ y, x (b, j) = some y ∧ P (b, j) y z) fun j => by
      cases ex : x (b, j) with
      | none => exact Yields.pure fun z e => nomatch e
      | some y => exact Yields.map ((h _ y ex).mono fun z hz z' e => by cases e; exact ⟨y, rfl, hz⟩)).mono
      fun w h j z hz => h j z hz
  intro n
  induction n with
  | zero => exact fun _ _ _ => Yields.pure fun b => b.elim0
  | succ n ih =>
    intro g Q hg
    exact (hg 0).bind fun a ha => (ih _ (fun b => Q b.succ) fun b => hg b.succ).bind fun v hv =>
      Yields.pure fun j => Fin.cases (by simpa using ha) (fun k => by simpa using hv k) j

variable {s s' : State G} {c : ℕ} {u : Run G} {a : Request G} {l : Book}
theorem adds_four {ts : Tn → Option Covered} {y : Tn → Moulin.F} (hl : s.led c = some (u, a)) (ht : a.attempts = .four ts)
    (ho : a.out2 = none ∧ a.out3 = none ∧ a.out4 = none) (msg : Msg) :
    adds (.turn c (.four y)) (some msg) s s' l = l.map fun e => if e.c = c ∧ (ts e.i).isSome then { e with counted := true } else e := by
  simp only [adds, hl, ht, ho, and_self, if_true]
theorem adds_two {ts : Tn → Option Ready} {y : Tn → Fin 256 → Moulin.F} (hl : s.led c = some (u, a)) (ht : a.attempts = .two ts)
    (msg : Msg) : adds (.turn c (.two y)) (some msg) s s' l = l ++ taken c u a ts y := by
  simp only [adds, hl, ht]
theorem mem_taken {ts : Tn → Option Ready} {y : Tn → Fin 256 → Moulin.F} {i : Tn} {t' : Ready} (h : ts i = some t') :
    (⟨c, i, u.of, u.row, a.A, a.mu, a.m, wTilde u.row a.A t'.rows.test.tie (y i), false⟩ : Entry) ∈ taken c u a ts y := by
  simp only [taken, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and]
  exact ⟨i, by rw [h]; rfl⟩

theorem waved_of (F : t.1.Facts O) (hl : t.1.1.s.led c = some (u, a)) :
    ∃ P key, u = .batch P key ∧ t.1.Waved O a key (t.1.known O 0 a.run (.batch P key)) := by
  obtain ⟨hw, hr, hd⟩ := led_iff.1 hl
  obtain ⟨P, key, hu⟩ := F.started a (List.mem_of_getElem? hw)
  rw [hr] at hu; cases hu
  exact ⟨P, key, rfl, Waves.Led.waved (D := t.1) (c := c) ⟨hw, hr, hd⟩ F 0⟩

theorem cover_step (F : t.1.Facts O) (I : Inv t) {y : Tn → Moulin.F} {ts : Tn → Option Covered}
    (hl : t.1.1.s.led c = some (u, a)) (ht : a.attempts = .four ts) :
    ∀ r ∈ (fixed O (lifted (x := .turn c (.four y)) t (t.1.1.cover u c a y ts))).support, Inv r.2 := by
  obtain ⟨hw, hr, hd⟩ := led_iff.1 hl
  obtain ⟨P, key, rfl, W⟩ := waved_of F hl
  set m := t.1.1
  let a' := { a with seen := .four y :: a.seen, attempts := .done }
  have hl' : (m.s.request c a').led c = some (.batch P key, a') := led_iff.2 ⟨by
    rw [State.request, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hw).1], hr, hd⟩
  refine step_of (f := fun _ => False) I (.turn c (.four y)) ?_ ?_
  · refine Yields.map (Yields.all fun o => ⟨Keeps.of_moves F (Moves.set hw rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ id
      fun _ => ⟨rfl, fun i e => e.elim⟩) fun _ _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩, fun _ _ _ _ e => e.elim⟩)
  · refine Tells.map ((Tells.onTries (S := fun i _ _ κ E => a.Uses (m.notes a.run i) i (y i) ∧ κ = (Run.batch P key).of ∧
      ∃ z, E = ⟨.release (blockNo a.run i) i.2, z⟩) fun i p _ => ?_).mono fun o κ E ⟨i, p, z, hx, _, hU, hk, z', hE⟩ => ?_)
    · obtain ⟨pt, ch⟩ := p
      refine Tells.ite (fun hU => Tells.bind ((Tells.under_third _ _ _ _).mono fun _ κ E ⟨e1, e2⟩ => ⟨hU, e1, e2⟩)
        (fun z => ?_) fun _ κ E h => Yields.all fun _ => h) fun _ => Tells.draw _
      cases z
      · exact Tells.draw _
      · exact Tells.pure _
    · subst hE
      refine ⟨fun no i' mm aw sh w e => (nomatch e), fun no i' z e => ?_⟩
      obtain ⟨rfl, rfl⟩ : no = blockNo a.run i ∧ i' = i.2 := by
        simp only [Sigma.mk.injEq, Box.Use.release.injEq] at e; exact ⟨e.1.1.symm, e.1.2.symm⟩
      obtain ⟨pt, hpt⟩ : ∃ pt, ts i = some pt := by
        cases e : ts i with
        | none => simp [e] at hx
        | some pt => exact ⟨pt, rfl⟩
      have hL : a.attempts.Late i := by rw [ht]; simp [Attempts.Late, hpt]
      obtain ⟨ho2, ho3, ho4, hW, -, -⟩ := hU
      refine ⟨c, _, a', i, hl', (W.late i hL).1, ho2, hk.symm, rfl, rfl, ?_⟩
      obtain ⟨e, he, c0, c1, c2, c3, c4, c5, -, c7⟩ := I.late c _ a i hl hL
      refine ⟨{ e with counted := true }, ?_, rfl, c2, c3, c4, c5, ?_⟩
      · rw [adds_four hl ht ⟨ho2, ho3, ho4⟩]
        refine List.mem_map.2 ⟨e, he, ?_⟩
        rw [if_pos ⟨c0, by rw [c1, hpt]; rfl⟩]
      · show e.wt = _
        rw [c7, wTilde, hW]
end Moulin.Proof.FirmUp.End
