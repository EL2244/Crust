import Graupel.Keygen.Joins.Witness.Tools
import Graupel.Keygen.Whole.Witness.Claims
/-! # Over ideal channels: a run of the coordinator before any later game, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins.Relay
open Classical Finset Function Common _root_.Graupel.Keygen.Joins Whole.Relay _root_.Graupel.Keygen.Whole.Order
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind)
open _root_.Graupel.Keygen.Whole.Joins.Control (Player asks deliver under)
open Whole.Control (Tests)
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
variable {T N : ℕ} {C : Finset Party} {D α : Type} {F : After D α} {d : D} {tests : Tests} {w : Held}
  {g : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z}

/-! ## Single answers -/
variable (F) in
abbrev State := Bool × Run × Rest F
variable (T N C F tests w) in
def answers : (x : Call F ⊕ Names) → State F → Code (Tamper.Named (Call.Ans F) Names x × State F) :=
  Early.known N C (under T N C F tests) w
theorem sure_asks {β : Type} {p : Code β} {P : β → Prop} (h : Sure g p P) (u : State F) :
    Sure g ((asks F p).serve (answers T N C F tests w) u) fun y => P y.1 ∧ y.2 = u := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
variable {s a : Run} {i : Party} {x : Reply} {ι : ℕ} {v v' : View} {b : Bool} {c : Rest F}
theorem sure_other {P} (hi : i ∉ honest N C) (h : P (none, b, s, c)) :
    Sure g (answers T N C F tests w (.inl (.inr (.inr (i, x, d)))) (b, s, c)) P := sure_map.2 (sure_pos hi h)
theorem sure_step {P} (hi : i ∈ honest N C) (hr : s.round i = ι) (hv : s.view i = v) (hx : Whole.Relay.Moves g v ι x v') (ht : tests s i v v' ι)
    (sends : ι ≠ 31 → ∀ u, let y := (s.note i x).send T N C i (ι + 1) v' u
      P (some y.1, b, y.2, noted T N C F i ι d (some (.inl y.1), y.2) c))
    (stores : ι = 31 → P (none, b, { s.note i x with round := update (s.note i x).round i 32 }, c.1, c.2.1.getD d,
      F.store ⟨inside N ((s.note i x).secrets T N C i v'), c.1, c.2.1.getD d⟩ c.2.2)) :
    Sure g (answers T N C F tests w (.inl (.inr (.inr (i, x, d)))) (b, s, c)) P := by
  obtain ⟨p, e, hp⟩ := hx
  refine sure_map.2 (sure_neg (not_not.2 hi) (sure_map.2 ?_))
  unfold Whole.Control.step
  simp only [hr, hv, e]
  refine hp.next (sure_neg (not_not.2 ht) ?_)
  by_cases h : ι = 31
  exacts [sure_pos h (stores h), sure_neg h fun u _ => sends h u]
variable (T N C) in
/-- The share of party j on the view v. -/
def formed (a : Run) (v : View) (j : Party) : RQ := coefficientElement fun k => v.opened (.ok k) + (a.points T N C j).1 k

/-! ## A round -/
variable {r : Party → Reply}
theorem sure_view {P} (h : Whole.Relay.Moves g v ι x v') (u : State F) (m : Party → Message) (hP : P ((v', m), u)) :
    Sure g ((asks F ((v.take ι x).getD (pure v)) >>= fun y => pure (y, m)).serve (answers T N C F tests w) u) P := by
  obtain ⟨p, e, hp⟩ := h
  rw [e]
  exact sure_serve_bind.2 ((sure_asks hp u).mono fun y e => by rw [e.1, e.2]; exact hP)
/-- All honest parties take their replies and send in the next round. -/
theorem sure_round (fit : Whole.Relay.Fit T N C) (hι : ι ≠ 31) (hs : Ready T N C a ι v s) (moves : ∀ j, Whole.Relay.Moves g v ι (r j) v')
    (notes : ∀ j, Notes a ι j (r j)) (pass : ∀ s, Mid T N C a ι v s → ∀ j ∈ honest N C, tests s j v v' ι) :
    Sure g ((deliver F d ι v r).serve (answers T N C F tests w) (b, s, c)) fun y => ∃ s' m f, y = ((v', m), b, s', f, c.2) ∧
      Ready T N C a (ι + 1) v' s' ∧ ∑ j, (m j).padded = ∑ j ∈ honest N C, a.share T j v' (ι + 1) ∧
      (∀ j, Said T N C a (ι + 1) v' j (m j)) ∧ ∀ j ∈ honest N C, f j = if ι = 28 then some (formed T N C a v' j) else c.1 j := by
  let I (k : ℕ) (u : State F) : Prop := ∃ s f, u = (b, s, f, c.2) ∧ Mid T N C a ι v s ∧
    (∀ j ∈ honest N C, if j.val < k then s.round j = ι + 1 ∧ s.sent j (ι + 1) = some v' ∧ (ι = 24 → s.extra j = a.extra j)
      else s.round j = ι ∧ s.view j = v) ∧
    ((∀ j ∈ honest N C, j.val < k) → ∑ j ∈ honest N C, s.pads j (ι + 1) = ∑ j ∈ honest N C, a.share T j v' (ι + 1)) ∧
    ∀ j ∈ honest N C, f j = if ι = 28 ∧ j.val < k then some (formed T N C a v' j) else c.1 j
  let P (i : Party) (m : Option Message) (u : State F) : Prop := Said T N C a (ι + 1) v' i (m.getD ⟨0, 0, 0, 0, 0⟩) ∧
    (m.getD ⟨0, 0, 0, 0, 0⟩).padded = if i ∈ honest N C then u.2.1.pads i (ι + 1) else 0
  refine sure_serve_bind.2 ((sure_each (I := I) (P := P) ?_ ⟨s, c.1, rfl, hs.toMid, hs.wait,
    fun h => absurd (h _ fit.lead_mem) (Nat.not_lt_zero _), fun _ _ => (if_neg fun e => Nat.not_lt_zero _ e.2).symm⟩).mono ?_)
  · rintro i _ ⟨s, f, rfl, mid, now, sum, rec⟩
    rw [serve_call]
    by_cases hi : i ∈ honest N C
    swap
    · have e (j) (m : j ∈ honest N C) : j.val < i.val + 1 ↔ j.val < i.val := by
        have : j.val ≠ i.val := fun e => hi (Fin.ext e ▸ m)
        omega
      exact sure_other hi ⟨⟨s, f, rfl, mid, fun j m => by simpa only [e j m] using now j m, fun h => sum fun j m => (e j m).1 (h j m),
        fun j m => by simpa only [e j m] using rec j m⟩, ⟨said_none hi, (if_neg hi).symm⟩, fun _ _ _ => id⟩
    have me := now i hi
    rw [if_neg (lt_irrefl _)] at me
    have mid' := mid.note (notes i)
    have extra := (notes i s mid.named).2
    refine sure_step hi me.1 me.2 (moves i) (pass s mid i hi) (fun _ u => ⟨⟨_, if ι = 28 then update f i (formed T N C a v' i) else f, ?_,
      mid'.send (i := i) (v' := v') u, fun j m => ?_, fun h => ?_, fun j m => ?_⟩,
      ⟨(said_send hi u).like mid'.toLike fun h _ => ?_, ?_⟩, fun j m ne h => ⟨h.1, ?_⟩⟩) fun e => absurd e hι
    · refine congrArg (fun y => (b, _, y)) ?_
      unfold noted
      dsimp only
      split_ifs with e
      swap; · rfl
      have mid'' := mid'.send (v' := v') (i := i) u
      rw [Run.view, send_round, send_sent, update_self, update_self, update_self, formed, ← mid''.points (mid''.extra (by omega) i hi)]
      unfold Run.secrets
      rfl
    · by_cases e : j = i
      · subst e
        rw [if_pos (Nat.lt_succ_self _), send_round, send_sent, send_extra, extra, update_self, update_self, update_self]
        exact ⟨rfl, rfl, fun h => by rw [if_pos h, update_self]⟩
      · have : j.val < i.val + 1 ↔ j.val < i.val := by have := Fin.val_ne_of_ne e; omega
        have was := now j m
        simp only [this, Run.view, send_round, send_sent, send_extra, extra, update_of_ne e, note_round, note_sent] at was ⊢
        split_ifs at was ⊢ <;> first | exact was | simp_all
    · refine (pads_last hi (fun j m ne => ?_) u).trans (by rw [mid'.share])
      have was := now j m
      rw [if_pos (by have := h j m; have := Fin.val_ne_of_ne ne; omega)] at was
      rw [note_sent, was.2.1]
    · by_cases e : j = i
      · subst e
        by_cases n : ι = 28
        · rw [if_pos n, update_self, if_pos ⟨n, Nat.lt_succ_self _⟩]
        · rw [if_neg n, rec j m, if_neg fun e => n e.1, if_neg fun e => n e.1]
      · have : j.val < i.val + 1 ↔ j.val < i.val := by have := Fin.val_ne_of_ne e; omega
        rw [ite_apply, update_of_ne e, ite_self, rec j m]
        simp only [this]
    · by_cases e : ι = 24
      · rw [extra, if_pos e, update_self]
      · exact mid'.extra (by omega) i hi
    · rw [if_pos hi, send_pads, update_self, update_self]; exact send_padded ..
    · rw [h.2, send_pads, update_of_ne ne, note_pads]
  rintro ⟨m, _⟩ ⟨⟨s', f, rfl, mid, now, sum, rec⟩, said⟩
  have now (j) (h : j ∈ honest N C) := (if_pos j.isLt).mp (now j h)
  have sum := sum fun j _ => j.isLt
  refine sure_view (moves 0) _ _ ⟨s', _, f, rfl, ⟨⟨mid.toLike, fun _ j h => (now j h).2.1, fun _ => sum, fun h j u => ?_⟩, fun j h => ?_⟩, ?_,
    fun j => (said j).1, fun j h => (rec j h).trans (if_congr (and_iff_left j.isLt) rfl rfl)⟩
  · by_cases e : ι = 24
    exacts [(now j u).2.2 e, mid.extra (by omega) j u]
  · exact ⟨(now j h).1, by rw [Run.view, (now j h).1, (now j h).2.1]; rfl⟩
  · rw [← sum, sum_congr rfl fun j _ => (said j).2, sum_ite_mem, univ_inter]
variable (N C) in
/-- The list holds a store of each honest party below k, and each store has the table t, the record f and the party's share in X. -/
def Lists (t : Table) (f : Formed) (X : Party → RQ) (k : ℕ) (l : List (Stored D)) : Prop :=
  (∀ y ∈ l, y.secrets.table = t ∧ y.formed = f ∧ y.secrets.id ∈ honest N C ∧ y.secrets.share = X y.secrets.id) ∧
    ∀ j ∈ honest N C, j.val < k → ∃ y ∈ l, y.secrets.id = j
/-- All honest parties take the last reply and store. -/
theorem sure_store (fit : Whole.Relay.Fit T N C) (hs : Ready T N C a 31 v s) (pass : ∀ s, Mid T N C a 31 v s → ∀ j ∈ honest N C, tests s j v v 31)
    {f o} : Sure g ((deliver F d 31 v fun _ => .store 0 0).serve (answers T N C F tests w) (b, s, f, o, F.init)) fun y =>
      y.1.1 = v ∧ y.2.2.1.stored.isSome ∧ ∃ l, y.2.2.2.2.2 = l.foldr F.store F.init ∧ Lists N C v.table f (formed T N C a v) 128 l := by
  let I (k : ℕ) (u : State F) : Prop := Mid T N C a 31 v u.2.1 ∧ u.2.2.1 = f ∧
    (∃ l, u.2.2.2.2 = l.foldr F.store F.init ∧ Lists N C v.table f (formed T N C a v) k l) ∧
    ∀ j ∈ honest N C, if j.val < k then u.2.1.stored.isSome = true else u.2.1.round j = 31 ∧ u.2.1.view j = v
  have moves : Whole.Relay.Moves g v 31 (.store 0 0) v := ⟨_, rfl, rfl⟩
  refine sure_serve_bind.2 ((sure_each (I := I) (P := fun _ _ _ => True) ?_ (s := (b, s, f, o, F.init))
    ⟨hs.toMid, rfl, ⟨[], rfl, nofun, fun _ _ => nofun⟩, fun j m => (if_neg (Nat.not_lt_zero _)).mpr (hs.wait j m)⟩).mono ?_)
  · rintro i ⟨b, s, _, o, _⟩ ⟨mid, rfl, ⟨l, rfl, la, lb⟩, now⟩
    rw [serve_call]
    have less {j : Party} (e : j ≠ i) : j.val < i.val + 1 ↔ j.val < i.val := by have := Fin.val_ne_of_ne e; omega
    by_cases hi : i ∈ honest N C
    swap
    · have e (j) (m : j ∈ honest N C) := less (j := j) fun e => hi (e ▸ m)
      exact sure_other hi ⟨⟨mid, rfl, ⟨l, rfl, la, fun j m u => lb j m ((e j m).1 u)⟩, fun j m => by simpa only [e j m] using now j m⟩,
        trivial, fun _ _ _ => id⟩
    have me := now i hi
    rw [if_neg (lt_irrefl _)] at me
    refine sure_step hi me.1 me.2 moves (pass s mid i hi) (fun e => absurd rfl e) fun _ =>
      ⟨⟨⟨⟨mid.draws, mid.streams, mid.keys, mid.held, mid.named⟩, mid.echo, mid.pads, mid.extra⟩, rfl,
        ⟨_ :: l, rfl, List.forall_mem_cons.2 ⟨⟨rfl, rfl, hi, ?_⟩, la⟩, fun j m u => ?_⟩, fun j m => ?_⟩, trivial, fun _ _ _ => id⟩
    · show _ = formed T N C a v i
      rw [formed, ← mid.points (mid.extra (by omega) i hi)]
      unfold inside Run.secrets
      rfl
    · by_cases e : j = i
      · exact ⟨_, List.mem_cons_self, e.symm⟩
      · exact (lb j m ((less e).1 u)).imp fun _ v => ⟨List.mem_cons_of_mem _ v.1, v.2⟩
    · by_cases e : j = i
      · rw [e, if_pos (Nat.lt_succ_self _)]; rfl
      · have was := now j m
        simp only [less e, Run.view, update_of_ne e, note_round, note_sent] at was ⊢
        split_ifs at was ⊢
        exacts [rfl, was]
  rintro ⟨m, u⟩ ⟨⟨-, -, rest, now⟩, -⟩
  exact sure_view moves _ _ ⟨rfl, (if_pos (lead N C).isLt).mp (now _ fit.lead_mem), rest⟩

/-! ## The whole run -/
variable {ρ : Path} {edit : ℕ → View → Reply → Party → Reply}
theorem sure_relay (fit : Whole.Relay.Fit T N C) (gives : Gives g ρ.P) (edits : Edits ρ edit)
    (pass : ∀ ι, 22 ≤ ι → ι ≤ 31 → ∀ s, Mid T N C (ρ.base N C) ι (ρ.view T N C ι) s → ∀ j ∈ honest N C,
      tests s j (ρ.view T N C ι) (ρ.view T N C (ι + 1)) ι) :
    Sure g ((Control.relay C F d edit).serve (answers T N C F tests ρ.d.whole) (false, Early.opening ρ.f ρ.x ρ.K, firstRest F)) fun y =>
      y.1 = ρ.v31 T N C ∧ y.2.2.1.stored.isSome ∧ ∃ l f, y.2.2.2.2.2 = l.foldr F.store F.init ∧
        Lists N C (ρ.v31 T N C).table f (ρ.share T N C) 128 l ∧ ∀ j ∈ honest N C, f j = some (ρ.share T N C j) := by
  unfold Control.relay
  refine sure_serve_bind.2 (show Sure g (Prog.serve _ _ (true, { Early.opening ρ.f ρ.x ρ.K with
    held := handed N C 0 ρ.d.whole, round := fun _ => 22 }, firstRest F)) _ from ?_)
  have e (ι v r r') (h : ∀ j, edit ι v r j = r' j) : edit ι v r = r' := funext h
  dsimp only
  rw [e _ _ _ _ (edits.begin _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (a := ρ.base N C) (v := .start) (v' := .start) (s := { Early.opening ρ.f ρ.x ρ.K with
    held := handed N C 0 ρ.d.whole, round := fun _ => 22 }) fit (by decide)
    ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd h (by decide)⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    (fun _ => moves_pure rfl) (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 22 le_rfl (by decide))) ?_)
  rintro _ ⟨s, m, _, rfl, ready, sum, -⟩
  dsimp only
  rw [total_eq fit sum, show View.start.share ρ.d.whole (ρ.own T N C) 1 23 = (ρ.came T N C, ρ.d.coin 0, 0, 0) from rfl]
  dsimp only
  rw [e _ _ _ _ (edits.opened _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v24 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun i s h => ⟨(congrArg (update · i 0) h).trans (update_eq_self i _), rfl⟩) (pass 23 (by decide) (by decide))) ?_)
  · show _ = _
    rw [show g (.inl (.expandA ((ρ.P.coin 0).bytes 10))) = _ from gives.a, show g (.inl (.halvesSk ((ρ.P.coin 0).bytes 12))) = _ from gives.sk,
      show g (.inl (.halvesOk ((ρ.P.coin 0).bytes 12))) = _ from gives.ok]
    rfl
  rintro _ ⟨s, m₄, _, rfl, ready, -, said₄, -⟩
  dsimp only
  have rows := sum_if (uploaders T N C) rfl fun j => (said₄ j).rows
  rw [← Prod.fst_sum, ← Prod.snd_sum, rows, e _ _ _ _ (edits.sums _ _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v25 T N C) fit (by decide) ready (fun _ => moves_pure rfl)
    (fun i s h => ⟨h, rfl⟩) (pass 24 (by decide) (by decide))) ?_)
  rintro _ ⟨s, m, _, rfl, ready, sum, -⟩
  dsimp only
  rw [total_eq fit sum, show ((ρ.v25 T N C).share ρ.d.whole (ρ.own T N C) 1 25).2.1 = ρ.d.coin 1 from rfl, e _ _ _ _ (edits.second _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v26 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 25 (by decide) (by decide))) ?_)
  · show _ = _
    rw [gives.bits]; rfl
  rintro _ ⟨s, m, _, rfl, ready, sum, said, -⟩
  dsimp only
  rw [total_eq fit sum, sum_if (uploaders T N C) rfl fun j => (said j).shown, e _ _ _ _ (edits.lengths _ _ _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v27 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 26 (by decide) (by decide))) ?_)
  · show _ = _
    simp only [View.share, one_smul]; rfl
  rintro _ ⟨s, m, _, rfl, ready, sum, -⟩
  dsimp only
  rw [total_eq fit sum, show ((ρ.v27 T N C).share ρ.d.whole (ρ.own T N C) 1 27).2.1 = ρ.d.coin 2 from rfl, e _ _ _ _ (edits.third _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v28 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 27 (by decide) (by decide))) ?_)
  · show _ = _
    rw [gives.weights]; rfl
  rintro _ ⟨s, m, _, rfl, ready, sum, -⟩
  dsimp only
  rw [total_eq fit sum, e _ _ _ _ (edits.digits _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v29 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 28 (by decide) (by decide))) ?_)
  · show _ = _
    simp only [View.share, one_smul]; rfl
  rintro _ ⟨s, m, f, rfl, ready, sum, said, rec⟩
  dsimp only
  have lists : (fun j => if j ∈ C then (ρ.v29 T N C).list (∑ i, (m₄ i).points j) else (m j).list) = ρ.listed T N C := by
    funext j
    unfold Path.listed
    dsimp only
    by_cases u : j ∈ C
    · rw [if_pos u, if_pos u, points_eq fit said₄ u]
    · rw [if_neg u, if_neg u, (said j).list]
      exact if_congr (by simp only [mem_honest, u, true_and, not_false_iff, and_true]) rfl rfl
  rw [total_eq fit sum, show ((ρ.v29 T N C).share ρ.d.whole (ρ.own T N C) 1 29).2.1 = ρ.d.coin 3 from rfl, lists,
    e _ _ _ _ (edits.lists _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v30 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 29 (by decide) (by decide))) ?_)
  · show _ = _
    rw [gives.factors]; rfl
  rintro _ ⟨s, m, f', rfl, ready, -, -, rec'⟩
  dsimp only
  rw [e _ _ _ _ (edits.commits _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v31 T N C) fit (by decide) ready (fun _ => moves_pure rfl)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 30 (by decide) (by decide))) ?_)
  rintro _ ⟨s, m, f'', rfl, ready, -, -, rec''⟩
  dsimp only
  rw [e _ _ _ _ (edits.store _)]
  exact sure_serve_bind.2 ((sure_store fit ready (pass 31 (by decide) le_rfl)).mono fun _ ⟨a, b, l, c, e⟩ =>
    ⟨a, b, l, f'', c, e, fun j m => (rec'' j m).trans ((rec' j m).trans (rec j m))⟩)
end Graupel.Keygen.Whole.Joins.Relay
