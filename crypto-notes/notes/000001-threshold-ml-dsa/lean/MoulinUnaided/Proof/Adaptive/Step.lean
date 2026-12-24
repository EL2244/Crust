import MoulinUnaided.Proof.Adaptive.Start
import Common.Tools.Prog
import Common.Threshold.Proof.Simulate
/-! # The calls of the adversary to the resource -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
variable {Q : Caps} {g : Table} {l rem : List ℕ} {plan : Plans} {bad : ℕ → Prop} {b b' : Board} {s : Pair} {σ' : CS} {n : Memo}

/-- The run can still end in the cell: all receivers stay below their thresholds, and the lists follow the plan. -/
def Alive (l : List ℕ) (plan : Plans) (bad : ℕ → Prop) (b : Board) : Prop :=
  (∀ t x, b.keyed t = some x → Few x.c l ∧ (b.listed t = none → Plan x.c l bad (plan t))) ∧
    ∀ t y, b.listed t = some y → plan t = some y
theorem info_eq (B : Both Q g l rem plan bad b s b' n σ') (sid : ℕ) :
    ((b'.batch sid).bind fun x => (b'.hold x.old).map fun h => (x.old, h, x.S, x.k, x.pub)) =
      (b.batch sid).bind fun x => (b.hold x.old).map fun h => (x.old, h, x.S, x.k, x.pub) := by
  cases e : b.batch sid with
  | none => simp [(B.2.batch_none e).1]
  | some x => obtain ⟨x', top, e', L, -⟩ := B.2.batch_some e; simp [e', L.old, L.S, L.k, L.pub, (B.2.hold _).1]
theorem mine_eq (B : Both Q g l rem plan bad b s b' n σ') {i : ℕ} (hi : bad i) (sid : ℕ) :
    ((b.keyed sid).map fun x => (x.share i, x.wide i, x.dealt i), (b.batch sid).map (·.part i)) =
      ((b'.keyed sid).map fun x => (x.share i, x.wide i, x.dealt i), (b'.batch sid).map (·.part i)) := by
  refine Prod.ext ?_ ?_
  · cases e : b.keyed sid with
    | none => simp [(B.2.keyed_none e).1]
    | some x =>
      obtain ⟨x', st, e', few, pl, -, L, D, -⟩ := B.2.keyed_some e
      have := L.shown i fun m => (mem_filter.1 m).2 hi
      have d := D.shown few ((B.2.cell i).2 (.inl hi)) fun c y hy m =>
        (pl (by simpa using c) y hy).1 (mem_filter.2 ⟨m, hi⟩)
      simp only [e', Option.map_some, this.1, this.2, d]
  · cases e : b.batch sid with
    | none => simp [(B.2.batch_none e).1]
    | some x =>
      obtain ⟨x', top, e', L, -⟩ := B.2.batch_some e
      simp only [e', Option.map_some, L.shown i fun m => (mem_filter.1 m).2 hi]
theorem list_eq (B : Both Q g l rem plan bad b s b' n σ') (sid j : ℕ) :
    ((b.keyed sid).bind fun x => (b.listed sid).map fun y => listing y.1 (x.dealt j).2) =
      (b'.keyed sid).bind fun x => (b'.listed sid).map fun y => listing y.1 (x.dealt j).2 := by
  cases e : b.keyed sid with
  | none => simp [(B.2.keyed_none e).1]
  | some x =>
    obtain ⟨x', st, e', -, -, pl, -, D, -⟩ := B.2.keyed_some e
    rw [e', B.2.listed]
    cases c : b.listed sid with
    | none => simp only [Option.bind_some, Option.map_none]
    | some y =>
      obtain ⟨ws, C⟩ := y
      rw [pl _ c, c] at D
      exact congrArg some (Dealts.list (g := ws) (C := C) D j)
theorem fixed_sample {α : Type} (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p
theorem fixed_call (z : Oracle) : fixed g (call z) = .pure (g z) := rfl
theorem core_oracle (z : Oracle) (σ' : CS) : lawWith (core Q g) (viaCore z) σ' = .pure (g z, σ') := (law_call _ _).trans rfl
theorem fixed_leaves {α : Type} {P : α → Prop} {p : Prog Oracle Oracle.Answer α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  intro a ha
  rw [fixed_eq_lawWith, PMF.mem_support_map_iff] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  exact lawWith_leaves h _ r hr
theorem keyed_fits {t : Told} {G : Finset ℕ} {z : ℕ → KeyingShare} {shares : KeyingShare} {M : Auth} {N : ℕ → Dealt} :
    ∀ x ∈ (keyed t bad G z shares M N).support, x.old = t.old.map (·.1) ∧ x.S = t.S ∧ x.c = t.c := by
  intro x hx
  obtain ⟨_, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
  obtain ⟨_, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
  cases (PMF.mem_support_pure_iff ..).1 hx
  exact ⟨rfl, rfl, rfl⟩
theorem real_keying {t : Told} {shares : (ℕ → KeyingShare) × KeyingShare} {N : ℕ → Dealt} : ∀ z ∈ (fixed g (truth.keying t bad shares N s)).support,
    z.1.old = t.old.map (·.1) ∧ z.1.S = t.S ∧ z.1.c = t.c ∧ z.2 = s := by
  intro z hz
  obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  cases (PMF.mem_support_pure_iff ..).1 hz
  exact ⟨(keyed_fits x hx).1, (keyed_fits x hx).2.1, (keyed_fits x hx).2.2, rfl⟩
theorem coupled_left {α β : Type} {Rel : α → β → Prop} {p : PMF α} (p' : PMF β) (e : ∀ a ∈ p.support, ∀ b, Rel a b) :
    Coupled Rel 1 0 p p' := fun F F' _ hF => by
  rw [one_mul, add_zero]
  exact mean_le p fun a ha => le_mean p' fun b _ => hF a b (e a ha b)
/-- The real board after a test. -/
def tested (b : Board) (bad : ℕ → Prop) (c : Option ℕ) (p : Place) (ws : Weights) : Board :=
  if p.isCheck ∧ b.Closed bad p then c.elim b fun i => b.pass bad i p 0 ws 0 else b
theorem real_test (c : Option ℕ) (p : Place) (ws : Weights) :
    answer Q truth bad c (.test p ws) (b, s) = pure ((), tested b bad c p ws, s) := by
  simp only [answer, tested]; split <;> rfl
theorem test_law (B : Both Q g l rem plan bad b s b' n σ') (c : Option ℕ) (p : Place) {ws : Weights}
    (hw : (∀ i ∈ c, bad i) ∨ ∀ r, p = .seedCheck r → ws = g (.weights (label r.sid) r.sd))
    (pl : ∀ t y, (tested b bad c p ws).listed t = some y → plan t = some y) : ∃ b₂' n₂ σ₂,
      lawWith (core Q g) (answer Q shadow bad c (.test p ws) (b', n)) σ' = .pure (((), b₂', n₂), σ₂) ∧
      Both Q g l rem plan bad (tested b bad c p ws) s b₂' n₂ σ₂ := by
  obtain ⟨p', u'⟩ := σ'
  simp only [answer, B.2.closed, tested] at pl ⊢
  split
  · rename_i C
    rw [if_pos C] at pl
    obtain ⟨n₂, p₂, e, W, got⟩ := asked B.2 B.1 C.2
    have own : b'.own (lead (b'.honest bad p.name)) p = 0 := by
      have := C.1
      cases p <;> simp [Place.isCheck] at this <;> simp only [Board.own, Place.name, Place.ctx]
      · cases b'.keyed _ <;> rfl
      · cases b'.keyed _ <;> rfl
      · cases b'.batch _ <;> rfl
    refine ⟨_, n₂, (p₂, u'), by simp only [shadow, lawWith_map, e, PMF.pure_map, own, sub_zero]; rfl, ?_⟩
    cases c with
    | none => exact ⟨B.1, W⟩
    | some i =>
      rcases hw with hw | hw
      · have no {z : Board} (δ v) : z.pass bad i p δ ws v = z := if_neg fun m => (mem_filter.1 (show i ∈ z.honest bad p.name from m.1)).2 (hw i rfl)
        simp only [Option.elim, no]; exact ⟨B.1, W⟩
      · exact Both.pass ⟨B.1, W⟩ i C.1 C.2 (got C.1) hw pl
  · exact ⟨b', n, _, rfl, B⟩

/-- Equal answers and both invariants, unless the cell has closed. -/
def AskRel {α : Type} (Q : Caps) (g : Table) (l rem : List ℕ) (plan : Plans) (bad : ℕ → Prop) (r : α × Board × Pair)
    (r' : (α × Board × Memo) × CS) : Prop :=
  ¬ Alive l plan bad r.2.1 ∨ r.1 = r'.1.1 ∧ Both Q g l rem plan bad r.2.1 r.2.2 r'.1.2.1 r'.1.2.2 r'.2
theorem Both.same {α : Type} (B : Both Q g l rem plan bad b s b' n σ') {a : α} : AskRel Q g l rem plan bad (a, b, s) ((a, b', n), σ') :=
  .inr ⟨rfl, B⟩
theorem idle_acts {i : ℕ} (hi : bad i) (z : Board) : (∀ run t new, z.agree bad i run t new = z) ∧
    (∀ run, z.store bad i run = (none, z)) ∧ (∀ p, z.send bad Q i p = (False, z)) ∧ (∀ p σ, z.countAt bad i p σ = z) ∧
      ∀ p ws, tested z bad (some i) p ws = z := by
  have no {m} : i ∉ z.honest bad m := fun m => (mem_filter.1 m).2 hi
  refine ⟨fun _ _ _ => if_pos hi, fun run => ?_, fun p => ?_, fun _ _ => if_neg fun m => no m.1, fun p ws => ?_⟩
  · unfold Board.store; split
    · exact if_neg fun m => m.1 hi
    · rfl
  · have : ¬ z.May bad i p := fun m => no m.1
    simp [Board.send, this]
  · unfold tested; split
    · exact if_neg fun m => no m.1
    · rfl
/-- A call of the adversary, in its own name or in that of a corrupt party. -/
theorem ask_coupled (B : Both Q g l rem plan bad b s b' n σ') {c : Option ℕ} (hc : ∀ i ∈ c, bad i) (x : Ask) :
    Coupled (AskRel Q g l rem plan bad) 1 0
      (fixed g (answer Q truth bad c x (b, s))) (lawWith (core Q g) (answer Q shadow bad c x (b', n)) σ') := by
  have T := B.1; have W := B.2
  obtain ⟨p', u'⟩ := σ'
  cases x with
  | keying t shares N =>
    have st : b'.KeyStarts bad Q t = b.KeyStarts bad Q t := by
      have : (b'.keyed t.sid = none) = (b.keyed t.sid = none) := by
        cases e : b.keyed t.sid with
        | none => simp [(W.keyed_none e).1]
        | some x => obtain ⟨_, _, e', -⟩ := W.keyed_some e; simp [e']
      simp only [Board.KeyStarts, this, W.agreed, W.count, (W.hold _).1]
    simp only [answer, st]
    split
    swap
    · exact Coupled.pure B.same
    rename_i ok
    have nl : b.listed t.sid = none := by by_contra c; simpa [ok.1] using T.listed _ (Option.isSome_iff_ne_none.2 c)
    by_cases live : Few t.c l ∧ Plan t.c l bad (plan t.sid)
    swap
    · refine coupled_left _ fun r hr _ => .inl fun al => live ?_
      rw [Hop.fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨z, hz, rfl⟩ := hr
      have := al.1 t.sid _ (update_self ..)
      rw [(real_keying z hz).2.2.1] at this
      exact ⟨this.1, this.2 nl⟩
    have us : u'.s = s := W.s
    have ne : (_root_.Adaptive.Lead.left (t.S.filter (¬ bad ·)) rem).Nonempty := by
      have := ok.2.2.2.2
      rcases e : t.old with _ | o <;> rw [e] at this
      · exact (set_of W this.1.le (this.1 ▸ ok.2.1)).nonempty live.1
      · exact (set_of W this.2.1.1 this.2.1.2).nonempty (W.points this.1).2.1
    have go : p'.Starts Q t.sid (t.old.map (·.1)) := by
      refine ⟨(W.keyed_none ok.1).2.1, ?_⟩
      have := ok.2.2.2.2
      rcases e : t.old with _ | o <;> rw [e] at this
      · exact W.made this.2
      · exact ⟨(W.points this.1).2.2.2.2, by rw [show p'.count = _ from W.caps]; exact this.2.2⟩
    have := keyed_coupled t live.1 (ok.2.1.trans live.1.1) (fun j hj => (W.cell j).2 (.inl hj)) ne live.2
      (if t.old.isNone then authOf s <$> unif F else unif Auth) s shares.1 shares.2 N
    let o := t.old.map (·.1)
    convert Coupled.map (Rel := AskRel Q g l rem plan bad) (f := fun x => ((), b.keyStart t.sid x, s))
      (g := fun r => (((), b'.keyStart t.sid r.1,
        { n with first := update n.first (true, t.sid) ((r.2.total s).first o.isNone r.2.wide (oldM u' o) + (r.2.total s).seed) }),
        (p'.start t.sid o, { u' with keying := update u'.keying t.sid r.2 })))
      (this.mono (fun x r ⟨h1, h2, h3, L, D⟩ => .inr ⟨rfl, by
        simpa only [h1] using B.keyStart ok live.1 live.2 h1 h2 h3 L D⟩) le_rfl le_rfl) using 1
    · simp only [truth, Hop.fixed_map, Hop.fixed_bind, PMF.map_bind, fixed_sample, Hop.fixed_pure, PMF.pure_map]; rfl
    · simp only [shadow, lawWith_map, lawWith_seq, lawWith_sample, PMF.bind_map, PMF.map_bind, Function.comp_def]
      refine congrArg _ (funext fun x' => ?_)
      rw [law_call]
      simp only [core, Core.answer, if_pos go, Hop.fixed_bind, fixed_sample, PMF.bind_bind, PMF.map_comp, us, Option.isNone_map,
        Hop.fixed_pure, PMF.pure_bind, lawWith_pure, PMF.pure_map, o]
      rfl
  | batch sid old S k shares pads pub =>
    simp only [answer, (W.hold _).1]
    cases hh : b.hold old with
    | none => exact Coupled.pure B.same
    | some h =>
    have st : b'.Starts Q sid h S = b.Starts Q sid h S := by
      have : (b'.batch sid = none) = (b.batch sid = none) := by
        cases e : b.batch sid with
        | none => simp [(W.batch_none e).1]
        | some x => obtain ⟨_, _, e', -⟩ := W.batch_some e; simp [e']
      simp only [Board.Starts, this, W.count]
    simp only [st]
    split
    · rename_i ok
      obtain ⟨ps, few, P, key, kept⟩ := W.points hh
      have go : p'.Batches Q sid old := ⟨(W.batch_none ok.1).2.1, kept, by rw [show p'.count = _ from W.caps]; exact ok.2.1⟩
      replace key : p'.key.getD default = h.key := by rw [show p'.key = _ from key]; rfl
      have ps' : b'.parties old = h.com.parties := (W.hold old).2.trans ps
      set A := g (.expandA h.key.1) with hA
      have := parts_coupled few (set_of W ok.2.2.1 ok.2.2.2) P old k A (fun a => pubDigits k A (pub a)) shares.1 shares.2 pads
      let ys (r : (ℕ → Part) × Batch) (u : Pads) (j : Slot) := (IdealSigner.Attempt.make k (r.2.tries j).x 0 0 ((-u.1) j) (r.2.tries j).e).y
      let x (f : ℕ → Part) (v := -shares.2) : Session := ⟨old, S, k, A, fun a => pubDigits k A (pub a), f, v⟩
      let u (f : ℕ → Part) : Pads := (x f).padded h.com.parties (b'.point old (lead (S.filter (¬ bad ·)))) (lead (S.filter (¬ bad ·)))
      convert Coupled.map (Rel := AskRel Q g l rem plan bad) (f := fun f => ((), b.start sid (x f.1 f.2), s))
        (g := fun r => (((), b'.start sid (x r.1),
          { n with first := update n.first (false, sid) ((r.2.total k.row).first (u'.keying old).M fun j => packed A (ys r (u r.1) j))
                   ks := update n.ks sid (u r.1).2 }),
          ({ p'.setBatch sid (old, k, (x r.1).pub, .started) with count := p'.count + (0, 1) },
            { u' with batch := update u'.batch sid r.2, y := update u'.y sid (ys r (u r.1)) })))
        (this.mono (fun f r L => .inr ⟨rfl, B.start hh ok hA L⟩) le_rfl le_rfl) using 1
      · simp only [truth, Hop.fixed_map, Hop.fixed_bind, PMF.map_bind, fixed_sample]
        rw [fixed_call]
        simp only [PMF.pure_bind, Hop.fixed_pure, PMF.pure_map, PMF.map_comp]; rfl
      · simp only [shadow, lawWith_map, lawWith_seq, ps']
        rw [core_oracle]
        simp only [PMF.pure_bind, lawWith_sample, PMF.bind_map, PMF.map_bind, Function.comp_def]
        refine congrArg _ (funext fun f' => ?_)
        rw [law_call]
        simp only [core, Core.answer, if_pos go]
        rw [key]
        simp only [Hop.fixed_bind, fixed_sample, PMF.bind_bind, PMF.map_comp]
        rw [fixed_call]
        simp only [PMF.pure_bind, Hop.fixed_pure, lawWith_pure, PMF.pure_map, PMF.map_bind]; rfl
    · exact Coupled.pure B.same
  | read p =>
    simp only [answer, W.closed]
    split
    · rename_i C
      obtain ⟨n₂, p₂, e, W₂, -⟩ := asked W T C
      simp only [shadow, lawWith_map, e, PMF.pure_map]
      exact Coupled.pure (.inr ⟨congrArg some ((add_zero _).trans (W.sum T C.1.1)), T, W₂⟩)
    · exact Coupled.pure B.same
  | list sid j => exact Coupled.pure (.inr ⟨list_eq B sid j, B⟩)
  | mine sid =>
    refine Coupled.pure (.inr ⟨?_, B⟩)
    cases c with
    | none => rfl
    | some i => simp only [Option.elim, if_pos (hc i rfl)]; exact mine_eq B (hc i rfl) sid
  | info sid => exact Coupled.pure (.inr ⟨(info_eq B sid).symm, B⟩)
  | test p ws =>
    have e : tested b bad c p ws = b := by
      cases c with
      | none => unfold tested; split <;> rfl
      | some i => exact (idle_acts (Q := Q) (hc i rfl) b).2.2.2.2 p ws
    obtain ⟨b₂', n₂, σ₂, e', B₂⟩ := test_law B c p (ws := ws) (.inl hc) fun t y h => by
      rw [e] at h
      obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 (T.listed t (by simp [h]))
      obtain ⟨_, _, -, -, -, pl, -⟩ := W.keyed_some ex
      exact pl y h
    rw [real_test, e']; exact Coupled.pure (.inr ⟨rfl, B₂⟩)
  | _ =>
    cases c with
    | none => exact Coupled.pure B.same
    | some i =>
      have e := idle_acts (Q := Q) (hc i rfl)
      simp only [answer, Option.elim, (e _).1, (e _).2.1, (e _).2.2.1, (e _).2.2.2.1]
      exact Coupled.pure B.same
end MoulinUnaided.Adaptive
