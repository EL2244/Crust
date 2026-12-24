import Graupel.Adaptive.Whole.Proof.HopWait
import Graupel.Resets.Proof.EnteredBase
import Graupel.Resets.Proof.EnteredLow
import Graupel.Resets.Proof.Natural
/-! # Under the rules the record of the gate gets no flag -/
noncomputable section
namespace Graupel.Resets.Wide
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law table_countable leaves_weak)
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls Judge
variable {E : Evaluator} {α : Type} (g : (z : Table') → z.Ans) (P : Setting E) (κ : Dealt)

namespace Entry
/-- The true opener of j's commitment to w. -/
def opAt (j : Party) (s : Seed) (rid : Digest) (a : Attempt) : Opener := g (.place ⟨j, s, .wOpener, ⟨rid, a, 0⟩⟩)
/-- The record of the games on the gate after a call. -/
def noted (x : Shifted.Call) (s : Shifted.Record) : Shifted.Record := s.after x
/-- The judgement on programs over these games at the tables g. -/
abbrev judge : Judge (Two Shifted.Call.Reply Table'.Ans) (Two Shifted.Call.Reply Table'.Ans) := Traces.judge _ noted g
/-- The invariant, with the signers and known parts named for each view. -/
structure Kept (m : Memory E) (γ : Shifted.Record) : Prop where
  low : Low (opAt g) P m γ.gate
  calm : ¬ γ.bad
  seen : ∀ d, ∀ y ∈ γ.seen d, ∃ W ∈ m.views, W.view P = d ∧ y = (P.honest W.t.signers, P.shift d W.t.signers)
/-- The real steps without the two that move the record. -/
def hushed : Code (Two Shifted.Call.Reply Table'.Ans) E Unit :=
  { plain P κ with free := fun _ _ _ _ s => pure s, emit := fun _ _ _ s => pure ((fun _ => none, fun _ => none), s) }
theorem table_still (γ : Shifted.Record) (z) : (judge g).Still (fun _ w => w = γ) 0 (table z) (table z) :=
  fun _ _ r => ⟨_, rfl, r⟩
theorem hushed_follows (γ : Shifted.Record) :
    Follows (judge g) (hushed P κ) (hushed P κ) (fun _ _ _ _ w => w = γ) .zero := by
  have ls : ∀ (k k' : ℕ) (w : Shifted.Record), k ≤ k' → w = γ → w = γ := fun _ _ _ _ r => r
  have cell := table_still g γ
  have rd (z : Place) : (judge g).Still (fun _ w => w = γ) 0 (read z) (read z) := cell (.place z)
  have pad (x i) : (judge g).Still (fun _ w => w = γ) 0 (padOf P x i) (padOf P x i) :=
    .map _ (.among ls (fun z => cell (.pad z)) _ _ _)
  have mv {β : Type} {v n} {p : Unit → Prog _ _ (β × Unit)} (h : ∀ s, (judge g).Still (fun _ w => w = γ) 0 (p s) (p s)) :
      Moves (judge g) (fun _ _ _ _ w => w = γ) v n p p :=
    fun k s _ w r => Judge.mono _ (h s k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.2⟩
  refine {
    less := fun _ _ _ _ _ _ _ r => r, low := le_rfl, low' := le_rfl, low'' := le_rfl, up := fun _ _ _ _ => cell _
    commit := fun _ _ _ _ _ => cell _, coin := fun _ _ _ _ => mv fun _ => .map _ (cell _), gate := fun _ _ _ _ _ _ _ _ _ r _ => ⟨_, rfl, r⟩
    lot := fun _ _ _ _ => mv fun _ => (rd _).bind (c' := 0) fun _ => .map _ (cell _)
    fix := fun _ _ _ => mv fun _ => Still.bind (c := 0) (c' := 0) (Still.bind (c := 2 * 0) (c' := 0) (.nonce ls _ rd _ _) fun _ => .map _ (pad _ _))
      fun _ => (rd _).bind (c' := 0) fun _ => (cell _).bind (c' := 0) fun _ => .pure ls _
    bare := fun _ _ _ _ => mv fun _ => .map _ (rd _), «unseal» := fun _ _ _ => mv fun _ => .map _ (rd _)
    test := fun _ _ _ _ => mv fun _ => .map _ (cell _), settle := fun _ _ _ _ _ _ _ r => ⟨(), r⟩
    free := fun _ _ _ _ _ _ _ _ _ r => ⟨(), r⟩, emit := fun _ _ _ _ => mv fun _ => .pure ls _
    tell := fun _ _ => mv fun _ => .map _ ((Still.value _ rd _ _).bind (c' := 0) fun _ => .map _ (pad _ _))
    close := fun _ _ _ _ => mv fun _ => .map _ ?_, grow := fun _ _ _ _ _ _ r => r, frees := rfl }
  exact (Still.response ls _ rd (fun z => cell (.top z)) _ _ _ _).bind (c' := 0) fun _ => (pad _ _).bind (c' := 0) fun _ =>
    (Still.lock ls _ rd (fun z => cell (.top z)) _ _ _ _).bind (c' := 0) fun _ => (pad _ _).bind (c' := 0) fun _ => .pure ls _
theorem tests_hushed (stem L o) : ∀ l s, (plain P κ).tests stem L o l s = (hushed P κ).tests stem L o l s
  | [], _ => rfl
  | _ :: l, s => by simp only [Code.tests, tests_hushed stem L o l]; rfl
theorem alone_hushed (m j W s) : (plain P κ).alone P m j W s = (hushed P κ).alone P m j W s := rfl
/-- The request neither frees an opener, nor sends a message, nor fetches an opener. -/
def mild : Call E → Bool | .unseal .. | .emit .. | .steer _ => false | _ => true
theorem serve_hushed {x : Call E} (h : mild x) (m) : (plain P κ).serve P x (m, ()) = (hushed P κ).serve P x (m, ()) := by
  cases x
  case «unseal» | emit | steer => cases h
  all_goals simp only [Code.serve, tests_hushed]
  all_goals rfl
/-- The commitments to w are as they were. -/
def Same (m m' : Memory E) : Prop := ∀ h : Handle, (∀ y, handle none y ≠ some h) → m'.opener h = m.opener h ∧ m'.opened h = m.opened h
theorem serve_same {Z σ : Type} {R : Z → Type} (c : Code R E σ) {x : Call E} (h : mild x) (m s) :
    Leaves (fun r => Same m r.2.1) (c.serve P x (m, s)) := by
  have any {α β : Type} {p : Prog Z R α} {f : α → Prog Z R β} {q : β → Prop} (h : ∀ a, Leaves q (f a)) : Leaves q (p >>= f) :=
    leaves_bind (leaves_true _) fun a _ => h a
  cases x
  case «unseal» | emit | steer => cases h
  all_goals simp only [Code.serve]
  case reveal =>
    split; swap; · exact fun _ _ => ⟨rfl, rfl⟩
    rename_i y k e
    split_ifs
    any_goals exact fun _ _ => ⟨rfl, rfl⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, -, _, e, rfl, rfl⟩ := e
    refine any fun _ => any fun _ k n => ?_
    have : k ≠ _ := fun q => n _ (e.trans (congrArg some q.symm))
    exact ⟨update_of_ne this .., update_of_ne this ..⟩
  case toss =>
    split; swap; · exact fun _ _ => ⟨rfl, rfl⟩
    refine any fun _ => ?_
    split_ifs; swap; · exact fun _ _ => ⟨rfl, rfl⟩
    refine any fun _ => any fun _ _ _ => ?_
    split_ifs <;> exact ⟨rfl, rfl⟩
  case close =>
    repeat' split
    any_goals exact fun _ _ => ⟨rfl, rfl⟩
    all_goals refine leaves_map _ fun _ _ _ => ?_
    · simp only [Code.note]; split_ifs <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  all_goals
    repeat' split
    all_goals first | exact fun _ _ => ⟨rfl, rfl⟩ | refine leaves_map _ fun _ _ _ => ?_
    all_goals first | exact ⟨rfl, rfl⟩ | (split_ifs <;> exact ⟨rfl, rfl⟩)

variable {g P} {m m' : Memory E} {γ : Shifted.Record}
theorem Kept.mild (h : Kept g P m γ) (s : Step P m m') (t : Learns (opAt g) P m m') (o : Shut m m') : Kept g P m' γ :=
  ⟨h.low.mild s t o, h.calm, fun d y u => let ⟨W, v, c⟩ := h.seen d y u; ⟨W, (h.low.good.grows s).views v, c⟩⟩
theorem Kept.same (h : Kept g P m γ) (s : Step P m m') (e : Same m m') : Kept g P m' γ :=
  have n {j B a u} (q : m'.at' j B a = some u) := e u.2.1 fun _ c => at'_kind q c rfl
  h.mild s (fun q _ c => .inl ((n q).1 ▸ c)) fun q c => (n q).2 ▸ c
theorem still_traces {p : Prog _ (Two Shifted.Call.Reply Table'.Ans) α} (h : (judge g).Still (fun _ w => w = γ) 0 p p) :
    Traces noted g p γ fun _ w => w = γ := Traces.mono (h 0 γ rfl) fun _ _ ⟨_, e⟩ => e.2
/-- The party's own opener is the true one. -/
theorem Kept.fetch (h : Kept g P m γ) {j B a u k c} (e : m.at' j B a = some (u, k, c)) :
    Traces noted g ((m.opener k).elim ((plain P κ).unseal k u ()) fun o => pure (o, ())) γ
      fun r w => r.1 = opAt g j u.s (B.rid P) a ∧ w = γ := by
  cases q : m.opener k with
  | some o => exact ⟨h.low.opener e o q, rfl⟩
  | none =>
    obtain ⟨rfl, rfl, rfl, -⟩ := at'_data e
    exact ⟨rfl, rfl⟩
theorem Kept.unseal (h : Kept g P m γ) (j W a) :
    Traces noted g ((plain P κ).serve P (.unseal j W a) (m, ())) γ fun r => Kept g P r.2.1 := by
  simp only [Code.serve]; split; swap; · exact h
  rename_i u k c e
  split_ifs with q; swap; · exact h
  refine (h.fetch κ e).bind ?_
  rintro ⟨_, _⟩ _ ⟨rfl, rfl⟩ _
  exact ⟨h.low.unseal e q.1 q.2, h.calm, h.seen⟩
attribute [local irreducible] Up.steer in
theorem Kept.steer (h : Kept g P m γ) (z) :
    Traces noted g ((plain P κ).serve P (.steer z) (m, ())) γ fun r w => Step P m r.2.1 → Kept g P r.2.1 w := by
  simp only [Code.serve]; split
  any_goals exact fun _ => h
  rename_i u k c _ e
  split_ifs; swap; · exact fun _ => h
  rw [tests_hushed]
  refine Traces.bind ((hushed_follows g P κ γ).tests' [] _ _ _ _ 0 () () γ rfl) ?_
  rintro ⟨t, _⟩ _ ⟨_, -, rfl⟩
  split_ifs; swap; · exact fun _ => h
  refine (h.fetch κ e).bind ?_
  rintro ⟨_, _⟩ _ ⟨rfl, rfl⟩
  split_ifs
  · refine Traces.map (still_traces (Still.steer (c := 0) (up := (plain P κ).up) (up' := (plain P κ).up) (fun _ _ _ _ r => r)
      (fun z => table_still g _ (.top z)) _ _ _)) ?_
    rintro p _ rfl s
    exact h.mild s (true_update (h.low.good.step s) e rfl) fun _ => id
  · exact fun s => h.mild s (true_update (h.low.good.step s) e rfl) fun _ => id
attribute [local irreducible] Code.alone in
theorem Kept.emit (h : Kept g P m γ) (j W) :
    Traces noted g ((plain P κ).serve P (.emit j W) (m, ())) γ fun r w => Step P m r.2.1 → Kept g P r.2.1 w := by
  simp only [Code.serve]; split
  any_goals exact fun _ => h
  rename_i b n e
  refine (Classical.em _).elim (fun q => ?_) fun q => by rw [if_neg q]; exact fun _ => h
  rw [if_pos q]
  have mild {y} (s : Step P m { m with sent := update m.sent (j, W) (some y) }) := h.mild s (fun _ _ => .inl) fun _ => id
  split_ifs with two
  swap
  · rw [alone_hushed]
    refine Traces.map (Traces.map (P' := fun _ w => w = γ) (still_traces ((hushed_follows g P κ γ).alone m j W [] () ())) fun _ _ => id) ?_
    rintro _ _ rfl; exact mild
  refine Traces.map (P := fun _ w => w = γ.after (sending P j W fun a => if a ∈ W.I then opAt g j b.1 (W.rid P) a else 0)) ?_ ?_
  · refine (Traces.each (v := fun a => if a ∈ W.I then opAt g j b.1 (W.rid P) a else 0) fun a => ?_).bind ?_
    · split_ifs <;> exact ⟨rfl, rfl⟩
    · rintro _ _ ⟨rfl, rfl⟩ _; rfl
  rintro r _ rfl s
  have h' := mild s
  have view := (h.low.good.chain.asked q.1).1
  have own : (update m.sent (j, W) (some (r.1.1, fun k => if k ∈ W.t.signers ∩ P.C then some (P.value (W.view P) k j) else r.1.2 k))
    (j, W)).isSome := by rw [update_self]; rfl
  have tidy (all : ∀ k ∈ P.honest W.t.signers, (update m.sent (j, W) (some (r.1.1, fun k =>
      if k ∈ W.t.signers ∩ P.C then some (P.value (W.view P) k j) else r.1.2 k)) (k, W)).isSome) : m.Shown P W := q.2 fun k c => by
    have := all k (mem_of_mem_erase c)
    rwa [update_of_ne fun z => (mem_erase.1 c).1 (Prod.mk.inj z).1] at this
  have new : (W.view P, j) ∉ γ.gate.sent := fun c => by
    obtain ⟨W', c1, c2⟩ := h.low.sent _ c
    obtain rfl := h.low.good.chain.views _ (sent_view h.low.good c2) _ view c1
    simp [n] at c2
  refine ⟨Low.shows (by exact view) (by exact tidy) _ (h'.low.post (by exact view) (by exact tidy) e own new) ?_, ?_, fun d y u => ?_⟩
  · unfold Gate.Record.post; dsimp only; split_ifs <;> exact List.mem_cons_self
  · simp only [sending, Shifted.Record.after, h.calm, Bool.false_or, decide_eq_true_eq, not_or, not_not]
    refine ⟨(h.low.good.signer e).1, two.ne_empty, ?_⟩
    rintro ⟨y, u, c⟩
    obtain ⟨W', v, c1, rfl⟩ := h.seen _ y u
    exact c (by rw [h.low.good.chain.views _ v _ view c1])
  · simp only [sending, Shifted.Record.after] at u
    by_cases z : d = W.view P
    · subst z; rw [update_self] at u; exact ⟨W, view, rfl, (Option.some.inj u).symm⟩
    · rw [update_of_ne z] at u; exact h.seen d y u
/-- Each request keeps the invariant. -/
theorem Kept.serve (h : Kept g P m γ) (x : Call E) : Traces noted g ((plain P κ).serve P x (m, ())) γ fun r => Kept g P r.2.1 := by
  have st := serve_step P (plain P κ) x m ()
  by_cases c : Entry.mild x
  · have : Traces noted g ((plain P κ).serve P x (m, ())) γ fun _ w => w = γ := by
      rw [serve_hushed P κ c]
      exact Traces.mono ((hushed_follows g P κ γ).serve x m 0 () () γ rfl) fun _ _ ⟨_, e⟩ => e.2.2
    refine ((this.leaves st).leaves (serve_same P _ c m ())).mono ?_
    rintro _ _ ⟨e, s, rfl⟩; exact h.same s e
  cases x
  case «unseal» => exact h.unseal κ ..
  case emit => exact ((h.emit κ _ _).leaves st).mono fun _ _ e => e.2 e.1
  case steer => exact ((h.steer κ _).leaves st).mono fun _ _ e => e.2 e.1
  all_goals exact absurd rfl c

section
variable (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool) (g : (z : Table') → z.Ans)
theorem gated_first : Traces noted g ((gated F n N C rel).first ()) .start fun y γ => Kept g (setting F n N C y.2.1) y.2.2.1 γ := by
  refine Traces.map (still_traces (still_dealing (u := 0) (up := fun z => table (.top z)) (up' := fun z => table (.top z))
    (fun _ _ _ _ r => r) n fun z => table_still _ _ (.top z))) ?_
  rintro κ _ rfl; exact ⟨low_start, nofun, nofun⟩
theorem gated_host (x) (s : Dealt × Memory E × Unit) (γ) (h : Kept g (setting F n N C s.1) s.2.1 γ) :
    Traces noted g ((gated F n N C rel).host x s) γ fun r γ => Kept g (setting F n N C r.2.1) r.2.2.1 γ :=
  Traces.map (h.serve s.1 x) fun _ _ => id
theorem gated_last (o) (s : Dealt × Memory E × Unit) (γ) (h : Kept g (setting F n N C s.1) s.2.1 γ) :
    Traces noted g ((gated F n N C rel).last o s) γ fun _ γ => ¬ γ.gate.bad ∧ ¬ γ.bad := by
  refine Traces.map (still_traces (Still.forges (c := 0) (up := fun z => table (.top z)) (up' := fun z => table (.top z))
    (fun _ _ _ _ r => r) (fun z => table_still _ _ (.top z)) _ _ _)) ?_
  rintro _ _ rfl; exact ⟨h.low.calm, h.calm⟩
end
end Entry
open Entry in
theorem entered : Entered := fun _ F n N C rel B _ _ _ =>
  Traces.box_le (next := noted) (V' := Shifted.Cell.Ans)
    (fun | .inl _ => inferInstanceAs (Countable Key) | .inr _ => inferInstanceAs (Countable Opener)) (gated F n N C rel) table_countable _
    (fun _ _ => leaves_map _ fun _ => rfl) _ _ _ (fun g s γ => Entry.Kept g (setting F n N C s.1) s.2.1 γ) (gated_first F n N C rel)
    (gated_host F n N C rel) (gated_last F n N C rel) B
end Graupel.Resets.Wide
