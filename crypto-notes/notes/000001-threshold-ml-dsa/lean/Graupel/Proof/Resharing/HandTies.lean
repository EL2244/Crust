import Graupel.Proof.Resharing.BookStep
import Graupel.Proof.Resharing.SigFrame
import Graupel.Proof.Resharing.SigGrow
import Graupel.Proof.Resharing.TopRel
open Graupel.Proof
/-! # Graupel across resharing: the ties after a change within one run -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under host_on val_call)
open Graupel.Proof.Whole (code number under)
open Graupel.Reshare.Out (hashed drawn Hid)
open Graupel.Reshare.Runs
open Graupel.Mirror (Outside Under)
open scoped ENNReal
open Graupel.Proof.Two.Whole.Wide.Wait (Grows)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
theorem number_inj {X : Type} [Countable X] : Injective (number (X := X)) := (exists_injective_nat X).choose_spec
theorem code_inj (a : Digest) : Injective (code a) := fun x y h => by
  unfold code at h
  split_ifs at h with u w w
  exacts [u.trans w.symm, number_inj (Nat.succ_injective h)]
theorem below_inj {table : Table} {q q' : Request L} (h : q.below F table = q'.below F table) : q = q' := by
  obtain ⟨a, b, c, d⟩ := q; obtain ⟨a', b', c', d'⟩ := q'
  obtain ⟨x, y, z, u⟩ := Offsets.Task.mk.inj h
  cases Fin.ext x; cases Fin.ext y; cases code_inj _ z; cases u; rfl
theorem mem_bad {s : Seat L} : s.2 ∈ bad C s.1 ↔ s ∈ C :=
  ⟨fun m => by obtain ⟨p, e, m⟩ := (mem_filter.1 m).2; cases Fin.ext e; exact m, fun m => mem_filter.2 ⟨mem_univ _, s.1, rfl, m⟩⟩
theorem kept_sub {s : Seat L} (m : s.2 ∈ kept C s.1) : s ∈ C := by
  unfold kept at m
  split_ifs at m with a b
  exacts [mem_bad.1 (a ▸ m), mem_bad.1 (mem_filter.1 m).1, nomatch m]
theorem mem_kept {s : Seat L} (tol : Tolerated C s.1) (lt : s.2.val < L.n s.1) : s.2 ∈ kept C s.1 ↔ s ∈ C := by
  refine ⟨kept_sub, fun m => ?_⟩
  unfold kept
  split_ifs with a
  exacts [a ▸ mem_bad.2 m, mem_filter.2 ⟨mem_bad.2 m, lt⟩]
theorem veil_put (f : Flags L) (c : Core E L) (r x) : (c.put r x).veil f = (c.veil f).put r (x.veil f.lives) := by
  simp only [Core.veil, Core.put]
  exact congrArg (Core.mk _ _ _ _) (funext fun r' => apply_update (fun _ => Stage.veil f.lives) ..)
theorem tie_live {P core l v s r} {x : Stage L} {f f' : Flags L} (t : Tie F C P core l v s r x) (st : Steady f P core f') :
    x.Live f'.lives ↔ x.Live f.lives := by
  cases x <;> first | exact Iff.rfl | exact st.lives _ _ _ _ t.1
/-- Shares and runs that keep their status keep their veil. -/
theorem veil_steady {P core l v table Begun} {f f' : Flags L} (B : Book F C P core l v table Begun) (st : Steady f P core f') (s) :
    (core s).veil f' = (core s).veil f := by
  simp only [Core.veil, Core.mk.injEq, true_and, (B.seat s).1]
  refine ⟨?_, funext fun r => if_congr (tie_live (B.stage s r) st) rfl rfl⟩
  cases e : (core s).held with
  | none => rfl
  | some x => simp only [Option.map_some, st.holds s (by simp [e])]
namespace Tables
variable {g : Tables F C} {κ : Up.Keys engine} {table : Table} {f f' : Flags L} {P P' : Past L} {core : Seat L → Core E L} {l l' : Trace E L}
  {v v' : Vault L kem.CT} {u u' : Ghost L} {d d' : Deep E C} {n n' : ℕ} {s s' : Seat L} {r r' : ℕ} {o o' : Role L} {rid rid' : Digest}
  {Begun Begun' : Seat L → ℕ → Prop} {c' : Core E L} {site site' : Digest → ℕ × Digest × ℕ} {w : Under E (L.t 0) (L.n 0) (bad C 0)}
namespace Handed
variable (H : g.Handed κ table f P core l u d n) (B : Book F C P core l v table Begun)
include H
theorem code_inj (cap : n ≤ 2 ^ 32) {x y : Digest} (h : u.code (some x) = u.code (some y)) : x = y := by
  simp only [Ghost.code, Option.elim] at h
  have := H.next
  cases a : u.drew.lookup x <;> cases b : u.drew.lookup y <;> rw [a, b] at h <;> simp only [Option.getD] at h
  · exact number_inj (Nat.add_left_cancel h)
  · have := (H.drawn _ _ b).2.1; omega
  · have := (H.drawn _ _ a).2.1; omega
  · exact (H.drawn _ _ b).2.2 _ (h ▸ a)
include B
theorem boxName_inj (cap : n ≤ 2 ^ 32) (a : P.joined s r = some (o, rid)) (b : P.joined s' r' = some (o', rid'))
    (e : boxName F s table u r o.q = boxName F s' table u r' o'.q) : rid = rid' := by
  obtain ⟨-, ⟨y, x, -⟩, -⟩ := B.joined _ _ _ _ a; obtain ⟨-, ⟨y', x', -⟩, -⟩ := B.joined _ _ _ _ b
  rw [boxName, boxName, H.named _ _ _ _ a y x, H.named _ _ _ _ b y' x'] at e
  obtain ⟨q, e₁, e₂⟩ := Offsets.Rid.mk.inj e
  obtain ⟨t, a₁, a₂, a₃⟩ := x; obtain ⟨t', b₁, b₂, b₃⟩ := x'
  rw [← below_inj q] at b₁ b₃
  obtain rfl : y = y' := funext fun k => by
    have same : u.code (y k) = u.code (y' k) := by
      by_cases lt : k.val < 128
      · rw [← old_party lt]; exact congrFun e₁ _
      · rw [← new_party (Nat.not_lt.1 lt)]; exact congrFun e₂ _
    have some := (a₃ k).trans (b₃ k).symm
    cases p : y k <;> cases p' : y' k <;> rw [p, p'] at same some
    · simp at some
    · simp at some
    · exact congrArg _ (H.code_inj cap same)
  rw [a₂.2, b₂.2, B.named a₁ b₁]
/-- Two runs that began have two processes. -/
theorem apart (a : P.nonce s r ≠ none) (b : P.nonce s' r' ≠ none) (e : u.process s' r' = u.process s r) : s' = s ∧ r' = r := by
  obtain ⟨x, a⟩ := Option.ne_none_iff_exists'.1 a; obtain ⟨y, b⟩ := Option.ne_none_iff_exists'.1 b
  exact B.apart _ _ _ _ _ b (((H.drawn _ _ (H.drew _ _ _ b)).2.2 x (e ▸ H.drew _ _ _ a)) ▸ a)
/-- The run's own nonce stands for its process. -/
theorem own (a : P.joined s r = some (o, rid)) : u.named s r o.me = u.process s r := by
  obtain ⟨-, ⟨y, x, z⟩, -⟩ := B.joined _ _ _ _ a
  obtain ⟨t, e⟩ := Option.ne_none_iff_exists'.1 (B.started (a := ⟨l, v, []⟩) a)
  rw [H.named _ _ _ _ a y x]
  simp only [z, e, Ghost.code, Option.elim, H.drew _ _ _ e, Option.getD]
omit H B in
theorem other {x : Stage L} (t : Tie F C P core l v s' r' x) (p : g.Process s' table f core l u d r' x)
    (steady : Steady f P core f') (stay : Stay core (update core s c')) (sub : l.runs ⊆ l'.runs) (a : u'.named s' r' = u.named s' r')
    (b : x ≠ .idle → d'.store.2.proc (u'.process s' r') = d.store.2.proc (u.process s' r')) :
    g.Process s' table f' (update core s c') l' u' d' r' x := by
  have share {o : Role L} (h : Owns core s' o) (m : o.me.val < 128) : (update core s c' s').held.elim 0 (·.secrets.share) =
      (core s').held.elim 0 (·.secrets.share) := by
    obtain ⟨st, e, -⟩ := h m
    obtain ⟨st', e', z⟩ := stay _ _ e
    rw [show (core s').held = some st from e, show (update core s c' s').held = some st' from e']
    exact congrArg Secrets.share z
  have holds {o : Role L} (h : Owns core s' o) (z : o.me.val < 128 → f'.Holds s') (m : o.me.val < 128) : f.Holds s' :=
    let ⟨_, e, _⟩ := h m; (steady.holds _ (Option.isSome_iff_exists.2 ⟨_, e⟩)).1 (z m)
  cases x <;> simp only [Process, boxName, a] at p ⊢
  case greeted o _ _ =>
    intro z; rw [b nofun, p (holds t.2.1 z)]; split_ifs with m; exacts [congrArg _ (share t.2.1 m).symm, rfl]
  case joined o _ =>
    intro z; rw [b nofun, p (holds t.2.2 z)]; split_ifs with m; exacts [congrArg _ (share t.2.2 m).symm, rfl]
  case weighed =>
    intro z
    have p := p ((steady.lives _ _ _ _ t.1).1 z)
    exact ⟨(b nofun).trans p.1, let ⟨y, z, e⟩ := p.2; ⟨y, z.mono sub, e⟩⟩
  all_goals exact fun z => (b nofun).trans (p ((steady.lives _ _ _ _ t.1).1 z))
/-- A step after the first one of a run. -/
theorem turn (both : Both F l') (grown : Grown l l') (after : After P core v P' (update core s c') v') (near : Runs.Near s r P P')
    (steady : Steady f P core f') (nonce : P'.nonce s r = P.nonce s r) (others : ∀ r' ≠ r, c'.runs r' = (core s).runs r') (le : n ≤ n')
    (e : d'.store.1.e = d.store.1.e) (next : d'.store.2.next = d.store.2.next) (drew : u'.drew = u.drew)
    (process : u'.process = u.process) (named : ∀ s' r', ¬ (s' = s ∧ r' = r) → u'.named s' r' = u.named s' r')
    (mine : P'.joined s r = P.joined s r ∧ u'.named s r = u.named s r ∨ P.joined s r = none ∧ ∀ o rid,
      P'.joined s r = some (o, rid) → ∀ y, Ran F l' o.q rid y → u'.named s r = fun k => u.code (y k))
    (proc : ∀ p, (P.nonce s r ≠ none → p ≠ u.process s r) → d'.store.2.proc p = d.store.2.proc p)
    (stage : g.Process s table f' (update core s c') l' u' d' r (c'.runs r))
    (echo : ∀ ρ W, d'.store.2.echo ρ = some W → d.store.2.echo ρ = some W ∨ ∃ o rid view b, P'.joined s r = some (o, rid) ∧
      P'.view s r = some view ∧ Listed F l' (.view rid b) view ∧ ρ = boxName F s table u' r o.q ∧
      W = (rosters E C).weights (g.at' κ d 0).low.T (g.weights rid b))
    (lists : d'.store.1.lists + #{p ∈ range d.store.2.next | Waiting (d'.store.2.proc p)} ≤ d.store.2.next)
    (reads : ∀ e ∈ d'.reads, e ∈ d.reads ∨ ∃ o rid near j i, P'.joined s r = some (o, rid) ∧ e = ((), Whole.under
      ⟨keyNumber rid, near, boxName F s table u' r o.q, j, i⟩, ⟨keyNumber rid, near, boxName F s table u' r o.q, j, i⟩))
    (disk : ∀ s' ∉ C, (update core s c' s').held = none → ∀ name, d'.store.2.disk s'.1 name s'.2 = none) :
    g.Handed κ table f' P' (update core s c') l' u' d' n' := by
  have code : u'.code = u.code := funext fun x => by simp only [Ghost.code, drew]
  have same (s' r') : P'.nonce s' r' = P.nonce s' r' := by
    by_cases c : s' = s ∧ r' = r
    exacts [c.1 ▸ c.2 ▸ nonce, (near _ _ c).1]
  have kept {s' r' x} (j : P.joined s' r' = some x) : u'.named s' r' = u.named s' r' := by
    by_cases c : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := c; exact mine.elim (·.2) fun z => absurd (z.1.symm.trans j) nofun
    · exact named _ _ c
  have box {s' r' x} (j : P.joined s' r' = some x) (q) : boxName F s' table u' r' q = boxName F s' table u r' q := by
    rw [boxName, kept j]; rfl
  have T : (g.at' κ d' 0).low.T = (g.at' κ d 0).low.T := congrArg (Up.Held.added κ.table) e
  refine ⟨next ▸ H.next.trans le, fun s' r' x a => by rw [drew, process]; exact H.drew _ _ _ (same .. ▸ a), fun x p a => ?_,
    fun s' r' o rid j y ran => ?_, fun s' r' => ?_, fun ρ W a => ?_, next ▸ lists, fun x m => ?_, disk⟩
  · rw [drew] at a ⊢; rw [next]
    exact ⟨grown.2.subset (H.drawn _ _ a).1, (H.drawn _ _ a).2⟩
  · have back (i : P.joined s' r' = some (o, rid)) : u'.named s' r' = fun k => u'.code (y k) := by
      obtain ⟨-, ⟨y₀, x, -⟩, -⟩ := B.joined _ _ _ _ i
      rw [kept i, code, H.named _ _ _ _ i y₀ x, ((x.mono grown.2.subset).inj both.1 ran).2]
    by_cases c : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := c
      exact mine.elim (fun z => back (z.1 ▸ j)) fun z => code ▸ z.2 _ _ j y ran
    · exact back ((near _ _ c).2.1 ▸ j)
  · by_cases c : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := c; rw [update_self]; exact stage
    · have run : (update core s c' s').runs r' = (core s').runs r' := by
        by_cases i : s' = s
        · subst i; rw [update_self]; exact others r' fun z => c ⟨rfl, z⟩
        · rw [update_of_ne i]
      rw [run]
      exact other (B.stage s' r') (H.process s' r') steady after.stay grown.2.subset (named _ _ c) fun live => by
        rw [process]; exact proc _ fun a z => c (H.apart B a (fun i => live (B.idle _ _ i).1) z)
  · rw [T]
    rcases echo ρ W a with a | a
    · obtain ⟨s', r', o, rid, view, b, j, x, y, z, t⟩ := H.echo ρ W a
      exact ⟨s', r', o, rid, view, b, (after.later.joined _ _ _ j).1, after.later.view _ _ _ x, y.mono grown.2.subset,
        z.trans (box j _).symm, t⟩
    · exact ⟨s, r, a⟩
  · rcases reads x m with a | a
    · obtain ⟨s', r', o, rid, near, j, i, a, z⟩ := H.reads x a
      exact ⟨s', r', o, rid, near, j, i, (after.later.joined _ _ _ a).1, by rw [box a]; exact z⟩
    · exact ⟨s, r, a⟩
end Handed
theorem waiting_put {M N : Type} (f : ℕ → Offsets.Proc M N 128) (n p x) (h : Waiting x → Waiting (f p)) :
    #{q ∈ range n | Waiting (update f p x q)} ≤ #{q ∈ range n | Waiting (f q)} :=
  card_le_card fun q m => mem_filter.2 ⟨(mem_filter.1 m).1, by
    have := (mem_filter.1 m).2
    by_cases e : q = p
    · subst e; rw [update_self] at this; exact h this
    · rwa [update_of_ne e] at this⟩
theorem waiting_lt {M N : Type} (f : ℕ → Offsets.Proc M N 128) {n p x} (lt : p < n) (a : Waiting (f p)) (b : ¬ Waiting x) :
    #{q ∈ range n | Waiting (update f p x q)} < #{q ∈ range n | Waiting (f q)} :=
  card_lt_card ⟨fun q m => mem_filter.2 ⟨(mem_filter.1 m).1, by
    have := (mem_filter.1 m).2
    by_cases e : q = p
    · exact e ▸ a
    · rwa [update_of_ne e] at this⟩, fun sub => b (by simpa using (mem_filter.1 (sub (mem_filter.2 ⟨mem_range.2 lt, a⟩))).2)⟩
theorem at_table (e : d'.store.1.e = d.store.1.e) : (g.at' κ d' site').table = (g.at' κ d site).table :=
  congrArg (fun x => Table.above (Up.Held.added κ.table x)) e
/-- The ties of signing stay when records and places are added. -/
theorem Ties.turn (h : g.Ties κ f P core l v u d site w Begun n) (grown : Grown l l')
    (book : Book F C P' (update core s c') l' v' (g.at' κ d site).table Begun') (after : After P core v P' (update core s c') v')
    (alive : Alive F C f' P' (update core s c') l' v') (steady : Steady f P core f') (e : d'.store.1.e = d.store.1.e) (up : Grows d.store d'.store) (numbers : u'.numbers = u.numbers)
    (places : ∀ s' ∉ C, ∀ st ∈ (core s').held, site' st.secrets.handle = site st.secrets.handle)
    (mine : c'.held = (core s).held ∨ (core s).held = none ∧ ∀ st ∈ c'.held, f'.Holds s →
      site' st.secrets.handle = (s.1.val, (v'.ring s).rid, code (first F (g.at' κ d site).table) st.secrets.handle) ∧
      (g.holder κ s v' d' site' st).Sound s.2 ∧ (g.holder κ s v' d' site' st).Member l'.base w s.2 st (u.numbers s))
    (handed : g.Handed κ (g.at' κ d site).table f' P' (update core s c') l' u' d' n') :
    g.Ties κ f' P' (update core s c') l' v' u' d' site' w Begun' n' ∧ ∀ k t, .task k t ∈ l.base → site' k = site k := by
  have tasks (k t) (m : HashInput.task k t ∈ l.base) : site' k = site k := by
    obtain ⟨s', hs, st, a, rfl⟩ := h.book.tasks k t m
    exact places s' hs st a
  have all := h.global.grow (store := d'.store) (reads := d'.reads) e tasks
  refine ⟨⟨(at_table e).symm ▸ book, ⟨all.e, all.cap, all.fresh, all.lots, all.spaced, fun n U m =>
    let ⟨k, t, a, b⟩ := all.tasks n U m; ⟨k, t, a, grown.1 b⟩, fun x m => ⟨(all.inputs x m).1, fun y z =>
      grown.1 ((all.inputs x m).2 y z)⟩⟩, ?_, fun s' hs st m holds => ?_, (at_table e).symm ▸ handed, alive⟩, tasks⟩
  · exact (congrArg (fun x => (rosters E C).Short κ (Up.Held.added κ.table x)) e).mpr h.short
  rw [at_table (d := d) (site := site) e, numbers]
  have back (m : st ∈ (core s').held) : site' st.secrets.handle = (s'.1.val, (v'.ring s').rid,
      code (first F (g.at' κ d site).table) st.secrets.handle) ∧ ((g.holder κ s' v' d' site' st).Sound s'.2 ∧
      (g.holder κ s' v' d' site' st).Member l'.base w s'.2 st (u.numbers s') ∨ s'.1 = 0 ∧ Outside (L.n 0) s'.2 st) := by
    obtain ⟨a, b⟩ := h.members s' hs st m ((steady.holds _ (Option.isSome_iff_exists.2 ⟨_, m⟩)).1 holds)
    obtain ⟨x, y⟩ := after.kept s' (Option.isSome_iff_exists.2 ⟨_, m⟩)
    have same : g.holder κ s' v' d' site' st = (g.holder κ s' v d site st).grow d'.store d'.reads site' := by
      unfold holder member; rw [x, y]
    rw [same, y, places s' hs st m]
    exact ⟨a, b.imp_left fun b => ⟨b.1.grow up (places s' hs st m), (b.2.grow b.1 e up (places s' hs st m)).frame grown.1
      fun _ _ => .refl ..⟩⟩
  by_cases i : s' = s
  · subst i
    rw [update_self] at m
    exact mine.elim (fun z => back (z ▸ m)) fun z => (z.2 st m holds).imp_right .inl
  · rw [update_of_ne i] at m; exact back m
end Tables
end Graupel.Reshare.Mirror
