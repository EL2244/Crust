import Sylvanite.Proof.Impl.Tokens.DeskFactsBase
/-! An invariant of the ideal client, for every simulator. -/
open Aeneas Aeneas.Std sylvanite_tokens Function
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Gate
variable {Λ : Keys.Lists} {F : Feed Λ} {l : Limits} {D P : ℕ} {k : Kind} {s : Ideal Λ} {h : ℕ} {j : Job} {c : accept.Config × Mem}
  {x : Reply} {p' : Phase} {key : Option Bytes} {t : ℕ}

theorem wf_era_lt (hP : 0 < P) (t) : t < (era P t + 1) * P + 300 := by
  have := Nat.lt_div_mul_add (a := t - 300) hP
  unfold era; rw [add_mul]; omega
theorem wf_era_le (t) : era P t * P ≤ t - 300 := Nat.div_mul_le_self ..
theorem wf_era_eq {e} (a : e * P + 300 ≤ t) (b : t < (e + 1) * P + 300) : era P t = e :=
  Nat.div_eq_of_lt_le (by omega) (by omega)
theorem wf_era_mono {t'} (a : t ≤ t') : era P t ≤ era P t' := Nat.div_le_div_right (by omega)
theorem wf_lt_of_mul {a b : ℕ} (h : a * P < b * P) : a < b := lt_of_mul_lt_mul_right h (Nat.zero_le _)

/-- Whether the step writes. -/
def Wrote (P : ℕ) (m : Mem) (j : Job) (t : ℕ) (x : Reply) : Prop := x.fault ≠ some false ∧ (j.phase.swaps → bit P m j t x.jitter)

open _root_.Classical in
noncomputable def Mem.after (P : ℕ) (k : Kind) (c : accept.Config × Mem) (j : Job) (t : ℕ) (x : Reply) : Mem :=
  if Wrote P c.2 j t x then c.2.write P j t (batch k c.1) else c.2

open _root_.Classical in
noncomputable def Job.stale (g j : Job) (wrote : Prop) : Job := { g with fresh := fun r => g.fresh r ∧
  ¬ (wrote ∧ g.owner = j.owner ∧ j.phase.writes = some r ∧ (r = .wallet → g.shelf = j.shelf)) }

theorem wf_issue (r) : (s.issue P k r).now = s.now ∧ (s.issue P k r).jobs = s.jobs ∧ ∃ κ : Bool → Bool, (∀ b, κ b → b) ∧
    ∀ n, (s.issue P k r).clients n = (s.clients n).map fun c => (c.1, { c.2 with kept := κ c.2.kept }) := by
  unfold Ideal.issue
  dsimp only
  split
  · exact ⟨rfl, rfl, fun b => decide (b ∧ s.newest = some r), fun _ e => (of_decide_eq_true e).1, fun _ => rfl⟩
  · exact ⟨rfl, rfl, id, fun _ e => e, fun n => by cases s.clients n <;> rfl⟩

theorem wf_fin : let u := s.fin P k h j c x p' key
    u.now = s.now ∧ u.jobs h = some { j with phase := p', fresh := fun r => j.fresh r ∨ j.phase.reads = some r } ∧
    (∀ g, g ≠ h → u.jobs g = (s.jobs g).map (·.stale j (Wrote P c.2 j s.now.1 x))) ∧ ∃ κ : Bool → Bool, (∀ b, κ b → b) ∧
    ∀ n, u.clients n = (if n = j.owner then some (c.1, Mem.after P k c j s.now.1 x) else s.clients n).map
      fun c => (c.1, { c.2 with kept := κ c.2.kept }) := by
  let e := s.effect P k h j c x.fault (bit P c.2 j s.now.1 x.jitter) p'
  have a : e.jobs h = some { j with phase := p', fresh := fun r => j.fresh r ∨ j.phase.reads = some r } := by
    simp [e, Ideal.effect]
  have b : ∀ g, g ≠ h → e.jobs g = (s.jobs g).map (·.stale j (Wrote P c.2 j s.now.1 x)) := fun g n => by
    simp only [e, Ideal.effect, update_of_ne n, Job.stale, Wrote]; congr; funext y; congr; funext r; congr
  have d : ∀ n, e.clients n = if n = j.owner then some (c.1, Mem.after P k c j s.now.1 x) else s.clients n := fun n => by
    simp only [e, Ideal.effect, update_apply, Mem.after, Wrote, batch]; congr
  have z : e.now = s.now ∧ e.jobs h = _ ∧ (∀ g, g ≠ h → e.jobs g = _) ∧ ∃ κ : Bool → Bool, (∀ b, κ b → b) ∧
      ∀ n, e.clients n = (if n = j.owner then some (c.1, Mem.after P k c j s.now.1 x) else s.clients n).map
        fun c => (c.1, { c.2 with kept := κ c.2.kept }) :=
    ⟨rfl, a, b, id, fun _ e => e, fun n => by rw [d]; generalize (if n = j.owner then _ else _ : Option _) = o; cases o <;> rfl⟩
  unfold Ideal.fin
  dsimp only
  split
  · cases key with
    | none => exact z
    | some r =>
      obtain ⟨u, v, κ, y, w⟩ := wf_issue (s := e) (P := P) (k := k) r
      exact ⟨u, v ▸ a, v ▸ b, κ, y, fun n => by rw [← d]; exact w n⟩
  · exact z

/-- The records of a client with `n` cells and `b` tokens a refill. -/
structure Shape (D P : ℕ) (n b t : ℕ) (m : Mem) : Prop where
  lead : m.lead.val ≤ D
  tried : ∀ i, m.tried i → i.val < n
  cell : ∀ β i, m.purse β i ≠ 0 → i.val < n
  most : ∀ β i, (m.purse β i).val ≤ b
  asked : ∀ i, m.purse true i ≠ 0 → m.tried i
  whole : t + min D 3000 + 300 < (era P t + 1) * P → ∀ i, m.purse true i = 0 ∨ m.purse true i = .ofNat _ b

def Phase.fills (p : Phase) : Prop := Phase.marks.ctorIdx ≤ p.ctorIdx
def Phase.past (p : Phase) : Prop := Phase.mark.ctorIdx < p.ctorIdx ∧ p ≠ .release

structure Sane (D P : ℕ) (t : ℕ) (c : accept.Config × Mem) (j : Job) : Prop where
  shows : j.phase = .look ∨ j.phase = .take → j.op = 0#u8 ∧ j.used ∧
    ∃ m, j.shelf = m % 3 ∧ m * P ≤ t + min D 3000 + 300 ∧ j.began < (m + 1) * P
  drops : j.phase = .bar ∨ j.phase = .read ∨ j.phase = .clear → j.op = 3#u8 ∧ j.used
  fills : j.phase.fills → j.op = 1#u8 ∧ j.used ∧ j.cell.val < c.1.cells.length ∧
    ∃ e, j.shelf = (e + 1) % 3 ∧ e * P + 300 ≤ t ∧ j.began + 7200 < (e + 1) * P ∧ (t < (e + 1) * P + 300 →
      (j.phase.past → c.2.tried j.cell) ∧ (j.phase ≠ .marks → j.phase.ctorIdx ≤ Phase.mark.ctorIdx → j.fresh .marks → ¬ c.2.tried j.cell))

structure Wf (D P : ℕ) (k : Kind) (s : Ideal Λ) : Prop where
  shape : ∀ n c, s.clients n = some c → Shape D P c.1.cells.length (batch k c.1) s.now.1 c.2
  ops : ∀ h j, s.jobs h = some j → j.op ∈ [0#u8, 1#u8, 3#u8]
  sane : ∀ h j, s.jobs h = some j → ∃ c, s.clients j.owner = some c ∧ Sane D P s.now.1 c j

theorem Sane.idle (e : j.phase = .idle) : Sane D P t c j :=
  ⟨by simp [e], by simp [e], by simp [e, Phase.fills, Phase.ctorIdx]⟩

theorem wf_ofNat_le {n} [NeZero n] (a) : (Fin.ofNat n a).val ≤ a := Nat.mod_le ..

/-- A refill that is in time is in its period. -/
theorem Sane.era (y : Sane D P t c j) (f : j.phase.fills) (i : InTime j t x) :
    j.shelf = (era P t + 1) % 3 ∧ t + 3300 < (era P t + 1) * P ∧ (j.phase.past → c.2.tried j.cell) ∧
      (j.phase ≠ .marks → j.phase.ctorIdx ≤ Phase.mark.ctorIdx → j.fresh .marks → ¬ c.2.tried j.cell) := by
  obtain ⟨o, -, -, e, a, b, d, z⟩ := y.fills f
  have := i.2.2
  rw [if_pos o] at this
  obtain rfl := (wf_era_eq b (by omega)).symm
  exact ⟨a, by omega, z (by omega)⟩

theorem Shape.after (y : Shape D P c.1.cells.length (batch k c.1) t c.2) (z : Sane D P t c j) (i : InTime j t x) :
    Shape D P c.1.cells.length (batch k c.1) t (Mem.after P k c j t x) := by
  unfold Mem.after
  split
  swap; · exact y
  unfold Mem.write
  split <;> try first | exact y | exact { y with }
  · rename_i e
    have dn : ∀ β i, (if j.on P t β ∧ i = j.cell then Fin.ofNat 32 ((c.2.purse β i).val - 1) else c.2.purse β i).val ≤ (c.2.purse β i).val :=
      fun β i => by split; exacts [(wf_ofNat_le _).trans (Nat.sub_le ..), le_rfl]
    have nz : ∀ β i, (if j.on P t β ∧ i = j.cell then Fin.ofNat 32 ((c.2.purse β i).val - 1) else c.2.purse β i) ≠ 0 → c.2.purse β i ≠ 0 :=
      fun β i n q => n (Fin.ext (by have := dn β i; have : (c.2.purse β i).val = 0 := congrArg Fin.val q; simp only [Fin.val_zero]; omega))
    refine { y with cell := fun β i n => y.cell β i (nz β i n), most := fun β i => (dn β i).trans (y.most β i)
                    asked := fun i n => y.asked i (nz _ i n), whole := fun w g => ?_ }
    obtain ⟨o, -, m, a, b, d⟩ := z.shows (.inr e)
    have := i.2.2
    rw [if_neg (by rw [o]; decide)] at this
    have no : ¬ j.on P t true := fun q => by
      simp only [Job.on, Bool.toNat_true] at q
      have h₁ : m < era P t + 1 := wf_lt_of_mul (P := P) (by omega)
      have h₂ : era P t < m + 1 := wf_lt_of_mul (P := P) (by have := wf_era_le (P := P) t; omega)
      omega
    simpa only [no, false_and, if_false] using y.whole w g
  · have nz : ∀ β i, (if j.on P t β then 0 else c.2.purse β i) ≠ 0 → c.2.purse β i ≠ 0 := fun β i n => by
      split at n; exacts [(n rfl).elim, n]
    refine { y with cell := fun β i n => y.cell β i (nz β i n), most := fun β i => ?_
                    asked := fun i n => y.asked i (nz _ i n), whole := fun w g => ?_ } <;> dsimp only <;> split
    exacts [Nat.zero_le _, y.most .., .inl rfl, y.whole w g]
  · rename_i e
    have f : j.phase.fills := by simp [e, Phase.fills, Phase.ctorIdx]
    have := (z.era f i).2.2.1 (by simp [e, Phase.past, Phase.ctorIdx])
    refine { y with cell := fun β g => ?_, most := fun β g => ?_, asked := fun g => ?_, whole := fun w g => ?_ } <;> dsimp only <;> split
    all_goals rename_i q
    exacts [fun _ => q.2 ▸ (z.fills f).2.2.1, y.cell β g, wf_ofNat_le _, y.most .., fun _ => q.2 ▸ this, y.asked g, .inr rfl, y.whole w g]
  · rename_i e
    have f : j.phase.fills := by simp [e, Phase.fills, Phase.ctorIdx]
    refine { y with tried := fun g => ?_, asked := fun g n => ?_ } <;> dsimp only <;> rw [update_apply] <;> split
    all_goals rename_i q
    exacts [fun _ => q ▸ (z.fills f).2.2.1, y.tried g, rfl, y.asked g n]

theorem after_tried (g) : (Mem.after P k c j t x).tried g ↔ c.2.tried g ∨ Wrote P c.2 j t x ∧ j.phase = .mark ∧ g = j.cell := by
  unfold Mem.after Mem.write
  split
  · split <;> simp_all [update_apply]
    tauto
  · tauto

theorem Shape.later {n b t' m} (y : Shape D P n b t m) (le : t ≤ t') : Shape D P n b t' (m.later P t t') := by
  unfold Mem.later
  dsimp only
  split
  · rename_i e
    exact { y with whole := fun w => y.whole (by rw [← e]; omega) }
  · refine ⟨y.lead, nofun, fun β i => ?_, fun β i => ?_, by simp, by simp⟩ <;> dsimp only <;> split
    exacts [y.cell _ i, fun q => (q rfl).elim, y.most _ i, Nat.zero_le _]

theorem start_sane (hP : 86400 ≤ P) {field jit} (y : c.2.lead.val ≤ D) (a : jit ≤ 300) (o : j.op ∈ [0#u8, 1#u8, 3#u8]) (z : Sane D P t c j) :
    let j' := (j.start P c.1 field (t + jit) (t + c.2.lead + jit)).2
    j'.owner = j.owner ∧ j'.op = j.op ∧ ((j.phase = .idle ∨ j.op = 0#u8) → Sane D P t c j') := by
  have lt := c.2.lead.isLt
  generalize hn : t + c.2.lead + jit = n
  have q := Nat.div_add_mod n P
  have r := Nat.mod_lt n (show 0 < P by omega)
  rw [mul_comm] at q
  unfold Job.start
  dsimp only
  repeat' split
  all_goals refine ⟨rfl, rfl, fun w => ?_⟩
  all_goals first | exact z | exact .idle rfl | skip
  · exact ⟨fun _ => ⟨‹_›, rfl, _, rfl, by omega, by dsimp only; rw [add_mul]; omega⟩, by simp, by simp [Phase.fills, Phase.ctorIdx]⟩
  · exact ⟨by simp, fun _ => ⟨‹_›, rfl⟩, by simp [Phase.fills, Phase.ctorIdx]⟩
  · rename_i n₀ _ n₃ d e
    refine ⟨by simp, by simp, fun _ => ⟨by simpa [n₀, n₃] using o, rfl, (wf_ofNat_le _).trans_lt e.2, n / P, rfl, by omega,
      by dsimp only; rw [add_mul]; omega, fun _ => ⟨by simp [Phase.past, Phase.ctorIdx], by simp⟩⟩⟩
  · exact .idle (w.resolve_right ‹_›)

theorem Sane.next (z : Sane D P t c j) (i : InTime j t x) {keyed} (f : Follows j.phase p' (Good P c.2 j t x) keyed)
    {m : Mem} (e : m.tried = (Mem.after P k c j t x).tried) :
    Sane D P t (c.1, m) { j with phase := p', fresh := fun r => j.fresh r ∨ j.phase.reads = some r } := by
  rcases f with rfl | f
  · exact .idle rfl
  have tr := fun g => after_tried (P := P) (k := k) (c := c) (j := j) (t := t) (x := x) g
  rw [← e] at tr
  by_cases fl : j.phase.fills
  · obtain ⟨o, u, ce, n, a, b, d, w⟩ := z.fills fl
    have f : j.phase.Next p' (Good P c.2 j t x ∧ (j.phase = .mark → keyed)) := by
      revert f fl; cases j.phase <;> simp [Phase.fills, Phase.ctorIdx]
    rcases f with rfl | ⟨lt, -, f⟩
    · exact .idle rfl
    have fl' : p'.fills := fl.trans lt.le
    refine ⟨fun q => ?_, fun q => ?_, fun _ => ⟨o, u, ce, n, a, b, d, fun q => ⟨fun p => (tr _).2 ?_, fun _ p v => ?_⟩⟩⟩
    · rcases q with rfl | rfl <;> simp [Phase.fills, Phase.ctorIdx] at fl'
    · rcases q with rfl | rfl | rfl <;> simp [Phase.fills, Phase.ctorIdx] at fl'
    · by_cases g : j.phase.ctorIdx ≤ Phase.mark.ctorIdx
      · obtain ⟨⟨g₁, -⟩, g₂⟩ := f (.inl ⟨g, p.2⟩)
        have pm : j.phase = .mark := by
          have := p.1; revert g₂ g this; cases j.phase <;> simp [Phase.ctorIdx] <;> omega
        simp only [Good, pm] at g₁
        exact .inr ⟨⟨by simp_all, fun _ => by simpa [Phase.wants, Phase.swaps] using g₁.2⟩, pm, rfl⟩
      · refine .inl ((w q).1 ⟨by omega, fun r => ?_⟩)
        rw [r] at lt; revert lt; cases p' <;> simp [Phase.ctorIdx]
    · dsimp only at p v
      have ne : j.phase ≠ .mark := fun r => by rw [r] at lt; omega
      rw [tr]
      rintro (r | r)
      swap; · exact ne r.2.1
      by_cases g : j.phase = .marks
      · have := (f (.inl ⟨by omega, by rintro rfl; simp [Phase.ctorIdx] at p⟩)).1.1.2
        simp [g, Phase.wants, bit, r] at this
      · refine (w q).2 g (by omega) ?_ r
        revert v g; cases j.phase <;> simp [Phase.reads]
  · revert f fl z
    obtain ⟨_, _, _, _, ph, _⟩ := j
    cases ph <;> simp [Phase.fills, Phase.ctorIdx]
    all_goals rintro z - rfl
    · exact ⟨fun _ => z.shows (.inl rfl), by simp, by simp [Phase.fills, Phase.ctorIdx]⟩
    · exact ⟨by simp, fun _ => z.drops (.inl rfl), by simp [Phase.fills, Phase.ctorIdx]⟩
    · exact ⟨by simp, fun _ => z.drops (.inr (.inl rfl)), by simp [Phase.fills, Phase.ctorIdx]⟩

theorem Wf.init {p} : Wf D P k ({ now := p } : Ideal Λ) := ⟨nofun, nofun, nofun⟩

theorem Wf.set (y : Wf D P k s) {j' : Job} (o : j'.op ∈ [0#u8, 1#u8, 3#u8]) (z : ∃ c, s.clients j'.owner = some c ∧ Sane D P s.now.1 c j') :
    Wf D P k (s.set h j') := by
  refine ⟨y.shape, fun g u e => ?_, fun g u e => ?_⟩ <;> simp only [Ideal.set, update_apply] at e <;> split at e
  exacts [Option.some.inj e ▸ o, y.ops g u e, Option.some.inj e ▸ z, y.sane g u e]

theorem Wf.step (hP : 86400 ≤ P) (y : Wf D P k s) {q u} (st : Step F D P k s q u) : Wf D P k u := by
  cases st with
  | same => exact y
  | setup e a =>
    refine ⟨fun g u v => ?_, y.ops, fun g u v => ?_⟩
    · simp only [update_apply] at v
      split at v
      · cases v; exact ⟨a, nofun, by simp, by simp, by simp, by simp⟩
      · exact y.shape g u v
    · obtain ⟨c, a, b⟩ := y.sane g u v
      exact ⟨c, by rw [← a]; exact update_of_ne (by rintro r; rw [r, e] at a; cases a) .., b⟩
  | make _ a o => obtain ⟨c, a⟩ := Option.isSome_iff_exists.1 a; exact y.set o ⟨c, a, .idle rfl⟩
  | start e f a b =>
    obtain ⟨_, f', z⟩ := y.sane _ _ e
    cases f.symm.trans f'
    obtain ⟨u, v, w⟩ := start_sane hP (y.shape _ _ f).lead a (y.ops _ _ e) z
    exact y.set (v ▸ y.ops _ _ e) ⟨_, u ▸ f, w b⟩
  | late e => obtain ⟨c, f, -⟩ := y.sane _ _ e; exact y.set (y.ops _ _ e :) ⟨c, f, .idle rfl⟩
  | @go h x j c p' key e f i g =>
    obtain ⟨_, f', z⟩ := y.sane _ _ e
    cases f.symm.trans f'
    obtain ⟨nw, jh, jg, κ, -, cl⟩ := wf_fin (s := s) (P := P) (k := k) (h := h) (j := j) (c := c) (x := x) (p' := p') (key := key)
    refine ⟨fun n d v => ?_, fun n d v => ?_, fun n d v => ?_⟩
    · rw [cl] at v
      obtain ⟨d, v₁, rfl⟩ := Option.map_eq_some_iff.1 v
      rw [nw]
      split at v₁
      · cases v₁; exact { (y.shape _ _ f).after z i with }
      · exact { y.shape n d v₁ with }
    · by_cases r : n = h
      · subst r; cases jh.symm.trans v; exact y.ops _ j e
      · rw [jg n r] at v
        obtain ⟨d, v₁, rfl⟩ := Option.map_eq_some_iff.1 v; exact y.ops _ d v₁
    · rw [nw]
      by_cases r : n = h
      · subst r; cases jh.symm.trans v
        exact ⟨_, by rw [cl, if_pos rfl]; rfl, z.next (k := k) (m := { Mem.after P k c j s.now.1 x with kept := κ _ }) i g rfl⟩
      · rw [jg n r] at v
        obtain ⟨d, v₁, rfl⟩ := Option.map_eq_some_iff.1 v
        obtain ⟨b, a, w⟩ := y.sane n d v₁
        by_cases ow : d.owner = j.owner
        · cases (ow ▸ a).symm.trans f
          refine ⟨_, by rw [cl, if_pos (by exact ow)]; rfl, w.shows, w.drops, fun fl => ?_⟩
          obtain ⟨o, us, ce, m, a₁, a₂, a₃, a₄⟩ := w.fills fl
          refine ⟨o, us, ce, m, a₁, a₂, a₃, fun q => ⟨fun p => (after_tried _).2 (.inl ((a₄ q).1 p)), fun n₁ n₂ fr tr => ?_⟩⟩
          simp only [Job.stale, decide_eq_true_eq] at fr
          rcases (after_tried _).1 tr with tr | tr
          · exact (a₄ q).2 n₁ n₂ fr.1 tr
          · exact fr.2 ⟨tr.1, ow, by rw [tr.2.1]; rfl, nofun⟩
        · refine ⟨_, by rw [cl, if_neg (by exact ow), show (d.stale j _).owner = d.owner from rfl, a]; rfl, w.shows, w.drops, fun fl => ?_⟩
          obtain ⟨o, us, ce, m, a₁, a₂, a₃, a₄⟩ := w.fills fl
          exact ⟨o, us, ce, m, a₁, a₂, a₃, fun q => ⟨(a₄ q).1, fun n₁ n₂ fr => (a₄ q).2 n₁ n₂ (by
            simp only [Job.stale, decide_eq_true_eq] at fr; exact fr.1)⟩⟩
  | ask z =>
    have le := pass_le (F := F) z s.now
    refine ⟨fun n d v => ?_, y.ops, fun g u v => ?_⟩
    · obtain ⟨d, v₁, rfl⟩ := Option.map_eq_some_iff.1 v; exact (y.shape n d v₁).later le
    · obtain ⟨c, a, w⟩ := y.sane g u v
      refine ⟨_, by simp only [a]; rfl, fun q => ?_, w.drops, fun fl => ?_⟩
      · obtain ⟨o, us, m, a₁, a₂, a₃⟩ := w.shows q; exact ⟨o, us, m, a₁, by dsimp only; omega, a₃⟩
      obtain ⟨o, us, ce, m, a₁, a₂, a₃, a₄⟩ := w.fills fl
      refine ⟨o, us, ce, m, a₁, a₂.trans le, a₃, fun q => ?_⟩
      dsimp only at q ⊢
      have : era P (F.pass z s.now).1 = era P s.now.1 := (wf_era_eq (a₂.trans le) q).trans (wf_era_eq a₂ (by omega)).symm
      simpa only [Mem.later, this, if_true] using a₄ (by omega)

end Sylvanite.Tok.Desk
