import Gyre.Records.Proof.RelabelRead
import Gyre.Records.Proof.InvStep
/-! # What honest code reads, and that jobs, transcripts and names translate -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask rowsOf dealt slice pick)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {α β : Type} {g : Whole p π} {keys : ℕ → Party p → Key} {enc : Text p π → Bytes}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s : State p π} {u : Shadow p π}

theorem Path.both {Q : Type} {R : Q → Type} {ok ok' : Q → Prop} {ans ans' : (x : Q) → R x → Prop} {P P' : α → Prop} {c : Prog Q R α}
    (h : Path ok ans P c) (h' : Path ok' ans' P' c) (i : ∀ x r, ans' x r → ans x r) :
    Path (fun x => ok x ∧ ok' x) ans' (fun a => P a ∧ P' a) c := by
  induction c with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact ⟨⟨h.1, h'.1⟩, fun r a => ih r (h.2 r (i x r a)) (h'.2 r a)⟩
theorem Path.weak {Q : Type} {R : Q → Type} {ok : Q → Prop} {ans ans' : (x : Q) → R x → Prop} {P : α → Prop} {c : Prog Q R α}
    (h : Path ok ans P c) (i : ∀ x r, ans' x r → ans x r) : Path ok ans' P c := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r a => ih r (h.2 r (i x r a))⟩
variable (enc s) in
def Heads (a : Party p × Bytes) : Prop := ∀ sid h, a.2 = enc (.head sid h) → ∃ y ∈ s.dealer sid a.1, y.2.own = some h
variable (enc u) in
/-- The batch and the transcript of signed parcels translate. -/
def Gifts (a : Party p × Bytes) : Prop := ∀ sid V P, a.2 = enc (.gift sid V P) → (trTask u sid.1).isSome ∧ (trView u sid V).isSome
variable (enc s u) in
def Src (a : Party p × Bytes) : Prop := Heads enc s a ∧ Gifts enc u a
variable (g keys enc s u) in
def Ans' (x : Service p.N π ⊕ In p π) (r : Two Service.Reply In.Out x) : Prop := Ans (Src enc s u) x r ∧
  match x, r with | .inr (.half k sid i l), r => drawn keys sid i l = some k → r = gPriv g (.half k sid i l) | _, _ => True
variable (g keys s) in
def Ok' : Service p.N π ⊕ In p π → Prop | .inr x => Honest g keys s x | _ => True
/-- Jobs, transcripts and stored names translate, as far as names are short enough. -/
structure Trs (u : Shadow p π) (s : State p π) : Prop where
  procs : ∀ (n : ℕ) x, s.procs[n]? = some x → (trTask u x.job).isSome ∧ ∀ M ∈ x.members, ∀ V ∈ x.script, (trView u (x.job, M.1) V).isSome
  disk : ∀ d ∈ s.disk, d.2.1.depth ≤ π.slots → (trName u d.2.1).isSome
theorem some_of {a b : Option α} (h : ∀ x, a = some x → b = some x) (e : a.isSome) : b.isSome := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 e; simp [h x hx]
theorem Trs.wider (h : Trs u s) {u'} (w : Wider u u') : Trs u' s :=
  ⟨fun n x e => ⟨some_of (fun _ => w.task) (h.1 n x e).1, fun M a V b => some_of (fun _ => w.view) ((h.1 n x e).2 M a V b)⟩,
    fun d e c => some_of (fun _ => w.name) (h.2 d e c)⟩
theorem Gifts.wider {a} (h : Gifts enc u a) {u'} (w : Wider u u') : Gifts enc u' a := fun sid V P e =>
  ⟨some_of (fun _ => w.task) (h sid V P e).1, some_of (fun _ => w.view) (h sid V P e).2⟩
theorem Trs.set (h : Trs u s) {n : ℕ} {x y : Proc p π} (hx : s.procs[n]? = some x) (e : y.job = x.job)
    (v : ∀ M ∈ y.members, ∀ V ∈ y.script, (trView u (x.job, M.1) V).isSome) {d f σ}
    (hd : ∀ a ∈ d, a.2.1.depth ≤ π.slots → (trName u a.2.1).isSome) : Trs u ⟨s.procs.set n y, d, f, σ⟩ := ⟨fun m w hw => by
  by_cases c : n = m
  · subst c; dsimp only at hw; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hw; cases hw
    rw [e]; exact ⟨(h.1 n x hx).1, v⟩
  · dsimp only at hw; rw [List.getElem?_set_ne c] at hw; exact h.1 m w hw, hd⟩
/-- What the invariants give for a process that has dealt. -/
structure Member (keys : ℕ → Party p → Key) (s : State p π) (n : ℕ) (x : Proc p π) (sid : Batch p π) : Prop where
  fine : Fine keys s
  own : s.dealer sid x.party = some (n, x)
  keys : ∀ i ∉ p.C, ∀ k ∈ x.keys i, ∃ y ∈ s.dealer sid i, k = y.2.out x.party
  script : ∀ V ∈ x.script, ∀ i ∈ V.D, (x.keys i).isSome ∨ i = x.party
variable {n : ℕ} {x : Proc p π} {sid : Batch p π}
theorem ask' {y : In p π} (h : Honest g keys s y) : Path (Ok' g keys s) (Ans' g keys enc s u) (fun _ => True) (ask y) := ⟨h, fun _ _ => trivial⟩
theorem use' (y : Service p.N π) : Path (Ok' g keys s) (Ans' g keys enc s u) (fun _ => True) (use y) := ⟨trivial, fun _ _ => trivial⟩
theorem signedBy' (i t σ) : Path (Ok' g keys s) (Ans' g keys enc s u) (fun r => r → i ∈ p.C ∨ Src enc s u (i, enc t)) (signedBy enc i t σ) := by
  cases σ with
  | none => exact False.elim
  | some σ => exact ⟨trivial, fun _ a => a.1⟩
theorem not_drawn {i l k} (c : i ∈ p.C) : drawn keys sid i l ≠ some k := by simp [drawn, c]
theorem Member.dealt (m : Member keys s n x sid) {i l k k'} (e : x.keys i = some k) (d : drawn keys sid i l = some k') : (s.dealer sid i).isSome := by
  obtain ⟨y, hy, -⟩ := m.keys i (fun c => not_drawn c d) k e; exact hy ▸ rfl
theorem tagsOn' (m : Member keys s n x sid) (y) : Path (Ok' g keys s) (Ans' g keys enc s u) (fun _ => True) (tagsOn x sid y) :=
  Path.each' fun l => by
    cases e : x.keys l with
    | none => trivial
    | some k => exact (ask' (y := .tagKey k sid l x.party) (m.dealt e)).bind fun k' _ =>
        (ask' (y := .tag k' sid l x.party y) fun _ => m.dealt e).map fun _ _ => trivial
theorem valid' (m : Member keys s n x sid) (y τ) : Path (Ok' g keys s) (Ans' g keys enc s u) (fun _ => True) (valid enc x sid y τ) :=
  (Path.each' fun i => by
    split
    · exact (ask' (y := .tagKey _ sid x.party i) fun _ => m.own ▸ rfl).bind fun k' _ =>
        (ask' (y := .tag k' sid x.party i _) fun _ _ => m.own ▸ rfl).map fun _ _ => trivial
    · exact (signedBy' ..).imp fun _ _ => trivial
    · trivial).map fun _ _ => trivial
theorem part' (m : Member keys s n x sid) {V G} (hV : x.script = some V) (hG : G ⊆ V.D) (v a) :
    Path (Ok' g keys s) (Ans' g keys enc s u) (fun _ => True) (part x sid V G v a) := Path.foldlM _ (fun _ i hi => by
  obtain ⟨ne, hi⟩ := mem_erase.1 (mem_toList.1 hi)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ((m.script V hV i (hG hi)).resolve_right ne)
  rw [hk, Option.getD_some]
  refine ⟨fun _ => m.own ▸ rfl, fun r1 h1 => ⟨m.dealt hk, fun r2 h2 => ⟨?_, fun _ _ => trivial⟩⟩⟩
  have d1 := m.fine.drawn m.own i
  have key (c : i ∉ p.C) : drawn keys sid i x.party = some k := by
    obtain ⟨y, hy, rfl⟩ := m.keys i c k hk; exact m.fine.drawn hy _
  rcases lt_or_gt_of_ne ne with c | c
  · rw [min_eq_left c.le, max_eq_right c.le]
    exact ⟨ne, fun a _ => ⟨_, _, key a, d1, by rw [h1.2 d1, h2.2 (key a), add_comm]⟩⟩
  · rw [min_eq_right c.le, max_eq_left c.le]
    exact ⟨ne.symm, fun _ a => ⟨_, _, d1, key a, by rw [h1.2 d1, h2.2 (key a)]⟩⟩) _
theorem test' {M} (hM : x.members = some M) (tr : Trs u s) (hx : s.procs[n]? = some x) {D h} (σ a)
    (hv : (∀ i k, h i = some k → i ∈ p.C ∨ Heads enc s (i, enc (.head (x.job, M.1) k))) → (trView u (x.job, M.1) ⟨D, h, []⟩).isSome) :
    Path (Ok' g keys s) (Ans' g keys enc s u) (fun r => Trs u { s with procs := s.procs.set n r.2 }) (test enc x (x.job, M.1) D h σ a) := by
  have same {y : Proc p π} (a : y.job = x.job) (b : y.members = x.members) (c : y.script = x.script) :
      Trs u { s with procs := s.procs.set n y } := tr.set hx a (by rw [b, c]; exact (tr.1 n x hx).2) tr.2
  unfold test
  refine (Path.each (P := fun i r => r → ∀ k, h i = some k → i ∈ p.C ∨ Heads enc s (i, enc (.head (x.job, M.1) k))) fun i => ?_).bind
    fun ok hok => ?_
  · cases e : h i with
    | none => intro _ _ e; cases e
    | some k => exact (signedBy' ..).imp fun _ hs r k' e' => by cases e'; exact (hs r).imp_right And.left
  dsimp only
  split
  · exact same rfl rfl rfl
  rename_i hc
  have hc (i k) (e : h i = some k) := hok i (not_not.1 fun e => hc ⟨i, e⟩) k e
  have dl {i w k} (e : (h i).bind (·.wires x.party) = some w) (d : drawn keys (x.job, M.1) i x.party = some k) :
      (s.dealer (x.job, M.1) i).isSome := by
    obtain ⟨k', e', -⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, hy, -⟩ := (hc i k' e').resolve_left (fun c => not_drawn c d) _ _ rfl
    exact hy ▸ rfl
  refine (Path.each' fun i => ?_).bind fun _ _ => ?_
  · cases h i with
    | none => trivial
    | some k => exact (ask' (y := .deal ..) trivial).map fun _ _ => trivial
  split
  · exact same rfl rfl rfl
  split
  · exact same rfl rfl rfl
  refine (Path.each' fun i => ?_).bind fun ks _ => ?_
  · cases e : (h i).bind (·.wires x.party) with
    | none => trivial
    | some w =>
      rw [Option.elim, unmask_eq, unmaskAt]
      split
      · exact ⟨trivial, fun _ _ => ⟨dl e, fun _ _ => trivial⟩⟩
      · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨dl e, fun _ _ => trivial⟩⟩⟩
  split
  · refine (Path.each' fun i => ?_).bind fun _ _ => same rfl rfl rfl
    split
    · exact use' _
    · trivial
  refine (Path.each' fun i => ?_).bind fun _ _ => ?_
  · split
    · next k w _ e => exact (ask' (y := .stream ..) (dl e)).map fun _ _ => trivial
    · split <;> trivial
  · rw [Path.pure_iff]; dsimp only; split
    · refine Trs.set tr hx ?_ (fun M' a V b => ?_) tr.2
      · rfl
      · cases hM.symm.trans a; cases b; exact hv hc
    · exact same rfl rfl rfl
theorem step' {M} (hM : x.members = some M) (m : Member keys s n x (x.job, M.1)) (tr : Trs u s) (mv : Move p π)
    (hv : ∀ k D h σ a, mv = .test k D h σ a → (∀ i k, h i = some k → i ∈ p.C ∨ Heads enc s (i, enc (.head (x.job, M.1) k))) →
      (trView u (x.job, M.1) ⟨D, h, []⟩).isSome) :
    Path (Ok' g keys s) (Ans' g keys enc s u) (fun r => Trs u r.2) (step enc Γ H E n x (x.job, M.1) M.2 mv s) := by
  have hx := (dealer_iff.1 m.own).2.1
  have same {y : Proc p π} {f} (a : y.job = x.job) (b : y.members = x.members) (c : y.script = x.script) :
      Trs u ⟨s.procs.set n y, s.disk, f, s.seeds⟩ := tr.set hx a (by rw [b, c]; exact (tr.1 n x hx).2) tr.2
  have push {V} (hV : x.script = some V) (e) : (trView u (x.job, M.1) (V.push e)).isSome := by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((tr.1 n x hx).2 M hM V hV); simp [trView_push e ha]
  have next {y : Proc p π} {f V e} (hV : x.script = some V) (a : y.job = x.job) (b : y.members = x.members)
      (c : y.script = some (V.push e)) : Trs u ⟨s.procs.set n y, s.disk, f, s.seeds⟩ :=
    tr.set hx a (fun M' a V' d => by cases (b.trans hM).symm.trans a; cases c.symm.trans d; exact push hV e) tr.2
  unfold step
  generalize hp : place Γ H E s x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  split
  · cases x.own.bind (·.wires _) with
    | none => exact tr
    | some w =>
      refine (signedBy' ..).bind fun _ _ => ?_
      split
      · exact tr
      · exact ((ask' (y := .mask ..) trivial).map (mid := fun _ => True) fun _ _ => trivial).bind (mid := fun _ => True) fun _ _ => tr
  · split
    · exact (use' _).map fun _ _ => tr
    · exact tr
  · split
    · exact tr
    · exact (tagsOn' m _).map fun _ _ => same rfl rfl rfl
  · refine (valid' m ..).map fun _ _ => ?_
    split <;> exact tr
  · split
    · exact tr
    · exact (test' hM tr hx _ _ (hv _ _ _ _ _ rfl)).map fun r hr => hr
  split
  swap
  · exact tr
  rename_i V hh hV
  split
  · split
    · next hG =>
      refine (Path.mapM _ fun i hi => ?_).map fun _ _ => tr
      split
      · next G e =>
        split
        · exact part' m hV (hG.2 i (List.mem_range.1 hi) G e).1 ..
        · trivial
      · trivial
    · exact tr
  · rw [Path.pure_iff]; dsimp only; split
    · exact next hV rfl rfl rfl
    · exact tr
  · exact (ask' (y := .coin ..) trivial).map fun _ _ => next hV rfl rfl rfl
  · exact (tagsOn' m _).map fun _ _ => same rfl rfl rfl
  · refine (valid' m ..).map fun _ _ => ?_
    dsimp only; split
    · exact next hV rfl rfl rfl
    · exact tr
  · exact next hV rfl rfl rfl
  · rw [if_pos rfl]
    refine (tagsOn' m _).bind fun _ _ => ?_
    rw [Path.pure_iff]; dsimp only; split <;> exact same rfl rfl rfl
  · split
    · refine (Path.weak (path_reach (fun _ _ => trivial) (fun _ _ => trivial) ..) fun _ _ => And.left).bind fun r _ => ?_
      split
      · exact (Path.weak (path_hand (fun _ _ _ => trivial) (fun _ => trivial) ..) fun _ _ => And.left).bind fun _ _ => next hV rfl rfl rfl
      · exact tr
    · rw [if_neg (by simp), pure_bind, Path.pure_iff]; dsimp only; split <;> exact next hV rfl rfl rfl
  · refine (valid' m ..).bind fun _ _ => ?_
    rw [Path.pure_iff]; dsimp only; split
    · split
      · next e =>
        refine Trs.set tr hx ?_ (fun M' a V' d => ?_) fun a ha => ?_
        · rfl
        · cases hM.symm.trans a; cases d; exact push hV _
        rcases List.mem_append.1 ha with ha | ha
        · exact tr.2 a ha
        · obtain ⟨R, r, hj⟩ := place_store (congrArg Prod.fst hp) e
          rw [hj] at push
          rw [List.mem_singleton.1 ha, trName, Option.isSome_map]
          simp only [hj, Job.record, Job.rows, Nat.unpair_pair]
          exact fun _ => push hV _
      · exact next hV rfl rfl rfl
    · exact tr
  · exact tr
theorem Trs.holds (tr : Trs u s) (dp : ∀ d ∈ s.disk, d.2.1.depth ≤ π.slots) (i) (job : Job p π) (h : ∀ a ∈ job.name, (s.stored i a).isSome) :
    (trTask u job).isSome := by
  have nm (a) (ha : a ∈ job.name) : (trName u a).isSome :=
    let ⟨_, hv⟩ := Option.isSome_iff_exists.1 (h a ha); tr.2 _ (Records.stored_mem hv) (dp _ (Records.stored_mem hv))
  cases job with
  | keygen => rfl
  | sign a => simpa only [trTask, trKind, Option.isSome_map] using nm a rfl
  | reshare a => simpa only [trTask, trKind, Option.isSome_map] using nm a rfl
/-- A newcomer reads a vector only from a corrupt member or from a giver whose batch and transcript translate. -/
theorem arrive' (σ j V links gifts) : Path (Ok' g keys s) (Ans' g keys enc s u) (fun r => ∀ got ∈ r, ∀ old R k, sid.1 = .reshare old R k →
    old.record.com.Fit ∧ ∀ i, (got i).isSome → i ∈ old.record.com.members ∧ (i ∈ p.C ∨ (trTask u sid.1).isSome ∧ (trView u sid V).isSome))
    (arrive enc σ j sid V links gifts) := by
  obtain ⟨_ | _ | ⟨old, R, k⟩, M⟩ := sid
  · exact nofun
  · exact nofun
  rw [arrive_reshare]
  cases σ.slot _ with
  | none => exact nofun
  | some b =>
    refine (Path.weak (path_checkRecord (fun _ _ _ => trivial) ..) fun _ _ => And.left).bind fun ok _ => ?_
    split
    swap; · exact nofun
    next c =>
    rw [gather_eq]
    refine (Path.each (P := fun i r => r.isSome → i ∈ old.record.com.members ∧ (i ∈ p.C ∨ (trTask u (.reshare old R k)).isSome ∧
      (trView u (.reshare old R k, M) V).isSome)) fun i => ?_).map fun got h _ e _ _ _ e' => by cases e; cases e'; exact ⟨c.2.2.1, h⟩
    unfold gatherAt
    cases gifts i with
    | none => exact nofun
    | some a =>
      refine (signedBy' ..).bind fun ok h => ?_
      split
      swap; · exact nofun
      next d =>
      cases a.1 j with
      | none => exact nofun
      | some w => exact (use' _).bind fun _ _ => (ask' (y := .give ..) trivial).map fun _ _ _ => ⟨d.1, (h d.2).imp_right fun e => e.2 _ _ _ rfl⟩
theorem drive' (mv : Move p π) (hm : ∀ n M e a b, mv = .deal n M e a b → s.procs[n]? = none) (tr : Trs u s)
    (dp : ∀ d ∈ s.disk, d.2.1.depth ≤ π.slots)
    (m : ∀ x M, s.procs[mv.proc]? = some x → x.members = some M → Member keys s mv.proc x (x.job, M.1))
    (hv : ∀ x M k D h σ a, s.procs[mv.proc]? = some x → x.members = some M → mv = .test k D h σ a →
      (∀ i k, h i = some k → i ∈ p.C ∨ Heads enc s (i, enc (.head (x.job, M.1) k))) → (trView u (x.job, M.1) ⟨D, h, []⟩).isSome) :
    Path (Ok' g keys s) (Ans' g keys enc s u) (fun r => Trs u r.2) (drive enc Γ H E mv s) := by
  have steps (h : mv.Steps) : Path (Ok' g keys s) (Ans' g keys enc s u) (fun r => Trs u r.2) (drive enc Γ H E mv s) := by
    rw [drive_steps enc Γ H E h]
    cases hx : s.procs[mv.proc]? with
    | none => exact tr
    | some x =>
      rw [Option.elim_some]
      cases hM : x.members with
      | none => exact tr
      | some M => exact step' hM (m x M hx hM) tr _ fun k D h σ a e => hv x M k D h σ a hx hM e
  cases mv with
  | enrol => exact (use' _).map fun _ _ => tr
  | draw =>
    rw [drive_draw]; split
    · exact (use' _).bind fun _ _ => (use' _).bind fun _ _ => ⟨tr.1, tr.2⟩
    · exact tr
  | start i job links =>
    rw [drive_start]
    cases s.seeds.slot _ with
    | none => exact tr
    | some b =>
      refine Path.bind (mid := fun _ => True) ?_ fun ok _ => ?_
      · cases job.fresh with
        | none => trivial
        | some y => exact (Path.weak (path_checkRecord (fun _ _ _ => trivial) ..) fun _ _ => And.left).imp fun _ _ => trivial
      split
      swap; · exact tr
      next hc =>
      refine (Path.closed _).bind fun e _ => (use' _).bind fun _ _ => ⟨fun n x h => ?_, tr.2⟩
      rcases lt_trichotomy n s.procs.length with l | l | l
      · dsimp only at h; rw [List.getElem?_append_left l] at h; exact tr.1 n x h
      · subst l; simp only [List.getElem?_concat_length, Option.some.injEq] at h; subst h
        exact ⟨tr.holds dp _ _ hc.2.2.2.2, by simp⟩
      · dsimp only at h; rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
  | receive j sid V links gifts =>
    rw [drive_receive]
    refine (arrive' ..).map fun o ho => ?_
    rcases settle_cases s j sid V o with e | ⟨got, old, R, r, v, rfl, hs, hp, e⟩ <;> rw [e]
    · exact tr
    refine ⟨tr.1, fun d hd => (List.mem_append.1 hd).elim (tr.2 d) fun hd le => ?_⟩
    obtain rfl := List.mem_singleton.1 hd
    obtain ⟨fit, all⟩ := ho got rfl old R r hs
    obtain ⟨i, hi, hc⟩ := pick_honest fit (fun i hi => (all i (mem_filter.1 hi).2).1) hp
    obtain ⟨a, b⟩ := (all i (mem_filter.1 hi).2).2.resolve_left hc
    obtain ⟨job, M⟩ := sid
    cases hs
    obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a
    obtain ⟨_, a, -⟩ := trTask_reshare.1 a
    obtain ⟨_, b⟩ := Option.isSome_iff_exists.1 b
    exact Option.isSome_iff_exists.2 ⟨_, trName_moved.2 ⟨le, _, _, a, b, rfl⟩⟩
  | deal n => rw [drive_deal, hm _ _ _ _ _ rfl]; exact tr
  | status n => obtain ⟨o, e⟩ := drive_status enc Γ H E n s; rw [e]; exact tr
  | _ => exact steps trivial
end Gyre.Records.Shape
