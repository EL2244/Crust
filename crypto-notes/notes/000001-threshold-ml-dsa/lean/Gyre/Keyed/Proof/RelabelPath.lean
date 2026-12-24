import Gyre.Keyed.Proof.RelabelRead
import Gyre.Keyed.Proof.InvStep
import Gyre.Engine.Proof.Safe
/-! # What honest code reads, and that jobs, transcripts and names translate -/
noncomputable section
namespace Gyre.Keyed.Shape
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
variable {p : Setup} {π : Primitives} {α β : Type} {g : Whole p π} {keys : ℕ → Party p → Key} {enc : Text p π → Bytes}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s : State p π} {u : Shadow p π}

theorem Path.both {Q : Type} {R : Q → Type} {ok ok' : Q → Prop} {ans ans' : (x : Q) → R x → Prop} {P P' : α → Prop} {c : Prog Q R α}
    (h : Path ok ans P c) (h' : Path ok' ans' P' c) (i : ∀ x r, ans' x r → ans x r) :
    Path (fun x => ok x ∧ ok' x) ans' (fun a => P a ∧ P' a) c := by
  induction c with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact ⟨⟨h.1, h'.1⟩, fun r a => ih r (h.2 r (i x r a)) (h'.2 r a)⟩
theorem store_keygen {x : Proc p π} {v note k o rho t s1 b} (h : place Γ H E s x = (.show v note k, b)) (hs : k o = .store rho t s1) :
    x.job = .keygen := by
  unfold place at h
  split at h
  · rcases hj : x.job with _ | ⟨name, w, B⟩
    · rfl
    · rename_i V M _ _
      simp only [hj] at h
      have : (program Γ H E (size (Job.task (.sign name w B), M.1) V.D) ((s.stored x.party name).getD 0) (tape V.D x.points)
          (Job.task (.sign name w B))).Safe (fun _ => False) false := by
        unfold program Job.task; dsimp only; split
        · exact safe_sign (S := Fq) ..
        · trivial
      have := this.run V.rest
      rw [h] at this
      exact ((this o).1 ⟨_, _, _, hs⟩).elim
  · cases h
variable (enc s) in
def Heads (a : Party p × Bytes) : Prop := ∀ sid h, a.2 = enc (.head sid h) → ∃ y ∈ s.dealer sid a.1, y.2.own = some h
variable (g keys enc s) in
def Ans' (x : Service p.N π ⊕ In p π) (r : Two Service.Reply In.Out x) : Prop := Ans (Heads enc s) x r ∧
  match x, r with | .inr (.half k sid i l), r => drawn keys sid i l = some k → r = gPriv g (.half k sid i l) | _, _ => True
variable (g keys s) in
def Ok' : Service p.N π ⊕ In p π → Prop | .inr x => Honest g keys s x | _ => True
/-- Jobs, transcripts and stored names translate. -/
structure Trs (u : Shadow p π) (s : State p π) : Prop where
  procs : ∀ (n : ℕ) x, s.procs[n]? = some x → (trTask u x.job).isSome ∧ ∀ M ∈ x.members, ∀ V ∈ x.script, (trView u (x.job, M.1) V).isSome
  disk : ∀ d ∈ s.disk, (trName u d.2.1).isSome
theorem some_of {a b : Option α} (h : ∀ x, a = some x → b = some x) (e : a.isSome) : b.isSome := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 e; simp [h x hx]
theorem Trs.wider (h : Trs u s) {u'} (w : Wider u u') : Trs u' s :=
  ⟨fun n x e => ⟨some_of (fun _ => w.task) (h.1 n x e).1, fun M a V b => some_of (fun _ => w.view) ((h.1 n x e).2 M a V b)⟩,
    fun d e => some_of (fun _ => w.name) (h.2 d e)⟩
theorem Trs.set (h : Trs u s) {n : ℕ} {x y : Proc p π} (hx : s.procs[n]? = some x) (e : y.job = x.job)
    (v : ∀ M ∈ y.members, ∀ V ∈ y.script, (trView u (x.job, M.1) V).isSome) {d f} (hd : ∀ a ∈ d, (trName u a.2.1).isSome) :
    Trs u ⟨s.procs.set n y, d, f⟩ := ⟨fun m w hw => by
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
theorem ask' {y : In p π} (h : Honest g keys s y) : Path (Ok' g keys s) (Ans' g keys enc s) (fun _ => True) (ask y) := ⟨h, fun _ _ => trivial⟩
theorem use' (y : Service p.N π) : Path (Ok' g keys s) (Ans' g keys enc s) (fun _ => True) (use y) := ⟨trivial, fun _ _ => trivial⟩
theorem signedBy' (i t σ) : Path (Ok' g keys s) (Ans' g keys enc s) (fun r => r → i ∈ p.C ∨ Heads enc s (i, enc t)) (signedBy enc i t σ) := by
  cases σ with
  | none => exact False.elim
  | some σ => exact ⟨trivial, fun _ a => a.1⟩
theorem not_drawn {i l k} (c : i ∈ p.C) : drawn keys sid i l ≠ some k := by simp [drawn, c]
theorem Member.dealt (m : Member keys s n x sid) {i l k k'} (e : x.keys i = some k) (d : drawn keys sid i l = some k') : (s.dealer sid i).isSome := by
  obtain ⟨y, hy, -⟩ := m.keys i (fun c => not_drawn c d) k e; exact hy ▸ rfl
theorem tagsOn' (m : Member keys s n x sid) (y) : Path (Ok' g keys s) (Ans' g keys enc s) (fun _ => True) (tagsOn x sid y) :=
  Path.each' fun l => by
    cases e : x.keys l with
    | none => trivial
    | some k => exact (ask' (y := .tagKey k sid l x.party) (m.dealt e)).bind fun k' _ =>
        (ask' (y := .tag k' sid l x.party y) fun _ => m.dealt e).map fun _ _ => trivial
theorem valid' (m : Member keys s n x sid) (y τ) : Path (Ok' g keys s) (Ans' g keys enc s) (fun _ => True) (valid enc x sid y τ) :=
  (Path.each' fun i => by
    split
    · exact (ask' (y := .tagKey _ sid x.party i) fun _ => m.own ▸ rfl).bind fun k' _ =>
        (ask' (y := .tag k' sid x.party i _) fun _ _ => m.own ▸ rfl).map fun _ _ => trivial
    · exact (signedBy' ..).imp fun _ _ => trivial
    · trivial).map fun _ _ => trivial
theorem part' (m : Member keys s n x sid) {V G} (hV : x.script = some V) (hG : G ⊆ V.D) (v a) :
    Path (Ok' g keys s) (Ans' g keys enc s) (fun _ => True) (part x sid V G v a) := Path.foldlM _ (fun _ i hi => by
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
    Path (Ok' g keys s) (Ans' g keys enc s) (fun r => Trs u { s with procs := s.procs.set n r.2 }) (test enc x (x.job, M.1) D h σ a) := by
  have same {y : Proc p π} (a : y.job = x.job) (b : y.members = x.members) (c : y.script = x.script) :
      Trs u { s with procs := s.procs.set n y } := tr.set hx a (by rw [b, c]; exact (tr.1 n x hx).2) tr.2
  unfold test
  refine (Path.each (P := fun i r => r → ∀ k, h i = some k → i ∈ p.C ∨ Heads enc s (i, enc (.head (x.job, M.1) k))) fun i => ?_).bind
    fun ok hok => ?_
  · cases e : h i with
    | none => intro _ _ e; cases e
    | some k => exact (signedBy' ..).imp fun _ hs r k' e' => by cases e'; exact hs r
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
    Path (Ok' g keys s) (Ans' g keys enc s) (fun r => Trs u r.2) (step enc Γ H E n x (x.job, M.1) M.2 mv s) := by
  have hx := (dealer_iff.1 m.own).2.1
  have same {y : Proc p π} {f} (a : y.job = x.job) (b : y.members = x.members) (c : y.script = x.script) :
      Trs u ⟨s.procs.set n y, s.disk, f⟩ := tr.set hx a (by rw [b, c]; exact (tr.1 n x hx).2) tr.2
  have push {V} (hV : x.script = some V) (e) : (trView u (x.job, M.1) (V.push e)).isSome := by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((tr.1 n x hx).2 M hM V hV); simp [trView_push e ha]
  have next {y : Proc p π} {f V e} (hV : x.script = some V) (a : y.job = x.job) (b : y.members = x.members)
      (c : y.script = some (V.push e)) : Trs u ⟨s.procs.set n y, s.disk, f⟩ :=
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
        · rw [List.mem_singleton.1 ha, trName, Option.isSome_map, ← store_keygen hp e]; exact push hV _
      · exact next hV rfl rfl rfl
    · exact tr
  · exact tr
theorem Trs.holds (tr : Trs u s) (i) (job : Job p π) (h : match job with | .keygen => True | .sign name .. => (s.stored i name).isSome) :
    (trTask u job).isSome := by
  cases job with
  | keygen => rfl
  | sign name w B =>
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (Option.isSome_map.symm.trans h)
    have := List.find?_some hd
    simp only [decide_eq_true_eq] at this
    rw [trTask, Option.isSome_map, ← this.2]; exact tr.2 d (List.mem_of_find?_eq_some hd)
theorem drive' (mv : Move p π) (hm : ∀ n M e a b, mv = .deal n M e a b → s.procs[n]? = none) (tr : Trs u s)
    (m : ∀ x M, s.procs[mv.proc]? = some x → x.members = some M → Member keys s mv.proc x (x.job, M.1))
    (hv : ∀ x M k D h σ a, s.procs[mv.proc]? = some x → x.members = some M → mv = .test k D h σ a →
      (∀ i k, h i = some k → i ∈ p.C ∨ Heads enc s (i, enc (.head (x.job, M.1) k))) → (trView u (x.job, M.1) ⟨D, h, []⟩).isSome) :
    Path (Ok' g keys s) (Ans' g keys enc s) (fun r => Trs u r.2) (drive enc Γ H E mv s) := by
  unfold drive
  split
  · exact (use' _).map fun _ _ => tr
  · dsimp only
    split_ifs with hc
    swap
    · exact tr
    refine (Path.closed _).bind fun e _ => (use' _).bind fun _ _ => ⟨fun n x h => ?_, tr.2⟩
    rcases lt_trichotomy n s.procs.length with l | l | l
    · dsimp only at h; rw [List.getElem?_append_left l] at h; exact tr.1 n x h
    · subst l; simp only [List.getElem?_concat_length, Option.some.injEq] at h; subst h
      exact ⟨tr.holds _ _ hc.2.2, by simp⟩
    · dsimp only at h; rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
  · next h => exact absurd ((hm _ _ _ _ _ rfl).symm.trans h) (by simp)
  · exact tr
  · rename_i x _ _ _ _ hx
    cases hM : x.members with
    | none => exact tr
    | some M => exact step' hM (m x M hx hM) tr _ fun k D h σ a e => hv x M k D h σ a hx hM e
  · exact tr
end Gyre.Keyed.Shape
