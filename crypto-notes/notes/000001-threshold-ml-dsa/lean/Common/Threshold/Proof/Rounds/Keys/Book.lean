import Common.Threshold.Proof.Rounds.Keys.Drift
/-! # The toy of keys: the invariant between sessions, and one round -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {g : Hash G → F}
variable {s : ℕ} {M : Model (scheme Φ .none)} {c c' : State Φ} {j : Fin N}

abbrev Rec (Φ : Setting F G N) := Record (scheme Φ .none)
abbrev Spot (Φ : Setting F G N) := Place (scheme Φ .none)
/-- No false reply was heard in the name of `j`. -/
def Auth (fs : List (Frame (scheme Φ .none))) (j : Fin N) : Prop := ∀ f ∈ fs, f.card = j → f.Kept ∨ f.heard = none
theorem Auth.sub {fs fs' : List (Frame (scheme Φ .none))} (h : Auth fs j) (i : ∀ f ∈ fs', f ∈ fs) : Auth fs' j :=
  fun f hf => h f (i f hf)
theorem auth_of {w : Log (scheme Φ .none)} {l : List (Rec Φ)} (h : Authentic w l) (n : ¬ w.Corrupt j) : Auth (l.flatMap (·.frames)) j :=
  fun f hf e => h f hf ((clean_iff _ _).2 (e ▸ n))
def Moved (l : List (Rec Φ)) (h : Holding (types F G N)) : Prop :=
  ∃ r ∈ l, (∃ P c Q, r.task = .reshare h P c Q) ∧ r.verdict.key.isSome
abbrev history (l : List (Rec Φ)) : History F G N := l.map fun r => (r.task, r.verdict)
/-- An announced key was taken by each announced party that is honest and in whose name no false reply was heard. -/
def Fine (r : Rec Φ) (w : Log (scheme Φ .none)) (good : Fin N → Prop) : Prop := ∀ X D, r.verdict.key = some (X, D) → ∃ h : Holding (types F G N),
  h.key = X ∧ (r.task.new = some (h.com, D) ∨ ∃ x, r.task = .adopt h D x) ∧ (∀ x ∈ r.task.old, x.1.key = X) ∧ h.com.T ≤ #D ∧
    D ⊆ h.com.parties ∧ ∀ j ∈ D, good j → ¬ w.Corrupt j → r.Took w h j
theorem took_suffix {r : Rec Φ} {w w' : Log (scheme Φ .none)} (e : w.events <:+ w'.events) {h} (t : r.Took w h j) : r.Took w' h j := by
  unfold Record.Took at t ⊢
  split at t
  · exact got_suffix e t fun _ _ _ => noted_suffix e
  · exact got_suffix e t fun _ _ _ => id
theorem Fine.suffix {r : Rec Φ} {w w' : Log (scheme Φ .none)} {good good'} (h : Fine r w good) (e : w.events <:+ w'.events)
    (i : ∀ j, good' j → good j) : Fine r w' good' := fun X D k => by
  obtain ⟨h', a, b, p, q, u, t⟩ := h X D k
  exact ⟨h', a, b, p, q, u, fun j hj x n => took_suffix e (t j hj (i j x) fun z => n (e.subset z))⟩
theorem Fine.made {r : Rec Φ} {w : Log (scheme Φ .none)} {good} (h : Fine r w good) (a : ∀ j, ¬ w.Corrupt j → good j) {X D}
    (k : r.verdict.key = some (X, D)) : ∃ h : Holding (types F G N), h.key = X ∧ r.Made w h D ∧
      (r.task.new = some (h.com, D) ∨ ∃ x, r.task = .adopt h D x) ∧ h.com.T ≤ #D ∧ D ⊆ h.com.parties ∧
      ∀ j ∈ D, w.Clean j → r.Took w h j := by
  obtain ⟨h', rfl, b, p, q, u, t⟩ := h X D k
  have all : ∀ j ∈ D, w.Clean j → r.Took w h' j := fun j hj cl => t j hj (a j ((clean_iff _ _).1 cl)) ((clean_iff _ _).1 cl)
  exact ⟨h', rfl, ⟨⟨D, b, Subset.rfl⟩, k, p, u, by rwa [filter_true_of_mem all]⟩, b, q, u, all⟩
/-- If all takers are listed and the clean ones took the key, it was made for each taker that was ready. -/
theorem whole_of {r : Rec Φ} {w : Log (scheme Φ .none)} {l h D} (m : r.Made w h D)
    (kind : r.task.new = some (h.com, D) ∨ ∃ x, r.task = .adopt h D x) (all : ∀ j ∈ D, w.Clean j → r.Took w h j) :
    (Lead Φ).Whole s w r l h D := by
  refine ⟨m, fun j hj rd => ?_⟩
  have : j ∈ D := by
    rcases kind with q | ⟨x, q⟩
    · rwa [q] at hj
    · simpa [q, Task.new, Task.parties, Task.old] using hj
  exact ⟨this, all j this rd.1.1⟩
/-- A holder on record is in the list that the verdicts announce. -/
theorem listed_of_holds {w : Log (scheme Φ .none)} {l : List (Rec Φ)} {good} (f : ∀ r ∈ l, Fine r w good)
    (a : ∀ j, ¬ w.Corrupt j → good j) {h}
    (p : Holds w l h j) : ∃ e ∈ listed s (history l) h, j ∈ e.2 := by
  induction l with
  | nil => exact p.elim
  | cons r l ih =>
    have ih := ih (fun q hq => f q (List.mem_cons_of_mem _ hq))
    have mk := fun X D => (f r List.mem_cons_self).made (X := X) (D := D) a
    obtain ⟨t, rs, v⟩ := r
    rcases p with ⟨D, ⟨⟨P, p, -⟩, k, -⟩, hj⟩ | ⟨p, q⟩
    · dsimp only at p k
      cases t <;> simp_all [listed, Task.new]
    · cases k : v.key with
      | none => simpa [listed, k] using ih q
      | some x =>
        obtain ⟨X, D⟩ := x
        obtain ⟨h', rfl, m, n, -⟩ := mk X D k
        obtain ⟨p₁, p₂⟩ := p _ _ m
        have : listed s (history (⟨t, rs, v⟩ :: l)) h = listed s (history l) h := by
          cases t <;> simp_all [listed, Task.new, Task.old]
          all_goals exact fun e => absurd e.symm (by cases h'; simp_all)
        exact this ▸ ih q

variable (s) in
/-- What holds between sessions. -/
structure Inv (k : Book F G N) (u : Post Φ) (l : List (Rec Φ)) (c : State Φ) : Prop where
  net : Net c
  set : Settled (Lead Φ) s (l.flatMap (·.frames)) u c
  count : k.count = l.length
  runs : ∀ f ∈ l.flatMap (·.frames), f.input.1.unpair.2 < l.length
  core : Core s k.entry (Moved l) (Auth (l.flatMap (·.frames))) u c
  entry : ∀ h x C D, k.entry h = some (x, C, D) → C 0 = h.key ∧ D ⊆ h.com.parties
  listed : ∀ h, (k.entry h).map (fun e => (e.1, e.2.2)) = listed s (history l) h
  fine : ∀ r ∈ l, Fine r c.log (Auth (l.flatMap (·.frames)))
theorem Inv.moves {k l} {a b : Post Φ × State Φ} (h : Inv s k a.1 l a.2) (m : Moves g (Lead Φ) s M a b) : Inv s k b.1 l b.2 :=
  ⟨(h.net.moves m).1, h.set.moves m, h.count, h.runs, h.core.moves h.net m, h.entry, h.listed,
    fun r hr => (h.fine r hr).suffix m.suffix fun _ => id⟩
theorem Inv.start (C : Finset (Fin N)) (r) (hr : r ∈ (fixed g (scheme Φ .none).setup).support) :
    Inv s (Lead Φ).fresh (fun _ => none) [] (Rounds.start (S := scheme Φ .none) C r) := by
  obtain rfl : r = ((), fun _ => {}, [], []) := by simpa using hr
  have st : ∀ i run t, ¬ (Rounds.start (S := scheme Φ .none) C ((), fun _ => {}, [], [])).log.Started i run t := by simp [Log.Started]
  have nt : ∀ i run t, ¬ (Rounds.start (S := scheme Φ .none) C ((), fun _ => {}, [], [])).log.Noted i run t := by simp [Log.Noted]
  have ar : ∀ d j m, ¬ Around (Rounds.start (S := scheme Φ .none) C ((), fun _ => {}, [], [])) d j m := by simp [Around, Arrived]
  exact ⟨⟨fun i _ => ⟨nofun, nofun, nofun, nofun, fun _ _ q => (nt _ _ _ q).elim, fun _ _ q => (nt _ _ _ q).elim,
    fun _ _ _ q => (ar _ _ _ q).elim, fun _ _ _ _ q => (ar _ _ _ q).elim⟩, fun _ _ _ _ q => (st _ _ _ q).elim⟩,
    Settled.start (K := Lead Φ) (s := s) C ((), fun _ => {}, [], []), rfl, nofun, ⟨nofun, fun _ _ _ _ _ q => (nt _ _ _ q).elim, nofun⟩, nofun, fun _ => rfl, nofun⟩

/-! ## Within a session -/
variable {l : List (Rec Φ)} {t : Task (types F G N)} {e : Entries F G N} {moved : Holding (types F G N) → Prop}
/-- The frames so far. -/
abbrev seen (l : List (Rec Φ)) (z : Spot Φ) := z.2.1.flatten ++ l.flatMap (·.frames)
/-- The run of the session after `l`. -/
abbrev here (s : ℕ) (l : List (Rec Φ)) : ℕ := Nat.pair s l.length
theorem here_link : (here s l).unpair.1 = s := by simp
variable (s l e moved) in
structure Within (z : Spot Φ) : Prop where
  net : Net z.2.2
  set : Settled (Lead Φ) s (seen l z) z.1 z.2.2
  core : Core s e moved (Auth (seen l z)) z.1 z.2.2
  runs : ∀ f ∈ z.2.1.flatten, f.input.1 = here s l
  mail : ∀ f ∈ z.2.1.flatten, ∀ y, z.1 f.card = some y → y.1.1 = here s l
variable (l) in
/-- The party is honest, and no false reply was heard in its name. -/
def Fair (z : Spot Φ) (j : Fin N) : Prop := ¬ z.2.2.log.Corrupt j ∧ Auth (seen l z) j
def Missing (z : Spot Φ) (j : Fin N) : Prop := ∃ f ∈ z.2.1.flatten, f.card = j ∧ ¬ f.Kept
/-- A later place of the same session. -/
structure Later (z z' : Spot Φ) : Prop where
  grow : Grow z.2.2 z'.2.2
  frames : ∀ f ∈ z.2.1.flatten, f ∈ z'.2.1.flatten
theorem Later.trans {z z' z'' : Spot Φ} (a : Later z z') (b : Later z' z'') : Later z z'' :=
  ⟨a.grow.trans b.grow, fun f h => b.frames f (a.frames f h)⟩
theorem Later.fair {z z' : Spot Φ} (a : Later z z') (h : Fair l z' j) : Fair l z j :=
  ⟨a.grow.honest h.1, h.2.sub fun f hf => (List.mem_append.1 hf).elim (fun q => List.mem_append_left _ (a.frames f q))
    (List.mem_append_right _)⟩
variable (g s l) in
/-- What a round on `x` for the parties `P` shows. -/
structure Asked (P : Finset (Fin N)) (x : Command (types F G N) ⊕ In G N) (z : Spot Φ) (o : Fin N → Option (Out F G N)) (z' : Spot Φ) :
    Prop where
  later : Later z z'
  did : ∀ j ∈ P, ¬ z'.2.2.log.Corrupt j → ∃ f ∈ z'.2.1.flatten, f.card = j ∧ f.input = (here s l, x) ∧ f.heard = o j ∧
    (f.Kept → ∃ y, o j = some y.1.1 ∧ f.step = some (some y.1) ∧ Did g s j (here s l, x) z.2.2 z'.2.2 y)
  closed : ∀ j ∈ P, o j ≠ none → z'.1 j = none
  idle : ∀ j ∉ P, z.1 j = none → ¬ z'.2.2.log.Corrupt j → z'.1 j = none ∧ Drift s j z.2.2 z'.2.2
theorem Asked.heard {P x z o z'} (a : Asked g s l P x z o z') (hj : j ∈ P) (h : Fair l z' j) (n : o j ≠ none) :
    ∃ y, o j = some y.1.1 ∧ Did g s j (here s l, x) z.2.2 z'.2.2 y ∧
      ∃ f ∈ z'.2.1.flatten, f.card = j ∧ f.input.1 = here s l ∧ f.step = some (some y.1) := by
  obtain ⟨f, hf, a₁, a₂, a₃, a₄⟩ := a.did j hj h.1
  obtain ⟨y, b₁, b₂, b₃⟩ := a₄ ((h.2 f (List.mem_append_left _ hf) a₁).resolve_right (a₃ ▸ n))
  exact ⟨y, b₁, b₃, f, hf, a₁, by rw [a₂], b₂⟩
theorem Asked.timely {P x z o z'} (a : Asked g s l P x z o z') (hj : j ∈ P) (h : ¬ z'.2.2.log.Corrupt j) (n : ¬ Missing z' j) :
    ∃ y, o j = some y.1.1 ∧ Did g s j (here s l, x) z.2.2 z'.2.2 y := by
  obtain ⟨f, hf, a₁, -, -, a₄⟩ := a.did j hj h
  obtain ⟨y, b₁, -, b₃⟩ := a₄ (not_not.1 fun k => n ⟨f, hf, a₁, k⟩)
  exact ⟨y, b₁, b₃⟩
theorem leads_ask (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) {z : Spot Φ} (h : Within s l e moved z)
    {P : Finset (Fin N)} {x : Command (types F G N) ⊕ In G N} (sub : P ⊆ t.parties)
    (first : ∀ y, x = .inl y → t.Covers y ∧ ∀ f ∈ seen l z, f.input.1 = here s l → f.input.2.isRight)
    (erase : x = .inr .erase → ∀ j ∈ P, ∀ h a v, Fair l z j → (z.2.2.state j).job (here s l) = some (.reshare h a v) →
      moved h ∧ ∀ C D, e h = some (v.1, C, D) → j ∉ D)
    {Q : (Fin N → Option (Out F G N)) → Spot Φ → Prop} (k : ∀ o z', Within s l e moved z' → Asked g s l P x z o z' → Q o z') :
    Leads g (Lead Φ) s M t l (ask P (here s l) x) z Q := by
  intro u c said p
  let A : Fin N → Option (Input (scheme Φ .none)) := fun c => if c ∈ P then some (here s l, x) else none
  have fits : ∀ j ∈ P, (Lead Φ).Fits s t (seen l z) j (here s l, x) := fun j hj =>
    ⟨sub hj, here_link, fun y hy => ⟨(first y hy).1, fun f hf _ => (first y hy).2 f hf⟩⟩
  have snt : ∀ j ∈ P, sent (Lead Φ) s t l A z.2.1 j = some (here s l, x) := fun j hj => sent_some.2 ⟨if_pos hj, fits j hj⟩
  have uns : ∀ j ∉ P, sent (Lead Φ) s t l A z.2.1 j = none := fun j hj => by simp [sent, A, hj]
  obtain ⟨n, gr⟩ := h.net.plays p
  have op : Core s e moved (Auth (seen l z)) (opened (Lead Φ) s t l A z.2.1 z.1) z.2.2 := ⟨h.core.holder, h.core.erased,
    fun j run h' a v lk au hc w o => by
      by_cases hj : j ∈ P
      · rw [opened_sent (snt j hj)] at w
        obtain ⟨rfl, w'⟩ : here s l = run ∧ x = .inr .erase := ⟨congrArg (·.1.1) (Option.some.inj w), congrArg (·.1.2) (Option.some.inj w)⟩
        exact erase w' j hj h' a v ⟨hc, au⟩ o
      · exact h.core.stale j run h' a v lk au hc ((opened_none (uns j hj)).symm.trans w) o⟩
  have old : ∀ f ∈ z.2.1.flatten, f ∈ (after (Lead Φ) s t l A z.2.1 u said c).2.1.flatten := fun f hf => by
    simp only [after, List.flatten_cons]; exact List.mem_append_right _ hf
  have new : ∀ f ∈ (after (Lead Φ) s t l A z.2.1 u said c).2.1.flatten, f ∈ z.2.1.flatten ∨
      f.input = (here s l, x) ∨ (∃ y, z.1 f.card = some (f.input, y)) ∧ ∃ f' ∈ z.2.1.flatten, f'.card = f.card := fun f hf => by
    simp only [after, List.flatten_cons] at hf
    refine (List.mem_append.1 hf).symm.imp_right fun hf => ?_
    have d := (mem_framesOf.1 hf).2.1
    by_cases hj : f.card ∈ P
    · obtain ⟨y, q, -⟩ := frame_of_sent (said := said) (snt _ hj) p
      exact .inl (congrArg (·.1) (Option.some.inj ((due_sub d).symm.trans q)))
    · refine .inr ⟨?_, ?_⟩
      · rcases p.mail f.card with q | ⟨x', y, q, q'⟩
        · exact ⟨_, (opened_none (uns _ hj)).symm.trans (q.symm.trans (due_sub d))⟩
        · obtain ⟨rfl, -⟩ : _ ∧ _ := by simpa only [Option.some.injEq, Prod.mk.injEq] using q'.symm.trans (due_sub d)
          exact ⟨_, (opened_none (uns _ hj)).symm.trans q⟩
      · unfold due at d
        split_ifs at d with q
        exact q.resolve_left (by simp [uns _ hj])
  refine k _ _ ⟨n, h.set.round p, (op.plays h.net p).mono (fun _ => id) (fun j a => a.sub fun f hf => ?_)
    fun j run q => closed_sub q, fun f hf => ?_, fun f hf y q => ?_⟩ ⟨⟨gr, old⟩, fun j hj hc => ?_, fun j hj q => ?_, fun j hj q hc => ?_⟩
  · exact (List.mem_append.1 hf).elim (fun q => List.mem_append_left _ (old f q)) (List.mem_append_right _)
  · rcases new f hf with q | q | ⟨⟨y, q⟩, f', hf', e'⟩
    exacts [h.runs f q, by rw [q], h.mail f' hf' _ (e' ▸ q)]
  · replace q := closed_sub q
    by_cases hj : f.card ∈ P
    · obtain ⟨y', q', -⟩ := frame_of_sent (said := said) (snt _ hj) p
      rw [Option.some.inj (q.symm.trans q')]
    · obtain ⟨f', hf', e'⟩ : ∃ f' ∈ z.2.1.flatten, f'.card = f.card := by
        simp only [after, List.flatten_cons] at hf
        rcases List.mem_append.1 hf with hf | hf
        · have d := (mem_framesOf.1 hf).2.1
          unfold due at d
          split_ifs at d with q
          exact q.resolve_left fun a => by have := uns _ hj; simp only [A] at this; simp [this] at a
        · exact ⟨f, hf, rfl⟩
      rcases p.mail f.card with r | ⟨x', y', r, r'⟩
      · exact h.mail f' hf' _ (e' ▸ (opened_none (uns _ hj)).symm.trans (r.symm.trans q))
      · rw [Option.some.inj (q.symm.trans r')]
        exact h.mail f' hf' (x', none) (e' ▸ (opened_none (uns _ hj)).symm.trans r)
  · obtain ⟨y, q, hd, m⟩ := frame_of_sent (said := said) (snt j hj) p
    refine ⟨_, by simp only [after, List.flatten_cons]; exact List.mem_append_left _ m, rfl, rfl, hd.symm, fun kp => ?_⟩
    rcases split free h.net p hc (fun x' w lf t' => by
        rw [show (opened (Lead Φ) s t l A z.2.1 z.1, z.2.2).1 j = _ from opened_sent (snt j hj)] at w
        obtain ⟨rfl, -⟩ : _ ∧ _ := by simpa only [Option.some.injEq, Prod.mk.injEq] using w
        obtain ⟨y, rfl⟩ := Sum.isLeft_iff.1 lf
        exact h.set.fresh (fits j hj) t') with ⟨w, -⟩ | ⟨x', y', w₁, w₂, w₃⟩
    · obtain ⟨-, rfl⟩ : _ ∧ _ := by
        simpa only [Option.some.injEq, Prod.mk.injEq] using q.symm.trans (w.trans (opened_sent (snt j hj)))
      cases kp
    · obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa only [Option.some.injEq, Prod.mk.injEq] using q.symm.trans w₂
      exact ⟨y', hd.trans (Option.some.inj kp).symm, rfl, w₃⟩
  · exact if_pos (Option.isSome_iff_ne_none.2 q)
  · have o : (opened (Lead Φ) s t l A z.2.1 z.1, z.2.2).1 j = none := (opened_none (uns j hj)).trans q
    rcases split free h.net p hc (fun x' w => by rw [o] at w; cases w) with ⟨w, d⟩ | ⟨x', _, w, -⟩
    · refine ⟨?_, d⟩
      show closed (Lead Φ) s t l A z.2.1 u said j = none
      unfold closed; split_ifs; exacts [rfl, w.trans o]
    · rw [o] at w; cases w
theorem leads_flush {z : Spot Φ} (h : Within s l e moved z) {Q : Unit → Spot Φ → Prop}
    (k : ∀ z', Within s l e moved z' → Later z z' → z'.1 = z.1 → z'.2.1.flatten = z.2.1.flatten → z'.2.2.state = z.2.2.state →
      z'.2.2.log = z.2.2.log → (∀ d j m, Around z.2.2 d j m → Arrived z'.2.2 d j m) → Q () z') :
    Leads g (Lead Φ) s M t l (flush true) z Q := by
  show Leads g (Lead Φ) s M t l (.ask (.net .flush) fun _ => .ret ()) z Q
  rw [Leads, if_pos blind_flush]
  intro r hr
  have m : Moves g (Lead Φ) s M (z.1, z.2.2) (z.1, { z.2.2 with shared := r.2 }) := .ideal (who := none) nofun hr
  obtain rfl : r = ((), [], z.2.2.shared.2 ++ z.2.2.shared.1) := by simpa [Resource.channels] using hr
  refine k _ ⟨(h.net.moves m).1, h.set.moves m, h.core.moves h.net m, h.runs, h.mail⟩ ⟨(h.net.moves m).2, fun _ => id⟩ rfl rfl rfl rfl ?_
  rintro d j m (a | a | a)
  exacts [.inl (List.mem_append_right _ a), .inl (List.mem_append_left _ a), .inr a]
end Common.Threshold.Rounds.Keys
