import MoulinHelped.Adaptive.Counted.Proof.Code.GameKey
/-! # The waits, the padded messages and the streams for pads of rounds of four -/
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α γ : Type} {β : ℕ} {E : Library} {v w : Val} {c c' c'' : Code} {b m m' m'' n : ℕ} {d : Transcript G} {j : Party G}

theorem many_tail {r : _root_.Cost.Rep α} {l : List α} (h : many r n l w) : many r n l.tail w.snd := by
  cases l with
  | nil => rw [many_nil.1 h]; exact many_nil.2 rfl
  | cons y l => obtain ⟨u, t, rfl, -, g⟩ := h.split; exact g
theorem ev_older (h : Ev E v d (digest β) c m) : Ev E v (⟨d.task, d.past.tail⟩ : Transcript G) (digest β) (.comp (three (placeCode 0)
    (.comp .snd (placeCode 1)) (.pair (placeCode 0) (.comp (.comp .snd .snd) (placeCode 2)))) c) (m + 22) :=
  h.comp fun w u => ⟨tuple [place 0 w, (place 1 w).snd, pair (place 0 w) (place 2 w).snd.snd], _, rfl, ⟨u.1, many_tail u.2.1, by
    change pair (place 0 w) (place 2 w).snd.snd = _
    rw [u.2.2, u.1.1.1, dkey, dkey]; cases d.past <;> rfl⟩, le_rfl⟩
theorem lookup_other {_ : BEq α} [LawfulBEq α] {l : List (α × γ)} {y z : α} {u : γ} (e : z ≠ y) : ((y, u) :: l).lookup z = l.lookup z := by
  simp [List.lookup_cons, beq_false_of_ne e]
theorem lookup_less (c z : ℕ) : ∀ l : List (ℕ × γ), (l.filter (·.1 ≠ c)).lookup z = if z = c then none else l.lookup z
  | [] => by simp
  | (a, b) :: l => by
    have := lookup_less c z l
    by_cases e : a = c
    · subst e; rw [List.filter_cons_of_neg (by simp), this]; split_ifs with g; exacts [rfl, (lookup_other g).symm]
    · rw [List.filter_cons_of_pos (by simpa using e)]
      by_cases e' : z = a
      · subst e'; simp [e]
      · rw [lookup_other e', lookup_other e', this]
section
variable [Fair G] {f f' : Transcript G → γ} {r : Transcript G → _root_.Cost.Rep γ} (h : Ev E v f (keyedBy Fine dkey r) c m) (h' : Ev E v d (digest β) c' m')
include h h'
theorem ev_byDigest : Ev E v (f d) (r d) (ap .get c (.comp (placeCode 2) c')) (m + m' + 2 * keyBits β + 8) :=
  (keyedBy.get h (ev_dkey h') (h'.fact fun _ => digest.fine)).le (by omega)
theorem ev_atDigest {y : γ} (h'' : Ev E v y (r d) c'' m'') (e : f' d = y) (e' : ∀ z, z ≠ d → f' z = f z) :
    Ev E v f' (keyedBy Fine dkey r) (ap .put c (.pair (.comp (placeCode 2) c') c'')) (m + m' + m'' + 2 * keyBits β + 9) :=
  (keyedBy.put h (ev_dkey h') h'' (fun z hz => dkey_inj (h'.fact fun _ => digest.fine) hz) e fun z _ => e' z).le (by omega)
end

/-! ## The steps that wait -/
section
variable {l l' : List (OnlineRun G)} {x : ShortWaits G} {i : ℕ} (h : Ev E v x (pauses β l) c m) (h' : Ev E v i (sized b) c' m')
abbrev pausedAt (β : ℕ) : _root_.Cost.Rep (Transcript G × Party G × (Broadcast G → (Party G → Vals) → PostCommit G Unit) × ℕ) := fun y u =>
  (∃ f, going β (shortKind β G) y.1 y.2.1 3 (.send f y.2.2.1) u.fst) ∧ u.snd = num y.2.2.2 ∧ y.2.2.2 ≤ y.1.past.length
include h h'
theorem ev_paused : Ev E v (paused l x i) (maybe (pausedAt β)) (ap .get c c') (m + m' + 2 * b + 2) := table.get (h.as fun _ q => q.2) h'
/-- Run number i becomes a, which waits with g. -/
theorem ev_pause {a : OnlineRun G} {g} (h'' : Ev E v (a.transcript, a.party, g, a.log.length) (pausedAt β) c'' m'') (lt : i < l.length)
    (e : a.wait = none) (e' : a.result.join = none) :
    Ev E v ((i, g) :: x) (pauses β (l.set i a)) (ap .put c (.pair c' (.pair (.num 1) c''))) (m + m' + m'' + 2 * b + 6) :=
  ((table.put (f' := paused (l.set i a) ((i, g) :: x)) (f := paused l x) (h.as fun _ q => q.2) h' h''.some (by simp [paused, lt])
    fun z q => by simp only [paused, lookup_other q, List.getElem?_set_ne q.symm]).as fun _ q => ⟨fun z u => by
      by_cases g : z = i
      · subst g; exact ⟨a, List.getElem?_set_self lt, e, e'⟩
      · rw [lookup_other g] at u; rw [List.getElem?_set_ne (Ne.symm g)]; exact h.fact fun _ p => p.1 z u, q⟩).le (by omega)
/-- Run number i waits no more, and it alone may change. -/
theorem ev_resume (e : ∀ z, z ≠ i → l'[z]?.map waitView = l[z]?.map waitView) :
    Ev E v (x.filter (·.1 ≠ i)) (pauses β l') (ap .put c (.pair c' (.num 0))) (m + m' + 2 * b + 4) :=
  ((table.put (f' := paused l (x.filter (·.1 ≠ i))) (f := paused l x) (h.as fun _ q => q.2) h' evNone (by rw [paused, lookup_less, if_pos rfl]; rfl)
    fun z q => by rw [paused, paused, lookup_less, if_neg q]).as fun _ q => pauses.of ⟨fun z u => by
      rw [lookup_less] at u; split_ifs at u with g
      · cases u
      · exact h.fact fun _ p => p.1 z u, q⟩ fun z u => e z fun g => by rw [lookup_less, if_pos g] at u; cases u).le (by omega)
end
theorem withSide_made (G : Setup) : Made (2 ^ 8) fun c => ∀ E β [Bad] n (s : State G) x ws wx, state β n s ws → sideHeld β s.runs x wx →
    Ev E (pair ws wx) { s with fast := x } (state β n) c (2 ^ 7) :=
  ⟨_, fun E β _ n s x ws wx h h' => by
    have : Has _ s ws := ⟨h⟩
    exact (ev_state (s := { s with fast := x }) h.1.1 h.1.2 (ev s.runs) (ev s.tags) (ev s.stored) (ev s.reports) (ev s.sessions) (state_flags (ev s))
      (ev_snd h')).le (by omega), Sized.out.trans (by decide +kernel)⟩

/-! ## The padded messages -/
section
variable {l : List ((Party G × Transcript G) × Vals)} (h : Ev E v l (formedBy β) c m)
include h
theorem ev_formedOn [Fair G] (h' : Ev E v d (digest β) c' m') : Ev E v (fun j => l.lookup (j, d)) (table (maybe vals))
    (ap .get (.comp .fst c) (.comp (placeCode 2) c')) (m + m' + 2 * keyBits β + 10) :=
  (ev_byDigest (f := fun d j => l.lookup (j, d)) (h.place 0 fun _ u => u.1) h').le (by omega)
theorem ev_formedOf (h' : Ev E v j (sized b) c' m') : Ev E v ((l.filter (·.1.1 = j)).map fun y => (y.1.2, y.2))
    (many (_root_.Cost.both (digest β) vals) l.length) (ap .get (.comp .snd c) c') (m + m' + 2 * b + 4) :=
  (table.get (f := fun j => (l.filter (·.1.1 = j)).map fun y => (y.1.2, y.2)) (h.comp (c' := .snd) fun _ u => ⟨_, 1, rfl, u.2, le_rfl⟩) h').le (by omega)
end
theorem lastMark_made (k : Kit G) : Made (2 ^ 9) fun c => ∀ E β π [Lends E G k β π] [Bad] n (s : State G) a ws wa, state β n s ws → lateRun β a wa →
    Ev E (pair ws wa) (s.last a) vals c (82 * 2 ^ 38 + 176 * π) :=
  ⟨_, fun E β π L _ n s a ws wa h h' => by
    have : Has _ s ws := ⟨h⟩; have : Has _ a wa := ⟨h'⟩; have := L.large
    exact (Ev.caseOption (·.getD 0) (table.get (ev_formedOn (E := E) (v := pair ws wa) (ev s.fast.marks) (ev_older (ev a.transcript))) (ev a.party))
      ev_vals0 fun z => ev_snd z.ok).le (by rw [keyBits]; omega), Sized.out.trans (by decide +kernel)⟩
theorem isLast_made (k : Kit G) : Made (2 ^ 13) fun c => ∀ E β π [Lends E G k β π] [Bad] n (s : State G) a ws wa, state β n s ws → lateRun β a wa →
    Ev E (pair ws wa) (s.Last a) (sized 2) c (82 * 2 ^ 38 + 306 * π) :=
  ⟨_, fun E β π L _ n s a ws wa h h' => by
    have : Has _ s ws := ⟨h⟩; have : Has _ a wa := ⟨h'⟩; have := L.large
    refine' ((ev_formedOn (ev s.fast.marks) (ev a.transcript)).keep fun u p => ?a).le ?b
    case a =>
      have := state_flags (E := E) (v := pair (pair ws wa) u) (ev s)
      have g : Ev E (pair (pair ws wa) u) (((a.transcript.task.signers \ G.corrupt).erase a.party).sort (· ≤ ·)) (many seat 256) _ _ := inferInstance
      have g' : ∀ z : Held seat, Ev E (pair (pair (pair ws wa) u) z.w) (s.fast.marks.lookup (z.a, a.transcript)).isSome (sized 2) _ _ := fun z =>
        have := table.get (Ev.soFar p) (ev_snd (E := E) (v := pair (pair ws wa) u) z.ok); Ev.want
      exact (ev (∀ i ∈ ((a.transcript.task.signers \ G.corrupt).erase a.party).sort (· ≤ ·), (s.fast.marks.lookup (i, a.transcript)).isSome = true)).test
        (by simp only [State.Last, mem_sort, List.lookup_isSome_iff, List.mem_map, beq_iff_eq]; simp only [eq_comm])
    case b => rw [keyBits]; simp only [sizes]; omega, Sized.out.trans (by decide +kernel)⟩
/-- The state keeps the padded message y of party j on d. -/
theorem marked_made (k : Kit G) : Made (2 ^ 10) fun c => ∀ E β π [Lends E G k β π] [Bad] n (s : State G) (j : Party G) d y ws wj wd wy, state β n s ws →
    cnt j wj → digest β d wd → vals y wy →
    Ev E (pair ws (tuple [wj, wd, wy])) { s with fast.marks := ((j, d), y) :: s.fast.marks } (state β n) c (163 * 2 ^ 38 + 352 * π) :=
  ⟨_, fun E β π L _ n s j d y ws wj wd wy h₀ h₁ h₂ h₃ => by
    have : Has _ s ws := ⟨h₀⟩; have : Has _ j wj := ⟨h₁⟩; have : Has _ d wd := ⟨h₂⟩; have : Has _ y wy := ⟨h₃⟩; have := L.large
    rw [tuple3]
    have g₀ : Ev E (pair ws (pair wj (pair wd (pair wy (num 0))))) s.fast.marks (formedBy β) _ _ := ev _
    have g₁ : Ev E _ (((j, d), y) :: s.fast.marks) (formedBy β) _ _ := ((ev_atDigest (f' := fun d' i => (((j, d), y) :: s.fast.marks).lookup (i, d'))
      (g₀.place 0 fun _ u => u.1) (ev d) (table.put (ev_formedOn g₀ (ev d)) (ev j) (ev y).some (by simp) fun z q => lookup_other fun u => q (Prod.mk.inj u).1)
      rfl fun z q => funext fun i => lookup_other fun u => q (Prod.mk.inj u).2).two
      (table.push (f' := fun i => ((((j, d), y) :: s.fast.marks).filter (·.1.1 = i)).map fun y => (y.1.2, y.2))
        (g₀.comp (c' := .snd) fun _ u => ⟨_, 1, rfl, u.2, le_rfl⟩) (ev j) (ev_pair (ev d) (ev y)) (by simp) fun z q => by simp [q.symm])).as
      fun _ ⟨_, _, e, p, q⟩ => e ▸ ⟨p, q⟩
    exact (use2 (ev s) (ev_sideHeld (x := { s.fast with marks := ((j, d), y) :: s.fast.marks }) (ev s.fast.waits) g₁)
      ((withSide_made G).spec E β n s _)).le (by rw [keyBits]; omega), Sized.out.trans (by decide +kernel)⟩

/-! ## The streams for pads -/
section
variable {l : Stored.Links G} (h : Ev E v l (linkedBy β) c m)
include h
theorem ev_linkAt [Fair G] (h' : Ev E v d (digest β) c' m') : Ev E v (l.lookup d) (maybe fun T => streams d.task (lateOf T))
    (ap .get (.comp .fst c) (.comp (placeCode 2) c')) (m + m' + 2 * keyBits β + 10) :=
  (ev_byDigest (f := fun d => l.lookup d) (h.place 0 fun _ u => u.1) h').le (by omega)
theorem ev_linkedOf (h' : Ev E v j (sized b) c' m') :
    Ev E v (Stored.linked l j).reverse (many (digest β) l.length) (ap .get (.comp .snd c) c') (m + m' + 2 * b + 4) :=
  (table.get (f := fun j => (Stored.linked l j).reverse) (h.comp (c' := .snd) fun _ u => ⟨_, 1, rfl, u.2, le_rfl⟩) h').le (by omega)
end
theorem linkPush_made (k : Kit G) : Made (2 ^ 13) fun c => ∀ E β π [Lends E G k β π] (l : Stored.Links G) d T wl wd wT, linkedBy β l wl → digest β d wd →
    streams d.task (lateOf T) wT → l.lookup d = none → Ev E (tuple [wl, wd, wT]) (l ++ [(d, T)]) (linkedBy β) c (82 * 2 ^ 38 + 306 * π) :=
  ⟨_, fun E β π L l d T wl wd wT h hd hT e => by
    have f₁ : Ev E (tuple [wl, wd, wT]) l (linkedBy β) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have f₂ : Ev E (tuple [wl, wd, wT]) d (digest β) (placeCode 1) 3 := ⟨_, _, run_place 1 _, hd, le_rfl⟩
    have f₃ : Ev E (tuple [wl, wd, wT]) T (fun T => streams d.task (lateOf T)) (placeCode 2) 5 := ⟨_, _, run_place 2 _, hT, le_rfl⟩
    let g (j : Party G) := (Stored.linked l j).reverse
    have f₄ : Ev E (tuple [wl, wd, wT]) (fun j => if j ∈ d.task.signers.sort (· ≤ ·) then d :: g j else g j) (table (many (digest β) (l.length + 1))) _ _ :=
      Ev.walk (fun p => table (many (digest β) (l.length + 1)) fun j => if j ∈ p then d :: g j else g j) (ev (d.task.signers.sort (· ≤ ·)))
        (f₁.comp (c' := .snd) (e' := g) fun _ u => ⟨_, 1, rfl, u.2, le_rfl⟩) (fun _ p j => by simpa using (p j).le ((p j).1.trans (Nat.le_succ _)))
        (fun p j _ _ u s q p => (table.put (Ev.soFar p) (ev_snd q) (((f₂.inRound.two (ev_linkedOf f₁.inRound (ev_snd q))).as (e' := d :: g j)
          fun _ ⟨_, _, e, p, q⟩ => e ▸ many.cons p q).atCell) (by simp) fun z e => by simp [e]).as fun _ => id) fun _ => id
    have := L.large
    refine (((ev_atDigest (f' := fun z => (l ++ [(d, T)]).lookup z) (f₁.place 0 fun _ u => u.1) f₂ f₃.some (by simp [List.lookup_append, e])
      fun z q => by simp [List.lookup_append, lookup_other q]).two f₄).as ?_).le (by simp only [sizes, keyBits]; omega)
    rintro _ ⟨_, _, rfl, p, q⟩
    exact ⟨p, fun j => by have := q j; by_cases e : j ∈ d.task.signers <;> simpa [e, g, Val.snd, Stored.linked] using this⟩,
  Sized.out.trans (by decide +kernel)⟩
theorem linkSet_made (k : Kit G) : Made (2 ^ 8) fun c => ∀ E β π [Lends E G k β π] (l : Stored.Links G) d T wl wd wT, linkedBy β l wl → digest β d wd →
    streams d.task (lateOf T) wT → (l.lookup d).isSome →
    Ev E (tuple [wl, wd, wT]) (l.map fun y => if y.1 = d then (d, T) else y) (linkedBy β) c (82 * 2 ^ 38 + 176 * π) :=
  ⟨_, fun E β π L l d T wl wd wT h hd hT q => by
    have f₁ : Ev E (tuple [wl, wd, wT]) l (linkedBy β) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have f₂ : Ev E (tuple [wl, wd, wT]) d (digest β) (placeCode 1) 3 := ⟨_, _, run_place 1 _, hd, le_rfl⟩
    have f₃ : Ev E (tuple [wl, wd, wT]) T (fun T => streams d.task (lateOf T)) (placeCode 2) 5 := ⟨_, _, run_place 2 _, hT, le_rfl⟩
    have := L.large
    refine (((ev_atDigest (f' := fun z => (l.map fun y => if y.1 = d then (d, T) else y).lookup z) (f₁.place 0 fun _ u => u.1) f₂
      f₃.some (by obtain ⟨_, q⟩ := Option.isSome_iff_exists.1 q; rw [lookup_swap, if_pos rfl, q]; rfl)
      fun z e => by rw [lookup_swap, if_neg e]).two (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (tuple [wl, wd, wT]) () (same wl.snd) (.comp .snd .fst) 3)).as ?_).le
      (by rw [keyBits]; omega)
    rintro _ ⟨_, _, rfl, p, rfl⟩
    refine ⟨p, fun j => ?_⟩
    have e : (l.map fun y => if y.1 = d then (d, T) else y).map (·.1) = l.map (·.1) := by
      rw [List.map_map]; exact List.map_congr_left fun y _ => by by_cases g : y.1 = d <;> simp [g]
    have g (l : Stored.Links G) : Stored.linked l j = (l.map (·.1)).filter fun z => j ∈ z.task.signers := by
      rw [List.filter_map]; rfl
    have := h.2 j; dsimp only at this ⊢; rwa [g, e, ← g, List.length_map], Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
