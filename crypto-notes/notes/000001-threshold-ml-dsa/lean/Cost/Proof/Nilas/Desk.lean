import Cost.Proof.Nilas.Handlers
/-! # The desk of `toCore`, and reading and writing its parts -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas.Core
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Cost.Short (ev_fst ev_at ev_both)
variable {α β : Type} {P : Params} {L U ℓ k m m' m'' n b : ℕ} {E : Library} {v w t₀ : Val} {c c' c'' : Code} {a : Rho × Mat} {d : Desk P (stock L)}
  {g : State P (stock L)} {r : Party P L}

/-! ## Parts of codes, and fields of a run -/
theorem code_fst [Data α] [Data β] {x : α × β} (h : Ev E v x asCode c m) : Ev E v x.1 asCode (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, by rw [u]; rfl, le_rfl⟩
theorem code_snd [Data α] [Data β] {x : α × β} (h : Ev E v x asCode c m) : Ev E v x.2 asCode (.comp .snd c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, by rw [u]; rfl, le_rfl⟩
theorem code_maybe [Data α] {o : Option α} (h : Ev E v o asCode c m) : Ev E v o (maybe asCode) c m :=
  h.as fun _ u => by subst u; cases o; exacts [rfl, ⟨rfl, rfl⟩]
def nth : ℕ → Code | 0 => .fst | k + 1 => .comp (nth k) .snd
instance {k : ℕ} : Sized (nth k) (2 * k + 1) := ⟨by induction k with | zero => rfl | succ k ih => simp only [nth, Code.size]; omega⟩
section
variable (h : Ev E v r party c m)
include h
theorem party_good : Good r := let ⟨_, _, _, u, _⟩ := h.out; u.2.2
theorem fields : Ev E v (view r).1 asCode (.comp .fst c) (m + 1 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩
theorem field {x : β} {s : Rep β} (k j : ℕ) {u : Val} (e : run E (nth k) (code (view r).1) = pure (u, j)) (hs : s x u) :
    Ev E v x s (.comp (nth k) (.comp .fst c)) (m + j + 3) :=
  ((fields h).comp (c' := nth k) (m' := j) fun _ p => by subst p; exact ⟨_, _, e, hs, le_rfl⟩).le (by omega)
theorem field_p : Ev E v r.p (sized 33) (.comp (nth 0) (.comp .fst c)) (m + 1 + 3) := field h 0 1 rfl ⟨rfl, size_nat (party_good h).p⟩
theorem field_h : Ev E v r.h (sized 514) (.comp (nth 2) (.comp .fst c)) (m + 5 + 3) := field h 2 5 rfl ⟨rfl, dig_size _⟩
theorem field_i : Ev E v r.i (sized 9) (.comp (nth 3) (.comp .fst c)) (m + 7 + 3) :=
  field h 3 7 rfl ⟨rfl, size_nat (k := 8) ((party_good h).i.2.trans_lt (by decide))⟩
theorem field_s : Ev E v r.s asCode (.comp (nth 4) (.comp .fst c)) (m + 9 + 3) := field h 4 9 rfl rfl
theorem field_cm : Ev E v r.cm (sized 514) (.comp (nth 6) (.comp .fst c)) (m + 13 + 3) := field h 6 13 rfl ⟨rfl, dig_size _⟩
theorem field_opened [Ok P] : Ev E v r.opened (maybe opn) (.comp (nth 7) (.comp .fst c)) (m + 15 + 3) := field h 7 15 rfl (opened_rep (party_good h))
theorem field_made : Ev E v r.made (upto P.cap) (.comp (nth 9) (.comp .fst c)) (m + 19 + 3) := field h 9 19 rfl ⟨rfl, (party_good h).counts.1⟩
theorem field_count [Ok P] : Ev E v r.count (sized 15) (.comp (nth 10) (.comp .fst c)) (m + 21 + 3) :=
  field h 10 21 rfl ⟨rfl, size_nat (k := 14) (((party_good h).counts.2.1.trans Ok.cap).trans_lt (by decide))⟩
theorem field_nonce (h' : Ev E v k (sized b) c' m') : Ev E v (r.nonces k) (maybe asCode) (ap .get (.comp .snd c) c') (m + m' + 2 * b + 4) :=
  (code_maybe (ev_at (h.comp (r' := table asCode) (e' := r.nonces) fun _ u => ⟨_, 1, rfl, u.2.1, le_rfl⟩) h')).le (by omega)
end
theorem setOp : Made 400 fun c => ∀ E P [Ok P] L (r : Party P L) op w, party r w → Ev E (pair w (code op)) { r with op := op } party c 400 :=
  ⟨_, fun E P _ L r op w p => have h := ev_fst (E := E) (b := code op) p; have z := p.2.2
    (ev_set h (ev_snd rfl) (code_opened h) (code_key h) (code_made h) (code_count h) (code_answered h) (code_ledger h) (code_spent h) (code_nonces h)
      ⟨z.p, z.list, z.i, z.s, z.opened, z.counts, z.ledger, z.tidy, z.spent, z.nonces, z.used⟩).le (by decide), by decide +kernel⟩
theorem table_put [Data α] [Faithful α] {s : Rep β} {f : α → β} {x : α} {y : β} {u : Val} {_ : DecidableEq α} (h : table s f w) (h' : s y u) :
    table s (update f x y) (w.put (code x).path u) := fun z => by
  rw [get_put]
  by_cases e : z = x
  · subst e; rw [if_pos rfl, update_self]; exact h'
  · rw [if_neg fun u => e (code_inj u), update_of_ne e]; exact h z
theorem ev_put [Data α] [Faithful α] {s : Rep β} {f : α → β} {x : α} {y : β} [DecidableEq α] (h : Ev E v f (table s) c m)
    (h' : Ev E v x (sized b) c' m') (h'' : Ev E v y s c'' m'') : Ev E v (update f x y) (table s) (ap .put c (.pair c' c'')) (m + m' + m'' + 2 * b + 3) :=
  (h.op .put (h'.two h'') (k := 2 * b) fun _ _ p ⟨_, _, e, ⟨q, l⟩, q'⟩ => by
    subst e q; exact ⟨table_put p q', Nat.mul_le_mul_left 2 l⟩).le (by omega)
/-- A nonce gets its opening. -/
theorem set_nonce {e : Nonce P.b} {op : Seed} (he : r.nonces k = some e) (h : Ev E v r party c m) (h' : Ev E v k (sized b) c' m')
    (h'' : Ev E v { e with op := op } asCode c'' m'') : Ev E v { r with nonces := update r.nonces k (some { e with op := op }) } party
      (.pair (.comp .fst c) (ap .put (.comp .snd c) (.pair c' (.pair (.num 1) c'')))) (2 * m + m' + m'' + 2 * b + 12) := by
  have z := party_good h
  refine (((fields h).two (ev_put (h.comp (r' := table asCode) (e' := r.nonces) fun _ u => ⟨_, 1, rfl, u.2.1, le_rfl⟩) h' (code_some h''))).as
    fun _ u => ?_).le (by omega)
  obtain ⟨_, _, rfl, p, p'⟩ := u
  refine ⟨p, p', z.p, z.list, z.i, z.s, z.opened, z.counts, z.ledger, fun j hj => ?_, ?_, fun j x hx => ?_, z.used⟩
  · have : j ≠ k := fun u => by rw [← u, z.tidy j hj] at he; cases he
    exact (update_of_ne this ..).trans (z.tidy j hj)
  · refine le_trans (le_of_eq (congrArg _ (congrArg _ (filter_congr fun j _ => ?_)))) z.spent
    by_cases u : j = k
    · subst u; simp [he]
    · simp [update_of_ne u]
  · by_cases u : j = k
    · subst u
      obtain rfl : { e with op := op } = x := Option.some.inj ((update_self j _ r.nonces).symm.trans hx)
      exact z.nonces j e he
    · exact z.nonces j x ((update_of_ne u ..).symm.trans hx)

/-! ## The state -/
theorem state_keys (h : Ev E v g (state U) c m) : Ev E v g.keys keyring (.comp .fst c) (m + 1 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩
theorem state_corrupt (h : Ev E v g (state U) c m) : Ev E v g.corrupt asSet (.comp (nth 1) c) (m + 3 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.2.1, le_rfl⟩
theorem state_runs (h : Ev E v g (state U) c m) : Ev E v g.runs (table (maybe party)) (.comp (nth 2) c) (m + 5 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.2.2.1, le_rfl⟩
theorem state_next (h : Ev E v g (state U) c m) : Ev E v (min g.next U) (upto U) (.comp (.comp .snd (.comp .snd .snd)) c) (m + 5 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, ⟨u.2.2.2.1, min_le_right _ _⟩, le_rfl⟩
theorem state_below (h : Ev E v g (state U) c m) (e : g.runs ℓ = some r) : ℓ < U :=
  let ⟨_, _, _, u, _⟩ := h.out; lt_of_not_ge fun l => by rw [u.2.2.2.2 ℓ l] at e; cases e
/-- On (the state, the new table of runs, the new count). -/
abbrev newState : Code := .pair (.comp .fst .fst) (.pair (.comp (nth 1) .fst) .snd)
theorem state_set {f : ℕ → Option (Party P L)} {j : ℕ} {lg} (h : Ev E v g (state U) c m) (h' : Ev E v f (table (maybe party)) c' m')
    (h'' : Ev E v (min j U) (upto U) c'' m'') (hf : ∀ ℓ, U ≤ ℓ → f ℓ = none) :
    Ev E v { g with runs := f, next := j, log := lg } (state U) (.comp newState (.pair c (.pair c' c''))) (m + m' + m'' + 14) :=
  ((h.two (h'.two h'')).comp (m' := 11) fun _ ⟨_, _, e, p, _, _, e', q, q'⟩ => by
    subst e e'; exact ⟨_, _, rfl, ⟨p.1, p.2.1, q, q'.1, hf⟩, le_rfl⟩).le (by omega)
theorem update_below {f : ℕ → Option α} {x} (hf : ∀ j, U ≤ j → f j = none) (hl : ℓ < U) (j : ℕ) (hj : U ≤ j) : update f ℓ x j = none :=
  (update_of_ne (by omega) ..).trans (hf j hj)
theorem statePut : Made 60 fun c => ∀ E P L U (g : State P (stock L)) ℓ (r : Party P L) b u u' u'', ℓ < U → state U g u → sized b ℓ u' → party r u'' →
    Ev E (pair u (pair u' u'')) { g with runs := update g.runs ℓ (some r) } (state U) c (2 * b + 60) :=
  ⟨_, fun E P L U g ℓ r b u u' u'' hl p p' p'' => (state_set (lg := g.log) (ev_fst p) (ev_put (state_runs (ev_fst p))
    (⟨_, _, rfl, p', le_rfl⟩ : Ev E (pair u (pair u' u'')) ℓ (sized b) (.comp .fst .snd) 3)
    (⟨_, _, rfl, ⟨rfl, p''⟩, le_rfl⟩ : Ev E (pair u (pair u' u'')) (some r) (maybe party) (.pair (.num 1) (.comp .snd .snd)) 6))
    (state_next (ev_fst p)) (update_below p.2.2.2.2 hl)).le (by omega), Sized.out.trans (by decide +kernel)⟩

/-! ## The desk -/
variable (U a) in
def desk : Rep (Desk P (stock L)) := fun d w => w = pair (pair w.fst.fst w.fst.snd) w.snd ∧ cells 23 d.shareCells w.fst.fst ∧
  cells P.b d.nonceCells w.fst.snd ∧ world a w.snd.fst ∧ state U d.g w.snd.snd.fst ∧ table (vec 6) d.body w.snd.snd.snd.fst ∧
  table (pad P.b) d.bodies w.snd.snd.snd.snd.fst ∧ table (maybe (vec 6)) d.sharePads w.snd.snd.snd.snd.snd.fst ∧
  table (maybe (pad P.b)) d.noncePads w.snd.snd.snd.snd.snd.snd.fst ∧ table (sized 15) d.slots w.snd.snd.snd.snd.snd.snd.snd.fst
variable (U a) in
/-- The desk, whose tables of cells took at most `n` writes each since they were `t₀`. -/
def deskAt (t₀ : Val) (n : ℕ) : Rep (Desk P (stock L)) := fun d w => desk U a d w ∧ Grew 23 t₀.fst w.fst.fst (n * 100000) ∧ Grew P.b t₀.snd w.fst.snd (n * 100000)
theorem desk.at (h : desk U a d w) : deskAt U a w.fst 0 d w := ⟨h, Grew.refl _ _, Grew.refl _ _⟩
theorem deskAt.mono {n' : ℕ} (h : deskAt U a t₀ n d w) (e : n ≤ n') : deskAt U a t₀ n' d w :=
  ⟨h.1, h.2.1.mono (Nat.mul_le_mul_right _ e), h.2.2.mono (Nat.mul_le_mul_right _ e)⟩
theorem deskAt.writes (h : deskAt U a t₀ n d w) : (twin P.b).Writes Circuit.keyBits t₀ w.fst (n * (2 ^ 18 - 4) + 2) :=
  ⟨n * 100000, by omega, h.2.1, h.2.2.mono (by omega)⟩
theorem get_world (h : Ev E v d (deskAt U a t₀ n) c m) : Ev E v a world (.comp (nth 1) c) (m + 3 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1.2.2.2.1, le_rfl⟩
theorem get_state (h : Ev E v d (deskAt U a t₀ n) c m) : Ev E v d.g (state U) (.comp (nth 2) c) (m + 5 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1.2.2.2.2.1, le_rfl⟩
theorem get_body (h : Ev E v d (deskAt U a t₀ n) c m) : Ev E v d.body (table (vec 6)) (.comp (nth 3) c) (m + 7 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1.2.2.2.2.2.1, le_rfl⟩
theorem get_bodies (h : Ev E v d (deskAt U a t₀ n) c m) : Ev E v d.bodies (table (pad P.b)) (.comp (nth 4) c) (m + 9 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1.2.2.2.2.2.2.1, le_rfl⟩
theorem get_sharePads (h : Ev E v d (deskAt U a t₀ n) c m) : Ev E v d.sharePads (table (maybe (vec 6))) (.comp (nth 5) c) (m + 11 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1.2.2.2.2.2.2.2.1, le_rfl⟩
theorem get_noncePads (h : Ev E v d (deskAt U a t₀ n) c m) : Ev E v d.noncePads (table (maybe (pad P.b))) (.comp (nth 6) c) (m + 13 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1.2.2.2.2.2.2.2.2.1, le_rfl⟩
theorem get_slots (h : Ev E v d (deskAt U a t₀ n) c m) : Ev E v d.slots (table (sized 15)) (.comp (nth 7) c) (m + 15 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1.2.2.2.2.2.2.2.2.2, le_rfl⟩
theorem world_mat (h : Ev E v a world c m) : Ev E v a.2 mat (.comp .snd c) (m + 1 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩
/-- On (a right-nested tuple, a value): the tuple with the value at place `k`. -/
def setAt : ℕ → Code | 0 => .pair .snd (.comp .snd .fst) | k + 1 => .pair (.comp .fst .fst) (.comp (setAt k) (.pair (.comp .snd .fst) .snd))
instance {k : ℕ} : Sized (setAt k) (10 * k + 5) := ⟨by induction k with | zero => rfl | succ k ih => simp only [setAt, Code.size]; omega⟩
def setVal : ℕ → Val → Val → Val | 0, u, x => pair x u.snd | k + 1, u, x => pair u.fst (setVal k u.snd x)
theorem run_setAt (E : Library) (x : Val) : ∀ k u, run E (setAt k) (pair u x) = pure (setVal k u x, 10 * k + 5)
  | 0, _ => rfl
  | k + 1, u => by
    change Prog.bind (Prog.bind (run E (setAt k) (pair u.snd x)) _) _ = _
    rw [run_setAt E x k]; exact congrArg Prog.ret (Prod.ext rfl (by simp only; omega))
theorem grew_keep {x : Val} (h : deskAt U a t₀ n d w) : Grew 23 t₀.fst (pair w.fst x).fst.fst (n * 100000) ∧ Grew P.b t₀.snd (pair w.fst x).fst.snd (n * 100000) := h.2
theorem shape_keep (x : Val) (h : desk U a d w) : pair w.fst x = pair (pair (pair w.fst x).fst.fst (pair w.fst x).fst.snd) (pair w.fst x).snd :=
  congrArg (pair · x) (congrArg Val.fst h.1)
theorem set_state {x : State P (stock L)} (h : Ev E v d (deskAt U a t₀ n) c m) (h' : Ev E v x (state U) c' m') :
    Ev E v { d with g := x } (deskAt U a t₀ n) (.comp (setAt 2) (.pair c c')) (m + m' + 27) :=
  ((h.two h').comp (c' := setAt 2) (m' := 25) fun _ ⟨_, _, e, ⟨p, z⟩, q⟩ => by
    subst e; exact ⟨_, _, run_setAt E _ 2 _, ⟨⟨shape_keep _ p, p.2.1, p.2.2.1, p.2.2.2.1, q, p.2.2.2.2.2⟩, z⟩, le_rfl⟩).le (by omega)
theorem set_body {x : ℕ → Vec 6 Fq} (h : Ev E v d (deskAt U a t₀ n) c m) (h' : Ev E v x (table (vec 6)) c' m') :
    Ev E v { d with body := x } (deskAt U a t₀ n) (.comp (setAt 3) (.pair c c')) (m + m' + 37) :=
  ((h.two h').comp (c' := setAt 3) (m' := 35) fun _ ⟨_, _, e, ⟨p, z⟩, q⟩ => by
    subst e; exact ⟨_, _, run_setAt E _ 3 _, ⟨⟨shape_keep _ p, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, q, p.2.2.2.2.2.2⟩, z⟩, le_rfl⟩).le (by omega)
theorem set_bodies {x : ℕ × ℕ → Pad P.b} (h : Ev E v d (deskAt U a t₀ n) c m) (h' : Ev E v x (table (pad P.b)) c' m') :
    Ev E v { d with bodies := x } (deskAt U a t₀ n) (.comp (setAt 4) (.pair c c')) (m + m' + 47) :=
  ((h.two h').comp (c' := setAt 4) (m' := 45) fun _ ⟨_, _, e, ⟨p, z⟩, q⟩ => by
    subst e; exact ⟨_, _, run_setAt E _ 4 _, ⟨⟨shape_keep _ p, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, q, p.2.2.2.2.2.2.2⟩, z⟩, le_rfl⟩).le (by omega)
theorem set_sharePads {x : Dig × ℕ × Dig → Option (Vec 6 Fq)} (h : Ev E v d (deskAt U a t₀ n) c m) (h' : Ev E v x (table (maybe (vec 6))) c' m') :
    Ev E v { d with sharePads := x } (deskAt U a t₀ n) (.comp (setAt 5) (.pair c c')) (m + m' + 57) :=
  ((h.two h').comp (c' := setAt 5) (m' := 55) fun _ ⟨_, _, e, ⟨p, z⟩, q⟩ => by
    subst e; exact ⟨_, _, run_setAt E _ 5 _, ⟨⟨shape_keep _ p, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, q, p.2.2.2.2.2.2.2.2⟩, z⟩, le_rfl⟩).le (by omega)
theorem set_noncePads {x : Dig × ℕ × Dig → Option (Pad P.b)} (h : Ev E v d (deskAt U a t₀ n) c m) (h' : Ev E v x (table (maybe (pad P.b))) c' m') :
    Ev E v { d with noncePads := x } (deskAt U a t₀ n) (.comp (setAt 6) (.pair c c')) (m + m' + 67) :=
  ((h.two h').comp (c' := setAt 6) (m' := 65) fun _ ⟨_, _, e, ⟨p, z⟩, q⟩ => by
    subst e; exact ⟨_, _, run_setAt E _ 6 _, ⟨⟨shape_keep _ p, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, q, p.2.2.2.2.2.2.2.2.2⟩, z⟩, le_rfl⟩).le (by omega)
theorem set_slots {x : ℕ → ℕ} (h : Ev E v d (deskAt U a t₀ n) c m) (h' : Ev E v x (table (sized 15)) c' m') :
    Ev E v { d with slots := x } (deskAt U a t₀ n) (.comp (setAt 7) (.pair c c')) (m + m' + 77) :=
  ((h.two h').comp (c' := setAt 7) (m' := 75) fun _ ⟨_, _, e, ⟨p, z⟩, q⟩ => by
    subst e; exact ⟨_, _, run_setAt E _ 7 _, ⟨⟨shape_keep _ p, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1,
      p.2.2.2.2.2.2.2.2.1, q⟩, z⟩, le_rfl⟩).le (by omega)
theorem put_run (hl : ℓ < U) (h : Ev E v d (deskAt U a t₀ n) c m) (h' : Ev E v ℓ (sized b) c' m') (h'' : Ev E v r party c'' m'') :
    Ev E v (d.put ℓ r) (deskAt U a t₀ n) (.comp (setAt 2) (.pair c (.comp statePut.code (.pair (.comp (nth 2) c) (.pair c' c'')))))
      (2 * m + m' + m'' + 2 * b + 100) :=
  (set_state h (((get_state h).two (h'.two h'')).comp fun _ ⟨_, _, e, p, _, _, e', q, q'⟩ => by
    subst e e'; exact statePut.spec E P L U d.g ℓ r b _ _ _ hl p q q')).le (by omega)
/-- On (the desk, the code of the point, the code of the value). -/
abbrev writeLeft : Code := .pair (.pair (ap .put (.comp .fst (.comp .fst .fst)) (.pair (.comp .fst .snd) (.pair (.num 1) (.comp .snd .snd))))
  (.comp .snd (.comp .fst .fst))) (.comp .snd .fst)
abbrev writeRight : Code := .pair (.pair (.comp .fst (.comp .fst .fst))
  (ap .put (.comp .snd (.comp .fst .fst)) (.pair (.comp .fst .snd) (.pair (.num 1) (.comp .snd .snd))))) (.comp .snd .fst)
theorem run_writeLeft (E : Library) (u x y : Val) : run E writeLeft (pair u (pair x y)) =
    pure (pair (pair (u.fst.fst.put x.path (pair (num 1) y)) u.fst.snd) u.snd, 5 + (3 + (Nat.size 1 + 1 + 3 + 1) + 1) + 1 + 2 * x.size + 1 + 5 + 1 + 3 + 1) := rfl
theorem run_writeRight (E : Library) (u x y : Val) : run E writeRight (pair u (pair x y)) =
    pure (pair (pair u.fst.fst (u.fst.snd.put x.path (pair (num 1) y))) u.snd, 5 + (5 + (3 + (Nat.size 1 + 1 + 3 + 1) + 1) + 1 + 2 * x.size + 1) + 1 + 3 + 1) := rfl
theorem write_share {y : Dig × ℕ × Seed} {x : Dig × Vec 6 Fq} (hy : y.2.1 < 256) (h : Ev E v d (deskAt U a t₀ n) c m) (h' : Ev E v y asCode c' m')
    (h'' : Ev E v x asCode c'' m'') : Ev E v { d with shareCells := update d.shareCells y (some x) } (deskAt U a t₀ (n + 1))
      (.comp writeLeft (.pair c (.pair c' c''))) (m + m' + m'' + 1900) :=
  ((h.two (h'.two h'')).comp (m' := 1890) fun _ ⟨u, _, e, ⟨p, z⟩, _, _, e', q, q'⟩ => by
    subst e e' q q'
    refine ⟨pair (pair (wrote u.fst.fst y x) u.fst.snd) u.snd, _, run_writeLeft .., ⟨⟨rfl, p.2.1.put hy x, p.2.2⟩, (z.1.put hy x).mono (by omega), z.2.mono (by omega)⟩, ?_⟩
    have := key_size hy
    rw [Nat.size_one]; dsimp only; omega).le (by omega)
theorem write_nonce [Ok P] {y : Dig × ℕ × Seed} {x : Dig × Pad P.b} (hy : y.2.1 < 256) (h : Ev E v d (deskAt U a t₀ n) c m) (h' : Ev E v y asCode c' m')
    (h'' : Ev E v x asCode c'' m'') : Ev E v { d with nonceCells := update d.nonceCells y (some x) } (deskAt U a t₀ (n + 1))
      (.comp writeRight (.pair c (.pair c' c''))) (m + m' + m'' + 1900) :=
  ((h.two (h'.two h'')).comp (m' := 1890) fun _ ⟨u, _, e, ⟨p, z⟩, _, _, e', q, q'⟩ => by
    subst e e' q q'
    have := entries_pad (Ok.b (P := P)).2
    refine ⟨pair (pair u.fst.fst (wrote u.fst.snd y x)) u.snd, _, run_writeRight .., ⟨⟨rfl, p.2.1, p.2.2.1.put hy x, p.2.2.2⟩, z.1.mono (by omega),
      (z.2.put hy x).mono (by omega)⟩, ?_⟩
    have := key_size hy
    rw [Nat.size_one]; dsimp only; omega).le (by omega)
end Cost.Nilas.Core
