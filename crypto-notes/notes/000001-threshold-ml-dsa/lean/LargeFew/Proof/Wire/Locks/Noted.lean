import LargeFew.Proof.Wire.Locks.Thin

/-! # The notes hold the true numbers, and the last message reads open keys -/
noncomputable section
namespace LargeFew.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur coupled_seq coupled_maps coupled_binds)
open MoulinCores.Wire.Locks (Reads)
open LargeTables (Long)
open LargeFew.Wire.Sum (Rec Post maskedKits)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {k : ℕ} {α : Type} {B : Rec R} {K K' : Cells R} {v : View p} {j : p.Signer}
  {M : Sums R} {J : Job R}

theorem number_eq (y : R.P) : R.wide.number y = Guess.low (Nat.le_add_right 64 R.s) (R.wide.tr y) := (Guess.low_eq ..).symm
theorem number_sub (a b : R.P) : R.wide.number (a - b) = R.wide.number a - R.wide.number b := by simp only [number_eq, map_sub]
theorem number_with (ok : R.Ok) (y : R.P) (D : Long) : R.wide.number (withNumber y D) = D := by
  have one : R.wide.tr (R.dual 0) = 1 := by simpa [ok.dual.1] using ok.dual.2 0 0
  rw [withNumber, number_eq, map_add, map_add, ← number_eq, map_nsmul, one, map_nsmul, map_one, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, add_sub_cancel]
variable (Cs) in
def Noted (B : Rec R) (M : Sums R) : Prop :=
  ∀ u (n : Fin 16) J, Complete Cs B u → Masks u n → B.jobs u.list.coin.1 = some J → R.wide.number (M.masked u.list n) = J.number u n
theorem right_iff (gd : Good C Cs k B) {y d} (a : B.Allows C Cs k (.step j v y (some d))) (e : B.jobs v.list.coin.1 = some J) (nt : Noted Cs B M) (D W E) :
    Right (fronted M D v W E) v ↔ Sure J v := by
  have s := a.2.2.1
  have one (i : Fin 16) (b : Answers v i) : R.wide.number ((fronted M D v W E).masked v.list i - (said R (before v)).1 i) = 0 ↔ v.told[i.val]? = some (J.number v i) := by
    obtain ⟨three, m, -⟩ := s.masks_of b
    have c : chal (upTo v (v.steps.length - 2)) i = chal v i := by rw [chal, chal, prefix_get (picks_prefix' v _) m.2]
    have := nt _ i J (complete_upTo gd a nofun (by omega) (by omega)) m e
    rw [Job.number, c] at this
    simp only [fronted, update_self, if_neg fun x : Masks v i => (b.2.trans_le (answered_le v)).not_ge x.1]
    rw [number_sub, sub_eq_zero, s.told_eq b, Option.some_inj, eq_comm]
    exact iff_of_eq (congrArg _ this)
  exact ⟨fun h n b => (one ⟨n, s.lt16 b⟩ b).1 (h _ b), fun h i b => (one i b).2 (h i b)⟩
theorem noted_close (ok : R.Ok) (gd : Good C Cs k B) {y d} (a : B.Allows C Cs k (.step j v y (some d))) (nt : Noted Cs B M) (W E) {N : Sums R}
    (e : N.masked = (fronted M (fun i => (d.1 i).getD 0) v W E).masked) : Noted Cs (B.after (.step j v y (some d)) 0) N := by
  intro u n J c m e'
  obtain ⟨-, -, s, -, -, -, ⟨J', e₁, -, sh⟩, fr⟩ := id a
  rw [e]
  rcases (complete_step a).1 c with c | ⟨rfl, -⟩
  · rw [← nt u n J c m e']
    simp only [fronted, update_apply]
    split_ifs with q
    · dsimp only
      rw [if_neg, q]
      exact fun z => disjoint_left.1 (fr d rfl).1 (mem_image.2 ⟨n, by simpa using ⟨n, z, rfl⟩, rfl⟩) (q ▸ gd.kits u n c m)
    · rfl
  · cases e₁.symm.trans e'
    simp only [fronted, update_self, if_pos m, (sh d rfl n).1 m, Option.getD_some, number_with ok]
theorem noted_other (gd : Good C Cs k B) {x : Post R} (a : B.Allows C Cs k x) (n : ∀ j v y d, x ≠ .step j v y (some d)) (r) (nt : Noted Cs B M) {N : Sums R}
    (e : N.masked = M.masked) : Noted Cs (B.after x r) N := by
  intro u i J c m e'
  have c' : Complete Cs B u := by
    cases x with
    | step j v y d => exact ((complete_step a).1 c).resolve_right fun z => let ⟨d', q⟩ := Option.ne_none_iff_exists'.1 z.2; n j v y d' (q ▸ rfl)
    | _ => exact c
  obtain ⟨o, mo⟩ := c'.2
  obtain ⟨J', e₁⟩ := Option.ne_none_iff_exists'.1 (gd.who u o mo).2.2.2
  cases e'.symm.trans ((later B x r).jobs _ _ e₁)
  rw [e]; exact nt u i J c' m e₁
theorem opened_sigma {y d} (a : B.Allows C Cs k (.step j v y (some d))) {i : Fin 16} {z} (e : d.2 i = some z) {o} (m : o ∈ honest Cs v) :
    Opened Cs (B.after (.step j v y (some d)) 0) (.sigma v i o z.isSome) := by
  obtain ⟨-, -, -, -, -, -, ⟨J, e₁, -, sh⟩, -⟩ := id a
  rw [(sh d rfl i).2] at e
  split_ifs at e with c
  cases e
  exact ⟨m, (complete_step a).2 (.inr ⟨rfl, nofun⟩), c.1, J, e₁, c.2, by unfold Job.verdict; split_ifs with q <;> simp [q]⟩

variable (C Cs) in
/-- The last message after its sums for ξ. -/
def tail (sh : Shares R) (f : (Slot R → Rows R) × Sums R) (T : p.Signer → R.P) (j : p.Signer) (v : View p) (d : Shown) : OnC R (Msg R × Sums R) := do
  let t ← sample (unif (p.Signer → p.Signer → R.P))
  let u ← onC (shownKeys Cs f.2 v d (← sample (unif (Fin 16 → p.Signer → Bool → R.K))))
  let M ← (List.finRange 16).foldlM (fun (M : Sums R) (i : Fin 16) => (d.2 i).join.elim (pure M) fun Z => do
    onC (setLocks Cs M v i (← sh v i j (Z - response f.1 v i)))) f.2
  pure (pack f.1 M v (cuts Cs f.1 j v T t) u, M)
variable (Cs) in
/-- The message and the state, from the values of the last part. -/
def finish (s : St R) (j : p.Signer) (v : View p) (y : p.Helper → Wires R) (d : Option Shown) (r : Msg R × Sums R × Leak R) : OnC R (Message R × St R) := do
  let b ← bodiesBy ownSpot v j
  pure ((only v r.1, 0) + b, { s with
    B := s.B.after (.step j v y d) 0, M := { r.2.1 with sent := update r.2.1.sent v (update (r.2.1.sent v) j r.1) }
    leak := update s.leak v (r.2.2.or (s.leak v)), acc := s.acc + r.2.2.elim 0 fun e => Guess.weight R.wide e.2 })
variable (C Cs) in
def rest (s : St R) (j : p.Signer) (v : View p) (y : p.Helper → Wires R) (d : Shown) (f : (Slot R → Rows R) × Sums R) (T : (p.Signer → R.P) × Leak R) :
    OnC R (Message R × St R) :=
  tail Cs (byStreams C Cs) f T.1 j v d >>= fun r => finish s j v y (some d) (r.1 - ∑ l ∈ (honest Cs v).erase j, s.M.sent v l, r.2, T.2)
theorem last_eq (mid : Mid R) (s : St R) (y d) : board C Cs true mid (byStreams C Cs) (.step j v y (some d)) s =
    onC (front C s.M y (fun i => (d.1 i).getD 0) v) >>= fun f => mid f.2 v >>= fun T => rest C Cs s j v y d f T := by
  simp only [board, closeBy, rest, tail, finish, Option.elim_some, if_true, map_bind, map_pure, bind_assoc, pure_bind]
theorem early_eq (mid : Mid R) (s : St R) (y) : board C Cs true mid (byStreams C Cs) (.step j v y none) s =
    sample (unif (Msg R)) >>= fun m => finish s j v y none (m, s.M, none) := rfl
theorem leaves_seq {β : Type} (c : OnC R α) {f : α → OnC R β} {P : β → Prop} (h : ∀ a, Leaves P (f a)) : Leaves P (c >>= f) := by
  induction c with
  | ret a => exact h a
  | draw l k ih | ask x k ih => exact ih
theorem leaves_bind {β : Type} {c : OnC R α} {f : α → OnC R β} {Q : α → Prop} {P : β → Prop} (q : Leaves Q c) (h : ∀ a, Q a → Leaves P (f a)) : Leaves P (c >>= f) := by
  induction c with
  | ret a => exact h a q
  | draw l k ih | ask x k ih => exact fun b => ih b (q b)
theorem leaves_front {y D} : Leaves (fun f => ∃ W E, f.2 = fronted M D v W E) (onC (front C M y D v)) := fun _ W E => ⟨W, E, rfl⟩
theorem leaves_tail (sh : Shares R) (f T d) : Leaves (fun r => r.2.masked = f.2.masked) (tail Cs sh f T j v d) := by
  have fold {γ : Type} {g : Sums R → γ → OnC R (Sums R)} (h : ∀ M c, Leaves (·.masked = M.masked) (g M c)) (l : List γ) (M : Sums R) :
      Leaves (·.masked = M.masked) (l.foldlM g M) := by
    induction l generalizing M with
    | nil => exact rfl
    | cons c l ih => exact leaves_bind (h M c) fun N e => e ▸ ih N
  refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_bind (fold (fun M i => ?_) _ _) fun _ e => e
  cases (d.2 i).join
  · exact rfl
  · refine leaves_seq _ fun z => ?_
    rw [setLocks, onC_fold]
    refine fold (fun N l => ?_) _ _
    exact fun _ _ => rfl
theorem leaves_rest (s : St R) (y d f T) : Leaves (fun r => r.2.B = s.B.after (.step j v y (some d)) 0 ∧ r.2.M.masked = f.2.masked ∧ r.2.log = s.log ∧
    r.2.leak = update s.leak v (T.2.or (s.leak v)) ∧ r.2.acc = s.acc + T.2.elim 0 fun e => Guess.weight R.wide e.2) (rest C Cs s j v y d f T) :=
  leaves_bind (leaves_tail _ f _ d) fun _ e => leaves_seq _ fun _ => ⟨rfl, e, rfl, rfl, rfl⟩
variable (Cs) in
/-- The cell holds no key, or one that is open. -/
def Free (B : Rec R) (c : Cell R) : Prop := ∀ q : KeyAt p, c = q.cell → Opened Cs B q
theorem free_key {q : KeyAt p} (h : Opened Cs B q) : Free (R := R) Cs B q.cell := fun q' e => by cases q <;> cases q' <;> cases e <;> exact h
theorem free_of {c : Cell R} (h : ∀ v l, c ≠ .table (.xi v l)) (h' : ∀ v i l b, c ≠ .table (.sigma v i l b)) : Free Cs B c := fun q e => by
  cases q
  exacts [(h _ _ e).elim, (h' _ _ _ _ e).elim]
theorem reads_finish (s : St R) (y d r) : Reads (Free Cs B) (finish s j v y d r) :=
  (reads_bodies (own := ownSpot) fun _ => ⟨free_of nofun nofun, fun _ => trivial⟩).bind fun _ => trivial
theorem reads_rest {y d} (a : B.Allows C Cs k (.step j v y (some d))) (s : St R) (f T) :
    Reads (Free Cs (B.after (.step j v y (some d)) 0)) (rest C Cs s j v y d f T) := by
  refine Reads.bind ?_ fun _ => reads_finish ..
  refine fun _ u => Reads.bind (p := onC (shownKeys Cs f.2 v d u)) (reads_onC (LargeTables.Wire.Thin.reads_each fun i => ?_)) fun _ =>
    Reads.bind (LargeTables.Wire.Thin.reads_foldlM (fun N i => ?_) _ _) fun _ => trivial
  · rcases e : d.2 i with _ | z
    · trivial
    · rw [Option.filter]; split_ifs
      swap; · trivial
      refine LargeTables.Wire.Thin.reads_each fun o => Reads.map _ ?_
      split_ifs with m
      exacts [⟨free_key (opened_sigma a e m), fun _ => trivial⟩, trivial]
  · rcases e : (d.2 i).join with _ | Z
    · trivial
    refine ⟨free_of nofun nofun, fun r => reads_onC ?_⟩
    have key : ∀ o ∈ (honest Cs v).toList, Free Cs (B.after (.step j v y (some d)) 0) (.table (.sigma v i o true)) := fun o m =>
      free_key (q := .sigma ..) (opened_sigma a (Option.join_eq_some_iff.1 e) (mem_toList.1 m))
    unfold setLocks
    generalize (honest Cs v).toList = L at key
    induction L generalizing N with
    | nil => trivial
    | cons o L ih => exact ⟨key o List.mem_cons_self, fun _ => ⟨free_of nofun nofun, fun _ => ih _ fun o m => key o (List.mem_cons_of_mem _ m)⟩⟩
theorem reads_front {y D} : Reads (Free Cs B) (onC (front C M y D v)) := ⟨free_of nofun nofun, fun _ _ _ => trivial⟩
/-- All other posts read open keys only, and keep the leaks. -/
theorem reads_free (mid sh) {x : Post R} (n : ∀ j v y d, x ≠ .step j v y d) (s : St R) : Reads (Free Cs s.B) (board C Cs true mid sh x s) := by
  cases x with
  | step => exact (n _ _ _ _ rfl).elim
  | hash z => exact reads_hash _ _ _ z s (free_of nofun nofun) (fun _ => free_of nofun nofun) fun a b q m => free_key (shut_none a b q m)
  | other z =>
    refine Reads.map _ ?_
    split_ifs with m
    · exact ⟨free_of (fun _ _ e => by cases e; exact m) fun _ _ _ _ e => by cases e; exact m, fun _ => trivial⟩
    · exact fun _ => trivial
  | hand => exact Reads.map _ (reads_handing (fun _ => free_of nofun nofun) ..)
  | respond => exact Reads.map _ ⟨free_of nofun nofun, fun _ => trivial⟩
  | «show» =>
    simp only [board, if_true]; split_ifs with o
    exacts [Reads.map _ ⟨free_key (q := .sigma ..) o, fun _ => trivial⟩, trivial]
def isHash : Post R → Bool := (· matches .hash _)
def isShow : Post R → Bool := (· matches .show ..)
theorem leaves_other (mid sh) {x : Post R} (n : ∀ j v y d, x ≠ .step j v y d) (s : St R) : Leaves (fun r => r.2.B = s.B.after x r.1 ∧ r.2.M.masked = s.M.masked ∧
    r.2.leak = s.leak ∧ r.2.acc = s.acc ∧ (r.2.log = s.log ∨ ∃ q, r.2.log = q :: s.log ∧ ¬ Opened Cs s.B q.key ∧
      (isHash x ∨ isShow x ∧ ∃ v i l b c, q = .sigma v i l b c))) (board C Cs true mid sh x s) := by
  cases x with
  | step => exact (n _ _ _ _ rfl).elim
  | hash z =>
    refine leaves_seq _ fun _ => ⟨rfl, rfl, rfl, rfl, ?_⟩
    rcases e : shut Cs s.B z with _ | q
    exacts [.inl rfl, .inr ⟨q, rfl, (shut_some e).2, .inl rfl⟩]
  | hand a x J Ω done => simp only [board]; rw [handing_eq, onC_map, Functor.map_map]; exact leaves_seq _ fun _ => ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
  | «show» =>
    simp only [board, if_true]; split_ifs with o
    exacts [leaves_seq _ fun _ => ⟨rfl, rfl, rfl, rfl, .inl rfl⟩, ⟨rfl, rfl, rfl, rfl, .inr ⟨_, rfl, o, .inr ⟨rfl, _, _, _, _, _, rfl⟩⟩⟩]
  | _ => exact leaves_seq _ fun _ => ⟨rfl, rfl, rfl, rfl, .inl rfl⟩

end LargeFew.Wire.Locks
