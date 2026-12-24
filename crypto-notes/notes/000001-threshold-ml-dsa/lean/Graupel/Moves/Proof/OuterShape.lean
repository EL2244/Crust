import Common.Hops.Proof.Eval
import Graupel.Moves.Statement.Players
import Graupel.Proof.TextBase
/-! # Across resharing under adaptive corruption: where a step draws, reads its string and names a new share -/
noncomputable section
namespace Graupel.Reshare.Moves.Outside
open Classical Function Common Common.Threshold Common.Hop
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Q Q' α β γ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Programs with no draw and no marked call -/
/-- The program draws nothing and makes no call that m marks. -/
def Calm (m : Q → Bool) : Prog Q R α → Prop
  | .ret _ => True | .draw .. => False | .ask x k => m x = false ∧ ∀ y, Calm m (k y)
section
variable {m : Q → Bool} {p p' : Prog Q R α}
theorem Calm.noDraw (h : Calm m p) : NoDraw p := by
  induction p with
  | ret => trivial
  | draw => exact h
  | ask x k ih => exact fun y => ih y (h.2 y)
theorem Calm.calls (h : Calm m p) {m' : Q → Bool} (le : ∀ x, m x = false → m' x = false) : Law.Calls m' p 0 := by
  induction p with
  | ret => trivial
  | draw => exact h.elim
  | ask x k ih => exact ⟨by rw [le x h.1]; rfl, fun y => Law.calls_mono (ih y (h.2 y)) (Nat.zero_le _)⟩
theorem calm_pure (a : α) : Calm m (pure a : Prog Q R α) := trivial
theorem calm_call {x : Q} (h : m x = false) : Calm m (call x : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem calm_bind {f : α → Prog Q R β} (h : Calm m p) (h' : ∀ a, Calm m (f a)) : Calm m (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw => exact h
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem calm_map (f : α → β) (h : Calm m p) : Calm m (f <$> p) := calm_bind h fun _ => trivial
theorem calm_ite {c : Prop} [Decidable c] (h : Calm m p) (h' : Calm m p') : Calm m (if c then p else p') := by
  split_ifs <;> assumption
theorem calm_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Calm m (f i)) : Calm m (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact calm_bind (h 0) fun _ => calm_bind (ih fun i => h i.succ) fun _ => trivial
theorem calm_mapM {f : γ → Prog Q R α} (h : ∀ b, Calm m (f b)) : ∀ l : List γ, Calm m (l.mapM f)
  | [] => trivial
  | b :: l => by rw [List.mapM_cons]; exact calm_bind (h b) fun _ => calm_bind (calm_mapM h l) fun _ => trivial
theorem calm_elim {o : Option γ} {f : γ → Prog Q R α} (h : Calm m p) (h' : ∀ b, Calm m (f b)) : Calm m (o.elim p f) := by
  cases o; exacts [h, h' _]
theorem calm_via {m' : Q' → Bool} {r : (x : Q) → Prog Q' R' (R x)} (h : Calm m p) (hr : ∀ x, m x = false → Calm m' (r x)) :
    Calm m' (p.via r) := by
  induction p with
  | ret => trivial
  | draw => exact h
  | ask x k ih => exact calm_bind (p := r x) (hr x h.1) fun y => ih y (h.2 y)
end
theorem leaves_imp {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (u : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun y => ih y (h y)
theorem fed_quiet {p : Prog Q R α} (h : NoDraw p) (u) : fed u p = p := by
  induction p with
  | ret => rfl
  | draw => exact h.elim
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun y => ih y (h y))
theorem fed_draw (k : Seed → Prog Q R α) (u) : fed u (.draw (unif Seed) k) = fed u (k u) := dif_pos rfl
theorem leaves_fed {P} {p : Prog Q R α} (h : Leaves P p) (u) : Leaves P (fed u p) := by
  induction p with
  | ret => exact h
  | draw q k ih => unfold fed; split; exacts [ih _ (h _), fun b => ih b (h b)]
  | ask x k ih => exact fun y => ih y (h y)

/-! ## The code of signing -/
/-- Marks the read of the opener of a piece of the coin. -/
def opens : Graupel.Call E → Bool | .prf _ (.coins _ _ .coinOpener _) => true | _ => false
theorem calm_forEach {n : ℕ} {l : Fin n → Option β} {f : Fin n → β → Code E α} (h : ∀ k v, Calm opens (f k v)) :
    Calm opens (forEach l f) := calm_each fun k => calm_elim trivial fun _ => calm_map _ (h k _)
section
variable (p : Secrets) (S : Finset Party)
theorem calm_pad (m x) : Calm opens (pad (E := E) p S m x) := calm_map _ (calm_each fun _ => calm_ite (calm_call rfl) trivial)
theorem calm_openAll {commit : Party → Opener → Code E (Digest × β)} (h : ∀ j o, Calm opens (commit j o)) (l r) :
    Calm opens (openAll S commit l r) := calm_map _ (calm_each fun _ => calm_ite (calm_map _ (h _ _)) trivial)
theorem calm_commitW (string rid a b) : Calm opens (commitW (E := E) p S string rid a b) :=
  calm_bind (calm_call rfl) fun _ => calm_bind (calm_call rfl) fun _ => calm_bind (calm_pad ..) fun _ =>
    calm_bind (calm_call rfl) fun _ => calm_bind (calm_call rfl) fun _ => trivial
theorem calm_gated (view r) : Calm opens (gated (E := E) p S view r) :=
  calm_bind (calm_forEach fun _ _ => calm_call rfl) fun _ => calm_bind (calm_forEach fun _ _ => calm_call rfl) fun _ =>
    calm_map _ (calm_forEach fun _ _ => calm_map _ (calm_call rfl))
theorem calm_shareValue (view a k) : Calm opens (shareValue (E := E) p S view a k) :=
  calm_bind (calm_call rfl) fun _ => calm_bind (calm_call rfl) fun _ => calm_map _ (calm_pad ..)
theorem calm_shareResponse (rid view a k) : Calm opens (shareResponse (E := E) p S rid view a k) := by
  unfold shareResponse
  repeat' (first | exact calm_pure _ | exact calm_call rfl | exact calm_pad .. | refine calm_each fun _ => ?_ |
    refine calm_bind ?_ fun _ => ?_)
end
theorem calm_pick (A μ w) : Calm opens (pickChallenge (E := E) A μ w) :=
  calm_bind (calm_each fun _ => calm_call rfl) fun _ => calm_bind (calm_each fun _ => calm_map _ (calm_call rfl)) fun _ => trivial
/-- A step of signing is calm, or it starts a batch. -/
theorem sign_kinds (s : State E) (r : ℕ) (x : Input) : Calm opens (step s r x) ∨ ∃ t, x = .start t ∧ ∃ f : Seed → Digest → Opener → Digest × Digest → _,
    step s r x = .draw (unif Seed) fun u => .ask (.hash (.task s.secrets.handle t)) fun tid =>
      .ask (.prf s.secrets.id (.coins s.secrets.id u .coinOpener ⟨tid, 0, 0⟩)) fun o =>
        .ask (.oracle (.coinCommit tid s.secrets.id o)) fun c => .ret (f u tid o c) := by
  unfold step
  split
  all_goals dsimp only
  case h_1 => split_ifs; exacts [.inr ⟨_, rfl, _, rfl⟩, .inl trivial]
  all_goals refine .inl ?_
  case h_2 => exact calm_ite trivial trivial
  case h_3 =>
    refine calm_ite trivial (calm_bind (calm_openAll _ (fun _ _ => calm_call rfl) _ _) ?_)
    rintro (_ | pieces)
    · trivial
    · exact calm_bind (calm_call rfl) fun _ => calm_bind (calm_each fun _ => calm_bind (calm_call rfl) fun _ => calm_call rfl) fun _ =>
        calm_bind (calm_call rfl) fun _ => calm_bind (calm_mapM (f := fun b => hash (E := E) (.block b)) (fun _ => calm_call rfl) _) fun _ =>
        calm_bind (calm_call rfl) fun _ => calm_ite (calm_bind (calm_forEach fun _ _ => calm_commitW ..) fun _ => trivial) trivial
  case h_4 => split; exacts [calm_ite (calm_map _ (calm_call rfl)) trivial, trivial]
  case h_5 =>
    split
    · exact calm_ite (calm_bind (calm_bind (calm_call rfl) fun _ => calm_bind (calm_call rfl) fun _ => trivial) fun _ =>
        calm_bind (calm_call rfl) fun _ => calm_bind (calm_gated ..) fun _ => trivial) trivial
    · trivial
  case h_6 =>
    refine calm_ite trivial (calm_ite trivial (calm_bind (calm_forEach fun a v => calm_bind
      (calm_openAll _ (fun _ _ => calm_call rfl) _ _) ?_) fun c => calm_ite trivial (calm_bind (calm_call rfl) fun _ =>
        calm_map _ (calm_forEach fun _ _ => calm_shareValue ..))))
    rintro (_ | y); exacts [trivial, calm_map _ (calm_pick ..)]
  case h_7 =>
    exact calm_ite trivial (calm_ite trivial (calm_bind (calm_call rfl) fun _ => calm_map _ (calm_forEach fun _ _ => calm_shareResponse ..)))
  case h_8 => trivial

/-! ## The code of a machine -/
/-- The string that a call puts on the trace. -/
def stringOf : Ask E L CT → Option Seed
  | .key (.sign _ (.coins _ s .coinOpener _)) | .key (.draw _ s .nonce _) => some s | _ => none
/-- The input starts a batch or a run of resharing. -/
def Starts (x : Input' L kem) : Prop := (∃ t, x = .inl (.other (.inl (.inl t)))) ∨ ∃ g new aux, x = .inl (.reshare g new aux)
/-- Marks the calls that hash the picked handle. -/
def picks (F : Prims E L kem.CT) (h : Option Digest) : Ask E L kem.CT → Bool
  | .hash (.inr (.handle view l)) => decide (h = some (F.hash (.inr (.handle view l)))) | _ => false
/-- Marks the calls with a string, and those that hash a handle. -/
def loud : Ask E L CT → Bool | .hash (.inr (.handle ..)) => true | y => (stringOf y).isSome
theorem loud_string (y : Ask E L CT) (h : loud y = false) : stringOf y = none := by
  unfold loud at h; split at h; exacts [rfl, Option.not_isSome_iff_eq_none.1 (Bool.eq_false_iff.1 h)]
theorem loud_picks (F : Prims E L kem.CT) (d) (y) (h : loud y = false) : picks F d y = false := by
  unfold picks; split; exacts [(nomatch h), rfl]
theorem calm_signing (x : Graupel.Call E) (h : opens x = false) : Calm loud (signing x : Reshare.Steps E L CT _) := by
  rcases x with _ | _ | ⟨_, _ | _ | ⟨_, _, u, _⟩⟩
  any_goals exact calm_call rfl
  cases u <;> first | exact calm_call rfl | cases h
theorem calm_whenever {n : ℕ} {p : Fin n → Prop} {f : Fin n → Reshare.Steps E L CT α} (h : ∀ i, Calm loud (f i)) :
    Calm loud (whenever p f) := calm_each fun i => calm_ite (calm_map _ (h i)) trivial
theorem action_start {EK : Type} {c : Core E L} {x : Command (types L EK) ⊕ Input ⊕ Msg CT} {q} (h : action c x = some (.start q)) :
    ∃ g new aux, x = .inl (.reshare g new aux) := by
  unfold action at h
  split at h <;> first | exact ⟨_, _, _, rfl⟩ | (split_ifs at h <;> cases h) | cases h
theorem action_batch {EK : Type} {c : Core E L} {x : Command (types L EK) ⊕ Input ⊕ Msg CT} {t} (h : action c x = some (.sign (.start t))) :
    x = .inl (.other (.inl (.inl t))) := by
  rcases x with (_ | ⟨_, _, _ | _⟩ | ⟨_, _, _, (_ | _) | _⟩ | _ | ((_ | _) | _)) | (x | _)
  case inl.other.inl.inl => cases h; rfl
  case inr.inl => cases x <;> cases h
  all_goals first | cases h | (simp only [action] at h; split_ifs at h; cases h)
/-- No step changes the table. -/
theorem step_table (c : Core E L) (r) (x : Input' L kem) : Leaves (·.2.table = c.table) (c.step r x) := by
  unfold Core.step
  dsimp only
  split
  · rfl
  · cases c.held; exacts [rfl, leaves_map _ fun _ => rfl]
  · split_ifs; swap; · rfl
    cases c.role _; · rfl
    refine Graupel.Proof.Text.leaves_then (P := (·.2.table = c.table)) ?_ fun _ => id
    unfold greet
    iterate 4 refine leaves_bind (leaves_true _) fun _ _ => ?_
    rfl
  · refine Graupel.Proof.Text.leaves_then (P := (·.2.table = c.table)) ?_ fun _ => id
    unfold advance
    dsimp only
    split <;> repeat' first
      | exact (rfl : c.table = c.table) | exact leaves_map _ fun _ => rfl | split_ifs | refine leaves_bind (leaves_true _) fun _ _ => ?_
theorem action_msg {EK : Type} {c : Core E L} {x : Command (types L EK) ⊕ Input ⊕ Msg CT} {m} (h : action c x = some (.msg m)) :
    x = .inr (.inr m) := by
  unfold action at h
  split at h <;> first | (cases h; rfl) | (split_ifs at h; cases h) | (dsimp only at h; split_ifs at h; cases h) | cases h
/-- A step is calm, or it draws a string and reads it in its second call, or it hashes a handle first and stores a share. -/
theorem step_kinds (c : Core E L) (r) (x : Input' L kem) : Calm loud (c.step r x) ∨
    (Starts x ∧ ∃ (y : Hashed E L) (z : Seed → Digest → KeyCall L kem.CT) (k : ∀ u d, (z u d).Ans → _),
      c.step r x = .draw (unif Seed) (fun u => .ask (.hash y) fun d => .ask (.key (z u d)) (k u d)) ∧ loud (CT := kem.CT) (.hash y) = false ∧
      ∀ u d, stringOf (E := E) (.key (z u d)) = some u ∧ ∀ a, Calm loud (k u d a)) ∨
    ∃ o rid view share v l k, c.runs r = .listed o rid view share v ∧ x = .inr (.inr (.lists l)) ∧
      c.step r x = .ask (.hash (.inr (.handle view l))) k ∧ ∀ d, Calm loud (k d) ∧ Leaves (fun y => ∃ t, y.1 = .inr (.stored t)) (k d) := by
  have tags (o : Role L) (P rid name view) : Calm loud (o.tags r P rid name view : Reshare.Steps E L kem.CT _) :=
    calm_whenever fun _ => calm_call rfl
  unfold Core.step
  dsimp only
  split
  · exact .inl trivial
  · rename_i y e
    cases c.held with
    | none => exact .inl trivial
    | some s =>
      rcases sign_kinds s r y with h | ⟨t, rfl, f, h⟩
      · exact .inl (calm_map _ (calm_via h calm_signing))
      · dsimp only [Option.elim]
        rw [h]
        exact .inr (.inl ⟨.inl ⟨t, action_batch e⟩, _, fun u d => .sign s.secrets.id (.coins s.secrets.id u .coinOpener ⟨d, 0, 0⟩), _, rfl, rfl,
          fun _ _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩)
  · rename_i q e
    split_ifs; swap; exact .inl trivial
    cases c.role q with
    | none => exact .inl trivial
    | some me =>
      exact .inr (.inl ⟨.inr (action_start e), _, fun u d => .draw me u .nonce d, _, rfl, rfl, fun _ _ => ⟨rfl, fun _ =>
        calm_map (Prod.map Sum.inr id) (calm_bind (p := whenever ..) (calm_whenever fun _ => calm_call rfl) fun _ => trivial)⟩⟩)
  · rename_i y e
    cases action_msg e
    unfold advance
    dsimp only
    split
    case h_6 o rid view share v l now =>
      split_ifs; swap; exact .inl trivial
      refine .inr (.inr ⟨_, _, _, _, _, _, _, now, rfl, rfl, fun d => ⟨⟨rfl, fun _ => ⟨rfl, fun _ => ?_⟩⟩, fun _ _ => ?_⟩⟩)
      · exact calm_map (Prod.map Sum.inr id) (calm_map _ (tags ..))
      · exact Graupel.Proof.Text.leaves_then (f := Prod.map Sum.inr id) (leaves_map (P := fun y => ∃ t, y.1 = .stored t) _ fun t => ⟨t, rfl⟩)
          fun _ ⟨t, h⟩ => ⟨t, congrArg Sum.inr h⟩
    all_goals
      refine .inl (calm_map _ ?_)
      repeat' first
        | exact calm_pure _ | exact calm_call rfl | exact calm_whenever fun _ => calm_call rfl
        | exact calm_map _ (calm_whenever fun _ => calm_call rfl)
        | exact calm_each fun _ => calm_elim trivial fun _ => calm_call rfl
        | refine calm_ite ?_ ?_ | refine calm_bind ?_ fun _ => ?_
theorem step_fed (c : Core E L) (r) (x : Input' L kem) : (∀ u, NoDraw (fed u (c.step r x))) ∧
    ((NoDraw (c.step r x) ∧ Law.Calls (fun y => (stringOf y).isSome) (c.step r x) 0) ∨
    (Starts x ∧ c.step r x = .draw (unif Seed) (fun u => fed u (c.step r x)) ∧ ∀ u,
      Law.Calls (fun y => (stringOf y).isSome) (fed u (c.step r x)) 1 ∧
      Law.Calls (fun y => (stringOf y).any (· ≠ u)) (fed u (c.step r x)) 0)) := by
  have none {p : Reshare.Steps E L kem.CT ((Output ⊕ Reply kem.CT) × Core E L)} (h : Calm loud p) :=
    h.calls (m' := fun y => (stringOf y).isSome) fun y e => by rw [loud_string y e]; rfl
  rcases step_kinds c r x with h | ⟨s, y, z, k, e, q, h⟩ | ⟨_, _, _, _, _, _, k, -, -, e, h⟩
  · exact ⟨fun u => (fed_quiet h.noDraw u).symm ▸ h.noDraw, .inl ⟨h.noDraw, none h⟩⟩
  · have nd (u) : NoDraw (.ask (.hash y) fun d => .ask (.key (z u d)) (k u d) : Reshare.Steps E L kem.CT _) :=
      fun d a => ((h u d).2 a).noDraw
    have f (u) : fed u (c.step r x) = .ask (.hash y) fun d => .ask (.key (z u d)) (k u d) := by rw [e, fed_draw, fed_quiet (nd u)]
    simp only [f]
    refine ⟨nd, .inr ⟨s, e, fun u => ⟨⟨Nat.zero_le _, fun d => ⟨Bool.toNat_le _, fun a => Law.calls_mono (none ((h u d).2 a)) (Nat.zero_le _)⟩⟩,
      le_rfl, fun d => ⟨by simp [(h u d).1], fun a => Law.calls_mono (((h u d).2 a).calls fun y e => by rw [loud_string y e]; rfl) (Nat.zero_le _)⟩⟩⟩⟩
  · have nd : NoDraw (c.step r x) := e ▸ fun d => (h d).1.noDraw
    exact ⟨fun u => (fed_quiet nd u).symm ▸ nd, .inl ⟨nd, e ▸ ⟨le_rfl, fun d => none (h d).1⟩⟩⟩
theorem step_picks (F : Prims E L kem.CT) (h : Option Digest) (core : Seat L → Core E L) (i r) (x : Input' L kem) (c : Core E L)
    (same : c.runs = (core i).runs) (pk u) : Law.Calls (picks F h) (fed u (c.step r x)) 0 ∨
    Leaves (fun y => ∃ d ∈ h, d ∈ handles F core (.step i r x) (some (y.1, notes pk y.1))) (fed u (c.step r x)) := by
  rcases step_kinds c r x with q | ⟨-, y, z, k, e, q, a⟩ | ⟨_, _, view, _, _, l, k, now, rfl, e, a⟩
  · exact .inl ((fed_quiet q.noDraw u).symm ▸ q.calls (loud_picks F h))
  · have nd : NoDraw (.ask (.hash y) fun d => .ask (.key (z u d)) (k u d) : Reshare.Steps E L kem.CT _) := fun d b => ((a u d).2 b).noDraw
    rw [e, fed_draw, fed_quiet nd]
    exact .inl ⟨by rw [loud_picks F h _ q]; rfl, fun d => ⟨Nat.zero_le _, fun b =>
      Law.calls_mono (((a u d).2 b).calls (loud_picks F h)) (Nat.zero_le _)⟩⟩
  · rw [fed_quiet (e ▸ fun d => (a d).1.noDraw), e]
    by_cases hit : h = some (F.hash (.inr (.handle view l)))
    · refine .inr fun d => leaves_imp (a d).2 ?_
      rintro ⟨_, c'⟩ ⟨t, rfl⟩
      refine ⟨_, hit, ?_⟩
      simp only [handles, ← same, now, List.mem_singleton]
    · exact .inl ⟨by simp [picks, hit], fun d => Law.calls_mono ((a d).1.calls (loud_picks F h)) (Nat.zero_le _)⟩

/-! ## The stores and the history draw nothing -/
variable (F : Prims E L kem.CT)
theorem noDraw_store (i) (x : KeyCall L kem.CT) (g) : NoDraw (store F i x g) := by
  have coin (me : Number) (y : PrfIn kem.CT) : NoDraw ((if me.val < 128 then
      fun x => (call (Need.prf (.held i) (g.held i) x) : Prog (Need L kem.CT) Need.Ans _) else fun x => call (Need.prf .hk g.hk x)) y) := by
    split_ifs <;> exact noDraw_call _
  cases x <;> simp only [store]
  case draw => exact noDraw_map _ (coin ..)
  case send => exact noDraw_bind (coin ..) fun _ _ => trivial
  case link r _ k _ _ => cases g.sent r k; exacts [trivial, fun _ _ _ => trivial]
  case tag ref _ => cases ref <;> exact fun _ => trivial
  case test ref _ _ => cases ref <;> exact fun _ => trivial
  case keep => exact noDraw_bind (noDraw_each fun _ => by split_ifs; exacts [trivial, noDraw_call _]) fun _ _ => trivial
  all_goals exact fun _ => trivial
theorem noDraw_answers (ek i x g) : NoDraw (answers F ek i x g) := by
  cases x
  exacts [fun _ => trivial, trivial, noDraw_via (noDraw_store ..) fun y => by cases y; exacts [noDraw_call _, trivial, trivial]]
theorem noDraw_history (m) (l : Past L kem) : NoDraw (history F m l) := by
  induction l with
  | nil => trivial
  | cons y l ih => exact noDraw_bind ih fun _ => noDraw_map _ (noDraw_serve ((step_fed ..).1 _) (noDraw_answers F _ _) _)

/-! ## The trace -/
variable (h : Option Digest) (s : Seat L) (ek : Seat L → kem.EK) (mark : Bool)
/-- A call adds its input of the hash or its string to the trace. -/
theorem serving_leaves (x : Ask E L kem.CT) (l : Trace E L) : Leaves (fun r => l.hashed <:+ r.2.hashed ∧
    r.2.strings = (stringOf x).toList ++ l.strings) (serving F h s ek mark x l) := by
  rcases x with z | y | y
  · exact fun _ => ⟨List.suffix_refl _, rfl⟩
  · exact ⟨List.suffix_cons .., rfl⟩
  · refine leaves_map _ fun _ => ?_
    rcases y with ⟨_, _ | _ | ⟨_, _, u, _⟩⟩ | ⟨_, _, u, _⟩ | _ | _ | _ | _ | _ | _
    any_goals exact ⟨List.suffix_refl _, rfl⟩
    all_goals cases u <;> exact ⟨List.suffix_refl _, rfl⟩
theorem serving_grows (p : Reshare.Steps E L kem.CT α) (l : Trace E L) :
    Leaves (fun r => l.hashed <:+ r.2.hashed ∧ l.strings <:+ r.2.strings) (p.serve (serving F h s ek mark) l) := by
  induction p generalizing l with
  | ret => exact ⟨List.suffix_refl _, List.suffix_refl _⟩
  | draw q k ih => exact fun b => ih b l
  | ask x k ih =>
    refine leaves_bind (serving_leaves F h s ek mark x l) fun r a => leaves_imp (ih r.1 r.2) ?_
    exact fun y b => ⟨a.1.trans b.1, (a.2 ▸ List.suffix_append ..).trans b.2⟩
theorem serving_strings {p : Reshare.Steps E L kem.CT α} (nd : NoDraw p) {n u} (a : Law.Calls (fun y => (stringOf y).isSome) p n)
    (b : Law.Calls (fun y => (stringOf y).any (· ≠ u)) p 0) (l : Trace E L) :
    Leaves (fun r => ∃ m ≤ n, r.2.strings = List.replicate m u ++ l.strings) (p.serve (serving F h s ek mark) l) := by
  induction p generalizing l n with
  | ret => exact ⟨0, Nat.zero_le _, rfl⟩
  | draw => exact nd.elim
  | ask x k ih =>
    refine leaves_bind (serving_leaves F h s ek mark x l) fun r c => leaves_imp
      (ih r.1 (nd _) (a.2 _) ((Nat.zero_sub _) ▸ b.2 _) r.2) ?_
    rintro y ⟨m, le, e⟩
    have one := a.1; have other := b.1
    rw [c.2] at e
    cases v : stringOf x with
    | none => exact ⟨m, le.trans (Nat.sub_le ..), by rw [v] at e; exact e⟩
    | some w =>
      simp only [v, Option.isSome_some, Bool.toNat_true] at one le
      obtain rfl : w = u := by simpa [v] using other
      exact ⟨m + 1, by omega, by rw [v] at e; rw [e, List.replicate_succ', List.append_assoc]; rfl⟩
end Graupel.Reshare.Moves.Outside
