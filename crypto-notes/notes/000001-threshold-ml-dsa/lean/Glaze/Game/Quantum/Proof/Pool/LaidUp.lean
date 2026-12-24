import Glaze.Game.Quantum.Proof.Pool.LaidLow
/-! # At fixed tables, the upper layer answers as the middle of world zero -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Laying
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat SecSt BaseSt Point upper coinLayer calling base)
open Hybrid.Lay renaming Sim → Paired
open Hybrid.Lay (Cp Host put put_self put_ne ro_eq TopSt)
open Sess (Runs)
variable {Γ : Setting} {α β Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ} {g : Values V Γ} {K : Hybrid.Lay.Keys Γ} {tr : Bytes}

/-- Two states of the upper layer that differ in their lists, and in whether they hold the hash tr of the key. -/
structure Alike (tr : Bytes) (u u' : Up Γ) : Prop where
  (seats : u.seats = u'.seats) (board : u.board = u'.board) (joins : u.joins = u'.joins) (clash : u.clash = u'.clash)
  (here : u.tr.getD tr = tr) (there : u'.tr.getD tr = tr)
abbrev Next (tr : Bytes) (K : Hybrid.Lay.Keys Γ) (a : α × Up Γ) (s : CoinSt Γ × SecSt Γ × Unit) (b : α × Up Γ) (t : CoinSt Γ × Bureau Γ × Unit) : Prop :=
  a.1 = b.1 ∧ Alike tr a.2 b.2 ∧ Level K s t
theorem proper_oracle (z : Ora₂ Γ) : Runs (Proper C) (fun _ => True) (Hybrid.oracle z) := by cases z <;> first | exact .call trivial | exact .call rfl
theorem proper_each {n} {f : Fin n → Hybrid.Low Γ α} (e : ∀ j, Runs (Proper C) (fun _ => True) (f j)) :
    Runs (Proper C) (fun _ => True) (each n f) := (Runs.each e).mono (fun _ => id) fun _ _ => trivial
theorem proper_members {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Hybrid.Low Γ α} (e : ∀ j, Runs (Proper C) (fun _ => True) (f j)) :
    Runs (Proper C) (fun _ => True) (forMembers S d f) := proper_each fun j => .ite (fun _ => e j) fun _ => trivial
variable {u u' : Up Γ} {s : CoinSt Γ × SecSt Γ × Unit} {t : CoinSt Γ × Bureau Γ × Unit}
theorem alike_asking (i sent x) (a : Alike tr u u') (h : Level K s t) : Paired (lowLeft C g K) (lowRight C g)
    (Hybrid.asking C Qa Qr i sent x u) s (Hybrid.asking C Qa Qr i sent x u') t (Next tr K) := by
  obtain ⟨st, bd, L, jn, cl, τ⟩ := u; obtain ⟨_, _, L', _, _, τ'⟩ := u'; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, l, r⟩ := a
  have same {δ : Type} {v : δ} {s t} (h : Level K s t) : Next tr K (v, ⟨st, bd, L, jn, cl, τ⟩) s (v, ⟨st, bd, L', jn, cl, τ'⟩) t := ⟨rfl, ⟨rfl, rfl, rfl, rfl, l, r⟩, h⟩
  rcases x with ⟨id, S, B⟩ | ⟨id, _⟩ | id | id | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, n, m, ct, c, o⟩
  · rw [Hybrid.asking, Hybrid.asking]
    refine .ite Iff.rfl (fun _ => level_seq h (.call trivial) fun o s t h => ?_) fun _ => .pure (same h)
    rcases o with _ | _
    · exact .pure (same h)
    · refine level_seq h (proper_each fun _ => proper_members fun _ => .ite (fun c => .call (.inr c)) fun _ => .map (.call trivial)) fun _ _ _ h => ?_
      exact .pure ⟨rfl, ⟨rfl, rfl, rfl, rfl, l, r⟩, h⟩
  all_goals
    simp only [Hybrid.asking, Ask.pool]
    rcases st i id with _ | p
    · exact .pure (same h)
    try dsimp only
  · refine .ite Iff.rfl (fun _ => level_seq h (.sample _) fun _ _ _ h => level_seq h (.call trivial) fun _ _ _ h => level_seq h (.call trivial) fun _ _ _ h => ?_)
      fun _ => .pure (same h)
    exact .pure ⟨rfl, ⟨rfl, rfl, rfl, rfl, l, r⟩, h⟩
  · exact .pure (same h)
  · exact .pure (same h)
  · exact .ite Iff.rfl (fun _ => level_map h (proper_oracle (.tossOut ..)) fun _ _ _ h => same h) fun _ => .pure (same h)
  · exact .ite Iff.rfl (fun _ => level_map h (.call trivial) fun _ _ _ h => same h) fun _ => .pure (same h)
  · refine .ite Iff.rfl (fun _ => level_seq h (proper_oracle (.tossOut ..)) fun _ _ _ h => level_seq h (.call trivial) fun _ _ _ h => .pure ⟨rfl, ?_, h⟩)
      fun _ => .pure (same h)
    dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, l, r⟩
  · refine .ite Iff.rfl (fun _ => ?_) fun _ => .pure (same h)
    rcases sent m with _ | _
    exacts [.pure (same h), level_seq h (proper_oracle (.tossOut ..)) fun _ _ _ h => .pure (same h)]
theorem alike_completing (id p) {v : α} (a : Alike tr u u') (h : Level K s t) : Paired (lowLeft C g K) (lowRight C g)
    ((v, ·) <$> Hybrid.completing C tr id p u) s ((v, ·) <$> Hybrid.completing C tr id p u') t (Next tr K) :=
  let ⟨_, e⟩ := quiet_left.completing tr id p u s
  let ⟨_, e'⟩ := quiet_right.completing tr id p u' t
  sure e e' ⟨rfl, ⟨a.1, a.2, a.3, a.4, a.5, a.6⟩, h⟩
theorem alike_pooling (i id p x) (a : Alike tr u u') (h : Level K s t) : Paired (lowLeft C g K) (lowRight C g)
    (Hybrid.pooling C i tr id p u x) s (Hybrid.pooling C i tr id p u' x) t (Next tr K) := by
  obtain ⟨st, bd, L, jn, cl, τ⟩ := u; obtain ⟨_, _, L', _, _, τ'⟩ := u'; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, l, r⟩ := a
  have same {δ : Type} {v : δ} {s t} (h : Level K s t) : Next tr K (v, ⟨st, bd, L, jn, cl, τ⟩) s (v, ⟨st, bd, L', jn, cl, τ'⟩) t := ⟨rfl, ⟨rfl, rfl, rfl, rfl, l, r⟩, h⟩
  have sat {δ : Type} {v : δ} {s t q} (h : Level K s t) : Next tr K (v, Up.sit ⟨st, bd, L, jn, cl, τ⟩ i id q) s (v, Up.sit ⟨st, bd, L', jn, cl, τ'⟩ i id q) t :=
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, l, r⟩, h⟩
  cases x <;> simp only [Hybrid.pooling]
  case pool2 =>
    exact .ite Iff.rfl (fun _ => level_seq h (.call trivial) fun _ _ _ h => alike_completing _ _ ⟨rfl, rfl, rfl, rfl, l, r⟩ h)
      fun _ => alike_completing _ _ ⟨rfl, rfl, rfl, rfl, l, r⟩ h
  case pool3 =>
    exact level_seq h (proper_members fun _ => proper_oracle (.tossCommit ..)) fun _ _ _ h => .ite Iff.rfl (fun _ => level_seq h (proper_oracle (.toss ..)) fun _ _ _ h =>
      level_seq h (proper_oracle (.link _)) fun _ _ _ h => level_seq h (.call trivial) fun _ _ _ h => .pure (sat h)) fun _ => .pure (same h)
  case pool4 | pool6 => exact .ite Iff.rfl (fun _ => level_map h (.call trivial) fun _ _ _ h => sat h) fun _ => .pure (same h)
  case pool5 =>
    exact level_seq h (proper_members fun _ => proper_oracle (.checkCommit ..)) fun _ _ _ h => .ite Iff.rfl (fun _ => level_seq h (proper_oracle (.checkSeed ..)) fun _ _ _ h =>
      level_seq h (proper_each fun _ => proper_oracle (.weights ..)) fun _ _ _ h => level_seq h (proper_oracle (.view ..)) fun _ _ _ h =>
      level_seq h (proper_members fun _ => .call trivial) fun _ _ _ h => level_seq h (.call trivial) fun _ _ _ h => .pure (sat h)) fun _ => .pure (same h)
  case pool7 =>
    exact level_seq h (proper_members fun _ => proper_oracle (.shareCommit ..)) fun _ _ _ h => .ite Iff.rfl (fun _ => .ite Iff.rfl (fun _ =>
      level_seq h (.call trivial) fun _ _ _ h => .left_pure (quiet_left.ready ..) (.right_pure (quiet_right.ready ..) (.pure (sat h))))
        fun _ => .pure (sat h)) fun _ => .pure (same h)
  all_goals exact .pure (same h)
theorem alike_upper (x : Mid Γ) (ok : ∀ i τ id y, x = .pool i τ id y → τ = tr) (a : Alike tr u u') (h : Level K s t) :
    Paired (lowLeft C g K) (lowRight C g) (upper C Qa Qr x u) s (upper C Qa Qr x u') t (Next tr K) := by
  cases x with
  | ora z => exact level_map h (.call trivial) fun _ _ _ h => ⟨rfl, a, h⟩
  | key => exact level_map h (.call trivial) fun _ _ _ h => ⟨rfl, a, h⟩
  | mask => exact level_map h (.call trivial) fun _ _ _ h => ⟨rfl, a, h⟩
  | ora₂ z => exact level_map h (proper_oracle z) fun _ _ _ h => ⟨rfl, a, h⟩
  | ideal c x =>
    simp only [upper]
    refine .ite Iff.rfl (fun _ => ?_) fun _ => .pure ⟨rfl, a, h⟩
    split
    · exact level_map h (.call trivial) fun _ _ _ h => ⟨rfl, a, h⟩
    · exact level_map h (.call trivial) fun _ _ _ h => ⟨rfl, a, h⟩
    · rw [a.board]; exact level_map h (.sample _) fun _ _ _ h => ⟨rfl, ⟨a.1, rfl, a.3, a.4, a.5, a.6⟩, h⟩
  | ask i sent x => exact .ite Iff.rfl (fun _ => alike_asking i sent x a h) fun _ => .pure ⟨rfl, a, h⟩
  | pool i τ id x =>
    obtain rfl := ok _ _ _ _ rfl
    simp only [upper, a.here, a.there, a.seats]
    refine .ite Iff.rfl (fun _ => ?_) fun _ => .pure ⟨rfl, a, h⟩
    rcases u'.seats i id with _ | p
    exacts [.pure ⟨rfl, a, h⟩, alike_pooling i id p x ⟨rfl, a.2, a.3, a.4, rfl, rfl⟩ h]
  | look | link | gate => exact .pure ⟨by simp only [a.seats], a, h⟩
/-- Look-ups on the left alone keep the relation. -/
theorem left_looks {Q σ : Type} {R : Q → Type} {h' : Host Q R σ} {q : Prog Q R β} {δ : Type} {w} {P : δ → _ → β → σ → Prop} {n} {d : α} {c : Fin n → Prop} [DecidablePred c]
    {f : Fin n → Hybrid.Low Γ α} (e : ∀ j s, Level K s t → ∃ v s', lawWith (lowLeft C g K) (f j) s = .pure (v, s') ∧ Level K s' t)
    {k : (Fin n → α) → Hybrid.Low Γ δ} (h : Level K s t) (next : ∀ v s, Level K s t → Paired (lowLeft C g K) h' (k v) s q w P) :
    Paired (lowLeft C g K) h' (each n (fun j => if c j then f j else pure d) >>= k) s q w P := by
  induction n generalizing s with
  | zero => exact next _ s h
  | succ n ih =>
    rw [each_succ, LawfulMonad.bind_assoc]
    have : ∃ v s', lawWith (lowLeft C g K) (if c 0 then f 0 else pure d) s = .pure (v, s') ∧ Level K s' t := by
      split; exacts [e 0 s h, ⟨d, s, rfl, h⟩]
    obtain ⟨v, s', e', h⟩ := this
    refine .left_pure e' ?_
    rw [LawfulMonad.bind_assoc]
    exact ih (fun j => e j.succ) h fun _ s h => next _ s h
/-- A step that its party refuses by its number gives nothing on the left. -/
theorem left_refused {Q σ : Type} {R : Q → Type} {h' : Host Q R σ} {w : σ} {b : β} {i id} {x : In₂ Γ} {p : Seat Γ} (e : u.seats i id = some p)
    (no : match x with
      | .pool2 _ lines => ¬ (i ∉ C ∧ p.step = 1 ∧ lines i = p.own) | .pool3 .. => p.step ≠ 2 | .pool4 .. => ¬ (i ∉ C ∧ p.step = 3) | .pool5 .. => p.step ≠ 4
      | .pool6 _ commits => ¬ (i ∉ C ∧ p.step = 5 ∧ commits i = p.commit) | .pool7 .. => p.step ≠ 6 | _ => True)
    (a : Alike tr u u') (h : Level K s t) : Paired (lowLeft C g K) h' (upper C Qa Qr (.pool i tr id x) u) s (pure b : Prog Q R β) w
      fun r s b' w' => b' = b ∧ w' = w ∧ r.1 = none ∧ Alike tr r.2 u' ∧ Level K s t := by
  simp only [upper, a.here, e, Option.elim_some]
  split
  case isFalse => exact .pure ⟨rfl, rfl, rfl, a, h⟩
  rename_i hi
  have a' : Alike tr { u with tr := some tr } u' := ⟨a.1, a.2, a.3, a.4, rfl, a.6⟩
  have looks (z : Party Γ.ρ → Ora₂ Γ) (j s) (h : Level K s t) := (left_oracle (C := C) (g := g) (z j) h).elim fun s' e => (⟨_, s', e⟩ : ∃ v s',
    lawWith (lowLeft C g K) (Hybrid.oracle (z j)) s = .pure (v, s') ∧ Level K s' t)
  cases x <;> simp only [Hybrid.pooling]
  case pool2 =>
    rw [if_neg fun c => no ⟨hi, c⟩]
    obtain ⟨_, e⟩ := (quiet_left (C := C) (g := g) (K := K)).completing tr id p { u with tr := some tr } s
    exact .map_left (.of_laws e rfl (Cp.pure ⟨rfl, rfl, rfl, ⟨a.1, a.2, a.3, a.4, rfl, a.6⟩, h⟩))
  case pool3 x => exact left_looks (looks fun l => .tossCommit id l (x l)) h fun _ _ h => by rw [if_neg fun c => no c.1]; exact .pure ⟨rfl, rfl, rfl, a', h⟩
  case pool5 x => exact left_looks (looks fun l => .checkCommit id l (x l)) h fun _ _ h => by rw [if_neg fun c => no c.1]; exact .pure ⟨rfl, rfl, rfl, a', h⟩
  case pool7 x =>
    exact left_looks (looks fun l => .shareCommit id l (x l).1 (x l).2) h fun _ _ h => by rw [if_neg fun c => no c.1]; exact .pure ⟨rfl, rfl, rfl, a', h⟩
  case pool4 | pool6 => rw [if_neg fun c => no ⟨hi, c⟩]; exact .pure ⟨rfl, rfl, rfl, a', h⟩
  all_goals exact .pure ⟨rfl, rfl, rfl, a', h⟩

/-! ## The middle -/
theorem fold_pure {Q : Type} {R : Q → Type} {l : List β} {f : α → β → Prog Q R α} (e : ∀ s x, f s x = pure s) (s : α) : l.foldlM f s = pure s := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldlM_cons, e, pure_bind, ih]
theorem elim_same {β : Type 1} {o : Option α} {p : β} {f : α → β} (e : ∀ x, f x = p) : o.elim p f = p := by cases o; exacts [rfl, e _]
theorem hold_zero (b : Bureau Γ) (k id S cms) : b.hold (V := V) 0 k id S cms = pure b := if_neg (by omega)
theorem draw_zero (b : Bureau Γ) (z under) : b.draw (V := V) 0 z under = pure b := if_neg (by omega)
theorem tosses_zero (b : Bureau Γ) (u tr id) : b.tosses (V := V) 0 u tr id = pure b :=
  fold_pure (fun _ _ => elim_same fun _ => draw_zero ..) b
theorem checks_zero (b : Bureau Γ) (u id) : b.checks (V := V) 0 u id = pure b :=
  fold_pure (fun _ _ => elim_same fun _ => by simp only [draw_zero, pure_bind]; exact if_neg (by omega)) b
def Above (tr : Bytes) (K : Hybrid.Lay.Keys Γ) (s : Kept Γ) (t : Under Γ) : Prop := Alike tr s.1 t.1 ∧ s.2.1 = t.2.1 ∧ Even K s.2.2 t.2.2
theorem above_middle (x) (ok : ∀ i τ id y, x = .inl (.pool i τ id y) → τ = tr) {s : Kept Γ} {t : Under Γ} (h : Above tr K s t) :
    Paired (left g) (right g) (layers C Qa Qr K x s) () (middle C Qa Qr 0 x t) () fun a _ b _ => a.1 = b.1 ∧ Above tr K a.2 b.2 := by
  have lv : Level K (s.2.1, s.2.2, ()) (t.2.1, t.2.2, ()) := h.2
  rcases x with x | y
  swap
  · exact sure (left_old g _) (right_ground g _) ⟨rfl, h⟩
  have thru : Paired (left g) (right g) (layers C Qa Qr K (.inl x) s) () (through C Qa Qr 0 x t) () fun a _ b _ => a.1 = b.1 ∧ Above tr K a.2 b.2 :=
    .map (.serve_left (.serve_left (.serve_right (.serve_right (alike_upper x (fun _ _ _ _ e => ok _ _ _ _ (by rw [e])) h.1 lv)))))
  cases x with
  | ora₂ z =>
    obtain ⟨s', e, l⟩ := left_oracle (C := C) (g := g) z lv
    exact .map_left (.serve_left (.serve_left (sure e (right_read g h.2.2 z) ⟨rfl, h.1, l⟩)))
  | pool i τ id x =>
    obtain rfl := ok _ _ _ _ rfl
    rw [middle]
    rcases e : t.1.seats i id with _ | p
    · refine .map_left (.serve_left (.serve_left ?_))
      simp only [upper, h.1.seats, e, Option.elim_none, ite_self]
      exact .pure ⟨rfl, h⟩
    have no (n) : Paired (left g) (right g) (layers C Qa Qr K (.inl (.pool i τ id x)) s) () (pure (none, t)) () fun a _ b _ => a.1 = b.1 ∧ Above τ K a.2 b.2 :=
      .map_left (.serve_left (.serve_left ((left_refused (h.1.seats ▸ e) n h.1 lv).mono fun _ _ _ _ c => c.1 ▸ ⟨c.2.2.1, c.2.2.2⟩)))
    rw [Option.elim_some]
    cases x <;> simp only [hold_zero, tosses_zero, checks_zero, pure_bind, map_pure, Prod.mk.eta, bind_pure]
    case pool2 | pool3 | pool4 | pool5 | pool6 | pool7 => split; exacts [thru, no ‹_›]
    all_goals exact no trivial
  | _ => exact thru

end Glaze.Game.Quantum.Pool.Laying
