import Refine.RangeKeys.Proof.Game.Deal
import Refine.RangeKeys.Proof.Game.Blind
import Refine.Nilas.Proof.Game.Top
/-! # Each move has one reply on both sides -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {T : Table Y.sam} {a : Rho × Mat} {k : Fin Y.n → Bytes × Y.SK} {grp : shape.Group}

open Refine.Nilas.Code (fixed_bind serve_bind)
variable {κ : Fin Y.U} {l : Fin Y.n} {m m' : Model Y} {s : State Y} {L : Hall Y Local} {R : Fresh Y}

theorem Blind.aside {g : Group} {W W' : World (frame Y g)} {x x'} (h : Blind W κ l m x x') (e : m'.1.proc κ l = m.1.proc κ l)
    (hh : held W' κ l = held W κ l) : Blind W' κ l m' x x' := by
  have th : ∀ π, theirs W' κ l π = theirs W κ l π := fun π => by funext w j; simp only [theirs, sharesAt, hh]
  have su : ∀ π, theirSum W' κ l π = theirSum W κ l π := fun π => by funext w; simp only [theirSum, th]
  have hn : ∀ π, hideNonce W' κ l m' π = hideNonce W κ l m π := fun π => by funext v z; simp only [hideNonce, th, su, e]
  cases x <;> first | exact h | simpa only [Blind, e, su, hn] using h
theorem Blind.idle {g : Group} {W : World (frame Y g)} {x x'} (h : Blind W κ l m x x') : x' = .idle ↔ x = .idle := by
  cases x with
  | opened | signer => obtain ⟨_, -, rfl⟩ := h; exact ⟨nofun, nofun⟩
  | idle => exact ⟨fun _ => rfl, fun _ => h⟩
  | _ => rw [show x' = _ from h] <;> exact ⟨nofun, nofun⟩
theorem aside {g : Group} {W W' : World (frame Y g)} {κ' l' x x' t} (mv : Moved (F := frame Y g) κ l m m') (n : ¬ (κ' = κ ∧ l' = l))
    (hT : W'.T = W.T) (hb : W'.bad κ' l' = W.bad κ' l') (h : Plays W κ' l' m x ∧ Blind W κ' l' m x x' ∧ Noted W κ' l' m t x) :
    Plays W' κ' l' m' x ∧ Blind W' κ' l' m' x x' ∧ Noted W' κ' l' m' t x :=
  have hh : held W' κ' l' = held W κ' l' := by funext i; simp only [held, hb, hT]
  ⟨h.1.frame mv n hT hh, h.2.1.aside (mv.other κ' l' n).1 hh, h.2.2.aside hT mv.le (mv.other κ' l' n).1⟩
/-- The relation after a step of party l in session κ. -/
theorem Rel.put (r : Rel T a k s L m) (hl : l ∉ Y.C) {bad bad'}
    (old : ∀ κ, ∀ l ∉ Y.C, let W : World (frame Y (groupOf a k)) := ⟨T, fun i => (k i).2, bad⟩; let p := s.hall.proc κ l
      ProcGood (groupOf a k) p ∧ Plays W κ l m p.read ∧ Blind W κ l m p.read (L.proc κ l) ∧ Noted W κ l m (s.notes κ l) p.read)
    (mv : Moved (F := frame Y (groupOf a k)) κ l m m') (hb : ∀ κ' l', ¬ (κ' = κ ∧ l' = l) → bad' κ' l' = bad κ' l') {q y' t sec snd tr}
    (new : let W : World (frame Y (groupOf a k)) := ⟨T, fun i => (k i).2, bad'⟩
      ProcGood (groupOf a k) q ∧ Plays W κ l m' q.read ∧ Blind W κ l m' q.read y' ∧ Noted W κ l m' t q.read)
    (far : Apart (update (s.notes κ) l t)) (sub : (s.notes κ l).vouched ⊆ t.vouched)
    (vo : ∀ e ∈ m'.1.vouched, e ∈ m.1.vouched ∨ e.1 = l ∧ e.2 ∈ t.vouched) :
    Rel T a k ⟨s.hall.put κ l q, update s.notes κ (update (s.notes κ) l t), sec, snd, s.broke, tr⟩ (L.put κ l y') m' := by
  have at' : ∀ {α : Type} (f : Fin Y.U → Fin Y.n → α) v κ' l', ¬ (κ' = κ ∧ l' = l) → update f κ (update (f κ) l v) κ' l' = f κ' l' :=
    fun f v κ' l' n => by
      by_cases c : κ' = κ
      · subst c; rw [update_self, update_of_ne fun e => n ⟨rfl, e⟩]
      · rw [update_of_ne c]
  refine ⟨r.whole, r.names, r.pool, r.waiting, fun κ' => ?_, fun κ' l' hc => ?_, fun e he => ?_, bad', fun κ' l' hl' => ?_⟩
  · by_cases c : κ' = κ
    · subst c; simpa only [update_self] using far
    · simpa only [update_of_ne c] using r.apart κ'
  · have n : ¬ (κ' = κ ∧ l' = l) := fun e => hl (e.2 ▸ hc)
    simp only [at' _ _ _ _ n, (mv.other κ' l' n).1]; exact r.corrupt κ' l' hc
  · rcases vo e he with b | ⟨rfl, b⟩
    · obtain ⟨κ', b⟩ := r.vouched e b
      refine ⟨κ', ?_⟩
      by_cases n : κ' = κ ∧ e.1 = l
      · obtain ⟨rfl, rfl⟩ := n; simpa only [update_self] using sub b
      · simpa only [at' _ _ _ _ n] using b
    · exact ⟨κ, by simpa only [update_self] using b⟩
  · by_cases n : κ' = κ ∧ l' = l
    · obtain ⟨rfl, rfl⟩ := n; simpa only [Hall.put, update_self] using new
    · simp only [Hall.put, at' _ _ _ _ n]
      exact ⟨(old κ' l' hl').1, aside mv n (by dsimp only) (hb κ' l' n) (old κ' l' hl').2⟩

/-- The relation on the ends of a move. -/
abbrev Ends (T : Table Y.sam) (a : Rho × Mat) (k : Fin Y.n → Bytes × Y.SK) {ρ : Type} (u : ρ × State Y) (v : ρ × Hall Y Local × Model Y) : Prop :=
  ¬ u.2.sound ∨ (u.1 = v.1 ∧ Rel T a k u.2 v.2.1 v.2.2)
def served {ρ : Type} (T : Table Y.sam) (a : Rho × Mat) (k : Fin Y.n → Bytes × Y.SK) (p : Below Y (ρ × Hall Y Local)) (m : Model Y) :
    PMF (ρ × Hall Y Local × Model Y) :=
  (Common.fixed T (p.serve (Full.host a fun i => (k i).2) m)).map fun v => (v.1.1, v.1.2, v.2)
theorem served_bind {ρ α : Type} {bad} {p : Below Y α} {v : α} (f : α → Below Y (ρ × Hall Y Local))
    (h : Yields (g := groupOf a k) ⟨T, fun i => (k i).2, bad⟩ p m v m') : served T a k (p >>= f) m = served T a k (f v) m' := by
  refine congrArg (PMF.map _) ?_
  rw [show p >>= f = p.bind f from rfl, serve_bind, fixed_bind, show Common.fixed T (p.serve (Full.host a fun i => (k i).2) m) = _ from
    Refine.Nilas.fixed_of_eval _ _ _ h, PMF.pure_bind]
theorem served_pure {ρ : Type} (v : ρ × Hall Y Local) : served T a k (pure v) m = PMF.pure (v.1, v.2, m) := PMF.pure_map ..
theorem served_sign {ρ : Type} {i msg} (h : m.1.MaySign i msg) (f : Option Bytes → Below Y (ρ × Hall Y Local)) :
    served T a k (move (.base (.sign i msg)) >>= f) m = (Y.sign (k i).2 msg).bind fun σ => served T a k (f σ) m := by
  simp only [served, ← PMF.map_bind]
  refine congrArg (PMF.map _) ?_
  show Common.fixed T (Prog.bind (Full.host a (fun i => (k i).2) (.base (.sign i msg)) m) _) = _
  simp only [Full.host, _root_.RangeKeys.host, if_pos h]
  rfl
theorem served_ret {ρ α β : Type} (v : α) (e : α → β) (f : β → Below Y (ρ × Hall Y Local)) :
    served T a k ((e <$> pure v : Below Y β) >>= f) m = served T a k (f (e v)) m := rfl
theorem fixed_sample {α β : Type} (p : PMF α) (f : α → Prog Empty (fun _ => Unit) β) :
    Common.fixed (fun _ => ()) (sample p >>= f) = p.bind fun x => Common.fixed (fun _ => ()) (f x) := rfl
/-- The end of a request: the reply, or a signature of the identity key. -/
theorem tail (c : Ask) (r : Told × (Fin Y.n → Vals)) {S S₀ : State Y} {L₁ L₀ : Hall Y Local} (rel : Rel T a k S L₁ m)
    (rel₀ : ∀ z ∈ r.1.bind (·.toOption.bind (toSign c)), Rel T a k S₀ L₀ m ∧ m.1.MaySign l z.2) :
    Coupled (Ends T a k) 1 0 (Common.fixed (fun _ : Empty => ()) (signed (fun z => sample (Y.sign (k l).2 z)) c r S S₀))
      (served T a k (signed (fun z => move (.base (.sign l z))) c r L₁ L₀) m) := by
  unfold signed
  cases h : r.1.bind (·.toOption.bind (toSign c)) with
  | none => rw [served_pure]; exact .pure (.inr ⟨rfl, rel⟩)
  | some z =>
    obtain ⟨r0, may⟩ := rel₀ z h
    dsimp only
    rw [fixed_sample, served_sign may]
    refine ((Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) fun σ σ' e => ?_).mono (fun _ _ r => r) (by simp) (by simp)
    subst e
    cases σ <;> dsimp only <;> rw [served_pure]
    · exact .pure (.inr ⟨rfl, r0⟩)
    · exact .pure (.inr ⟨rfl, rel⟩)
theorem tail' (c : Ask) {r r' : Told × (Fin Y.n → Vals)} (e : r = r') {S S₀ : State Y} {L₁ L₀ : Hall Y Local} (rel : Rel T a k S L₁ m)
    (rel₀ : ∀ z ∈ r.1.bind (·.toOption.bind (toSign c)), Rel T a k S₀ L₀ m ∧ m.1.MaySign l z.2) :
    Coupled (Ends T a k) 1 0 (Common.fixed (fun _ : Empty => ()) (signed (fun z => sample (Y.sign (k l).2 z)) c r S S₀))
      (served T a k (signed (fun z => move (.base (.sign l z))) c r' L₁ L₀) m) := e ▸ tail c r rel rel₀
theorem tail_unsound (c : Ask) (r : Told × (Fin Y.n → Vals)) {S S₀ : State Y} (h : ¬ S.sound) (h₀ : ¬ S₀.sound) (q) :
    Coupled (Ends T a k) 1 0 (Common.fixed (fun _ : Empty => ()) (signed (fun z => sample (Y.sign (k l).2 z)) c r S S₀)) q := by
  have one : ∀ {u : (Told × (Fin Y.n → Vals)) × State Y}, ¬ u.2.sound → Coupled (Ends T a k) 1 0 (PMF.pure u) q := fun {u} hu F F' _ hF => by
    rw [mean_pure, one_mul, add_zero, ← mean_const q (F u)]
    exact mean_mono q fun b _ => hF u b (.inl hu)
  unfold signed
  cases r.1.bind (·.toOption.bind (toSign c)) with
  | none => exact one h
  | some z =>
    dsimp only
    rw [fixed_sample, ← PMF.bind_const (Y.sign (k l).2 z.2) q]
    refine ((Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) fun σ _ _ => ?_).mono (fun _ _ r => r) (by simp) (by simp)
    cases σ
    · exact one h₀
    · exact one h

/-- The comparison of one request, at fixed fresh values. -/
def Request (T : Table Y.sam) (a : Rho × Mat) (k : Fin Y.n → Bytes × Y.SK) (s : State Y) (L : Hall Y Local) (m : Model Y) (κ : Fin Y.U)
    (l : Fin Y.n) (c : Ask) (R : Fresh Y) : Prop :=
  let p := s.hall.enter Proc.read .idle .gone κ l c
  let y := step (oraclesFor T a k s κ l R p.read c) (groupOf a k) p.read (c.call R l (k l).1)
  ProcGood (groupOf a k) p ∧ ∀ p', p'.read = y.1 → ProcGood (groupOf a k) p' → Coupled (Ends T a k) 1 0
    (Common.fixed (fun _ => ()) (closes T a k s κ l c R p p' y.2))
    (served T a k (serves (groupOf a k) κ l (turn T a κ l R) (k l).1 (L.enter id .idle .gone κ l c) c >>= fun y =>
      if ¬ L.Admits κ c y.1 then pure ((none, nothing), L) else
      signed (fun m => move (.base (.sign l m))) c y.2 (L.leave id .gone κ l y.1 c) (L.leave id .gone κ l .gone c)) m)
theorem matches_ask (h : Ready T a k grp) {c : Ask}
    (each : ∀ s L m, Rel T a k s L m → s.sound → l ∉ Y.C → ∀ R, Request T a k s L m κ l c R) : Matches T a k grp (.ask κ l c) := by
  intro s L m rel snd
  show Coupled (Ends T a k) 1 0 _ (served T a k _ m)
  simp only [onCode, host, relay]
  by_cases c1 : l ∈ Y.C ∨ ¬ c.Fits
  · rw [if_pos c1, if_pos c1, served_pure]; exact .pure (.inr ⟨rfl, rel⟩)
  rw [if_neg c1, if_neg c1, fixed_sample]
  rw [not_or, not_not] at c1
  have e : ∀ f : Fresh Y → Below Y ((Told × (Fin Y.n → Vals)) × Hall Y Local), served T a k (sample (unif (Fresh Y)) >>= f) m =
      (unif (Fresh Y)).bind fun R => served T a k (f (turn T a κ l R)) m := fun f => by
    rw [show served T a k (sample (unif (Fresh Y)) >>= f) m = (unif (Fresh Y)).bind fun R => served T a k (f R) m from PMF.map_bind ..]
    conv_lhs => rw [← unif_map_equiv (turn_turn (T := T) (a := a) (κ := κ) (l := l)).toPerm, PMF.bind_map]
    rfl
  rw [e]
  refine ((Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) fun R _ e => ?_).mono (fun _ _ r => r) (by simp) (by simp)
  subst e
  obtain ⟨good, go⟩ := each s L m rel snd c1.1 R
  have n := h.ok.size
  have len : (k l).1.length ≤ Usize.max := by
    have := h.group.ok.2.2.2.2.1 _ (List.mem_ofFn.2 ⟨l, if_neg c1.1⟩)
    have := usize_big
    rename_i e; rw [e]; split <;> omega
  obtain ⟨v, hv, ev⟩ := spec_imp_exists (vec_spec _ len)
  obtain ⟨v', hv', ev'⟩ := spec_imp_exists (vec_spec (.ofFn R.1) (by have := usize_big; rw [List.length_ofFn]; omega))
  obtain ⟨p', e1, e2, e3⟩ := run_step ⟨h.ok.wide, h.ok.runs _ ((plain_for s κ l R _ c).lengths h.ok), h.group⟩ good c c1.2 R l
    (by have := l.isLt; omega) (k l).1 ⟨Y.set, (value (vec (k l).1)).getD (alloc.vec.Vec.new U8), (value (vec (.ofFn R.1))).getD (alloc.vec.Vec.new U8)⟩
    (by rw [Refine.Nilas.Code.value_ok hv, Refine.Nilas.Code.value_ok hv']; simp only [identityOf, Option.getD_some, ev, ev'])
  erw [e1]
  exact go p' e2 e3

theorem matches_point (z) : Matches T a k grp (.point z) := fun s L m rel _ => by
  obtain ⟨bad, -⟩ := rel.honest
  show Coupled (Ends T a k) 1 0 _ (served T a k (z.get >>= fun v => pure (v, L)) m)
  rw [served_bind (bad := bad) _ (yields_get z), served_pure]; exact .pure (.inr ⟨rfl, rel⟩)
theorem matches_guess (x) : Matches T a k grp (.guess x) := fun s L m rel _ => by
  show Coupled (Ends T a k) 1 0 _ (served T a k (pure (none, L)) m)
  rw [served_pure]
  by_cases c : s.secrets.lookup x = none
  · exact .pure (.inr ⟨c, rel.whole, rel.names, rel.pool, rel.waiting, rel.apart, rel.corrupt, rel.vouched, rel.honest⟩)
  · exact .pure (.inl fun e => c e.2)
theorem matches_sign (i z) : Matches T a k grp (.sign i z) := fun s L m rel _ => by
  show Coupled (Ends T a k) 1 0 _ (served T a k _ m)
  simp only [onCode, host, relay]
  split <;> rename_i c
  · rw [show ((·, L) <$> move (.base (.sign i z)) : Below Y _) = move (.base (.sign i z)) >>= fun v => pure (v, L) from rfl,
      served_sign ⟨c.1, .inr c.2.1⟩]
    refine ((Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) fun σ σ' e => ?_).mono (fun _ _ r => r) (by simp) (by simp)
    subst e; rw [served_pure]; exact .pure (.inr ⟨rfl, rel⟩)
  · rw [served_pure]; exact .pure (.inr ⟨rfl, rel⟩)

end Refine.RangeKeys.Code
