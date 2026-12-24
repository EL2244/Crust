import Nunatak.Engine.Keygen.Proof.Wire.Heads
import Nunatak.Engine.Keygen.Proof.Hybrids.Kem
import Nunatak.Engine.Keygen.Proof.Hybrids.Pair
/-! # Two byte games, run by run

A plan that ties two games with the ideal link ties the byte games too, if besides the reads of records, tags and pads from
round 2 on are tied and a late step keeps the relation of runs (`More`). -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Common.Channels Nunatak.Protocol Hybrids
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb X X' ω τ τ' : Type} {RX : X → Type} {RX' : X' → Type} {L : ℕ}

theorem tie_bind_leaves {Q Q' υ υ' α α' β β' : Type} {R : Q → Type} {R' : Q' → Type} {S : Sides Q R υ Q' R' υ'}
    {Rel : α → υ → α' → υ' → Prop} {Rel₂ : β → υ → β' → υ' → Prop} {p : Prog Q R α} {p' : Prog Q' R' α'} {u : υ} {u' : υ'}
    {f : α → Prog Q R β} {f' : α' → Prog Q' R' β'} {P : α → Prop} {P' : α' → Prop} (h : S.Tie Rel p u p' u')
    (hp : Leaves P p) (hp' : Leaves P' p') (agree : ∀ a t a' t', Rel a t a' t' → (P a ↔ P' a'))
    (k : ∀ a t a' t', Rel a t a' t' → P a → S.Tie Rel₂ (f a) t (f' a') t') : S.Tie Rel₂ (p >>= f) u (p' >>= f') u' :=
  fun Φ Φ' g e => by
  rw [mean_lawWith_seq, mean_lawWith_seq]
  refine (mean_congr _ fun r hr => (if_pos (lawWith_leaves hp u r hr)).symm).trans
    ((h (fun r => if P r.1 then mean (lawWith S.left (f r.1) r.2) Φ else 0)
      (fun r => if P' r.1 then mean (lawWith S.right (f' r.1) r.2) Φ' else 0) (fun a => ?_) fun a t a' t' r => ?_).trans
      (mean_congr _ fun r hr => if_pos (lawWith_leaves hp' u' r hr)))
  · by_cases x : P' a <;> simp only [x, if_true, if_false]
    exacts [S.run (f' a) Φ' g, S.const 0]
  · by_cases x : P a
    · rw [if_pos x, if_pos ((agree _ _ _ _ r).1 x)]; exact k a t a' t' r x Φ Φ' g e
    · rw [if_neg x, if_neg fun y => x ((agree _ _ _ _ r).2 y)]
theorem leaves_then {Q α β : Type} {R : Q → Type} {P : α → Prop} {P₂ : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β}
    (hp : Leaves P p) (h : ∀ a, P a → Leaves P₂ (f a)) : Leaves P₂ (p >>= f) := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)
theorem leaves_ev {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (q : Prog Q R α)
    (s : σ) : Leaves (fun o => Sound.Ev (fun _ _ => True) q o.1) (q.serve h s) := by
  have mono {β : Type} {P P' : β → Prop} {p : Prog Q' R' β} (hp : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
    simpa using leaves_then hp (f := pure) i
  induction q generalizing s with
  | ret a => rfl
  | draw l k ih => exact fun b => mono (ih b s) fun _ e => ⟨b, e⟩
  | ask x k ih => exact leaves_seq _ fun y => mono (ih y.1 y.2) fun _ e => ⟨y.1, trivial, e⟩
/-- The step's messages are broadcasts, or the party holds its pair keys after it. -/
def Sendable (x : Outbox G κ × PState G κ) : Prop := 3 ≤ x.2.stage ∨ ∀ j, bodyOf (x.1 j) = none
theorem post_sendable (st : PState G κ) (ext : Over) (A : Rho → Mat) (ib : Outbox G κ) :
    Sound.Post Sendable (st.step ext A ib) := fun τ o h => by
  have fr := (Sound.post_step _ _ _ _ τ o h).2.1
  by_cases e : 2 ≤ st.stage
  · exact .inl (by omega)
  refine .inr ?_
  unfold PState.step at h
  split at h
  · refine (?_ : Sound.Post (fun o => ∀ j, bodyOf (o.1 j) = none) _) _ _ h
    exact .bind fun _ => .pure fun j => by dsimp only; split <;> rfl
  · refine (?_ : Sound.Post (fun o => ∀ j, bodyOf (o.1 j) = none) _) _ _ h
    exact .bind fun _ => .bind fun _ => .bind fun _ => .pure fun j => by dsimp only; split <;> rfl
  any_goals omega
  exact (Sound.ok_fail.1 h).elim
theorem par_headsFrom {K : Party → Str32} {s : Str64} {st st' : PState G κ} (h : Alike K s st st') (r : ℕ) (j : Party) :
    Par K s id (headsFrom st r j) (headsFrom st' r j) := by
  obtain ⟨rfl, hs⟩ := h
  rw [headsFrom_eq, headsFrom_eq]
  refine .seq ?_ fun _ => .seq ?_ fun _ => .pure rfl
  · unfold deltaOf
    dsimp only
    split
    exacts [.pure rfl, .map (.delta ⟨rfl, hs⟩ _)]
  · show Par _ _ _ (chainOf _ (finalOf r (st.roles.symm j) st.role)) (chainOf _ (finalOf r (st.roles.symm j) st.role))
    cases finalOf r (st.roles.symm j) st.role
    exacts [.pure rfl, .map (.myDigests ⟨rfl, hs⟩ _)]

variable [Fintype Yb] [Nonempty Yb] (C : Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Tag)
  (F : Str32 → Name → (Yb × Link L) × KRec G) (c : Party) (expandA : Rho → Mat)
theorem leaves_runStep (m : Mode G κ (Yb × Link L) X RX) (r : Run G κ (Yb × Link L)) (i : Party) (ib : Outbox G κ) :
    Leaves (fun o => ∀ x, o.1 = some x → Sendable x) (runStep F c expandA m r i (fun _ => none) ib) :=
  leaves_then (leaves_ev _ _ _) fun o e x hx => post_sendable _ _ _ _ _ x (by
    have hx : o.1 = some x := hx
    rwa [hx] at e)
theorem heads_late (m : Mode G κ (Yb × Link L) X RX) (r : Run G κ (Yb × Link L)) (i : Party) (st : PState G κ) (K : Party → Str32)
    (ρ : ℕ) (j : Party) (T : Tables G (Yb × Link L)) : (headsFrom (rekey st K) ρ j).run.serve (answer F c m r i) T =
      (headsFrom st ρ j).run.serve (lateAns F c m r i K st.sid) T := by
  rw [par_headsFrom (K := K) (st := st) ⟨rfl, rfl⟩ ρ j, Option.map_id, id_map, serve_via]; rfl

variable (Glob : ℕ → τ → τ' → Prop) (Loc : ℕ → Run G κ (Yb × Link L) → τ → Run G κ (Yb × Link L) → τ' → Prop)
/-- Equal results, and the runs with their new tables still related. -/
abbrev Held (n k : ℕ) (r r' : Run G κ (Yb × Link L)) (t : τ) (t' : τ') {α : Type} (a : α × Tables G (Yb × Link L)) (u : ω × τ)
    (a' : α × Tables G (Yb × Link L)) (u' : ω × τ') : Prop :=
  a.1 = a'.1 ∧ u.1 = u'.1 ∧ Loc k { r with tables := a.2 } u.2 { r' with tables := a'.2 } u'.2 ∧ Keeps Glob Loc n k t t' u.2 u'.2
/-- What ties two byte games beside a plan. -/
structure More (S : GSides G κ X RX τ X' RX' τ' ω) (mode : ℕ → Mode G κ (Yb × Link L) X RX) (src : ℕ → LinkSource G κ X RX L)
    (mode' : ℕ → Mode G κ (Yb × Link L) X' RX') (src' : ℕ → LinkSource G κ X' RX' L) : Prop where
  plan : Plan Glob Loc F c expandA S mode mode'
  twin : ∀ {k r t r' t'} i, Loc k r t r' t' → r'.party i = rekey (r.party i) (r'.party i).keys
  seed : ∀ {n k} {r r' : Run G κ (Yb × Link L)} {T t T' t'} w i, k < n → Glob n t t' →
    Loc k { r with tables := T } t { r' with tables := T' } t' → i ≠ c → 3 ≤ (r.party i).stage →
    S.Tie (Held Glob Loc n k r r' t t') (answer F c (mode k) r i (.seed c ((r.party i).keys c) (r.party i).sid) T) (w, t)
      (answer F c (mode' k) r' i (.seed c ((r'.party i).keys c) (r.party i).sid) T') (w, t')
  link : ∀ {n k} {r r' : Run G κ (Yb × Link L)} {T t T' t'} w i ρ j v x, k < n → Glob n t t' →
    Loc k { r with tables := T } t { r' with tables := T' } t' → i ≠ c → 3 ≤ (r.party i).stage → third i j = c →
    (∀ b, x ≠ .heads b) → S.Tie (Held Glob Loc n k r r' t t') (linkHost Mac F c (mode k) (src k) r i ρ j v x T) (w, t)
      (linkHost Mac F c (mode' k) (src' k) r' i ρ j v x T') (w, t')
  after : ∀ {k r t r' t'} i (o : Option (Outbox G κ × PState G κ)), Loc k r t r' t' → i ≠ c → 3 ≤ (r.party i).stage →
    Loc k (r.after i (r.party i).stage (o.map (Hybrids.settle (r.party i)))) t
      (r'.after i (r.party i).stage (o.map (Hybrids.settle (r'.party i)))) t'

variable {Mac F c expandA Glob Loc} {S : GSides G κ X RX τ X' RX' τ' ω} {mode : ℕ → Mode G κ (Yb × Link L) X RX}
  {src : ℕ → LinkSource G κ X RX L} {mode' : ℕ → Mode G κ (Yb × Link L) X' RX'} {src' : ℕ → LinkSource G κ X' RX' L}
  (P : More Mac F c expandA Glob Loc S mode src mode' src') {n k : ℕ} {r r' : Run G κ (Yb × Link L)} {i : Party}
  {T T' : Tables G (Yb × Link L)} {t : τ} {t' : τ'} {w : ω}
include P
theorem More.late {α : Type} (q : Prog (PCall G κ) PCall.Reply α) (lt : k < n) (g : Glob n t t')
    (l : Loc k { r with tables := T } t { r' with tables := T' } t') (hi : i ≠ c) (h3 : 3 ≤ (r.party i).stage) :
    S.Tie (Held Glob Loc n k r r' t t') (q.serve (lateAns F c (mode k) r i (r.party i).keys (r.party i).sid) T) (w, t)
      (q.serve (lateAns F c (mode' k) r' i (r'.party i).keys (r.party i).sid) T') (w, t') := by
  refine tie_late P.plan.oracles (Inv := fun T u T' u' => Loc k { r with tables := T } u { r' with tables := T' } u' ∧
    Keeps Glob Loc n k t t' u u') ?_ q ⟨l, .same g⟩
  rintro p w T u T' u' ⟨l, kp⟩
  by_cases e : p = c
  · subst e
    exact (P.seed w i lt kp.1 l hi h3).mono fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, kp.trans h.2.2.2⟩
  · simp only [answer, if_neg e]
    exact .pure ⟨by rw [((P.plan.seen l).2 i).2.2.2.2 p e], rfl, l, kp⟩
theorem More.linkProg {α : Type} (q : LProg G L α) (ρ : ℕ) (j v : Party) (lt : k < n) (g : Glob n t t')
    (l : Loc k { r with tables := T } t { r' with tables := T' } t') (hi : i ≠ c) (h3 : 3 ≤ (r.party i).stage) :
    S.Tie (Held Glob Loc n k r r' t t') (q.serve (linkHost Mac F c (mode k) (src k) r i ρ j v) T) (w, t)
      (q.serve (linkHost Mac F c (mode' k) (src' k) r' i ρ j v) T') (w, t') := by
  refine Sides.Tie.serve (Inv := fun T (u : ω × τ) T' (u' : ω × τ') => u.1 = u'.1 ∧
    Loc k { r with tables := T } u.2 { r' with tables := T' } u'.2 ∧ Keeps Glob Loc n k t t' u.2 u'.2) ?_ q ⟨rfl, l, .same g⟩
  rintro x T ⟨w, u⟩ T' ⟨_, u'⟩ ⟨rfl, l, kp⟩
  have tw : r'.party i = rekey (r.party i) (r'.party i).keys := (P.twin i l :)
  by_cases hx : ∀ b, x ≠ .heads b
  · by_cases e : third i j = c
    · exact (P.link w i ρ j v x lt kp.1 l hi h3 e hx).mono fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, kp.trans h.2.2.2⟩
    have ks : (r'.party i).keys (third i j) = (r.party i).keys (third i j) := ((P.plan.seen l).2 i).2.2.2.2 _ e
    have sd : (r'.party i).sid = (r.party i).sid := ((P.plan.seen l).2 i).2.2.1
    rcases x with y | y | b
    iterate 2
      simp only [linkHost, linkAt, if_neg e, map_pure, ks, sd]
      exact .pure ⟨rfl, rfl, l, kp⟩
    exact absurd rfl (hx b)
  · obtain ⟨b, rfl⟩ : ∃ b, x = .heads b := by simpa using hx
    refine .of_eq (heads_late F c _ r i ((r.party i).keep ρ j b) (r.party i).keys ρ j T) ?_
      ((P.late _ lt kp.1 l hi h3).mono fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, kp.trans h.2.2.2⟩)
    simp only [linkHost]
    rw [tw]
    exact heads_late F c _ r' i ((r.party i).keep ρ j b) (r'.party i).keys ρ j T'
/-- Equal answers, and the new runs related. -/
abbrev Stepped (Glob : ℕ → τ → τ' → Prop) (Loc : ℕ → Run G κ (Yb × Link L) → τ → Run G κ (Yb × Link L) → τ' → Prop) (n k : ℕ)
    (t : τ) (t' : τ') {α : Type} (a : α × Run G κ (Yb × Link L)) (u : ω × τ) (a' : α × Run G κ (Yb × Link L)) (u' : ω × τ') :
    Prop := a.1 = a'.1 ∧ u.1 = u'.1 ∧ Loc k a.2 u.2 a'.2 u'.2 ∧ Keeps Glob Loc n k t t' u.2 u'.2
theorem More.send (ρ : ℕ) (out : Outbox G κ) (lt : k < n) (g : Glob n t t') (l : Loc k r t r' t') (hi : i ≠ c)
    (h : Sendable (out, r.party i)) : S.Tie (Stepped Glob Loc n k t t') (send C nm Mac F c (mode k) (src k) r i ρ out) (w, t)
      (send C nm Mac F c (mode' k) (src' k) r' i ρ out) (w, t') := by
  have sd : (r'.party i).sid = (r.party i).sid := ((P.plan.seen l).2 i).2.2.1
  unfold Wire.send
  dsimp only
  rw [sd]
  rcases h with h3 | h
  · refine (P.linkProg _ ρ c i lt g l hi h3).bind ?_
    rintro ⟨a, T⟩ ⟨w, u⟩ ⟨_, T'⟩ ⟨_, u'⟩ ⟨rfl, rfl, l, kp⟩
    refine (P.linkProg _ ρ (third i c) i lt kp.1 l hi h3).bind ?_
    rintro ⟨b, T⟩ u ⟨_, T'⟩ u' ⟨rfl, e, l, kp'⟩
    exact .pure ⟨rfl, e, l, kp.trans kp'⟩
  · have e (j : Party) : travel C nm (r.party i).sid (out j) = pure ((out j).map .inl) := by
      have : bodyOf (out j) = none := h j
      unfold travel
      split
      · rename_i x; rw [x] at this; cases this
      · rfl
    simp only [e, serve_pure, pure_bind]
    exact .pure ⟨rfl, rfl, l, .same g⟩
theorem More.deliver (bad : Option (Msg G κ)) (honest : Bool) (xs : Party → Option Bytes) (lt : k < n) (g : Glob n t t')
    (l : Loc k r t r' t') (hi : i ≠ c) : S.Tie (Stepped Glob Loc n k t t')
      (deliver C nm Mac F c expandA (mode k) (src k) r i bad honest xs) (w, t)
      (deliver C nm Mac F c expandA (mode' k) (src' k) r' i bad honest xs) (w, t') := by
  obtain ⟨sent, v⟩ := P.plan.seen l
  have tw := P.twin i l
  have rest {s : ℕ} {a a' : Option (Outbox G κ × PState G κ) × Run G κ (Yb × Link L)} {u : ω × τ} {u' : ω × τ'}
      (e₁ : a.1.map (·.1) = a'.1.map (·.1)) (e₂ : u.1 = u'.1) (l : Loc k (a.2.after i s a.1) u.2 (a'.2.after i s a'.1) u'.2)
      (kp : Keeps Glob Loc n k t t' u.2 u'.2) (h : ∀ x, a.1 = some x → Sendable x) : S.Tie (Stepped Glob Loc n k t t')
      (a.1.elim (pure (none, a.2.after i s a.1)) fun x => (fun y => (some y.1, y.2)) <$>
        Wire.send C nm Mac F c (mode k) (src k) (a.2.after i s a.1) i s x.1) u
      (a'.1.elim (pure (none, a'.2.after i s a'.1)) fun x => (fun y => (some y.1, y.2)) <$>
        Wire.send C nm Mac F c (mode' k) (src' k) (a'.2.after i s a'.1) i s x.1) u' := by
    obtain ⟨_ | ⟨out, st⟩, q⟩ := a <;> obtain ⟨_ | ⟨out', st'⟩, q'⟩ := a' <;> cases e₁
    · exact .pure ⟨rfl, e₂, l, kp⟩
    obtain ⟨w, u⟩ := u
    obtain ⟨_, u'⟩ := u'
    cases e₂
    refine (P.send C nm s out lt kp.1 l hi ?_).map fun _ _ _ _ h => ⟨congrArg some h.1, h.2.1, h.2.2.1, kp.trans h.2.2.2⟩
    simpa only [Run.after, update_self] using h _ rfl
  have agree {s : ℕ} {a a' : Option (Outbox G κ × PState G κ) × Run G κ (Yb × Link L)} {u : τ} {u' : τ'}
      (e₁ : a.1.map (·.1) = a'.1.map (·.1)) (l : Loc k (a.2.after i s a.1) u (a'.2.after i s a'.1) u') :
      (∀ x, a.1 = some x → Sendable x) ↔ ∀ x, a'.1 = some x → Sendable x := by
    obtain ⟨_ | ⟨out, st⟩, q⟩ := a <;> obtain ⟨_ | ⟨out', st'⟩, q'⟩ := a' <;> cases e₁
    · rfl
    have : st'.stage = st.stage := by simpa only [Run.after, update_self] using ((P.plan.seen l).2 i).1
    simp only [Option.some.injEq, forall_eq', Sendable, this]
  unfold Wire.deliver receive
  dsimp only
  rw [(v i).1, (v i).2.2.1, show (r'.party i).roles = (r.party i).roles by rw [tw]]
  by_cases h2 : (r.party i).stage ≤ 2
  · have ib : inboxOf c r' i bad honest = inboxOf c r i bad honest := by
      simp only [inboxOf, sent, (v i).1, (v i).2.2.1, (v (third i c)).2.2.1]
    simp only [if_pos h2, pure_bind, Option.elim_some, ib]
    exact tie_bind_leaves (P.plan.step w i bad honest lt g l hi) (leaves_runStep F c expandA ..) (leaves_runStep F c expandA ..)
      (fun _ _ _ _ h => agree h.1 h.2.2.1) fun _ _ _ _ h x => rest h.1 h.2.1 h.2.2.1 h.2.2.2 x
  have h3 : 3 ≤ (r.party i).stage := by omega
  simp only [if_neg h2, bind_assoc, pure_bind]
  refine (P.linkProg _ _ c c lt g l hi h3).bind ?_
  rintro ⟨a, T⟩ ⟨w, u⟩ ⟨_, T'⟩ ⟨_, u'⟩ ⟨rfl, rfl, l, kp⟩
  refine (P.linkProg _ _ (third i c) (third i c) lt kp.1 l hi h3).bind ?_
  rintro ⟨b, T⟩ ⟨w, u⟩ ⟨_, T'⟩ ⟨_, u'⟩ ⟨rfl, rfl, l, kp'⟩
  replace kp := kp.trans kp'
  dsimp only at l kp ⊢
  cases a.bind fun a => b.map fun b => pairUp c i a b with
  | none => exact .pure ⟨rfl, rfl, P.after i none l hi h3, kp⟩
  | some ib =>
    refine tie_bind_leaves (Rel := fun a u a' u' => a.1.map (·.1) = a'.1.map (·.1) ∧ u.1 = u'.1 ∧
      Loc k (a.2.after i (r.party i).stage a.1) u.2 (a'.2.after i (r.party i).stage a'.1) u'.2 ∧
      Keeps Glob Loc n k t t' u.2 u'.2) ?_ (leaves_runStep F c expandA ..) (leaves_runStep F c expandA ..)
      (fun _ _ _ _ h => agree h.1 h.2.2.1) fun _ _ _ _ h x => rest h.1 h.2.1 h.2.2.1 h.2.2.2 x
    simp only [Option.elim_some, runStep]
    rw [step_late₀ (h := h3), tw, step_late (h := h3), ← tw, Functor.map_map, Functor.map_map]
    refine (P.late (r := { r with tables := T }) (r' := { r' with tables := T' }) _ lt kp.1 l hi h3).map ?_
    rintro ⟨o, T⟩ u ⟨_, T'⟩ u' ⟨rfl, e, l, kp'⟩
    exact ⟨by cases o <;> rfl, e, P.after i o l hi h3, kp.trans kp'⟩
theorem More.ask (x : Call G κ ⊕ Ask G κ Yb) (hx : ∀ ρ, x ≠ .inr (.start ρ)) {s s' : List (Run G κ (Yb × Link L))} {u : ω × τ}
    {u' : ω × τ'} (h : Hybrids.Rel Glob Loc s u s' u') : S.Tie (fun a t a' t' => a.1 = a'.1 ∧ Hybrids.Rel Glob Loc a.2 t a'.2 t')
      (host C nm Mac F c expandA mode src x s) u (host C nm Mac F c expandA mode' src' x s') u' := by
  rcases x with x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact P.plan.ask (.inl x) nofun h
  · exact absurd rfl (hx ρ)
  · obtain ⟨w, t⟩ := u
    obtain ⟨w', t'⟩ := u'
    obtain rfl : w = w' := h.1
    by_cases lt : k < s.length
    swap
    · simp only [host, List.getElem?_eq_none (not_lt.1 lt), List.getElem?_eq_none (h.2.1 ▸ not_lt.1 lt)]
      exact .pure ⟨rfl, h⟩
    have e := List.getElem?_eq_getElem lt
    have e' := List.getElem?_eq_getElem (h.2.1 ▸ lt)
    have l := h.2.2.2 k _ _ e e'
    simp only [host, e, e']
    generalize s[k] = r at l
    generalize s'[k]'(h.2.1 ▸ lt) = r' at l
    obtain ⟨-, v⟩ := P.plan.seen l
    have d : (r'.party i).done = (r.party i).done := by unfold PState.done; rw [(v i).1, (v i).2.1]
    by_cases a : i = c ∨ (r.party i).done
    · rw [if_pos a, if_pos (by rwa [d])]; exact .pure ⟨rfl, h⟩
    · rw [if_neg a, if_neg (by rwa [d])]
      exact (P.deliver C nm bad honest xs lt h.2.2.1 l fun x => a (.inl x)).map
        fun _ _ _ _ y => ⟨y.1, h.set y.2.1 y.2.2.1 y.2.2.2⟩
  · exact P.plan.ask (.inr (.share k i)) nofun h
  · exact (P.plan.ask (.inr (.batch k i p x)) nofun h).map fun _ _ _ _ y => ⟨congrArg (Option.map Prod.fst) y.1, y.2⟩
  · exact P.plan.ask (.inr (.link k i)) nofun h
/-- Two byte games tied by a plan and by their starts of runs give the guess one chance. -/
theorem More.wins_eq (start : Hybrids.Starts Glob Loc S) (B : Adversary G κ Yb) {s s' : List (Run G κ (Yb × Link L))} {u : ω × τ}
    {u' : ω × τ'} (h : Hybrids.Rel Glob Loc s u s' u') :
    wins S.left (Prod.fst <$> B.serve (host C nm Mac F c expandA mode src) s) u =
      wins S.right (Prod.fst <$> B.serve (host C nm Mac F c expandA mode' src') s') u' := by
  refine (Sides.Tie.serve (Inv := Hybrids.Rel Glob Loc) (fun x s u s' u' h => ?_) B h).wins_eq fun _ _ _ _ r => r.1
  by_cases hx : ∀ ρ, x ≠ .inr (.start ρ)
  · exact P.ask C nm x hx h
  · obtain ⟨ρ, rfl⟩ : ∃ ρ, x = .inr (.start ρ) := by simpa using hx
    obtain ⟨w, t⟩ := u
    obtain ⟨w', t'⟩ := u'
    obtain rfl : w = w' := h.1
    exact (start ρ s s' w t t' h).bind fun a _ a' _ r => .pure ⟨rfl, r⟩

end Nunatak.Engine.Keygen.Wire
