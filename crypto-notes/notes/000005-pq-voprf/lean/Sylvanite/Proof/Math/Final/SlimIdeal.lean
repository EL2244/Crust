import Sylvanite.Proof.Math.Final.SlimAbs
/-! The extended simulator on `A` is the inner simulator on the slim form of `A`. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

namespace Comp.Twin
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β γ δ σ τ : Type} {Ψ : α → β → Prop}

theorem bind₂ {Φ : γ → δ → Prop} {c : Comp Q R α} {c' : Comp Q R β} (h : Twin Ψ c c') {k k'}
    (hk : ∀ a b, Ψ a b → Twin Φ (k a) (k' b)) : Twin Φ (c >>= k) (c' >>= k') := by
  induction h with
  | pure h => exact hk _ _ h
  | query q _ ih => exact .query q ih
  | sample p _ ih => exact .sample p ih

theorem bind_ends {Φ : γ → δ → Prop} {c : Comp Q R α} {P} (hc : c.Ends P) {k k'}
    (h : ∀ a, P a → Twin Φ (k a) (k' a)) : Twin Φ (c >>= k) (c >>= k') := by
  induction hc with
  | pure a ha => exact h a ha
  | query q _ _ ih => exact .query q ih
  | sample p _ _ ih => exact .sample p ih

theorem map_eq {c : Comp Q R α} {c' : Comp Q R β} {f : α → γ} {g : β → γ}
    (h : Twin (fun a b => f a = g b) c c') : f <$> c = g <$> c' := by
  induction h with
  | pure h => exact congrArg Comp.pure h
  | query q _ ih => exact congrArg (Comp.query q) (funext ih)
  | sample p _ ih => exact congrArg (Comp.sample p) (funext ih)

theorem sim_idx {h : ∀ q, σ → Comp Q' R' (R q × σ)} {h' : ∀ q, τ → Comp Q' R' (R q × τ)}
    {w : Q → ℕ} (Φ : ℕ → σ → τ → Prop)
    (step : ∀ q m s t, Φ (w q + m) s t → Twin (fun o o' => o.1 = o'.1 ∧ Φ m o.2 o'.2) (h q s) (h' q t))
    {c : Comp Q R α} {n} (hc : c.Cost w n) {s t} (hs : Φ n s t) :
    Twin (fun o o' => o.1 = o'.1) (c.sim h s) (c.sim h' t) := by
  induction hc generalizing s t with
  | pure a n => exact .pure rfl
  | query q k n _ ih =>
    refine (step q n s t hs).bind₂ ?_
    rintro ⟨a, s⟩ ⟨_, t⟩ ⟨rfl, hs⟩
    exact ih a hs
  | sample p k n _ ih => exact .sample p fun b => ih b hs
end Comp.Twin

theorem Comp.Ends.subst {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α : Type} {P : α → Prop}
    {c : Comp Q R α} (h : c.Ends P) (g : ∀ q, Comp Q' R' (R q)) : (c.subst g).Ends P := by
  induction h with
  | pure a ha => exact .pure a ha
  | query q k _ ih => exact Ends.bind' _ ih
  | sample p k _ ih => exact .sample _ _ ih

namespace Final.Scheme
open Model
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak : Type} (S : Scheme Q R Leak)
  {M : Model Q R} {M' : Model Q' R'} {α β : Type} (L : S.Last) (X : S.ClientSim) (E : S.Echo X)

def raise (c : Front R Leak α) : Comp (SI M) (SA Leak M) α :=
  c.subst fun
    | .inl q => ask (Q := SI M) (R := SA Leak M) (.inl (.inr q))
    | .inr q => ask (Q := SI M) (R := SA Leak M) (.inr q)

abbrev Pre := Option (List (Given Leak)) × S.Outer X

def frontAll (u : ℕ) : ∀ q : SI M, S.Pre X → Comp (SI M) (SA Leak M) (SA Leak M q × S.Pre X)
  | .inl (.inl e), a => raise (boot u a.1) >>= fun made =>
      (·, some made, a.2) <$> ask (Q := SI M) (R := SA Leak M) (.inl (.inl e))
  | .inl (.inr q), a => raise (S.fronted L X E u (.inl q) a)
  | .inr q, a => raise (S.fronted L X E u (.inr q) a)

/-- `extend` for any simulator. -/
def fronting (u : ℕ) (X₀ : Simulator M M' Leak) : Simulator M M' Leak where
  σ := S.Pre X × X₀.σ
  init := ((none, {}, none), X₀.init)
  step q s := (fun o => (o.1.1, o.1.2, o.2)) <$> (S.frontAll L X E u q s.1).sim X₀.step s.2

/-- All calls under the same tickets. -/
def tagged (κ : Tk) (c : Comp (SI M) (SA Leak M) α) : Tkd Leak M α := c.subst (under κ)

def frontT (u : ℕ) (x : Tk × SI M) (a : S.Pre X) : Tkd Leak M (SA Leak M x.2 × S.Pre X) :=
  tagged x.1 (S.frontAll L X E u x.2 a)

theorem back_fronting (u) (X₀ : Simulator M M' Leak) (F x) (s : S.Pre X × X₀.σ × Fn) :
    S.back (S.fronting L X E u X₀) F x ((s.1, s.2.1), s.2.2) =
      (fun o => (o.1, (o.2.1, o.2.2.1), o.2.2.2)) <$>
        ((fun o => (o.1.1, o.1.2, o.2)) <$> (S.frontT L X E u x s.1).sim (S.back X₀ F) s.2) := by
  simp only [back, simStepO, fronting, frontT, tagged, sim_subst, under, sim_ask, wrap_eq, fix,
    sim_map, sim_sim, subst_map, subst_sim]
  simp only [map_def, bind_assoc', pure_bind']

/-- The two worlds call by call are `stepE` and `stepS`. -/
def stepE (u : ℕ) (F : Triple → Bytes) (q : (M.E ⊕ Q) ⊕ Srv) (s : Book × S.Pre X) :
    Tkd Leak M (SumR (SumR M.RE R) (Srv.Ans Leak) q × (Book × S.Pre X)) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (S.absStep F q s.1).sim (S.frontT L X E u) s.2

def stepS (F : Triple → Bytes) (made : List (Given Leak)) (q : (M.E ⊕ Q) ⊕ Srv)
    (s : S.Slim X × Book) : Tkd Leak M (SumR (SumR M.RE R) (Srv.Ans Leak) q × (S.Slim X × Book)) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (wrapH (S.slimCall L X E made) q s.1).sim (S.absStep F) s.2

structure SlimRel (u : ℕ) (made : List (Given Leak)) (m : ℕ) (s : Book × S.Pre X) (t : S.Slim X × Book) :
    Prop where
  made : s.2.1 = some made
  slim : s.2.2.1 = t.1
  tk : s.1.tk = t.2.tk
  keys : s.1.keys = t.1.live.length
  all : t.2.keys = u
  room : t.1.live.length + m ≤ u
  seen : ∀ x, x ∈ s.1.seen ↔ x ∈ t.2.seen ∨ (t.1.replies.lookup x).isSome

/-- An honest program in the slim world. -/
theorem sim_hon (F) (c : Comp Q R α) (b : Book) :
    (alone (hon c) : M.Adv Srv (Srv.Ans Leak) α).sim (S.absStep F) b =
      (·, b) <$> tagged b.tk (raise (hashed c)) := by
  induction c with
  | pure a => rfl
  | query q k ih =>
    simp only [alone, hon, tagged, raise, hashed, subst_query, subst_bind, subst_ask, sim_bind,
      sim_ask, absStep, map_def, bind_assoc', pure_bind'] at ih ⊢
    simp only [ih]
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem twin_values (F i t xs) (b : Book) :
    Twin (fun (o : Bool) o' => o'.1.all Option.isSome = o ∧ o'.2.tk = b.tk ∧ o'.2.keys = b.keys ∧
        o'.2.seen = b.seen ∧ (o → o'.1.map (·.getD []) = xs.map fun x => F (i, t, x)))
      (tagged b.tk (raise (M := M) (permits (R := R) (Leak := Leak) i t (xs.map List.length))))
      ((values i t xs).sim (S.absStep F) b) := by
  induction xs generalizing b with
  | nil => exact .pure (by simp)
  | cons x xs ih =>
    simp only [List.map_cons, permits, values, tagged, raise, inner, srv, call, subst_bind, subst_ask,
      sim_bind, sim_ask, absStep, absCall, map_def, bind_assoc', pure_bind']
    refine Twin.bind _ fun o => (ih (S.note b (.value i t x) _)).bind₂ ?_
    rintro a ⟨ys, b'⟩ ⟨rfl, h1, h2, h3, h4⟩
    refine .pure ⟨?_, h1, h2, h3, ?_⟩ <;> cases o.2 <;> simp_all

/-- What a simulated request does to the state. -/
def Asked (i : ℕ) (t : Bytes) (s s' : S.Slim X) (req : Option Bytes) : Prop :=
  s'.live = s.live ∧ ∀ x, (s'.replies.lookup x).isSome ↔
    x ∈ req.toList.map (fun q => (i, t, S.reqId q)) ∨ (s.replies.lookup x).isSome

theorem ends_request (i t lens k s) : (S.slimRequest X E i t lens k s).Ends fun o =>
    S.Asked X i t s o.2 (o.1.2.map Prod.fst) := by
  refine Ends.bind' _ ?_
  rintro ⟨l, _ | ck⟩
  · exact .pure _ ⟨rfl, by simp⟩
  refine Ends.bind' _ ?_
  rintro ⟨l, _ | ⟨req, st⟩⟩
  · exact .pure _ ⟨rfl, by simp⟩
  refine Ends.bind' _ fun resp => .pure _ ⟨rfl, fun x => ?_⟩
  by_cases h : x = (i, t, S.reqId req)
  · simp [h]
  · simp [List.lookup_cons, h, beq_false_of_ne h]

theorem ends_session (i t lens k s) : (S.slimSession X E i t lens k s).Ends fun o =>
    S.Asked X i t s o.2 o.1.2.1 := by
  refine (S.ends_request X E i t lens k s).bind ?_
  rintro ⟨⟨l, _ | ⟨req, st, resp⟩⟩, s'⟩ h
  · exact .pure _ h
  refine Ends.bind' _ ?_
  rintro ⟨l, _ | resp⟩
  · exact .pure _ h
  exact Ends.bind' _ fun _ => .pure _ h

theorem ends_start (i t lens s) : (S.slimStart X E i t lens s).Ends fun o =>
    S.Asked X i t s o.2 o.1.2 := by
  unfold slimStart
  rcases s.key i with _ | k
  · exact .pure _ ⟨rfl, by simp⟩
  · exact (S.ends_request X E i t lens k s).bind fun o h => .pure _ h

theorem ends_finish (j r s) : (S.slimFinish X j r s).Ends fun o =>
    o.2.live = s.live ∧ o.2.replies = s.replies := by
  unfold slimFinish; split
  · exact Ends.bind' _ fun _ => .pure _ ⟨rfl, rfl⟩
  · exact .pure _ ⟨rfl, rfl⟩

theorem ends_tagged {P : α → Prop} {c : Comp Q R α} (h : c.Ends P) (κ) :
    (tagged κ (raise (M := M) (hashed (Leak := Leak) c))).Ends P := ((h.subst _).subst _).subst _

theorem tr_bind (κ) (c : Front R Leak α) (k : α → Front R Leak β) :
    tagged κ (raise (M := M) (c >>= k)) = tagged κ (raise c) >>= fun a => tagged κ (raise (k a)) := by
  simp [tagged, raise]
theorem tr_pure (κ) (a : α) :
    tagged κ (raise (M := M) (.pure a : Front R Leak α)) = .pure a := rfl
theorem tw_inner {γ δ} {Φ : γ → δ → Prop} {κ κ' : Tk} (h : κ = κ') {q : SimQ} {k k'}
    (hk : ∀ a, Twin Φ (k a) (k' a)) :
    Twin Φ (tagged κ (raise (M := M) (inner (R := R) (Leak := Leak) q)) >>= k)
      (ask (Q := Tk × SI M) (R := fun x => SA Leak M x.2) (κ', .inr q) >>= k') := by
  subst h; exact Twin.bind _ hk

theorem sim_under (u κ q made o) : S.frontT (M := M) L X E u (κ, .inr q) (some made, o) =
    tagged κ (raise (S.front L X E made (.inr q) o)) >>= fun r => .pure (r.1, some made, r.2) := by
  simp only [frontT, frontAll, fronted, boot, Option.elim, pure_def, pure_bind',
    map_def, tr_bind]; rfl

theorem SlimRel.next {u made m b s r b'} (h : S.SlimRel X u made m (b, some made, s, r) (s, b'))
    {i t s' req r'} (a : S.Asked X i t s s' req) {c c' : Book} (e1 : c.tk = c'.tk)
    (e2 : c.keys = b.keys) (e3 : c.seen = req.toList.map (fun q => (i, t, S.reqId q)) ++ b.seen)
    (e5 : c'.keys = b'.keys) (e6 : c'.seen = b'.seen) :
    S.SlimRel X u made m (c, some made, s', r') (s', c') :=
  ⟨rfl, rfl, e1, by simpa [e2, a.1] using h.keys, e5.trans h.all, by simpa [a.1] using h.room,
    fun x => by have := h.seen x; simp only [e3, e6, List.mem_append, a.2] at this ⊢; tauto⟩

theorem SlimRel.keep {u made m b s r b'} (h : S.SlimRel X u made m (b, some made, s, r) (s, b'))
    {r'} {c c' : Book} (e1 : c.tk = c'.tk) (e2 : c.keys = b.keys) (e3 : c.seen = b.seen)
    (e5 : c'.keys = b'.keys) (e6 : c'.seen = b'.seen) :
    S.SlimRel X u made m (c, some made, s, r') (s, c') :=
  h.next (i := 0) (t := []) (req := none) S X ⟨rfl, by simp⟩ e1 e2 e3 e5 e6

theorem twin_step (u F made) (q : (M.E ⊕ Q) ⊕ Srv) (m) (s t)
    (h : S.SlimRel X u made (Sum.elim (fun _ => 0) Srv.wKey q + m) s t) :
    Twin (fun o o' => o.1 = o'.1 ∧ S.SlimRel X u made m o.2 o'.2)
      (S.stepE L X E u F q s) (S.stepS L X E F made q t) := by
  obtain ⟨⟨nk, cor, seen, cnt, giv, tes⟩, mo, s, r⟩ := s
  obtain ⟨t, ⟨nk', cor', seen', cnt', giv', tes'⟩⟩ := t
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  dsimp only at h1 h2 h4 h5 h6 h7
  cases h3
  subst h1 h2 h4 h5
  have room : s.live.length + m ≤ nk' := by omega
  have same : S.SlimRel X nk' made m (⟨_, cor, seen, cnt, giv, tes⟩, some made, s, r)
      (s, ⟨nk', cor, seen', cnt, giv', tes'⟩) := ⟨rfl, rfl, rfl, rfl, rfl, room, h7⟩
  rcases q with (e | q) | q
  · simp only [stepE, stepS, absStep, frontT, frontAll, boot, wrapH, sim_ask,
      under, tagged, raise, Option.elim, subst_ask, map_def,
      bind_assoc', pure_bind', subst_bind, sim_bind, pure_def, subst_pure, sim_pure]
    exact Twin.bind _ fun _ => .pure ⟨rfl, same⟩
  · simp only [stepE, stepS, absStep, frontT, frontAll, fronted, front, boot, wrapH,
      sim_ask, under, tagged, raise, Option.elim, subst_ask, map_def,
      bind_assoc', pure_bind', subst_bind, sim_bind, pure_def, subst_pure, sim_pure]
    exact Twin.bind _ fun _ => .pure ⟨rfl, same⟩
  cases q <;> simp only [stepE, stepS, absStep, absCall, wrapH, slimCall, map_def, sim_bind,
    under, sim_ask, sim_under, front, bind_assoc', pure_bind', pure_def, sim_pure]
  case key src =>
    exact .pure ⟨rfl, rfl, rfl, rfl, by simp [note, Slim.give], rfl,
      by simp [Slim.give, Srv.wKey] at h6 ⊢; omega, h7⟩
  case corrupt i =>
    by_cases hi : i < s.live.length
    · have hu : i < nk' := by omega
      simp only [hi, hu, note, if_true, tr_bind, tr_pure, sim_bind, srv, call, sim_ask, absStep,
        under, absCall, bind_assoc', pure_bind', sim_pure, map_def]
      exact tw_inner (by simp [hu, Book.tk]) fun o => .pure ⟨rfl, same.keep S X rfl rfl rfl rfl rfl⟩
    · simp only [hi, note, if_false, tr_pure, pure_bind', sim_pure]
      exact .pure ⟨rfl, same⟩
  case start i t xs =>
    simp only [S.sim_hon, tr_bind, tr_pure, map_def, bind_assoc', pure_bind']
    exact Twin.bind_ends (ends_tagged (S.ends_start X E ..) _) fun o a =>
      .pure ⟨rfl, same.next S X a rfl rfl rfl rfl rfl⟩
  case finish j r =>
    simp only [S.sim_hon, tr_bind, tr_pure, map_def, bind_assoc', pure_bind']
    exact Twin.bind_ends (ends_tagged (S.ends_finish X ..) _) fun o a => .pure ⟨rfl,
      same.next (i := 0) (t := []) (req := none) S X ⟨a.1, by simp [a.2]⟩ rfl rfl rfl rfl rfl⟩
  all_goals rcases hk : s.key _ with _ | k <;>
    simp only [Option.elim_none, Option.elim_some, tr_bind, tr_pure, sim_bind, srv, call, sim_ask,
      absStep, under, absCall, bind_assoc', pure_bind', sim_pure, map_def, S.sim_hon, hk]
  case upkeep.none => exact .pure ⟨rfl, same⟩
  case upkeep.some => exact Twin.bind _ fun _ => .pure ⟨rfl, same⟩
  case value.none => exact .pure ⟨rfl, same.keep S X rfl rfl rfl rfl rfl⟩
  case value.some => exact Twin.bind _ fun _ => .pure ⟨rfl, same.keep S X rfl rfl rfl rfl rfl⟩
  case check.none => exact .pure ⟨rfl, same.keep S X rfl rfl rfl rfl rfl⟩
  case check.some i t x y =>
    refine Twin.bind _ fun a => ?_
    have e : decide ((if a.2 = true then some (F (i, t, x)) else none) = some y) =
        (a.2 && decide (F (i, t, x) = y)) := by cases a.2 <;> simp
    rw [e]
    exact Twin.bind _ fun _ => .pure ⟨rfl, same.keep S X rfl rfl rfl rfl rfl⟩
  case eval.none => exact .pure ⟨rfl, same⟩
  case eval.some i t req =>
    rcases hl : s.replies.lookup (i, t, S.reqId req) with _ | resp <;>
      simp only [Option.elim_none, Option.elim_some, tr_bind, tr_pure, sim_bind, sim_ask, absStep,
        absCall, under, bind_assoc', pure_bind', sim_pure, map_def, S.sim_hon]
    · refine Twin.bind _ ?_
      rintro ⟨l, _ | _⟩
      · exact .pure ⟨rfl, same.keep S X rfl rfl rfl rfl rfl⟩
      have hs := h7 (i, t, S.reqId req)
      simp only [hl, Option.isSome_none, Bool.false_eq_true, or_false] at hs
      simp only [Bool.not_true, Bool.false_eq_true, if_false, sim_bind, sim_ask, sim_under, front,
        Option.elim_none, map_def, tr_bind, tr_pure, bind_assoc', pure_bind', sim_pure, note,
        Option.isSome_some, if_true, Book.answer, hs]
      split <;> rename_i hm
      · exact tw_inner (by simp [hm, Book.tk]) fun _ =>
          .pure ⟨rfl, same.keep S X rfl rfl rfl rfl rfl⟩
      · exact tw_inner (by simp [hm, Book.tk]) fun _ => .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, room, fun x => by
          simp only [List.mem_cons, h7, or_assoc]⟩
    · refine Twin.bind _ ?_
      rintro ⟨l, _ | y⟩
      · exact .pure ⟨rfl, same.keep S X rfl rfl rfl rfl rfl⟩
      have hs := (h7 (i, t, S.reqId req)).2 (.inr (by simp [hl]))
      simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, if_false, sim_bind, sim_ask,
        sim_under, front, Option.elim_some, tr_pure, pure_bind', sim_pure, pure_def, note, if_true,
        Book.answer, hs]
      exact .pure ⟨rfl, same.keep S X rfl rfl rfl rfl rfl⟩
  case session.none => exact .pure ⟨rfl, same.keep S X rfl rfl rfl rfl rfl⟩
  case session.some i t xs shown =>
    refine Twin.bind_ends (ends_tagged (S.ends_session X E ..) _) ?_
    rintro ⟨⟨l, req, resp, _ | _⟩, s'⟩ a
    · exact .pure ⟨rfl, same.next S X a rfl rfl rfl rfl rfl⟩
    simp only [Bool.not_true, Bool.false_eq_true, if_false, tr_bind, tr_pure, sim_bind, bind_assoc',
      pure_bind', sim_pure]
    refine (S.twin_values F i t xs ⟨nk', cor, seen', cnt, giv', tes'⟩).bind₂ ?_
    rintro ok ⟨ys, c⟩ ⟨rfl, e1, e2, e3, e4⟩
    refine .pure ⟨?_, same.next S X a e1.symm rfl rfl e2 e3⟩
    cases h : ys.all Option.isSome <;> simp_all

theorem sim_newKeys (F u) : (newKeys u : M.Adv Srv (Srv.Ans Leak) _).sim (S.absStep F) {} =
    (·, { keys := u }) <$> tagged ({} : Book).tk (raise (innerKeys u)) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    simp only [newKeys, innerKeys, sim_bind, ih, map_def, tr_bind, bind_assoc', pure_bind', tr_pure,
      srv, call, sim_ask, absStep, absCall, under, sim_pure]
    rfl

/-- The first call makes the keys. -/
theorem stepE_boot (u F) (q : (M.E ⊕ Q) ⊕ Srv) (o) : S.stepE L X E u F q ({}, none, o) =
    tagged ({} : Book).tk (raise (innerKeys u)) >>= fun made =>
      S.stepE L X E u F q ({}, some made, o) := by
  have e : ∀ κ x, S.frontT (M := M) L X E u (κ, x) (none, o) = tagged κ (raise (innerKeys u)) >>=
      fun made => S.frontT L X E u (κ, x) (some made, o) := by
    rintro κ ((e | q) | q) <;>
      simp [frontT, frontAll, fronted, boot, tagged, raise]
  rcases q with q | q
  · simp only [stepE, absStep, under, map_def, sim_bind, sim_ask, e, bind_assoc']
  cases q <;>
    simp only [stepE, absStep, absCall, under, map_def, sim_bind, sim_ask, e, bind_assoc']
  rfl

theorem run_boot {σ} (g : ∀ x : Tk × SI M, σ → PMF (SA Leak M x.2 × σ)) (u F) (A : M.Adv Srv (Srv.Ans Leak) α)
    (o m) : ((Prod.fst <$> A.sim (S.stepE L X E u F) ({}, none, o)).run g m).map Prod.fst =
      ((tagged ({} : Book).tk (raise (innerKeys u)) >>= fun made =>
        Prod.fst <$> A.sim (S.stepE L X E u F) ({}, some made, o)).run g m).map Prod.fst := by
  induction A with
  | pure a => simp [PMF.map_bind, PMF.pure_map, map_def]
  | query q k _ => simp only [sim_query, stepE_boot, map_def, bind_assoc']
  | sample p k ih =>
    simp only [sim_sample, map_def, sample_bind, run_sample, run_bind, PMF.map_bind] at ih ⊢
    simp only [ih]
    exact PMF.bind_comm ..

/-- **The ideal worlds agree.** -/
theorem ideal_fronting {u} (X₀ : Simulator M M' Leak) {A : M.Adv Srv (Srv.Ans Leak) α}
    (hA : Calls A Srv.wKey u) :
    S.ideal (S.fronting L X E u X₀) A = S.ideal X₀ (S.slim L X E u A) := by
  refine S.ideal_congr _ _ fun F m => ?_
  have fst_run : ∀ (c : Tkd Leak M α), ((Prod.fst <$> c.sim (S.back X₀ F) (X₀.init, {})).run
      M'.step m).map Prod.fst = (c.run (compose (S.back X₀ F) M'.step) ((X₀.init, {}), m)).map
        Prod.fst := fun c => by rw [run_map, run_sim, PMF.map_comp, PMF.map_comp]; rfl
  rw [fix_idealO, fix_idealO]
  have e1 := sim_map_state (h := S.back (S.fronting L X E u X₀) F)
    (fun s : S.Pre X × X₀.σ × Fn => ((s.1, s.2.1), s.2.2)) (S.back_fronting L X E u X₀ F)
    (Prod.fst <$> A.sim (S.absStep F) {}) ((none, {}, none), X₀.init, {})
  have e2 : Prod.fst <$> (Prod.fst <$> A.sim (S.absStep F) {}).sim
      (S.back (S.fronting L X E u X₀) F) ((S.fronting L X E u X₀).init, {}) =
      Prod.fst <$> (Prod.fst <$> A.sim (S.stepE L X E u F) ({}, none, {}, none)).sim (S.back X₀ F)
        (X₀.init, {}) := by
    refine (congrArg _ e1).trans ?_
    have e3 := sim_sim (h := S.frontT L X E u) (S.back X₀ F) (Prod.fst <$> A.sim (S.absStep F) {})
      (none, {}, none) (X₀.init, {})
    have e4 := sim_sim (h := S.absStep F) (S.frontT L X E u) A {} (none, {}, none)
    have e5 := congrArg ((fun o => o.1.1) <$> ·) e3
    rw [sim_map (h := S.frontT L X E u), e4] at e5
    simp only [map_def, bind_assoc', pure_bind', sim_bind, sim_pure] at e5 ⊢
    exact e5.symm
  rw [e2, fst_run, fst_run, run_boot]
  congr 2
  rw [slim, sim_bind, sim_newKeys]
  simp only [map_def, bind_assoc', pure_bind']
  congr 1; funext made
  have := (Twin.sim_idx _ (S.twin_step L X E u F made) hA (s := ({}, some made, {}, none))
    (t := ({}, { keys := u })) ⟨rfl, rfl, rfl, rfl, rfl, by simp, by simp⟩).map_eq
  rw [slimRest, sim_map, wrap_eq, sim_sim]
  simp only [map_def, bind_assoc', pure_bind'] at this ⊢
  exact this

end Final.Scheme
end Sylvanite
