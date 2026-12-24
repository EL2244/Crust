import RimeCapped.Levers.Witness.HonestBase
import RimeCapped.Levers.Proof.BasicsGrid
import RimeCapped.Witness.HonestRun
/-! # The values of an honest session -/
noncomputable section
namespace RimeCapped.Levers.Wit
open Classical Finset Function Common Levers.Row RimeCapped.Wit
variable {ρ : Row} {D : Draws ρ} {O : Ora D} {A : Mat} {gid : Dig} {pk : Public} {F : Bytes}

variable (O A gid) in
/-- The tokens, nonces and pads of a session that all parties have committed. -/
structure Begun (pk : Public) (F : Bytes) where
  (tk : Fin ρ.T → Dig) (Y : Fin ρ.T → Fin ρ.K → Pair) (p : Fin ρ.T → LowPads ρ) (p' : Fin ρ.T → HighPads ρ)
  hY : ∀ l j, D.nonce A (O.C (.draw (tk l) 0 j)) = some (Y l j)
  hp : ∀ l, (O.C (.low gid l (O.C (.seeds (tk l))).1)).2 = some (p l)
  hp' : ∀ l, (O.C (.high gid l (O.C (.seeds (tk l))).2)).2 = some (p' l)
namespace Begun
variable (B : Begun O A gid pk F)
def sd (l : Fin ρ.T) : Seed := (O.C (.seeds (B.tk l))).1
def sd' (l : Fin ρ.T) : Seed := (O.C (.seeds (B.tk l))).2
def list (l : Fin ρ.T) : Dig × Dig := ((O.C (.low gid l (B.sd l))).1, (O.C (.high gid l (B.sd' l))).1)
def sent (l : Fin ρ.T) (j : Fin ρ.K) : ρ.Index := index (image A (B.Y l j)) + pad (B.p l j) (B.p' l j).1
def S : Fin ρ.K → ρ.Index := ∑ l, B.sent l
def committed (l : Fin ρ.T) : Committed ρ := ⟨B.tk l, B.sd l, B.sd' l, (B.list l).1, (B.list l).2, fun j => (B.p' l j).2, B.Y l⟩
def vw : Dig := O.C (.view gid (O.C (.file gid F)) B.list B.S)
def opened (l : Fin ρ.T) : Opened ρ := ⟨B.committed l, 0, B.list, B.S, B.vw, pk, F⟩
def lo (j : Fin ρ.K) : ρ.Low := low (B.S j) - ∑ l, B.p l j
def sets (j : Fin ρ.K) : Fin ρ.J → Option (Vec 6 Fq × ρ.Places) := offer (ρ.offsets pk F) (B.lo j) (O.C (.order B.vw B.sd j))
def es (j : Fin ρ.K) : Option (Fin ρ.J) := if h : ∃ e, (B.sets j e).isSome then some h.choose else none
def kept (l : Fin ρ.T) (j : Fin ρ.K) : Option (ρ.Fine × Kept ρ) := O.kept A (B.opened l) B.sd B.es B.p j
def live (j : Fin ρ.K) : Option ρ.Fine := (every fun l => (B.kept l j).map (·.1)).map fun v : Fin ρ.T → ρ.Fine => ∑ l, v l
def refined (l : Fin ρ.T) : Refined ρ := ⟨B.opened l, B.p, fun j => (B.kept l j).map (·.2)⟩
def ready (mu : Bytes) (x : Pair) (l : Fin ρ.T) : Fin ρ.K → Option (Ready ρ) := O.ready x ⟨B.refined l, mu, B.live⟩ B.p' B.sd'
def asked : Asked ρ := ⟨gid, pk, F, B.list, B.S, B.sd, B.sd', B.es, B.live⟩
theorem lows : O.lows gid B.list B.sd = some B.p := every_eq_some.2 (funext fun l => by rw [if_pos (by rfl)]; exact B.hp l)
theorem highs : O.highs gid B.list B.sd' = some B.p' := every_eq_some.2 (funext fun l => by rw [if_pos (by rfl)]; exact B.hp' l)
theorem low_pads : (every fun l => (O.C (.low gid l (B.sd l))).2) = some B.p := every_eq_some.2 (funext B.hp)
theorem high_pads : (every fun l => (O.C (.high gid l (B.sd' l))).2) = some B.p' := every_eq_some.2 (funext B.hp')
theorem placed (sds' es live j) : O.placed ⟨gid, pk, F, B.list, B.S, B.sd, sds', es, live⟩ j = some (B.lo j, O.C (.order B.vw B.sd j)) := by
  rw [Ora.placed, B.low_pads]; rfl
theorem index_sum (j) : B.S j - ∑ l, pad (B.p l j) (B.p' l j).1 = ∑ l, index (image A (B.Y l j)) := by
  simp only [S, Finset.sum_apply, sent, sum_add_distrib, add_sub_cancel_right]
theorem low_sum (j) : B.lo j = ∑ l, low (index (image A (B.Y l j))) := by
  simp only [lo, S, Finset.sum_apply, sent, Row.low_sum, low_add, low_pad, sum_add_distrib, add_sub_cancel_right]
theorem kept_eq {l j v} : B.kept l j = some v ↔ ∃ e s r, B.es j = some e ∧ B.sets j e = some s ∧
    D.finer A (B.Y l j) s.2 (O.C (.draw (B.tk l) 1 j)) = some r ∧ v = (steps s.2 r + (B.p' l j).2, ⟨s.1, s.2, (B.Y l j).1, (B.Y l j).2 + r⟩) := by
  simp only [kept, Ora.kept, Option.bind_eq_some_iff, Option.some.injEq, eq_comm (b := v)]
  exact ⟨fun ⟨e, a, I, b, r, c⟩ => ⟨e, I, r, a, b, c⟩, fun ⟨e, I, r, a, b, c⟩ => ⟨e, a, I, b, r, c⟩⟩
/-- The attempt j was kept by all, on the index e with the image and set s, and with the refinements r. -/
def Lives (j : Fin ρ.K) (e : Fin ρ.J) (s : Vec 6 Fq × ρ.Places) (r : Fin ρ.T → Vec 6 ℤ) : Prop :=
  B.es j = some e ∧ B.sets j e = some s ∧ ∀ l, D.finer A (B.Y l j) s.2 (O.C (.draw (B.tk l) 1 j)) = some (r l)
/-- The vector a and the pick that all compute. -/
def pos (j : Fin ρ.K) (s : Vec 6 Fq × ρ.Places) (r : Fin ρ.T → Vec 6 ℤ) : Vec 6 ℤ := position s.1 s.2 (∑ l, index (image A (B.Y l j))) (∑ l, steps s.2 (r l))
def choice (mu : Bytes) (j : Fin ρ.K) (s : Vec 6 Fq × ρ.Places) (r : Fin ρ.T → Vec 6 ℤ) : Option (Fin ρ.G) :=
  pick (O.chs mu s.2 (B.pos j s r)) (ρ.rate pk s.2 (B.pos j s r) (O.chs mu s.2 (B.pos j s r))) (O.C (.rank B.vw B.sd' j))
variable {B} {j : Fin ρ.K} {e : Fin ρ.J} {s : Vec 6 Fq × ρ.Places} {r : Fin ρ.T → Vec 6 ℤ}
theorem Lives.kept (h : B.Lives j e s r) (l) : B.kept l j = some (steps s.2 (r l) + (B.p' l j).2, ⟨s.1, s.2, (B.Y l j).1, (B.Y l j).2 + r l⟩) :=
  B.kept_eq.2 ⟨e, s, r l, h.1, h.2.1, h.2.2 l, rfl⟩
theorem Lives.live (h : B.Lives j e s r) : B.live j = some (∑ l, (steps s.2 (r l) + (B.p' l j).2)) := by
  rw [Begun.live, every_eq_some.2 (funext fun l => by rw [h.kept l]; rfl)]; rfl
theorem Lives.ready (h : B.Lives j e s r) (mu x l) : B.ready mu x l j = (B.choice mu j s r).bind fun n =>
    let w := candidate s.2 (B.pos j s r) n; let c := O.ch mu w - ρ.fixed; let y := ((B.Y l j).1, (B.Y l j).2 + r l)
    if ρ.admits s.2 c ∧ D.accept (theta s.2 c (real x) y) (O.C (.draw (B.tk l) 2 j)) then some ⟨s.2, y, mu ++ w1Encode w, c⟩ else none := by
  simp only [Begun.ready, Ora.ready, refined, h.live, h.kept, Option.map_some, Option.bind_some, opened, B.index_sum, sum_add_distrib,
    add_sub_cancel_right, committed, picked, Option.bind_map]
  exact congrArg (Option.bind _) (funext fun n => ite_bind _)
theorem Lives.aimed (h : B.Lives j e s r) (mu) : O.aimed B.asked mu j =
    (B.choice mu j s r).bind fun n => some (ρ.off pk F e (beta (B.lo j)), candidate s.2 (B.pos j s r) n) := by
  simp only [Ora.aimed, asked, B.placed, h.1, show offer (ρ.offsets pk F) (B.lo j) (O.C (.order B.vw B.sd j)) e = some s from h.2.1, h.live,
    Option.bind_some, B.low_pads, B.high_pads, B.index_sum, sum_add_distrib, add_sub_cancel_right]
  rfl
theorem lives_of_ready {mu x l v} (h : B.ready mu x l j = some v) : ∃ e s r, B.Lives j e s r := by
  obtain ⟨S', h, -⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u, h, -⟩ := Option.map_eq_some_iff.1 (show B.live j = some S' from h)
  have k (l) : ∃ v, B.kept l j = some v := (Option.map_eq_some_iff.1 (congrFun (every_eq_some.1 h) l)).imp fun _ h => h.1
  obtain ⟨e, I, -, a, b, -⟩ := B.kept_eq.1 (k l).choose_spec
  have f (l) : ∃ r, D.finer A (B.Y l j) I.2 (O.C (.draw (B.tk l) 1 j)) = some r := by
    obtain ⟨e', I', r, a', b', c, -⟩ := B.kept_eq.1 (k l).choose_spec
    cases a.symm.trans a'; cases b.symm.trans b'; exact ⟨r, c⟩
  exact ⟨e, I, fun l => (f l).choose, a, b, fun l => (f l).choose_spec⟩
end Begun
theorem begun_of (pk F) {tk : Fin ρ.T → Dig} {c : Fin ρ.T → Dig × Dig × (Fin ρ.K → ρ.Index)}
    (h : ∀ l, (O.commit l A gid (tk l)).map (·.1) = some (c l)) :
    ∃ B : Begun O A gid pk F, (∀ l, O.commit l A gid (tk l) = some (c l, B.committed l)) ∧ c = fun l => ((B.list l).1, (B.list l).2, B.sent l) := by
  simp only [Ora.commit, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq] at h
  choose _ h e using h
  choose Y hY p hp p' hp' e' using h
  obtain rfl : c = _ := funext fun l => (e l).symm.trans (congrArg (·.1) (e' l).symm)
  refine ⟨⟨tk, Y, p, p', fun l => congrFun (every_eq_some.1 (hY l)), hp, hp'⟩, fun l => ?_, rfl⟩
  simp only [Ora.commit, hY, hp, hp', Option.bind_some]; rfl

variable {i : Fin ρ.T} {a : Rho × Mat} {x : Fin ρ.T → Pair} {y : Pair} {ω : ℕ} {t : Vec 6 Fq} {msg : Bytes} {o : Option Forgery}
  {S S' : Fin ρ.T → State ρ}
theorem Crewed.same (hO : O.free = O) {m : Move ρ} {v} {r : Fin ρ.T → m.Reply D × State ρ} (c : Crewed O i a y (Wit.round D i a x m) S v S')
    (k : ∀ l, Is O.rel (answer D l a (update x i y l) m (S l)) (r l)) : v = (fun l => (r l).1) ∧ S' = fun l => (r l).2 :=
  have h l := (k l).eq _ (hO ▸ c.round l)
  ⟨funext fun l => congrArg (·.1) (h l), funext fun l => congrArg (·.2) (h l)⟩
/-- The coordinator's test, and what it then gives out. -/
def given (O : Ora D) (ω : ℕ) (k : PK) (msg : Bytes) (w : Vec 6 (ZMod 16)) (z : Vec 5 ℤ) : Option Forgery :=
  let mu := O.mu k msg; let σ := combine k (O.ct mu w) (O.ch mu w) w z
  if size z < 524288 - 196 ∧ (∀ p, useHint (σ.h p) (reached k (O.ch mu w) z p) = w p) ∧ weight σ.h ≤ ω then some (msg, σ) else none
/-- How a session can end. -/
theorem session_ends (hO : O.free = O) (c : Crewed O i a y (session D i ω a x t gid F msg).run (fun _ => keyed t gid) o S') :
    let X := update x i y; let mu := O.mu (.of a t) msg
    (o = none ∧ (∀ l f r, (S' l).sessions ≠ [.flagged f r]) ∧
      ((∃ l tk, O.commit l a.2 gid tk = none) ∨ ¬ (ρ.K ≤ ρ.Qa ∧ (Books.empty : Books ρ).Holds ρ.ns))) ∨
    ∃ B : Begun O a.2 gid (a, t) F, (∀ l f r, (S' l).sessions = [.flagged f r] → r = B.ready mu (X l) l) ∧
      ((o = none ∧ ¬ ((∃ j, ∀ l, (B.ready mu (X l) l j).isSome) ∧ 0 < ρ.Q ∧ 0 < ρ.ns)) ∨ ∃ j e s r n, B.Lives j e s r ∧ B.choice mu j s r = some n ∧
        let w := candidate s.2 (B.pos j s r) n
        ((S' i).key = some t ∧ (S' i).approved = [msg] ∧ (S' i).books.res = 1 ∧ mu ++ w1Encode w ∈ (S' i).flagged) ∧
        o = given O ω (.of a t) msg w (ρ.off (a, t) F e (beta (B.lo j)) + ∑ l, ((B.Y l j).1 + scale (O.ch mu w - ρ.fixed) (whole (X l)).1))) := by
  intro X mu
  obtain ⟨v, T, c₁, c⟩ := Crewed.all c
  choose _ tk _ e using fun l => can_answer_commit (gid := gid) rfl (hO ▸ c₁.round l)
  obtain rfl : v = _ := funext fun l => congrArg (·.1) (e l)
  obtain rfl : T = _ := funext fun l => congrArg (·.2) (e l)
  rcases c with ⟨⟨l, h⟩, rfl, rfl⟩ | ⟨u, hu, c⟩
  · refine .inl ⟨rfl, fun l f r => ?_, .inl ⟨l, tk l, by simpa using h⟩⟩
    cases O.commit l a.2 gid (tk l) <;> simp
  obtain ⟨B, hB, rfl⟩ := begun_of (a, t) F hu
  simp only [hB, Option.map_some, Option.toList_some, List.nil_append] at c
  clear c₁ e hu
  have pass {α : Type} {w : Fin ρ.T → α} {p : Prop} {P : (Fin ρ.T → α) → Prop}
      (h : ((∃ l, some (w l) = none) ∧ p) ∨ ∃ u, (∀ l, some (w l) = some (u l)) ∧ P u) : P w := by
    obtain ⟨u, e, h⟩ := h.resolve_left fun ⟨⟨_, h⟩, _⟩ => nomatch h
    exact (funext fun l => Option.some.inj (e l) : w = u) ▸ h
  -- Open
  obtain ⟨v, T, c₂, c⟩ := Crewed.all c
  by_cases room : ρ.K ≤ ρ.Qa ∧ (Books.empty : Books ρ).Holds ρ.ns
  swap
  · obtain ⟨rfl, rfl⟩ := c₂.same hO (r := fun l => (none, ⟨some t, some gid, [.gone], Books.empty.closed ∅, [], []⟩)) fun l =>
      (is_open O l a _ rfl rfl (u := B.committed l) rfl F B.list B.S).congr (by
        rw [if_neg fun h => room ⟨(zero_add ρ.K).ge.trans h.2.1, h.2.2⟩]; rfl)
    obtain ⟨-, rfl, rfl⟩ := c.resolve_right fun ⟨_, h, _⟩ => nomatch h i
    exact .inl ⟨rfl, fun l f r => by simp, .inr room⟩
  let b : Books ρ := (Books.empty.opened ρ.ns).drawn ρ.K
  obtain ⟨rfl, rfl⟩ := c₂.same hO (r := fun l => (some (B.sd l), ⟨some t, some gid, [.opened (B.opened l)], b, [], []⟩)) fun l =>
    (is_open O l a _ rfl rfl (u := B.committed l) rfl F B.list B.S).congr (by rw [if_pos ⟨rfl, (zero_add ρ.K).le.trans room.1, room.2⟩]; rfl)
  -- Refine
  replace c := (pass c).read (.each fun j => (Reads.placed _ j).congr (B.placed _ _ _ j))
  obtain ⟨v, T, c₃, c⟩ := Crewed.all c
  obtain ⟨rfl, rfl⟩ := c₃.same hO (r := fun l => (some fun j => (B.kept l j).map (·.1), ⟨some t, some gid, [.refined (B.refined l)], b, [], []⟩))
    fun l => (is_answer_refine O l a _ rfl (u := B.opened l) rfl B.sd B.es).congr (by
      rw [Ora.refine, show (B.opened l).list = B.list from rfl, B.lows]; rfl)
  -- Reveal
  replace c := pass c
  obtain ⟨v, T, c₄, c⟩ := Crewed.all c
  obtain ⟨rfl, rfl⟩ := c₄.same hO (r := fun l => (some (B.sd' l), ⟨some t, some gid, [.revealed ⟨B.refined l, mu, B.live⟩], b, [msg], []⟩))
    fun l => (is_reveal O l a _ rfl (u := B.refined l) rfl msg B.live).congr (by
      rw [if_pos fun j h => by simpa [Begun.refined] using (isSome_every.1 (Option.isSome_map.symm.trans h) l :)]; rfl)
  -- Sign
  replace c := pass c
  obtain ⟨v, T, c₅, c⟩ := Crewed.all c
  let fl l := (List.ofFn (B.ready mu (X l) l)).filterMap (·.map (·.input)) ++ []
  obtain ⟨rfl, rfl⟩ := c₅.same hO (r := fun l => (some fun j => (B.ready mu (X l) l j).isSome,
      ⟨some t, some gid, [.flagged 0 (B.ready mu (X l) l)], b, [msg], fl l⟩))
    fun l => (is_answer_sign O l a _ rfl (u := ⟨B.refined l, mu, B.live⟩) rfl B.sd').congr (by
      rw [Ora.sign, show (B.refined l).list = B.list from rfl, B.highs]; rfl)
  replace c := pass c
  refine .inr ⟨B, ?_⟩
  rcases c.nbind with ⟨h, rfl, rfl⟩ | ⟨j, h, c⟩
  · exact ⟨fun l f r h => by cases h; rfl, .inl ⟨rfl, fun k => by simp [k.1] at h⟩⟩
  have hj : ∀ l, (B.ready mu (X l) l j).isSome := by
    split_ifs at h with k
    exact Option.some.inj h ▸ k.choose_spec
  obtain ⟨e, s, r, L⟩ := Begun.lives_of_ready (Option.isSome_iff_exists.1 (hj i)).choose_spec
  obtain ⟨n, hn⟩ : ∃ n, B.choice mu j s r = some n := Option.ne_none_iff_exists'.1 fun z => by
    have := hj i; rw [L.ready, z] at this; cases this
  let w := candidate s.2 (B.pos j s r) n
  have hr (l) : B.ready mu (X l) l j = some ⟨s.2, ((B.Y l j).1, (B.Y l j).2 + r l), mu ++ w1Encode w, O.ch mu w - ρ.fixed⟩ := by
    have := hj l
    rw [L.ready, hn, Option.bind_some] at this ⊢
    exact if_pos (by simpa using this)
  -- Respond
  obtain ⟨v, T, c₆, c⟩ := Crewed.all c
  by_cases may : b.MayAnswer (0 + j % ρ.ns)
  swap
  · obtain ⟨rfl, rfl⟩ := c₆.same hO (r := fun l => (none, ⟨some t, some gid, [.gone], b.closed (Ico 0 (0 + ρ.ns)), [msg], fl l⟩)) fun l =>
      (is_respond O l a _ (first := 0) (ready := B.ready mu (X l) l) rfl j).congr (by rw [hr, Option.bind_some, if_neg may]; rfl)
    obtain ⟨-, rfl, rfl⟩ := c.resolve_right fun ⟨_, h, _⟩ => nomatch h i
    exact ⟨fun l f r => by simp, .inl ⟨rfl, fun k => may ⟨k.2.1, by simpa [b, Books.drawn, Books.opened, Books.empty] using Nat.mod_lt _ k.2.2⟩⟩⟩
  obtain ⟨rfl, rfl⟩ := c₆.same hO (r := fun l => (some ((B.Y l j).1 + scale (O.ch mu w - ρ.fixed) (whole (X l)).1),
      ⟨some t, some gid, [.flagged 0 (B.ready mu (X l) l)], b.answered (0 + j % ρ.ns) s.2 (O.ch mu w - ρ.fixed), [msg], fl l⟩)) fun l =>
    (is_respond O l a _ (first := 0) (ready := B.ready mu (X l) l) rfl j).congr (by
      rw [hr, Option.bind_some, if_pos may]; simp only [State.took, Option.elim, X])
  replace c := pass c
  replace c := c.read (Reads.digest _ _)
  replace c := c.read ((Reads.aimed _ _ j).congr ((L.aimed mu).trans (by rw [hn])))
  replace c := Crewed.read (.challengeOf _ _) c
  have last {p : Prop} {v : Forgery} {S} (c : Crewed O i a y (test p >>= fun _ => pure v : OptionT (Crew D) _).run S o S') :
      (∀ d, o = @ite _ p d (some v) none) ∧ S' = S := by
    rcases c.nbind with ⟨h, e, e'⟩ | ⟨_, h, c⟩
    · exact ⟨fun _ => e.trans (if_neg (by simpa using h)).symm, e'⟩
    · exact ⟨fun _ => c.pure.1.trans (if_pos (by simpa using h)).symm, c.pure.2⟩
  obtain ⟨e₁, rfl⟩ := last c
  refine ⟨fun l f r h => by cases h; rfl, .inr ⟨j, e, s, r, n, L, hn, ⟨rfl, rfl, rfl, ?_⟩, by dsimp only [given, mu] at e₁ ⊢; exact e₁ _⟩⟩
  simp only [fl, List.append_nil, List.mem_filterMap, List.mem_ofFn]
  exact ⟨_, ⟨j, rfl⟩, by rw [hr]; rfl⟩
end RimeCapped.Levers.Wit
