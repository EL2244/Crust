import Refine.AllLive.Proof.Game.Clean
import Common.OracleGames.Proof.WholeTop
import Common.Tools.Prog
/-! # The relation between the game on the code and the model's game behind the front -/
noncomputable section
namespace AllLive.Tie
open Classical Function Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive (Row Record Signer Stage State Req Ora Room answer shown merged rows deal encapsulate load commit reveal flag
  respond)
variable {Y : Setup} {α β : Type}

/-! ## The model's host -/
def ekOf (seeds : Y.r.Party → Dig) : Y.r.Party → Rime.B 1568 := fun i => Y.φ.ek (seeds i)
/-- The dealer draws from bytes that may follow the keys. -/
abbrev Coins (Y : Setup) := (Y.r.Party → Rime.B 1568) → Dig
def ans (seeds : Y.r.Party → Dig) (coins : Coins Y) : (x : Req Y.G) → State Y.G → Y.G.Code (x.Rep × State Y.G) :=
  answer (G := Y.G) (ekOf seeds) (fun ek => deal (dealt Y.φ Y.r (coins ek)) (encapsulate (dealt Y.φ Y.r (coins ek)) ek) ek)
    fun d i => load d.record i (seeds i)
abbrev Kept (Y : Setup) := (Y.r.Party → Dig) × Coins Y × State Y.G
def mhost : (y : Ora Y.r Y.φ.kem ⊕ Req Y.G) → Kept Y → Y.G.Code (AllLive.Reply Y.G y × Kept Y)
  | .inl z, s => (·, s) <$> call z
  | .inr x, s => (fun y => (y.1, s.1, s.2.1, y.2)) <$> ans s.1 s.2.1 x s.2.2
/-- The law of a program of the front under the model's host, on the tables g. -/
def below (g : Y.Tables) (p : Below Y α) (k : Kept Y) : PMF (α × Kept Y) := Common.fixed g (p.serve mhost k)
theorem below_ask (g : Y.Tables) (x : Req Y.G) (f : x.Rep → α) (k : Kept Y) :
    below g (f <$> ask x) k = (Common.fixed g (ans k.1 k.2.1 x k.2.2)).map fun y => (f y.1, k.1, k.2.1, y.2) := by
  show Common.fixed g (Prog.bind (mhost (.inr x) k) fun r => .ret (f r.1, r.2)) = _
  rw [fixed_bind', mhost, Hop.fixed_map, PMF.bind_map]
  rfl

theorem fixed_pure (g : Y.Tables) (a : α) : Common.fixed g (pure a : Y.G.Code α) = PMF.pure a := rfl
theorem unread (a : α) : (unif Seed).map (fun _ => a) = PMF.pure a := PMF.map_const _ _

theorem below_then (g : Y.Tables) (x : Req Y.G) (f : x.Rep → Below Y α) (seeds coins) (m : State Y.G) :
    below g (ask x >>= f) (seeds, coins, m) = (Common.fixed g (ans seeds coins x m)).bind fun y => below g (f y.1) (seeds, coins, y.2) := by
  show Common.fixed g (Prog.bind (mhost (.inr x) _) fun r => (f r.1).serve mhost r.2) = _
  rw [fixed_bind', mhost, Hop.fixed_map, PMF.bind_map]
  rfl
theorem below_look (g : Y.Tables) (x) (f : x.Ans → α) (k : Kept Y) : below g (f <$> look (Y := Y) x) k = PMF.pure (f (g (.inr x)), k) := rfl
theorem below_bind (g : Y.Tables) (p : Below Y α) (f : α → Below Y β) (k : Kept Y) :
    below g (p.bind f) k = (below g p k).bind fun r => below g (f r.1) r.2 := by
  rw [below, Prog.serve_bind, fixed_bind']; rfl
theorem below_each (g : Y.Tables) (k : Kept Y) : ∀ (n : ℕ) (p : Fin n → Below Y α) (v : Fin n → α),
    (∀ i, below g (p i) k = PMF.pure (v i, k)) → below g (Common.each n p) k = PMF.pure (v, k)
  | 0, _, _, _ => congrArg (fun u => PMF.pure (u, k)) (Subsingleton.elim _ _)
  | n + 1, p, v, h => by
    show below g (Prog.bind _ fun a => Prog.bind _ _) k = _
    rw [below_bind, h 0, PMF.pure_bind, below_bind, below_each g k n _ (fun i => v i.succ) fun i => h i.succ, PMF.pure_bind]
    exact congrArg (fun u => PMF.pure (u, k)) (Fin.cons_self_tail v)

/-! ## The relation -/
section
variable {r : Row} (R : Links r)
def HeldIs (a : Signer r) : Held → Mark r → Stage r → Prop
  | .committed c, .committed cm, .committed m => R.committed c a m ∧ cm = m.cm
  | .revealed v, .revealed cms, .revealed c e => R.revealed v a (c, e) ∧ cms = e.cms
  | .flagged f, .flagged, .flagged m => R.flagged f a m
  | .spent, .spent, _ => True
  | _, _, _ => False
/-- The signer holds the name that the front noted. -/
def Named (gid : Option (Dig × (r.Party → Rime.Key))) (a : Signer r) : Prop := ∃ ds, gid = some (a.g.gid, ds)
def Entry (gid : Option (Dig × (r.Party → Rime.Key))) :
    Option (r.Party × party.Signer × Held) → Option (r.Party × Mark r) → Option (Signer r × Stage r) → Prop
  | none, none, none => True
  | some u, some k, some w => R.signer u.2.1 w.1 ∧ w.1.i = u.1 ∧ k.1 = u.1 ∧ Named gid w.1 ∧ HeldIs R w.1 u.2.2 k.2 w.2
  | _, _, _ => False
variable {R} {gid} {u : Option (r.Party × party.Signer × Held)} {k : Option (r.Party × Mark r)} {w : Option (Signer r × Stage r)}
  (h : Entry R gid u k w)
include h
theorem Entry.committed : (∃ x c a m, u = some (a.i, x, .committed c) ∧ k = some (a.i, .committed m.cm) ∧
    w = some (a, .committed m) ∧ R.signer x a ∧ Named gid a ∧ R.committed c a m) ∨
    (∀ i x c, u ≠ some (i, x, .committed c)) ∧ ∀ i m, k ≠ some (i, .committed m) := by
  rcases u with _ | ⟨i, x, _ | _ | _ | _⟩ <;> rcases k with _ | ⟨j, _ | _ | _ | _⟩ <;> rcases w with _ | ⟨a, _ | _ | _ | _⟩ <;>
    first | exact h.elim | exact h.2.2.2.2.elim | (refine .inr ⟨?_, ?_⟩ <;> simp; done) | skip
  obtain ⟨h1, rfl, rfl, h2, h3, rfl⟩ := h
  exact .inl ⟨_, _, _, _, rfl, rfl, rfl, h1, h2, h3⟩
theorem Entry.revealed : (∃ x v a c e, u = some (a.i, x, .revealed v) ∧ k = some (a.i, .revealed e.cms) ∧
    w = some (a, .revealed c e) ∧ R.signer x a ∧ Named gid a ∧ R.revealed v a (c, e)) ∨
    (∀ i x v, u ≠ some (i, x, .revealed v)) ∧ ∀ i m, k ≠ some (i, .revealed m) := by
  rcases u with _ | ⟨i, x, _ | _ | _ | _⟩ <;> rcases k with _ | ⟨j, _ | _ | _ | _⟩ <;> rcases w with _ | ⟨a, _ | _ | _ | _⟩ <;>
    first | exact h.elim | exact h.2.2.2.2.elim | (refine .inr ⟨?_, ?_⟩ <;> simp; done) | skip
  obtain ⟨h1, rfl, rfl, h2, h3, rfl⟩ := h
  exact .inl ⟨_, _, _, _, _, rfl, rfl, rfl, h1, h2, h3⟩
theorem Entry.flagged : (∃ x f a m, u = some (a.i, x, .flagged f) ∧ k = some (a.i, .flagged) ∧
    w = some (a, .flagged m) ∧ R.signer x a ∧ Named gid a ∧ R.flagged f a m) ∨
    (∀ i x f, u ≠ some (i, x, .flagged f)) ∧ ∀ i, k ≠ some (i, .flagged) := by
  rcases u with _ | ⟨i, x, _ | _ | _ | _⟩ <;> rcases k with _ | ⟨j, _ | _ | _ | _⟩ <;> rcases w with _ | ⟨a, _ | _ | _ | _⟩ <;>
    first | exact h.elim | exact h.2.2.2.2.elim | (refine .inr ⟨?_, ?_⟩ <;> simp; done) | skip
  obtain ⟨h1, rfl, rfl, h2, h3⟩ := h
  exact .inl ⟨_, _, _, _, rfl, rfl, rfl, h1, h2, h3⟩
end
theorem set_other (l : List α) (n : ℕ) (x : α) : ∀ k ≠ n, (l.set n x)[k]? = l[k]? := fun _ h => List.getElem?_set_ne h.symm
theorem set_here {l : List α} {n : ℕ} {y : α} (h : l[n]? = some y) (x : α) : (l.set n x)[n]? = some x :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1

structure Sim (g : Y.Tables) (R : Links Y.r) (s : Play Y) (t : Notes Y.r) (m : State Y.G) : Prop where
  sound : s.broke = false
  asked : s.asked = t.asked
  early : s.asked = false → m.asked = false ∧ s.record = none
  bound : s.bound = m.bound
  noted : t.bound = s.bound.map (·.1)
  dealt : Option.Rel (fun b d => bytes b.val = recordBytes Y.r d.record ∧ Fits d.record.toHead) s.record m.dealt
  title : t.dealt = m.dealt.map fun d => (g (.inr (.group d.record)), d.record.digests)
  signers : ∀ i, Option.Rel (fun x a => R.signer x a ∧ a.i = i ∧ Named t.dealt a) (s.signers i) (m.signers i)
  loaded : ∀ i, t.loaded i = (s.signers i).isSome
  length : s.states.length = m.states.length
  marks : t.states.length = s.states.length
  states : ∀ n : ℕ, Entry R t.dealt s.states[n]? t.states[n]? m.states[n]?
/-- The relation after a move that touches state n alone. -/
theorem Sim.at {g} {R : Links Y.r} {s t m} (h : Sim g R s t m) (n : ℕ) {l k l' bound} (e : l.length = l'.length) (e' : k.length = l.length)
    (h1 : ∀ j ≠ n, l[j]? = s.states[j]?) (h2 : ∀ j ≠ n, k[j]? = t.states[j]?) (h3 : ∀ j ≠ n, l'[j]? = m.states[j]?)
    (here : Entry R t.dealt l[n]? k[n]? l'[n]?) :
    Sim g R { s with states := l, bound := bound } { t with states := k, bound := bound.map (·.1) } { m with states := l', bound := bound } :=
  ⟨h.sound, h.asked, h.early, rfl, rfl, h.dealt, h.title, h.signers, h.loaded, e, e', fun j => by
    by_cases c : j = n
    · exact c ▸ here
    · show Entry R t.dealt l[j]? k[j]? l'[j]?
      rw [h1 j c, h2 j c, h3 j c]; exact h.states j⟩
/-- The same if the bindings stay. -/
theorem Sim.keep {g} {R : Links Y.r} {s t m} (h : Sim g R s t m) (n : ℕ) {l k l'} (e : l.length = l'.length) (e' : k.length = l.length)
    (h1 : ∀ j ≠ n, l[j]? = s.states[j]?) (h2 : ∀ j ≠ n, k[j]? = t.states[j]?) (h3 : ∀ j ≠ n, l'[j]? = m.states[j]?)
    (here : Entry R t.dealt l[n]? k[n]? l'[n]?) :
    Sim g R { s with states := l } { t with states := k } { m with states := l' } := by
  have := h.at n (bound := s.bound) e e' h1 h2 h3 here
  rwa [← h.noted, show ({ m with states := l', bound := s.bound } : State Y.G) = { m with states := l' } by rw [h.bound]] at this
/-- A step on state n leaves the holder u, the mark k and the stage w. -/
theorem Sim.step {g} {R : Links Y.r} {s t m} (h : Sim g R s t m) {n : ℕ} {x a u₀ k₀ w₀} (e1 : s.states[n]? = some (a.i, x, u₀))
    (e2 : t.states[n]? = some (a.i, k₀)) (e3 : m.states[n]? = some (a, w₀)) (hx : R.signer x a) (ha : Named t.dealt a) {u k w}
    (here : HeldIs R a u k w) : Sim g R { s with states := s.states.set n (a.i, x, u) } (t.mark n a.i k)
      { m with states := m.states.set n (a, w) } :=
  h.keep n (by simp [h.length]) (by simp [h.marks]) (set_other _ n _) (set_other _ n _) (set_other _ n _)
    (by rw [set_here e1, set_here e2, set_here e3]; exact ⟨hx, rfl, rfl, ha, here⟩)
/-- The front drops state n, and the model keeps it. -/
theorem Sim.drop {g} {R : Links Y.r} {s t m} (h : Sim g R s t m) {n : ℕ} {x a u₀ k₀ w₀} (e1 : s.states[n]? = some (a.i, x, u₀))
    (e2 : t.states[n]? = some (a.i, k₀)) (e3 : m.states[n]? = some (a, w₀)) (hx : R.signer x a) (ha : Named t.dealt a) :
    Sim g R { s with states := s.states.set n (a.i, x, .spent) } (t.mark n a.i .spent) m :=
  h.keep n (l' := m.states) (by simp [h.length]) (by simp [h.marks]) (set_other _ n _) (set_other _ n _) (fun _ _ => rfl)
    (by rw [set_here e1, set_here e2, e3]; exact ⟨hx, rfl, rfl, ha, trivial⟩)

/-- On the same fresh bytes the code and the model behind the front give the same reply to the move, and stay related. -/
def Follows [all_live.Ext] (R : Links Y.r) (g : Y.Tables) (seeds : Y.r.Party → Dig) (raw : Dig) (coins : Coins Y)
    (y : Move Y) : Prop :=
  ∀ s t m, Sim g R s t m → ∃ b : Seed → Said × Notes Y.r × State Y.G,
    below g (front (shown (G := Y.G) (ekOf seeds)) (.inr y) t) (seeds, coins, m) =
      (unif Seed).map (fun f => (((b f).1, (b f).2.1), seeds, coins, (b f).2.2)) ∧
    ∀ f, ∃ s', serve seeds raw f y s = ok ((b f).1, s') ∧ Sim g R s' (b f).2.1 (b f).2.2
theorem follows_of [all_live.Ext] {R : Links Y.r} {g : Y.Tables} {seeds raw coins} {y : Move Y}
    (h : ∀ s t m, Sim g R s t m → ∃ said s' t' m',
      below g (front (shown (G := Y.G) (ekOf seeds)) (.inr y) t) (seeds, coins, m) = PMF.pure ((said, t'), seeds, coins, m') ∧
      (∀ f, serve seeds raw f y s = ok (said, s')) ∧ Sim g R s' t' m') : Follows R g seeds raw coins y := fun s t m hs => by
  obtain ⟨said, s', t', m', e1, e2, e3⟩ := h s t m hs
  exact ⟨fun _ => (said, t', m'), e1.trans (unread _).symm, fun f => ⟨s', e2 f, e3⟩⟩
end AllLive.Tie
