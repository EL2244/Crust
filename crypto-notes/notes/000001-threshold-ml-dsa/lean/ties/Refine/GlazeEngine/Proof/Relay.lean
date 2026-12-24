import Refine.GlazeEngine.Statement.Whole
import Refine.MoulinUnaided.Proof.HonestNet
/-! # The drivers follow the honest network of the text -/
noncomputable section
namespace Refine.GlazeEngine.Relay
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request

theorem bound {ε α β} {x : Except ε α} {f : α → Except ε β} {b} (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x
  · cases h
  · exact ⟨_, rfl, h⟩
theorem ran {α β} {x : Result α} {f : α → Result β} {b} (h : x >>= f = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x
  · exact ⟨_, rfl, by simpa using h⟩
  all_goals simp at h
theorem meets {α} {x : Result α} {Q a} (h : x ⦃ Q ⦄) (e : x = ok a) : Q a := (spec_ok _).1 (e ▸ h)
theorem ran_all {α β} {f : α → Result β} : ∀ {l : List α} {r}, l.mapM f = ok r → r.map ok = l.map f
  | [], _, h => by cases ok_injective h; rfl
  | a :: l, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, e, h⟩ := ran h
    obtain ⟨r, e', h⟩ := ran h
    cases ok_injective h
    rw [List.map_cons, List.map_cons, e, ran_all e']
theorem some_all {α β} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r → r.map some = l.map f
  | [], _, h => by cases h; rfl
  | a :: l, _, h => by
    simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, e, r, e', rfl⟩ := h
    rw [List.map_cons, List.map_cons, e, some_all e']
theorem same_at {α β γ} {f : α → γ} {g : β → γ} {l r} (h : List.map f l = List.map g r) :
    l.length = r.length ∧ ∀ i (a : i < l.length) (b : i < r.length), f l[i] = g r[i] :=
  ⟨by simpa using congrArg List.length h, fun i a _ => by
    have := List.getElem_of_eq h (i := i) (by simpa using a); rwa [List.getElem_map, List.getElem_map] at this⟩

/-- A relay that ends gives the same result on each count of rounds that suffices. -/
theorem fuel {σ A B : Type} {O} {S : ℕ → Session σ A B} {T x} : ∀ n n' ps ys c, relayAll O S T n ps ys c = .ok x →
    relayAll O S T n' ps ys c = .ok x ∨ relayAll O S T n' ps ys c = .error .OutOfTurn
  | _, 0, _, _, _, _ => .inr rfl
  | 0, _, _, _, _, h => nomatch h
  | n + 1, n' + 1, ps, ys, c, h => by
    rw [relayAll] at h ⊢
    obtain ⟨c', e, h⟩ := bound h
    obtain ⟨t, e', h⟩ := bound h
    simp only [e, e', Run.ok_bind'] at h ⊢
    split at h
    · exact .inl h
    · split at h
      · cases h
      · exact fuel _ _ _ _ _ h
theorem unguarded {σ A B : Type} (S : Session σ A B) {ready : Prop} (h : ready) : S.guarded ready = S := by
  have (ch : Chan) : check .Task (ch.party → ready) = .ok () := if_pos fun _ => h
  simp only [Session.guarded, this]; rfl

/-! ## Each round is read by all -/
/-- Among m signers, each step keeps the parties, and ends the session or opens a round that all read. -/
def Even {σ A B : Type} (m : ℕ) (S : Session σ A B) : Prop := ∀ ch s l nx ch' s', S.step ch s l = .ok (nx, ch', s') →
  ch' = ch ∧ (nx = .done ∨ ∃ r, nx = .round r ∧ (ch.parties.signers.length = m → readers r.fields = .all))
theorem reads {fs : List Field} (h : ∀ f ∈ fs, f.dst ≠ .new) : readers fs = .all := if_neg fun c => by
  cases fs with
  | nil => exact c.1 rfl
  | cons f _ => exact h f (by simp) (c.2 f (by simp))
theorem even {ε ω H O m} {E : Engine ε ω} {run} (dst : ∀ s, ∀ f ∈ E.fields s m, f.dst ≠ .new) : Even m (pooling H O E run) := fun ch s l nx ch' s' h => by
  have final {s : Pooling ε ω} {r k w} (h : s.final O E ch l r k w = .ok (nx, ch', s')) :
      ch' = ch ∧ (nx = .done ∨ ∃ r, nx = .round r ∧ (ch.parties.signers.length = m → readers r.fields = .all)) := by
    obtain ⟨⟨p, c, z⟩, e, h⟩ := bound h
    cases h
    refine ⟨rfl, .inr ⟨_, rfl, fun len => ?_⟩⟩
    have all : readers (Prep.checkFields E ch.parties.signers.length r) = .all := by
      rw [len]
      rcases r with _ | _ | _ | _ | _ <;> first | exact reads (dst _) | exact reads (by simp [Prep.checkFields, tossing', echo, plain])
    unfold Prep.finalCheck at e
    dsimp only at e
    repeat' first | (obtain ⟨_, -, e⟩ := bound e) | split_ifs at e
    all_goals cases e; exact all
  have proceed {s : Pooling ε ω} {x} (h : s.proceed O E ch l x = .ok (nx, ch', s')) :
      ch' = ch ∧ (nx = .done ∨ ∃ r, nx = .round r ∧ (ch.parties.signers.length = m → readers r.fields = .all)) := by
    cases x with
    | round => cases h; exact ⟨rfl, .inr ⟨_, rfl, fun _ => reads (by simp [Prep.opening, Field.values])⟩⟩
    | done => obtain ⟨_, -, h⟩ := bound h; exact final h
  have opens (before : List Field) (hb : ∀ f ∈ before, f.dst ≠ .new) e d (len : ch.parties.signers.length = m) :
      readers (withFirst (before ++ E.fields e ch.parties.signers.length) d).fields = .all :=
    reads fun f hf => (List.mem_append.1 hf).elim (hb f) (dst e f <| len ▸ ·)
  replace h : s.step O E run ch l = _ := h
  unfold Pooling.step at h
  dsimp only at h
  split at h
  iterate 3
    split_ifs at h <;> (repeat obtain ⟨_, -, h⟩ := bound h) <;> cases h <;>
      exact ⟨rfl, .inr ⟨_, rfl, opens _ (by simp [commitments, tossing', plain]) _ _⟩⟩
  · obtain ⟨_, -, h⟩ := bound h; exact proceed h
  · exact proceed h
  · split_ifs at h
    · cases h; exact ⟨rfl, .inl rfl⟩
    · exact final h
  · cases h

/-! ## The rounds -/
variable {σ : Type} {m : ℕ}
/-- The coordinator has an open round among m signers, which all read. -/
def Open (m : ℕ) (C : Coordinator σ) : Prop := C.last = false ∧ ∃ g ∈ C.gather, g.parties.new = 0 ∧ g.parties.signers.length = m ∧
  readers g.fields = .all
theorem Open.take {C : Coordinator σ} (h : Open m C) (j y) : Open m (C.take j y).2 := by
  obtain ⟨a, g, e, h⟩ := h
  rw [Coordinator.take, show C.gather = some g from e]
  dsimp only
  split
  · rename_i g' e'
    obtain ⟨_, -, e'⟩ := bound e'
    cases e'; exact ⟨a, _, rfl, h⟩
  · exact ⟨a, g, e, h⟩
theorem plain_step {A B} {S : Session σ A B} (even : Even m S) {O p y z} (e : (Party.round O S p y).1 = .ok z) : (∀ u, z ≠ .last u) ∧ ∀ u v, z ≠ .store u v := by
  rcases p with _ | p
  · cases e
  simp only [Party.round] at e
  split at e
  · cases e
  all_goals rename_i f; obtain ⟨_, -, f⟩ := bound f; obtain ⟨-, f | ⟨_, f, -⟩⟩ := even _ _ _ _ _ _ f <;> try cases f
  · cases e; split_ifs <;> exact ⟨nofun, nofun⟩
  · generalize S.atParty _ = a at e; cases a <;> cases e; exact ⟨nofun, nofun⟩

variable [X : glaze_engine.Ext] {E : Type} {I : engine.Engine E} {c : crs.Crs} {S : ℕ → Session σ (Option Glaze.Coins × Given) Bytes}
  {T : Session σ (Option Glaze.Coins × Given) Bytes} {Is : ℕ → pool.Pool E → Chan → σ → List Field → Prop} {Is₀ : pool.Pool E → Chan → σ → List Field → Prop}
  (hc : CoordinatorMeets (·.channel) Is₀ (code I) calls T c (bytes ·.val = ·))
include hc
theorem taken {ys : List (alloc.vec.Vec U8)} {ys' : ℕ → Bytes} : ∀ (L : List Usize) k k' C, CoordinatorIs (·.channel) Is₀ k C → Open m C →
    (∀ j ∈ L, bytes (ys.getD j.val (.new _)).val = ys' j.val) → takeAll I ys L k = ok (some k') →
    ∃ C', (nats L).foldlM (fun (c : Coordinator σ) j => (fun _ => (c.take j (ys' j)).2) <$> (c.take j (ys' j)).1) C = .ok C' ∧
      CoordinatorIs (·.channel) Is₀ k' C' ∧ Open m C'
  | [], k, _, C, h, o, _, e => by cases ok_injective e; exact ⟨C, rfl, h, o⟩
  | j :: L, k, k', C, h, o, e, f => by
    rw [takeAll] at f
    obtain ⟨⟨r, k₁⟩, e₁, f⟩ := ran f
    have hx := meets ((hc k C h).2.1 j _) e₁
    rw [deref_val, e j (by simp)] at hx
    cases r
    swap; · cases ok_injective f
    simp only [nats, List.map_cons, List.foldlM_cons]
    rcases e' : (C.take j.val (ys' j.val)).1 with _ | u <;> rw [e'] at hx
    · exact hx.1.elim
    · exact taken L k₁ k' _ hx.2 (o.take ..) (fun i hi => e i (by simp [hi])) f
theorem follows (evenS : ∀ i < m, Even m (S i)) (evenT : Even m T)
    (hp : ∀ i < m, ∀ p st (y : Slice U8) r, PartyIs (·.channel) (Is i) p st → session.Party.round (code I) p c y = ok r →
      let z := Party.round calls (S i) st (bytes y.val); Ends (StepIs Made) r.1 z.1 ∧ PartyIs (·.channel) (Is i) r.2 z.2) {id coins} :
    ∀ n (ps : List _) (ys : List (alloc.vec.Vec U8)) k st ys' C, ps.length = m → ys.length = m →
    (∀ i (h : i < ps.length), PartyIs (·.channel) (Is i) ps[i] (st i)) → (∀ i (h : i < ys.length), bytes ys[i].val = ys' i) →
    CoordinatorIs (·.channel) Is₀ k C → Open m C → rounds I c n ps ys k = ok (some (id, coins)) →
    ∃ x, relayAll calls S T n st ys' C = .ok (bytes id.val, x) ∧ coins.length = m ∧ ∀ j (h : j < coins.length), ∃ z, x j = .ok (.done z) ∧ Made coins[j] z
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, e => nomatch ok_injective e
  | n + 1, ps, ys, k, st, ys', C, lp, ly, hs, hy, h, o, e => by
    rw [rounds] at e
    obtain ⟨L, eL, e⟩ := ran e
    have hL := meets (hc k C h).1 eL
    obtain ⟨_ | k', ek, e⟩ := ran e
    · cases ok_injective e
    obtain ⟨C', fold, h', last, g, eg, new, len, rd⟩ := taken hc (ys' := ys') L.val k k' C h o (fun j hj => by
      obtain ⟨-, g, eg, new, len, -⟩ := o
      have : j.val ∈ g.owing := by
        have : j.val ∈ C.owing := hL ▸ List.mem_map_of_mem (f := fun x : Usize => x.val) hj
        rwa [Coordinator.owing, show C.gather = some g from eg] at this
      have lt : j.val < ys.length := by simpa [Parties.places, new, len, ly] using Run.in_all (List.mem_of_mem_filter this)
      rw [List.getD_eq_getElem _ _ lt, hy]) ek
    replace eg : C'.gather = some g := eg
    have par : g.parties = C'.ch.parties := by
      unfold CoordinatorIs at h'; rw [eg] at h'; split at h' <;> first | (rename_i a b; cases b; exact h'.2.1) | exact h'.elim | simp_all
    obtain ⟨⟨r, k''⟩, er, e⟩ := ran e
    have hx := meets (hc k' C' h').2.2 er
    rcases r with t | _
    swap; · cases ok_injective e
    rcases eT : (C'.close calls T).1 with _ | U <;> rw [eT] at hx
    · exact hx.1.elim
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hx
    have shape : U.readers = List.range m ∧ (U.done = none → Open m (C'.close calls T).2) := by
      unfold Coordinator.close at eT ⊢
      rw [eg] at eT ⊢
      dsimp only at eT ⊢
      split_ifs at eT ⊢
      all_goals try (simp only [last] at *; contradiction)
      rcases f : T.step _ _ _ with _ | ⟨nx, ch', s'⟩ <;> rw [f] at eT
      · cases eT
      have p : (C'.ch.absorb calls (g.landed (T.handOut C'.ch C'.state g.products))).parties = g.parties := by
        rw [par]; simp only [Chan.absorb]; split <;> rfl
      obtain ⟨rfl, rfl | ⟨r, rfl, rr⟩⟩ := evenT _ _ _ _ _ _ f
      · rcases f' : T.atCoordinator s' with _ | _ <;> simp only [f'] at eT <;> cases eT
        exact ⟨by simp [rd, Parties.places, new, len], nofun⟩
      · cases eT
        exact ⟨by simp [rd, Parties.places, new, len], fun _ => ⟨rfl, _, rfl, p ▸ new, p ▸ len, rr (p ▸ len)⟩⟩
    rw [shape.1] at h1
    have lr : t.readers.val.length = m := by simpa [nats] using congrArg List.length h1
    obtain ⟨next, en, e⟩ := ran e
    obtain ⟨ln, hn⟩ := same_at (ran_all en)
    replace ln : next.length = m := by simp [ln, lp, lr]
    have one i (hi : i < next.length) : let z := Party.round calls (S i) (st i) (U.reply i)
        Ends (StepIs Made) next[i].1 z.1 ∧ PartyIs (·.channel) (Is i) next[i].2 z.2 := by
      have at' : (t.readers.val[i]'(by omega)).val = i := by simpa [nats] using List.getElem_of_eq h1 (i := i) (by simp [nats]; omega)
      obtain ⟨y, ey, er⟩ := ran (hn i hi (by simp; omega)).symm
      simp only [List.getElem_zip] at ey er
      have := hp i (ln ▸ hi) _ _ _ _ (hs i (by omega)) er
      rwa [deref_val, meets (h3 _) ey, at'] at this
    rcases es : next.mapM (passed ·.1) with _ | steps <;> rw [es] at e
    · cases ok_injective e
    obtain ⟨ls, hst⟩ := same_at (some_all es)
    have step i (hi : i < steps.length) : ∃ z, (Party.round calls (S i) (st i) (U.reply i)).1 = .ok z ∧ StepIs Made steps[i] z := by
      have a := (one i (ls ▸ hi)).1; have b := hst i hi (ls ▸ hi)
      generalize (next[i]'(ls ▸ hi)).1 = x at a b
      generalize (Party.round calls (S i) (st i) (U.reply i)).1 = z at a ⊢
      cases x <;> cases b
      cases z; exacts [a.elim, ⟨_, rfl, a⟩]
    rw [relayAll, ← hL, fold]
    simp only [Run.ok_bind', eT]
    rcases d : t.done with _ | pc <;> rcases d' : U.done with _ | b <;> rw [d, d'] at h2 <;> try cases h2
    · rw [d] at e
      have none : (C'.ch.parties.places .all).findSome? (fun j => refusal (Party.round calls (S j) (st j) (U.reply j)).1) = none :=
        List.findSome?_eq_none_iff.2 fun j hj => by
          obtain ⟨z, ez, -⟩ := step j (by simpa [← par, Parties.places, new, len, ls, ln] using hj)
          rw [ez]; rfl
      simp only [none]
      refine follows evenS evenT hp n _ _ _ _ _ _ (by simp [ln]) (by simp [ls, ln]) (fun i hi => by simpa using (one i (by simpa using hi)).2)
        (fun i hi => ?_) h4 (shape.2 d') e
      have hi : i < steps.length := by simpa using hi
      obtain ⟨z, ez, hz⟩ := step i hi
      have := plain_step (evenS i (by omega)) ez
      rw [List.getElem_map, ez]
      generalize steps[i] = x at hz
      cases x <;> cases z <;> first | exact hz.elim | exact hz | rfl | exact absurd rfl (this.1 _) | exact absurd rfl (this.2 _ _)
    · rw [d] at e
      obtain ⟨u, eu, e⟩ := Option.map_eq_some_iff.1 (ok_injective e)
      cases e
      obtain ⟨lu, hu⟩ := same_at (some_all eu)
      refine ⟨_, congrArg (Except.ok <| Prod.mk · _) (Eq.symm ‹_›), by omega, fun j hj => ?_⟩
      obtain ⟨z, ez, hz⟩ := step j (lu ▸ hj)
      have := hu j hj (lu ▸ hj)
      generalize steps[j]'(lu ▸ hj) = x at hz this
      cases x <;> cases this
      cases z <;> first | exact hz.elim | exact ⟨_, ez, hz⟩
end Refine.GlazeEngine.Relay
