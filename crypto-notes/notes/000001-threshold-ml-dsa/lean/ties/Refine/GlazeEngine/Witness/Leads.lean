import Refine.GlazeEngine.Proof.Relay
/-! # Where the honest network of the text ends with coins, the drivers return -/
noncomputable section
namespace Refine.GlazeEngine.Relay
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request

theorem runs_all {α β} {f : α → Result β} {Q : ℕ → β → Prop} : ∀ {l : List α}, (∀ i (h : i < l.length), ∃ r, f l[i] = ok r ∧ Q i r) →
    ∃ rs, l.mapM f = ok rs ∧ rs.length = l.length ∧ ∀ i (h : i < rs.length), Q i rs[i]
  | [], _ => ⟨[], rfl, rfl, nofun⟩
  | a :: l, h => by
    obtain ⟨r, e, q⟩ := h 0 (by simp)
    obtain ⟨rs, e', len, qs⟩ := runs_all (l := l) (Q := fun i => Q (i + 1)) fun i hi => h (i + 1) (by simpa using hi)
    refine ⟨r :: rs, by rw [List.mapM_cons, show f a = _ from e, e', bind_tc_ok, bind_tc_ok]; rfl, by simp [len], fun i hi => ?_⟩
    cases i; exacts [q, qs _ (by simpa using hi)]
theorem all_some {α β} {f : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, (f x).isSome) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    obtain ⟨r, e'⟩ := all_some (l := l) fun x hx => h x (by simp [hx])
    exact ⟨x :: r, by rw [List.mapM_cons, e, e']; rfl⟩
/-- A party whose session is over gives no result. -/
theorem gone {σ A B : Type} {O} {S : ℕ → Session σ A B} {T x j} : ∀ n ps ys c, ps j = none → relayAll O S T n ps ys c = .ok x → x.2 j = .error .OutOfTurn
  | 0, _, _, _, _, h => nomatch h
  | n + 1, ps, ys, c, e, h => by
    rw [relayAll] at h
    obtain ⟨c', -, h⟩ := bound h
    obtain ⟨t, -, h⟩ := bound h
    dsimp only at h
    split at h
    · cases h; simp only [e]; rfl
    · split at h
      · cases h
      · exact gone n _ _ _ (by simp only [e]; rfl) h
theorem done_over {σ A B : Type} {O} {S : Session σ A B} {p y z} (e : (Party.round O S p y).1 = .ok (.done z)) : (Party.round O S p y).2 = none := by
  rcases p with _ | p
  · rfl
  simp only [Party.round] at e ⊢
  split at e <;> try rfl
  all_goals split_ifs at e ⊢ <;> first | rfl | cases e

variable {σ : Type} {m : ℕ} [X : glaze_engine.Ext] {E : Type} {I : engine.Engine E} {c : crs.Crs} {S : ℕ → Session σ (Option Glaze.Coins × Given) Bytes}
  {T : Session σ (Option Glaze.Coins × Given) Bytes} {Is : ℕ → pool.Pool E → Chan → σ → List Field → Prop} {Is₀ : pool.Pool E → Chan → σ → List Field → Prop}
  (hc : CoordinatorMeets (·.channel) Is₀ (code I) calls T c (bytes ·.val = ·))
include hc
theorem takes {ys : List (alloc.vec.Vec U8)} {ys' : ℕ → Bytes} : ∀ (L : List Usize) k C C', CoordinatorIs (·.channel) Is₀ k C → Open m C →
    (∀ j ∈ L, bytes (ys.getD j.val (.new _)).val = ys' j.val) →
    (nats L).foldlM (fun (c : Coordinator σ) j => (fun _ => (c.take j (ys' j)).2) <$> (c.take j (ys' j)).1) C = .ok C' →
    ∃ k', takeAll I ys L k = ok (some k') ∧ CoordinatorIs (·.channel) Is₀ k' C' ∧ Open m C'
  | [], k, C, _, h, o, _, f => by cases f; exact ⟨k, rfl, h, o⟩
  | j :: L, k, C, C', h, o, e, f => by
    obtain ⟨⟨r, k₁⟩, e₁, hx⟩ := spec_imp_exists ((hc k C h).2.1 j (ys.getD j.val (.new _)).deref)
    rw [deref_val, e j (by simp)] at hx
    simp only [nats, List.map_cons, List.foldlM_cons] at f
    rcases e' : (C.take j.val (ys' j.val)).1 with _ | u <;> rw [e'] at hx f
    · cases f
    cases r
    swap; · exact hx.1.elim
    obtain ⟨k', ek, h'⟩ := takes L k₁ _ C' hx.2 (o.take ..) (fun i hi => e i (by simp [hi])) f
    exact ⟨k', by rw [takeAll, e₁, bind_tc_ok]; exact ek, h'⟩
theorem leads (evenS : ∀ i < m, Even m (S i)) (evenT : Even m T)
    (hp : ∀ i < m, ∀ p st (y : Slice U8), PartyIs (·.channel) (Is i) p st → let z := Party.round calls (S i) st (bytes y.val)
      (∀ g, z.1 ≠ .ok (.done (none, g))) → session.Party.round (code I) p c y ⦃ r => Ends (StepIs Made) r.1 z.1 ∧ PartyIs (·.channel) (Is i) r.2 z.2 ⦄)
    {x} (ends : ∀ j < m, ∃ a g, x.2 j = .ok (.done (some a, g))) :
    ∀ n (ps : List _) (ys : List (alloc.vec.Vec U8)) k st ys' C, ps.length = m → ys.length = m →
    (∀ i (h : i < ps.length), PartyIs (·.channel) (Is i) ps[i] (st i)) → (∀ i (h : i < ys.length), bytes ys[i].val = ys' i) →
    CoordinatorIs (·.channel) Is₀ k C → Open m C → relayAll calls S T n st ys' C = .ok x → ∃ y, rounds I c n ps ys k = ok (some y)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, e => nomatch e
  | n + 1, ps, ys, k, st, ys', C, lp, ly, hs, hy, h, o, e => by
    rw [relayAll] at e
    obtain ⟨C', fold, e⟩ := bound e
    obtain ⟨U, eT, e⟩ := bound e
    obtain ⟨L, eL, hL⟩ := spec_imp_exists (hc k C h).1
    obtain ⟨k', ek, h', last, g, eg, new, len, rd⟩ := takes hc (ys := ys) (ys' := ys') L.val k C C' h o (fun j hj => by
      obtain ⟨-, g, eg, new, len, -⟩ := o
      have : j.val ∈ g.owing := by
        have : j.val ∈ C.owing := hL ▸ List.mem_map_of_mem (f := fun x : Usize => x.val) hj
        rwa [Coordinator.owing, show C.gather = some g from eg] at this
      have lt : j.val < ys.length := by simpa [Parties.places, new, len, ly] using Run.in_all (List.mem_of_mem_filter this)
      rw [List.getD_eq_getElem _ _ lt, hy]) (hL ▸ fold)
    replace eg : C'.gather = some g := eg
    have par : g.parties = C'.ch.parties := by
      unfold CoordinatorIs at h'; rw [eg] at h'; split at h' <;> first | (rename_i a b; cases b; exact h'.2.1) | exact h'.elim | simp_all
    obtain ⟨⟨r, k''⟩, er, hx⟩ := spec_imp_exists (hc k' C' h').2.2
    rw [eT] at hx
    rcases r with t | _
    swap; · exact hx.1.elim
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
    let z i := Party.round calls (S i) (st i) (U.reply i)
    have goes : (∀ i < m, (∃ u, (z i).1 = .ok u) ∧ ∀ g, (z i).1 ≠ .ok (.done (none, g))) ∧ (∀ b ∈ U.done, ∀ i < m, ∃ u, (z i).1 = .ok (.done u)) ∧
        (U.done = none → relayAll calls S T n (fun j => (z j).2) (fun j => spoken (z j).1) (C'.close calls T).2 = .ok x) := by
      dsimp only at e
      split at e
      · rename_i b d
        cases e
        refine ⟨fun i hi => ?_, fun _ _ i hi => ?_, by rw [d]; nofun⟩ <;> obtain ⟨a, u, ea⟩ := ends i hi
        exacts [⟨⟨_, ea⟩, fun g => by rw [show (z i).1 = _ from ea]; nofun⟩, ⟨_, ea⟩]
      · rename_i d
        split at e
        · cases e
        rename_i quiet
        refine ⟨fun i hi => ⟨?_, fun g e' => ?_⟩, by rw [d]; nofun, fun _ => e⟩
        · have := List.findSome?_eq_none_iff.1 quiet i (by simpa [← par, Parties.places, new, len] using hi)
          rcases e' : (z i).1 with _ | u
          · rw [show (Party.round calls (S i) (st i) (U.reply i)).1 = _ from e'] at this; cases this
          · exact ⟨u, rfl⟩
        · obtain ⟨a, u, ea⟩ := ends i hi
          cases (gone _ _ _ _ (done_over e') e).symm.trans ea
    obtain ⟨next, en, ln, one⟩ := runs_all (l := ps.zip t.readers.val) (f := fun x : _ × Usize => do
        let y ← session.Replies.to t.replies x.2
        session.Party.round (code I) x.1 c y.deref)
      (Q := fun i (r : Turned E) => Ends (StepIs Made) r.1 (z i).1 ∧ PartyIs (·.channel) (Is i) r.2 (z i).2) fun i hi => by
      have hi : i < m := by simpa [lp, lr] using hi
      have at' : (t.readers.val[i]'(by omega)).val = i := by simpa [nats] using List.getElem_of_eq h1 (i := i) (by simp [nats]; omega)
      obtain ⟨y, ey, hy⟩ := spec_imp_exists (h3 (t.readers.val[i]'(by omega)))
      have := hp i hi _ _ y.deref (hs i (by omega))
      rw [deref_val, hy, at'] at this
      obtain ⟨r, er, hr⟩ := spec_imp_exists (this (goes.1 i hi).2)
      exact ⟨r, by simp only [List.getElem_zip, ey, bind_tc_ok, er], hr⟩
    replace ln : next.length = m := by simp [ln, lp, lr]
    obtain ⟨steps, es⟩ := all_some (l := next) (f := (passed ·.1)) fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      obtain ⟨u, eu⟩ := (goes.1 i (ln ▸ hi)).1
      have := (one i hi).1
      rw [eu] at this
      generalize next[i].1 = r at this
      cases r; exacts [rfl, this.elim]
    obtain ⟨ls, hst⟩ := same_at (some_all es)
    have step i (hi : i < steps.length) u (e : (z i).1 = .ok u) : StepIs Made steps[i] u := by
      have a := (one i (ls ▸ hi)).1; have b := hst i hi (ls ▸ hi)
      rw [e] at a
      generalize (next[i]'(ls ▸ hi)).1 = x at a b
      cases x <;> cases b
      exact a
    simp only [rounds, eL, ek, er, en, es, bind_tc_ok]
    rcases d : t.done with _ | pc <;> rcases d' : U.done with _ | b <;> rw [d, d'] at h2 <;> try cases h2
    · refine leads evenS evenT hp ends n _ _ _ _ _ _ (by simp [ln]) (by simp [ls, ln]) (fun i hi => by simpa using (one i (by simpa using hi)).2)
        (fun i hi => ?_) h4 (shape.2 d') (goes.2.2 d')
      have hi : i < steps.length := by simpa using hi
      obtain ⟨u, eu⟩ := (goes.1 i (by omega)).1
      have hz := step i hi u eu
      have := plain_step (evenS i (by omega)) eu
      rw [List.getElem_map, eu]
      generalize steps[i] = x at hz
      cases x <;> cases u <;> first | exact hz.elim | exact hz | rfl | exact absurd rfl (this.1 _) | exact absurd rfl (this.2 _ _)
    · obtain ⟨u, eu⟩ := all_some (l := steps) (f := made) fun y hy => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        obtain ⟨u, eu⟩ := goes.2.1 _ d' i (by omega)
        have := step i hi _ eu
        generalize steps[i] = x at this
        cases x <;> first | exact this.elim | rfl
      exact ⟨(pc, u), by simp only [eu]; rfl⟩
end Refine.GlazeEngine.Relay
