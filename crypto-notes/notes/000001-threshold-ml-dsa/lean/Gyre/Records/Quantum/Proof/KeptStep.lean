import Gyre.Records.Quantum.Proof.KeptTest
/-! # The invariant along each step of a process in a batch -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid leaves_mono leaves_bind_all)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {enc : Use × Digest → Bytes}
  {m : Mem p π} {l l' : Log p π} {α β : Type}
theorem W.ite {c : Prop} [Decidable c] {x y : Code p π α} {b P} (h : c → W T z ν inlaid m x b l P) (h' : ¬ c → W T z ν inlaid m y b l P) :
    W T z ν inlaid m (if c then x else y) b l P := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem marked (s : State p π) (c : Prop) [Decidable c] (L : List (Proc p π)) (f) (t : State p π)
    (e : t = if c then { s with procs := L, first := f } else { s with procs := L }) :
    t.seeds = s.seeds ∧ t.procs = L ∧ t.disk = s.disk ∧ t.approved = s.approved := by
  subst e; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
/-- The shares of a release have been noted. -/
theorem noted_share {Γ H E n x b v k a cs} (hn : noted z Γ H E m (.release n) = m) (hx : m.state.procs[n]? = some x) (hb : x.batch = some b)
    (hp : (place Γ H E x).1 = .tell v k) (hj : x.duty.job = .reshare a cs) (ok : x.duty.next.com.Ok) {j ct} (hm : j ∈ x.duty.next.com.members)
    (hc : j ∉ p.C) (lk : Links z ct (x.duty.next.keys j)) :
    m.gifts (b.sid, x.num x.party) (num x.duty.next.com j) ct = fun c : Fin (5 * 256) => (slice v j).getD c 0 := by
  have := congrArg (·.gifts (b.sid, x.num x.party) (num x.duty.next.com j) ct) hn
  simp only [noted, hx, hp, hj, hb, Function.update_self, byNumber_member ok _ hm, if_pos (And.intro hc lk)] at this
  exact this.symm
variable [Inhabited π.kem.EK] (S : Sound T z ν inlaid enc m l) (he : Function.Injective enc) (hz : Apart z) (mat : Rho → Vec 6 Fq → List Fq)
  (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
include S hz
/-- A giver sends its parcels and signs their digests. -/
theorem w_give {n x b V v k a cs y A} (hx : m.state.procs[n]? = some x) (hb : x.batch = some b) (hV : x.seen = some V)
    (hn : noted z Γ H E m (.release n) = m) (hp : (place Γ H E x).1 = .tell v k) (hj : x.duty.job = .reshare a cs) (af : After T l l' A) {u}
    (hy : y = T.hash (.statement u b.sid V.V (T.hash (.body [])))) (hA : .body [] ∈ A ∧ .statement u b.sid V.V (T.hash (.body [])) ∈ A)
    (t : Proc p π → State p π) (ht : ∀ w, (t w).seeds = m.state.seeds ∧ (t w).procs = m.state.procs.set n w ∧ (t w).disk = m.state.disk ∧
      (t w).approved = m.state.approved) :
    W T z ν inlaid m (do
      let some links ← reach m.state.seeds x | pure (({} : Sent p π), m.state)
      let parcels : Party p → Option (Gift π) ← wrapped x b.sid V.V links fun l k => (slice v l).getD k 0
      let x' ← (fun d => ({ x with said := y :: x.said, seen := some ⟨V.D, V.rest ++ [.told], d⟩ } : Proc p π)) <$> hash (.next V.V .told)
      pure (← signGifts enc x.party x.duty b.sid V.V parcels, t x')) m.book l' fun y b' l' => Post T z ν inlaid enc m y.2 b' l' := by
  have F := S.procs n x hx
  have hm := List.mem_of_getElem? hx
  refine (w_reach _ x l').bind fun r b₁ l₁ ⟨e, wr, hr⟩ => ?_
  subst e
  cases r with
  | none => exact .pure (Post.signs S af ⟨rfl, rfl, rfl, fun _ => id, wr.holding _⟩ fun a ha => .inl (wr.signed ▸ ha))
  | some links =>
  refine .gives (gives_wrapped x _ _ links _) fun l₂ a₂ => .gives ((Gives.hash _).map _) fun l₃ a₃ => ?_
  generalize hw : wrappedV T z ν inlaid m x b.sid V.V links (fun l k => (slice v l).getD k 0) = w
  generalize hx' : ({ x with said := y :: x.said, seen := some ⟨V.D, V.rest ++ [.told], T.hash (.next V.V .told)⟩ } : Proc p π) = x'
  refine (W.signGifts enc F.honest.1 x.duty b.sid V.V w (Q := fun _ b' l' => Post T z ν inlaid enc m (t x') b' l') fun σ l₄ a₄ => ?_).bind
    fun _ _ _ h => .pure h
  have a₅ := ((af.trans a₂).trans a₃).trans a₄
  obtain ⟨e₁, e₂, e₃, e₄⟩ := ht x'
  have hold : Holding z m.state.seeds m.book { b₁ with signed := (x.party, enc (.given,
      T.hash (.given x.duty.task b.sid V.V (digestsV T x.duty.next.com w)))) :: b₁.signed } := (wr.holding _).trans (.of_eq ⟨rfl, rfl⟩)
  refine Post.goes S hx hb a₅ ⟨e₁, e₂, e₃ ▸ List.prefix_refl _, e₄⟩ hold (fun hc a ha => (List.mem_cons.1 ha).elim (fun e => .inr ?_) fun h => .inl (wr.signed ▸ h))
    (fun _ G => S.shelved G a₅.1.subset e₃) (by rw [← hx']) (.inr ⟨u, V.V, _, by rw [← hx', hy], .inl (.inl (.inl hA.2)),
      fun _ h => .inr ⟨_, a₅.2.1 _ (.inl (.inl (.inl hA.1))), .inl h⟩⟩) (.inl (by rw [← hx'])) (by rw [← hx']; exact id)
    (.inr ⟨V, _, _, hV, by rw [← hx']⟩)
  subst e
  have f : x'.party = x.party ∧ x'.duty = x.duty ∧ x'.slot = x.slot ∧ x'.batch = x.batch ∧ y ∈ x'.said ∧ Told x' := by
    rw [← hx']; exact ⟨rfl, rfl, rfl, rfl, List.mem_cons_self, _, rfl, by simp⟩
  have nm : x'.num = x.num := by funext i; rw [Proc.num, Proc.num, f.2.1]
  refine ⟨F.honest.1, _, _, rfl, x', e₂ ▸ List.mem_of_getElem? (i := n) (by simp [(List.getElem?_eq_some_iff.1 hx).1]), f.1, b, f.2.2.2.1.trans hb,
    V.V, digestsV T x.duty.next.com w, by rw [f.2.1]; exact a₄.2.1 _ (.inl rfl), ⟨a, cs, f.2.1 ▸ hj⟩, f.2.2.2.2.2,
    ⟨u, _, y, f.2.2.2.2.1, a₅.2.1 _ (.inl (.inl (.inl hA.1))), hy ▸ a₅.2.1 _ (.inl (.inl (.inl hA.2)))⟩, fun j hj' hC => ?_⟩
  rw [f.2.1] at hj' ⊢
  obtain ⟨s, u', e', g, N, sl, lk⟩ := S.link_newcomer hz hm hj hj' hC
  obtain ⟨h₁, h₂⟩ := hr links rfl j
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h₁ hj')
  rw [if_pos hj', hc] at h₂
  have ks : Links z c.1 (x.duty.next.keys j) := by
    cases st : seatOf π x.duty.who.com x.party with
    | none =>
      have := S.link_slot hz sl (.inr rfl) b₁ x.slot x.party x.duty.who.com
      rw [← h₂, st] at this; cases this
    | some q =>
      rw [st] at lk
      cases h₂.trans (wr.linkOf lk)
      exact ⟨_, s, S.kem sl, rfl⟩
  have ev : j ∈ everyone x.duty.next.com := by simp [everyone, roll, hj']
  have wj : w j = some (c.1, fun k : Fin (5 * 256) => (slice v j).getD k 0 +
      nth (show Long from rd T z ν inlaid m (.give c.2 c.1 b.sid V.V (x.num x.party) (num x.duty.next.com j))) k) := by
    rw [← hw, wrappedV, hc]; rfl
  refine ⟨_, ?_, _, a₄.2.1 _ (.inr ⟨j, ev, _, wj, rfl⟩), ?_⟩
  · have : linkFor z { m with state := t x', book := { b₁ with signed := (x.party, enc (.given,
        T.hash (.given x.duty.task b.sid V.V (digestsV T x.duty.next.com w)))) :: b₁.signed } } x' (x.duty.next.keys j) = some c := by
      unfold linkFor; rw [f.1, f.2.1, f.2.2.1]
      exact e₁ ▸ Lasting.of_eq ⟨rfl, rfl⟩ _ _ _ _ _ _ h₂.symm
    unfold giftAt
    rw [f.2.1, nm, f.1, this, Option.map_some, ← rd_same T z ν inlaid (m := m) ⟨rfl, rfl, rfl⟩]
    dsimp only
    rw [noted_share hn hx hb hp hj N.ok hj' hC ks]; rfl
  · rw [digestsV, List.getElem?_map, List.getElem?_idxOf ev, Option.map_some, wj]; rfl
include he
theorem w_step {n x b} (hx : m.state.procs[n]? = some x) (hb : x.batch = some b) (mv : Move p π)
    (hn : ∀ k, mv = .release k → noted z Γ H E m (.release n) = m) :
    W T z ν inlaid m (step enc mat Γ H E n x b mv m.state) m.book l fun y b' l' => Post T z ν inlaid enc m y.2 b' l' := by
  have F := S.procs n x hx
  have same {l' A} (af : After T l l' A) (o : Sent p π) :
      W T z ν inlaid m (pure (o, m.state)) m.book l' fun y b' l' => Post T z ν inlaid enc m y.2 b' l' := .pure (Post.same S af)
  have r := After.refl (T := T) l
  have mv' {l' A} (af : After T l l' A) {s : State p π} {y : Proc p π} := Post.moved (l' := l') (A := A) (s := s) (y := y) S hx hb af
  have std {y : Proc p π} : ({ m.state with procs := m.state.procs.set n y } : State p π).seeds = m.state.seeds ∧
      ({ m.state with procs := m.state.procs.set n y } : State p π).procs = m.state.procs.set n y ∧
      ({ m.state with procs := m.state.procs.set n y } : State p π).disk = m.state.disk ∧
      ({ m.state with procs := m.state.procs.set n y } : State p π).approved = m.state.approved := ⟨rfl, rfl, rfl, rfl⟩
  unfold step
  generalize hp : place Γ H E x = pl
  obtain ⟨cc, locked⟩ := pl
  replace hp : (place Γ H E x).1 = cc := by rw [hp]
  dsimp only
  split
  · split
    · refine .gives (gives_signedBy enc _ _ _ _ _) fun l₁ a₁ => ?_
      split
      · exact same a₁ _
      · exact .gives (gives_masked _ _ _ _ _ _ _) fun l₂ a₂ => same (a₁.trans a₂) _
    · exact same r _
  · split
    · refine .map (.sign F.honest.1 _ fun σ => Post.signs S r ⟨rfl, rfl, rfl, fun _ => id, .of_eq ⟨rfl, rfl⟩⟩ fun a ha => ?_)
      refine (List.mem_cons.1 ha).elim (fun e => .inr ?_) .inl
      subst e; exact ⟨F.honest.1, _, _, rfl, x, List.mem_of_getElem? hx, rfl, ‹_›⟩
    · exact same r _
  · refine .gives (.hash _) fun l₁ a₁ => ?_
    split
    · exact same a₁ _
    · exact .last ((gives_tagsOn _ _ _).map _) fun l₂ a₂ => mv' (a₁.trans a₂) std rfl (.inr ⟨_, _, _, rfl, .inl rfl, fun _ _ => .inl rfl⟩) (.inl rfl)
        (fun _ => rfl) (.inl rfl)
  · exact .gives (.hash _) fun l₁ a₁ => .gives (gives_valid enc _ _ _ _) fun l₂ a₂ => same (a₁.trans a₂) _
  · split
    · exact same r _
    · exact .map (w_test S he hz mat hx hb (Option.not_isSome_iff_eq_none.1 (not_or.1 ‹_›).2) _ _ _ _ _)
  · split
    swap
    · exact same r _
    rename_i V _ hV
    have nx {y : Proc p π} {e d} (h : y.seen = some ⟨V.D, V.rest ++ [e], d⟩) : Onward x y := .inr ⟨V, e, d, hV, h⟩
    have go {l' A} (af : After T l l' A) (y : Proc p π) (e : Event p) (fix : y = { x with approved := y.approved })
        (app : y.approved = x.approved ∨ y.approved = none) :
        W T z ν inlaid m ((fun y => (({} : Sent p π), ({ m.state with procs := m.state.procs.set n y } : State p π))) <$>
          (fun d => ({ y with seen := some ⟨V.D, V.rest ++ [e], d⟩ } : Proc p π)) <$> hash (.next V.V e)) m.book l'
          fun y b' l' => Post T z ν inlaid enc m y.2 b' l' :=
      .last (((Gives.hash _).map _).map _) fun l₂ a₂ => mv' (af.trans a₂) std (by rw [fix]) (.inl (by rw [fix])) app (by rw [fix]; exact id) (nx rfl)
    split
    · refine .gives (Gives.mapM _ fun k => .elim _ (.pure 0) fun G _ => .hash (.group V.V (numbers x.duty.who.com G))) fun l₁ a₁ => ?_
      split
      swap
      · exact same a₁ _
      split
      · exact same a₁ _
      rename_i g _ _ _ _ _ _ v _ _
      refine .gives (Gives.mapM (A := fun _ => ∅) (a := fun k =>
        let a := (v.take (start v.length #V.D (k + 1))).drop (start v.length #V.D k)
        match g k with
        | some G => if x.party ∈ G then partV T z ν inlaid m x b.sid
            (((List.range #V.D).map fun k => (g k).elim 0 fun G => T.hash (.group V.V (numbers x.duty.who.com G))).getD k 0) G k a else a.map fun _ => 0
        | none => a.map fun _ => 0) _ fun k => ?_) fun l₂ a₂ => same (a₁.trans a₂) _
      dsimp only
      cases g k with
      | none => exact .pure _
      | some G => dsimp only; split; exacts [gives_part _ _ _ _ _ _, .pure _]
    · split
      · split
        exacts [go r x _ rfl (.inl rfl), same r _]
      · exact same r _
    · split
      · exact .gives (.ask _) fun l₁ a₁ => go a₁ x _ rfl (.inl rfl)
      · exact same r _
    · refine .gives (gives_vouching _ _ _) fun l₁ a₁ => ?_
      split
      · exact .last ((gives_tagsOn _ _ _).map _) fun l₂ a₂ => mv' (a₁.trans a₂) std rfl
          (.inr ⟨_, _, _, rfl, .inl rfl, fun h => by split at h <;> cases h⟩) (.inl rfl) id (.inl rfl)
      · exact same a₁ _
    · refine .gives (gives_vouching _ _ _) fun l₁ a₁ => ?_
      split
      swap
      · exact same a₁ _
      refine .gives (gives_valid enc _ _ _ _) fun l₂ a₂ => ?_
      exact .ite (fun _ => go (a₁.trans a₂) x _ rfl (.inl rfl)) fun _ => same (a₁.trans a₂) _
    · rename_i σ _ _ _ _ _
      refine .gives (gives_allowed enc _ _ _ _ _) fun l₁ a₁ => ?_
      split
      · exact .ite (fun _ => go a₁ { x with approved := σ.bind fun _ => x.approved } _ rfl (by cases σ; exacts [.inr rfl, .inl rfl])) fun _ => same a₁ _
      · exact same a₁ _
    · refine .gives (gives_sharing _ _ _ _ _) fun l₁ a₁ => ?_
      split
      · refine .gives (gives_tagsOn _ _ _) fun l₂ a₂ => .pure (mv' (a₁.trans a₂) (y := { x with said := _ :: x.said }) ?_ rfl
          (.inr ⟨_, _, _, rfl, .inl (.inr rfl), fun _ h => .inr (⟨_, a₂.1.subset (a₁.2.1 _ (.inl rfl)), .inl h⟩)⟩) (.inl rfl) id (.inl rfl))
        exact marked _ _ _ _ _ rfl
      · rename_i hj
        simp only [hj] at a₁
        refine w_give S hz Γ H E hx hb hV (hn _ rfl) hp hj a₁ ?_ ⟨.inl rfl, .inr rfl⟩ _ fun w => marked _ _ _ _ _ rfl
        simp only [hj]
      · refine .gives ((Gives.hash _).map _) fun l₂ a₂ => .pure (mv' (a₁.trans a₂) (y := { x with
          said := _ :: x.said, seen := some ⟨V.D, V.rest ++ [.told], T.hash (.next V.V .told)⟩ }) ?_ rfl
          (.inr ⟨_, _, _, rfl, .inl (.inr rfl), fun _ h => .inr (⟨_, a₂.1.subset (a₁.2.1 _ (.inl rfl)), .inl h⟩)⟩) (.inl rfl) id (nx rfl))
        exact marked _ _ _ _ _ rfl
      · exact same a₁ _
    · refine .gives (Gives.each fun i => gives_sharing _ _ _ _ _) fun l₁ a₁ => ?_
      split
      swap
      · exact same a₁ _
      refine .gives (gives_valid enc _ _ _ _) fun l₂ a₂ => .ite (fun _ => same (a₁.trans a₂) _) fun _ => ?_
      refine .gives ((Gives.hash _).map _) fun l₃ a₃ => ?_
      split
      · rename_i hs
        refine .gives (.hash _) fun l₄ a₄ => .gives (.hash _) fun l₅ a₅ => .pure ?_
        have af := (((a₁.trans a₂).trans a₃).trans a₄).trans a₅
        exact Post.goes S hx hb af ⟨rfl, rfl, List.prefix_append _ _, rfl⟩ (.refl _ _) (fun _ _ => .inl)
          (fun hc G => S.shelve G af hc rfl ⟨F.honest.1, F.member, F.task.who.mono af.1.subset, F.covers, x, List.mem_of_getElem? hx, b, hb, _, _,
            a₅.2.1 _ rfl, af.2.1 _ (.inl (.inr rfl)), .inl ⟨store_keygen hp hs, rfl, rfl, rfl, rfl⟩⟩) rfl (.inl rfl) (.inl rfl) id (nx rfl)
      · exact .pure (mv' ((a₁.trans a₂).trans a₃) std rfl (.inl rfl) (.inl rfl) id (nx rfl))
    · exact same r _
end Gyre.Records.Typed.Lifted
