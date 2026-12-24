import Gyre.Adaptive.Statement
import Gyre.Engine.Proof.Inv
import Gyre.Engine.Proof.Said
/-! # The changes of state in a run in which only parties of `F` fall -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup}

/-- Member `j` accepts the header `k` of dealer `i`. -/
def Fine (F : Finset (Party p)) (ω : Coins p) (s : State p) (sid : Sid p) (h : Party p → Option (Header p)) (j i : Party p)
    (k : Header p) : Prop :=
  (i ∈ F ∧ k.points.isSome ∨ ∃ y ∈ s.member sid i, y.own = some k) ∧
  ∑ e, point j ^ e.val • k.sigma e = total k.gamma (pointsOf ω sid.2 h i j)
variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p)
inductive Change (F : Finset (Party p)) (s : State p) : State p → Prop
  | same : Change F s s
  | say (j) (sid : Sid p) (y) : j ∈ F → (sid.2 j).isSome → Change F s (s.say j sid y)
  | start (i task) : s.procs.length < p.procs → (∀ name w B, task = .sign name w B → (s.stored i name).isSome) →
      Change F s { s with procs := s.procs ++ [⟨i, task, none, [], false, none⟩] }
  | deal (n : ℕ) (x : Proc p) (M γ) : s.procs[n]? = some x → x.members = none → M x.party = some n →
      p.T ≤ #{i | (M i).isSome} → #{i | (M i).isSome} ≤ p.T + p.f →
      (∀ i ∉ F, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task) →
      Change F s { s with procs := s.procs.set n { x with members := some M, own := some (header (rowsOf (x.task, M)) (ω.of n) γ) } }
  | vote (n x M) : Acts s n x M → (node Γ H E ω s (x.task, M) x.party x.view).2 = false →
      Change F s ((s.halt n x).say x.party (x.task, M) .vote)
  | disclose (n x M) : Acts s n x M → (x.party, (x.task, M), .vote) ∈ s.said → p.T ≤ s.count (x.task, M) .vote →
      Change F s { s with disclosed := (x.party, (x.task, M)) :: s.disclosed }
  | refuse (n x M) : Acts s n x M → x.halted = false → x.view = [] → Change F s (s.halt n x)
  | test (n x M D h) : Acts s n x M → x.halted = false → x.view = [] → x.party ∈ D → p.T ≤ #D →
      (∀ i, if i ∈ D then (M i).isSome ∧ ∃ k ∈ h i, Fine F ω s (x.task, M) h x.party i k else h i = none) →
      Change F s (s.next n x (.dealt D h))
  | sums (n x M o v k) : Acts s n x M → x.halted = false → (node Γ H E ω s (x.task, M) x.party x.view).1 = .sum v k →
      o.length = v.length → Change F s (s.next n x (.sums o))
  | coin (n x M r k) : Acts s n x M → x.halted = false → (node Γ H E ω s (x.task, M) x.party x.view).1 = .coin k →
      Change F s (s.next n x (.coin r))
  | vouch (n x M k) : Acts s n x M → x.halted = false → (node Γ H E ω s (x.task, M) x.party x.view).1 = .echo k →
      Change F s (s.say x.party (x.task, M) (.vouch x.view))
  | pass (n x M k) : Acts s n x M → x.halted = false → (node Γ H E ω s (x.task, M) x.party x.view).1 = .echo k →
      (x.party, (x.task, M), .vouch x.view) ∈ s.said → p.T ≤ s.count (x.task, M) (.vouch x.view) →
      Change F s (s.next n x .echoed)
  | message (n x M m k) : Acts s n x M → x.halted = false → (node Γ H E ω s (x.task, M) x.party x.view).1 = .ask k →
      Change F s (s.next n x (.message m))
  | showOpen (n x M v note k) : Acts s n x M → x.halted = false →
      node Γ H E ω s (x.task, M) x.party x.view = (.show v note k, false) →
      Change F s (s.say x.party (x.task, M) (.shares x.view v))
  | showLocked (n x M v note k) : Acts s n x M → x.halted = false →
      node Γ H E ω s (x.task, M) x.party x.view = (.show v note k, true) →
      Change F s ((s.mark (x.task, M) x.view note.length).say x.party (x.task, M) (.shares x.view v))
  | tellOpen (n x M v k) : Acts s n x M → x.halted = false →
      node Γ H E ω s (x.task, M) x.party x.view = (.tell v k, false) →
      Change F s ((s.next n x .told).say x.party (x.task, M) (.shares x.view v))
  | tellLocked (n x M v k) : Acts s n x M → x.halted = false →
      node Γ H E ω s (x.task, M) x.party x.view = (.tell v k, true) →
      Change F s (((s.next n x .told).mark (x.task, M) x.view 0).say x.party (x.task, M) (.shares x.view v))
  | take (n x M P v note k) : Acts s n x M → x.halted = false →
      (node Γ H E ω s (x.task, M) x.party x.view).1 = .show v note k → Takes s (x.task, M) x.party x.view v P →
      (∀ rho t s1, k (P.map (· 0)) ≠ .store rho t s1) → Change F s (s.next n x (.shown (P.map (· 0))))
  | store (n x M P v note k rho t s1) : Acts s n x M → x.halted = false →
      (node Γ H E ω s (x.task, M) x.party x.view).1 = .show v note k → Takes s (x.task, M) x.party x.view v P →
      k (P.map (· 0)) = .store rho t s1 →
      Change F s ((s.next n x (.shown (P.map (· 0)))).keep x.party ⟨M, x.view ++ [.shown (P.map (· 0))], rho, t⟩ s1)

theorem step_change (F) {s s' : State p} {n x M mv r} (hA : Acts s n x M) (hmv : ∀ n D h, mv ≠ .test n D h)
    (h : Returns (step (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω n x (x.task, M) mv s ()) (r, s', ())) :
    Change Γ H E ω F s s' := by
  unfold step at h
  rcases hn : node Γ H E ω s (x.task, M) x.party x.view with ⟨c, locked⟩
  simp only [hn] at h
  split at h
  · obtain rfl := state_of_pure h
    split
    · exact .same
    · exact .vote n x M hA (by simp_all)
  · have := returns_pure.1 h
    split at this
    · rename_i hc; simp only [Prod.mk.injEq] at this; obtain ⟨-, rfl, -⟩ := this; exact .disclose n x M hA hc.1 hc.2
    · simp only [Prod.mk.injEq] at this; obtain ⟨-, rfl, -⟩ := this; exact .same
  · exact absurd rfl (hmv _ _ _)
  split at h
  · obtain rfl := state_of_pure h; exact .same
  rename_i hh
  have h1 : x.halted = false := by simpa using hh
  split at h
  · split at h
    · obtain ⟨a, rfl⟩ := state_of_map h; exact .same
    · obtain rfl := state_of_pure h; exact .same
  · obtain rfl := state_of_pure h
    split
    · rename_i ho; exact .sums n x M _ _ _ hA h1 (by rw [hn]) ho
    · exact .same
  · obtain ⟨a, rfl⟩ := state_of_map h; exact .coin n x M _ _ hA h1 (by rw [hn])
  · obtain rfl := state_of_pure h; exact .vouch n x M _ hA h1 (by rw [hn])
  · obtain rfl := state_of_pure h
    split
    · rename_i ho; exact .pass n x M _ hA h1 (by rw [hn]) ho.1 ho.2
    · exact .same
  · obtain rfl := state_of_pure h; exact .message n x M _ _ hA h1 (by rw [hn])
  · cases locked
    · obtain rfl := state_of_pure h; exact .showOpen n x M _ _ _ hA h1 hn
    · obtain rfl := state_of_pure h; exact .showLocked n x M _ _ _ hA h1 hn
  · cases locked
    · obtain rfl := state_of_pure h; exact .tellOpen n x M _ _ hA h1 hn
    · obtain rfl := state_of_pure h; exact .tellLocked n x M _ _ hA h1 hn
  · obtain rfl := state_of_pure h
    split
    · rename_i ho
      split
      · rename_i hs; exact .store n x M _ _ _ _ _ _ _ hA h1 (by rw [hn]) ⟨ho.1, ho.2.1, ho.2.2⟩ hs
      · rename_i hs; exact .take n x M _ _ _ _ hA h1 (by rw [hn]) ⟨ho.1, ho.2.1, ho.2.2⟩ hs
    · exact .same
  · obtain rfl := state_of_pure h; exact .same


/-- The real host on the coins `ω`, with the additions `e` to pads. -/
def host (mv : Move p) (y : (State p × Inner p) × Unit) : Act p Empty (fun _ => Unit) (List Fq × (State p × Inner p) × Unit) :=
  answer Γ H E (fun _ _ _ _ _ _ v z => pure (v, z)) (fun _ s u _ => (s, u)) mv y
theorem returns_via {Z Z' β : Type} {V : Z → Type} {V' : Z' → Type} {c : Prog Z V β} {g : (x : Z) → Prog Z' V' (V x)} {y : β}
    (h : Returns (c.via g) y) : Returns c y := by
  induction c with
  | ret a => exact h
  | draw q k ih =>
    obtain ⟨b, hb⟩ := not_forall.1 (show ¬ ∀ b, Leaves (· ≠ y) ((k b).via g) from h)
    exact fun hl => ih b hb (hl b)
  | ask x k ih =>
    obtain ⟨b, hb⟩ := returns_bind (c := g x) (f := fun r => (k r).via g) h
    exact fun hl => ih b hb (hl b)
theorem old_change (F) {s s' : State p} {mv r} (h1 : ∀ n M, mv ≠ .deal n M) (h2 : ∀ n D h, mv ≠ .test n D h)
    (h : Returns (Engine.answer (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω mv (s, ())) (r, s', ())) :
    Change Γ H E ω F s s' := by
  unfold Engine.answer at h
  split at h
  · rename_i he; cases he; obtain ⟨a, rfl⟩ := state_of_map h; exact .same
  · rename_i he; cases he
    dsimp only at h
    split at h
    · obtain ⟨a, rfl⟩ := state_of_map h; exact .same
    · obtain rfl := state_of_pure h; exact .same
  · rename_i he; cases he
    obtain rfl := state_of_pure h
    refine ite_ind (P := Change Γ H E ω F s) (fun hc => .start _ _ hc.2.1 ?_) fun _ => .same
    rintro name w B rfl; exact hc.2.2
  · rename_i he; cases he
    split at h
    · obtain rfl := state_of_pure h; exact .same
    · exact absurd rfl (h1 _ _)
    · obtain ⟨hm, h⟩ | ⟨M, hm, h⟩ := elim_cases h
      · obtain rfl := state_of_pure h; exact .same
      · exact step_change Γ H E ω F ⟨by assumption, hm⟩ h2 h
theorem returns_map' {Z β β' : Type} {V : Z → Type} {c : Prog Z V β} {f : β → β'} {y : β'} (h : Returns (f <$> c) y) :
    ∃ a, Returns c a ∧ f a = y := by
  induction c with
  | ret a => exact ⟨a, returns_pure.2 rfl, returns_pure.1 h⟩
  | draw q k ih =>
    obtain ⟨b, hb⟩ := not_forall.1 (show ¬ ∀ b, Leaves (· ≠ y) (f <$> k b) from h)
    obtain ⟨a, h1, h2⟩ := ih b hb
    exact ⟨a, fun hl => h1 (hl b), h2⟩
  | ask x k ih =>
    obtain ⟨b, hb⟩ := not_forall.1 (show ¬ ∀ b, Leaves (· ≠ y) (f <$> k b) from h)
    obtain ⟨a, h1, h2⟩ := ih b hb
    exact ⟨a, fun hl => h1 (hl b), h2⟩
variable {Γ H E ω}
theorem deal_change {F u n x M r} {s s' : State p} (hF : u.fallen ⊆ F) (hx : s.procs[n]? = some x)
    (h : Returns (deal (Q := Empty) (R := fun _ => Unit) u n x M s) (r, s')) : Change Γ H E u.coins F s s' := by
  unfold deal at h
  split at h
  · rename_i hc
    obtain ⟨γ, h⟩ := returns_bind h
    cases returns_pure.1 h
    exact .deal _ _ _ γ hx hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 fun i hi => hc.2.2.2.2 i fun h => hi (hF h)
  · cases returns_pure.1 h; exact .same
theorem test_change {F u n x D hd} {s s' : State p} (hF : u.fallen ⊆ F) (hx : s.procs[n]? = some x)
    (h : Returns (test (Q := Empty) (R := fun _ => Unit) u n x D hd s) s') : Change Γ H E u.coins F s s' := by
  unfold test at h
  obtain ⟨hm, h⟩ | ⟨M, hm, h⟩ := elim_cases h
  · cases returns_pure.1 h; exact .same
  split at h
  · cases returns_pure.1 h; exact .same
  rename_i hc
  obtain ⟨γ, h⟩ := returns_bind h
  cases returns_pure.1 h
  have h1 : x.halted = false := by simpa using fun hx => hc (Or.inl hx)
  have h2 : x.view = [] := by by_contra hv; exact hc (Or.inr hv)
  split
  · rename_i hk
    have := Change.test (Γ := Γ) (H := H) (E := E) (ω := u.coins) (F := F) n x M D hd ⟨hx, hm⟩ h1 h2 hk.1 hk.2.1 fun i => by
      have := hk.2.2 i
      split
      · rename_i hi
        rw [if_pos hi] at this
        obtain ⟨a, k, hk1, b, c⟩ := this
        refine ⟨a, k, hk1, b.imp (fun b => ⟨hF b.1, b.2.1⟩) ?_, c⟩
        rintro ⟨m, hm, y, hy, y1, y2, y3, y4⟩
        exact ⟨y, member_iff.2 ⟨m, hm, hy, y1, y2, y3⟩, y4⟩
      · rename_i hi; rwa [if_neg hi] at this
    simpa only [State.next, h2, List.nil_append] using this
  · exact .refuse n x M ⟨hx, hm⟩ h1 h2
/-- A move keeps the coins and the additions, lets the fallen set grow within the bound, and makes a change. -/
theorem host_change {mv r s s'} {u u' : Inner p} (h : Returns (host Γ H E mv ((s, u), ())) (r, (s', u'), ())) :
    u'.coins = u.coins ∧ u'.extra = u.extra ∧ u.fallen ⊆ u'.fallen ∧ (#u.fallen ≤ p.f → #u'.fallen ≤ p.f) ∧
      ∀ F, u'.fallen ⊆ F → Change Γ H E u.coins F s s' := by
  have run {mv : Engine.Move p} (h1 : ∀ n M, mv ≠ .deal n M) (h2 : ∀ n D h, mv ≠ .test n D h)
      (h : Returns ((fun y => (y.1, (y.2.1, u), y.2.2)) <$> withExtra u.extra (Engine.answer (Q := Empty) (R := fun _ => Unit) Γ H E
        (fun _ _ _ _ _ v z => pure (v, z)) u.coins mv (s, ()))) (r, (s', u'), ())) :
      u'.coins = u.coins ∧ u'.extra = u.extra ∧ u.fallen ⊆ u'.fallen ∧ (#u.fallen ≤ p.f → #u'.fallen ≤ p.f) ∧
      ∀ F, u'.fallen ⊆ F → Change Γ H E u.coins F s s' := by
    obtain ⟨⟨a, b, ⟨⟩⟩, h', e⟩ := returns_map' h
    cases e
    exact ⟨rfl, rfl, Subset.rfl, id, fun F _ => old_change Γ H E _ F h1 h2 (returns_via h')⟩
  have skip {r'} (h : Returns (pure (r', (s, u), ()) : Act p Empty (fun _ => Unit) _) (r, (s', u'), ())) :
      u'.coins = u.coins ∧ u'.extra = u.extra ∧ u.fallen ⊆ u'.fallen ∧ (#u.fallen ≤ p.f → #u'.fallen ≤ p.f) ∧
      ∀ F, u'.fallen ⊆ F → Change Γ H E u.coins F s s' := by
    cases returns_pure.1 h; exact ⟨rfl, rfl, Subset.rfl, id, fun _ _ => .same⟩
  unfold host at h
  cases mv with
  | fall j =>
    simp only [answer] at h
    split at h
    · rename_i hc
      cases returns_pure.1 h
      exact ⟨rfl, rfl, subset_insert _ _, fun _ => (card_insert_le _ _).trans hc.2, fun _ _ => .same⟩
    · exact skip h
  | say j sid y =>
    simp only [answer] at h
    split at h
    · rename_i hc
      cases returns_pure.1 h
      exact ⟨rfl, rfl, Subset.rfl, id, fun F hF => .say j sid y (hF hc.1) hc.2⟩
    · exact skip h
  | old mv =>
    simp only [answer] at h
    split at h
    · exact run (by simp) (by simp) h
    · split at h
      · obtain ⟨a, -, e⟩ := returns_map' h; exact skip (returns_pure.2 e)
      · exact run (by simp) (by simp) h
    · split at h
      · exact skip h
      · exact run (by simp) (by simp) h
    · split at h
      · exact skip h
      · rename_i x hx
        split at h
        · exact skip h
        split at h
        · obtain ⟨⟨a, b⟩, h', e⟩ := returns_map' h
          cases e
          exact ⟨rfl, rfl, Subset.rfl, id, fun F hF => deal_change hF hx h'⟩
        · obtain ⟨b, h', e⟩ := returns_map' h
          cases e
          exact ⟨rfl, rfl, Subset.rfl, id, fun F hF => test_change hF hx h'⟩
        · rename_i h1 h2
          exact run (fun _ _ e => h1 _ _ e) (fun _ _ _ e => h2 _ _ _ e) h
end Gyre.Adaptive
