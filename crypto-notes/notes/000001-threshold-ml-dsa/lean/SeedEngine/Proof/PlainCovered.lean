import SeedEngine.Proof.PlainRun

/-! Sealed programs with covered places: masks cancel, by a count. -/
noncomputable section
namespace SeedEngine.Proof.Plain
open Finset Function Classical Common Setting
variable {G : Setting} [G.Chosen]

theorem pick_plus {β : Type} (a : β) (t : G.Sets → β) : pick a t G.plus = a := if_pos rfl

theorem pick_self {β : Type} (t : G.Sets → β) : pick (t G.plus) t = t := by
  funext U
  unfold pick
  split_ifs with e
  exacts [e ▸ rfl, rfl]

theorem pick_pick {β : Type} (a b : β) (t : G.Sets → β) : pick a (pick b t) = pick a t := by
  funext U
  unfold pick
  split_ifs <;> rfl

theorem known_pick (a : G.Stream) (t : G.Sets → G.Stream) : known (pick a t) = known t := by
  funext U
  unfold known pick
  split_ifs <;> rfl

theorem eq_pick_of_known {t t' : G.Sets → G.Stream} (e : known t = known t') : pick (t' G.plus) t = t' := by
  funext U
  have := congrFun e U
  unfold known at this
  unfold pick
  split_ifs at this ⊢ with c
  exacts [c ▸ rfl, Option.some.inj this]

/-- The hand with another hidden stream. -/
def hide (h : G.Hand) (a : G.Stream) : G.Hand := { h with t := pick a h.t }

theorem hide_eq {M : G.Matching} {h h' : G.Hand} (al : M.Alike h h') (las : h.las = h'.las) : hide h (h'.t G.plus) = h' := by
  obtain ⟨k, -, c, v⟩ := al
  cases h; cases h'
  simp only [hide, Hand.mk.injEq] at *
  exact ⟨eq_pick_of_known k, v, c, las⟩

theorem alike_hide {M : G.Matching} (h : G.Hand) {a : G.Stream} (e : M.rest (pick a h.t) = M.rest h.t) :
    M.Alike h (hide h a) := ⟨(known_pick a h.t).symm, e.symm, rfl, rfl⟩

variable {P : G.Program} {M : G.Matching}

theorem covered_formed {p : G.Place} (hp : P.Opens p .covered) : P.Formed p ∧ P.Matched p := by
  obtain ⟨S, φ, e⟩ := hp
  unfold Program.Formed Program.Matched
  rw [e]
  exact ⟨trivial, trivial⟩

theorem formed_cases (sealed : P.Sealed) {p : G.Place} (hp : P.Formed p) : P.Matched p ∨ P.Opens p .fixed := by
  have hs := sealed p
  unfold Program.Formed at hp
  unfold Program.Matched Program.Opens
  cases e : P.role p with
  | opened S φ how =>
    rw [e] at hs
    cases how with
    | fixed => exact .inr ⟨S, φ, rfl⟩
    | covered => exact .inl trivial
    | bare => exact hs.elim
  | input j v => rw [e] at hp; exact .inl hp
  | kept S φ => exact .inl trivial
  | _ => rw [e] at hp; exact hp.elim

/-- In a sealed program the wires of sums have one value. -/
theorem summed_sealed (sealed : P.Sealed) (un : P.Unread M) {h h' : G.Hand} (hv : P.Values h) (al : M.Alike h h')
    (e e' : G.Replies) (p : G.Place) : P.summed h e p = P.summed h' e' p := by
  have hs := sealed p
  cases c : P.role p with
  | sum S term ws cut fixed =>
    rw [c] at hs
    cases fixed with
    | true => exact (un.1 h h' hv al).2.1 e e' p S term ws cut c
    | false => exact hs.elim
  | _ => unfold Program.summed; rw [c]

/-- On fixed replies, the true replies of the matched places fix the hidden stream. -/
theorem eq_of_truth (sp : P.Splits M) (od : P.Ordered M) {h : G.Hand} (hv : P.Values h) {a b : G.Stream}
    (hr : M.rest (pick a h.t) = M.rest (pick b h.t)) (x : G.H → G.Priv) (e : G.Replies)
    (ht : ∀ p, P.Matched p → P.truth (hide h a) x e p = P.truth (hide h b) x e p) : a = b := by
  have al : M.Alike (hide h a) (hide h b) := ⟨(known_pick a h.t).trans (known_pick b h.t).symm, hr, rfl, rfl⟩
  have key : ∀ n p, M.rank p = n → P.Matched p → M.piece (pick a h.t) p = M.piece (pick b h.t) p := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hn hp
      exact (od (hide h a) (hide h b) x e p hv al rfl hp fun p' hp' lt => ih _ (hn ▸ lt) p' rfl hp').1 (ht p hp)
  have := (sp (pick b h.t)).1 a (by rw [pick_pick, hr]) fun p hp => by rw [pick_pick, key _ p rfl hp]
  rwa [pick_plus] at this

/-- In a sealed program, the true replies of the matched places in the run fix the hidden stream. -/
theorem eq_of_run (sealed : P.Sealed) (sp : P.Splits M) (od : P.Ordered M) (un : P.Unread M) {h : G.Hand} (hv : P.Values h)
    {a b : G.Stream} (hr : M.rest (pick a h.t) = M.rest (pick b h.t)) (x : G.H → G.Priv) (named : G.Replies) (r : ℕ)
    (ht : ∀ p, P.Matched p → P.truth (hide h a) x (P.run (hide h a) x named r) p =
      P.truth (hide h b) x (P.run (hide h b) x named r) p) : a = b := by
  have al : M.Alike (hide h a) (hide h b) := ⟨(known_pick a h.t).trans (known_pick b h.t).symm, hr, rfl, rfl⟩
  have same : P.run (hide h a) x named r = P.run (hide h b) x named r := run_congr P _ x named fun p _ _ hf =>
    (formed_cases sealed hf).elim (ht p) ((un.1 (hide h a) (hide h b) hv al).1 x x _ _ p)
  exact eq_of_truth sp od hv hr x _ fun p hp => (ht p hp).trans (by rw [same])

theorem coveredCancels : CoveredCancels := by
  intro G _ X P M N shape sealed sp od un free drops under h h' x named r hv al las e e' cov
  refine ⟨fun p _ => ⟨fun ⟨S, φ, c⟩ => ?_, summed_sealed sealed un hv al _ _ p⟩, fun hd => ?_⟩
  · have := sealed p
    rw [c] at this
    exact this.elim
  have le : ∀ p, P.Opens p .covered → P.round p ≤ r := fun p ⟨_, _, c⟩ =>
    (shape.round_depth fun ⟨_, _, _, c'⟩ => by rw [c] at c'; cases c').trans hd
  choose ι rest piece using free h.t
  let Ψ (a : G.Stream) : G.Replies := P.truth (hide h a) x (P.run (hide h a) x named r)
  have shown : ∀ a p, P.Opens p .covered → Ψ a p = P.run (hide h a) x named r p := fun a p hp =>
    have := round_mem P shape (formed_ne_idle P (covered_formed hp).1)
    (run_formed P _ x named this.1 (le p hp) (covered_formed hp).1).symm
  have fixed : ∀ m p, P.Opens p .covered → Ψ (ι m) p = e p := fun m p hp =>
    (shown _ p hp).trans ((drops h _ x named r hv (alike_hide h (rest m)) rfl hd).1 p hp).symm
  let f (m : G.Replies) : G.Replies := fun p => if P.Matched p ∧ ¬ P.Opens p .covered then Ψ (ι m) p else m p
  have inj : Injective f := fun m m' c => by
    have same : ι m = ι m' := by
      refine eq_of_run sealed sp od un hv ((under _ _ (rest m)).trans (under _ _ (rest m')).symm) x named r fun p hp => ?_
      by_cases o : P.Opens p .covered
      · exact (fixed m p o).trans (fixed m' p o).symm
      · simpa only [f, if_pos (And.intro hp o)] using congrFun c p
    funext p
    by_cases o : P.Matched p ∧ ¬ P.Opens p .covered
    · rw [← piece m p o.1 o.2, ← piece m' p o.1 o.2, same]
    · simpa only [f, if_neg o] using congrFun c p
  obtain ⟨m, hm⟩ := Finite.surjective_of_injective inj (Ψ (h'.t G.plus))
  have back := hide_eq al las
  have same : ι m = h'.t G.plus := by
    refine eq_of_run sealed sp od un hv ?_ x named r fun p hp => ?_
    · rw [under _ _ (rest m), eq_pick_of_known al.1]
      exact al.2.1
    by_cases o : P.Opens p .covered
    · refine (fixed m p o).trans (.trans ?_ (shown _ p o).symm)
      rw [back]
      exact cov p o (le p o)
    · simpa only [f, if_pos (And.intro hp o)] using congrFun hm p
  have alN : N.Alike h h' := back ▸ same ▸ alike_hide h (rest m)
  exact (drops h h' x named r hv alN las hd).2

end SeedEngine.Proof.Plain
