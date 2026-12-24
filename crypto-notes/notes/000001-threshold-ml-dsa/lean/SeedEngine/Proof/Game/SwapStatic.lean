import SeedEngine.Proof.Game.Vault
import SeedEngine.Proof.Game.SwapLaws
/-! The hidden stream of a program is one to one with its rest and the true replies of matched places. -/
noncomputable section
namespace SeedEngine.Proof.Game.Swap
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
variable {P : G.Program} {N : G.Matching}

/-- The hand with the hidden stream `a`. -/
def handWith (h : G.Hand) (a : G.Stream) : G.Hand := { h with t := pick a h.t }

theorem pick_pick {β : Type} (a b : β) (k : G.Sets → β) : pick a (pick b k) = pick a k :=
  funext fun U => by unfold pick; split_ifs <;> rfl
theorem pick_plus {β : Type} (a : β) (k : G.Sets → β) : pick a k G.plus = a := if_pos rfl
theorem pick_self {β : Type} (k : G.Sets → β) : pick (k G.plus) k = k :=
  funext fun U => by
    unfold pick
    split_ifs with e
    · rw [e]
    · rfl
theorem known_pick (a : G.Stream) (k : G.Sets → G.Stream) : known (pick a k) = known k :=
  funext fun U => by unfold known pick; split_ifs <;> rfl

theorem wire_mem {h : G.Hand} (hh : P.Values h) {k : Kind G.H G.σ} (w : G.Wire k) (e : G.Replies) :
    P.wire w none h e ∈ k.W := by
  refine add_mem (add_mem (add_mem (sum_mem fun U _ => w.piece_mem ..) (sum_mem fun s _ => sum_mem fun c _ => ?_))
    (sum_mem fun s _ => sum_mem fun l _ => ?_)) (w.const_mem e)
  · cases w.carried s c e with
    | none => exact zero_mem _
    | some m => exact m.value _ (hh.1 s c).1
  · cases w.lasting s l e with
    | none => exact zero_mem _
    | some m => exact m.value _ (hh.2 s l)

/-- A true reply reads the replies of earlier rounds. -/
theorem truth_before {h : G.Hand} {x : G.H → G.Priv} {e e' : G.Replies} {p : G.Place}
    (he : P.before (P.round p) e = P.before (P.round p) e') : P.truth h x e p = P.truth h x e' p := by
  simp only [Program.truth, he]

/-- It reads the private values of the owner of an input. -/
theorem truth_priv {h : G.Hand} {x x' : G.H → G.Priv} {p : G.Place} (hx : ∀ j a, P.role p = .input j a → x j = x' j)
    (e : G.Replies) : P.truth h x e p = P.truth h x' e p := by
  unfold Program.truth
  split
  · next j a k => rw [hx j a k]
  all_goals rfl

theorem run_priv (hP : P.Shape X) {x x' : G.H → G.Priv} (hx : ∀ j ∈ P.preparers, j ∉ G.plus.1 → x j = x' j) (h : G.Hand)
    (named : G.Replies) (r : ℕ) : P.run h x named r = P.run h x' named r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext p
    simp only [Program.run, ih]
    split_ifs with a b
    · refine truth_priv (fun j v k => hx j ?_ ?_) _
      · have := (hP.places p).1
        simp only [Program.Fitted, k] at this
        exact this.2
      · simpa only [Program.Formed, k] using b
    · rfl
    · rfl

/-- The run keeps the value of a place after its round. -/
theorem run_stays (h : G.Hand) (x : G.H → G.Priv) (named : G.Replies) {p : G.Place} {r r' : ℕ} (hp : P.round p ≤ r)
    (hr : r ≤ r') : P.run h x named r' p = P.run h x named r p := by
  induction r', hr using Nat.le_induction with
  | base => rfl
  | succ m hm ih => simp only [Program.run, if_neg (show ¬ P.round p = m + 1 by omega), ih]

theorem run_names (h : G.Hand) (x : G.H → G.Priv) {named named' : G.Replies} {r : ℕ}
    (hn : ∀ p, P.round p ≤ r → named' p = named p) {m : ℕ} (hm : m ≤ r) : P.run h x named' m = P.run h x named m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext p
    simp only [Program.run, ih (by omega)]
    split_ifs with a b
    · rfl
    · exact hn p (by omega)
    · rfl

/-- Later rounds keep the run of earlier ones. -/
theorem run_before {named named' : G.Replies} {r r' k : ℕ} (hr : r ≤ r') (hn : ∀ p, P.round p ≤ r → named' p = named p)
    (hk : k ≤ r + 1) (h : G.Hand) (x : G.H → G.Priv) : P.before k (P.run h x named' r') = P.before k (P.run h x named r) := by
  funext p
  unfold Program.before
  split_ifs with a
  · rw [run_stays h x named' (show P.round p ≤ r by omega) hr, run_names h x hn le_rfl]
  · rfl

theorem run_formed {p : G.Place} (hp : P.Formed p) {r : ℕ} (h1 : 1 ≤ P.round p) (hr : P.round p ≤ r) (h : G.Hand)
    (x : G.H → G.Priv) (named : G.Replies) : P.run h x named r p = P.truth h x (P.run h x named r) p := by
  obtain ⟨m, e⟩ : ∃ m, P.round p = m + 1 := ⟨P.round p - 1, by omega⟩
  rw [run_stays h x named e.le (e ▸ hr)]
  simp only [Program.run, if_pos e, if_pos hp]
  exact (truth_before (run_before (by omega) (fun _ _ => rfl) e.le h x)).symm

theorem run_named {p : G.Place} (hp : ¬ P.Formed p) (h h' : G.Hand) (x x' : G.H → G.Priv) (named : G.Replies) (r : ℕ) :
    P.run h x named r p = P.run h' x' named r p := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Program.run, if_neg hp, ih]

theorem eq_of_known {t t' : G.Sets → G.Stream} (ht : known t = known t') {U : G.Sets} (hU : U ≠ G.plus) : t U = t' U := by
  have := congrFun ht U
  simpa only [known, if_neg hU, Option.some.injEq] using this

/-- An input of a member of `C⁺` reads known streams only. -/
theorem truth_plus {h h' : G.Hand} (ht : known h.t = known h'.t) (hv : h.vals = h'.vals) {p : G.Place} {j a}
    (hp : P.role p = .input j a) (hj : j ∈ G.plus.1) (x : G.H → G.Priv) (e : G.Replies) :
    P.truth h x e p = P.truth h' x e p := by
  have k (U : G.Sets) (hU : j ∉ U.1) : h.t U = h'.t U := eq_of_known ht fun c => hU (c ▸ hj)
  have e1 : Program.held j h.t = Program.held j h'.t := funext fun U => by
    unfold Program.held
    split_ifs with c
    · rfl
    · rw [k U c]
  have e2 : (without j fun U => (G.kind (G.sort p)).up (P.mask p (h.t U))) =
      without j fun U => (G.kind (G.sort p)).up (P.mask p (h'.t U)) := funext fun U => by
    unfold without
    split_ifs with c
    · rfl
    · simp only [k U c]
  simp only [Program.truth, Program.masked, hp, Program.own, Program.mine, e1, e2, hv]

/-- True replies on the replies `w p`, and pieces where there are none. -/
def tauP (P : G.Program) (N : G.Matching) (x : G.H → G.Priv) (w : G.Place → Option G.Replies) (h : G.Hand) : G.Replies :=
  fun p => match w p with
    | some e => P.truth h x e p
    | none => N.piece h.t p

/-- If the values agree at all matched places, so do the pieces. -/
theorem piece_eq (hP : P.Good N X) {h h' : G.Hand} (hh : P.Values h) (al : N.Alike h h') (las : h.las = h'.las)
    {x : G.H → G.Priv} {w : G.Place → Option G.Replies} (e : ∀ p, P.Matched p → tauP P N x w h p = tauP P N x w h' p) :
    ∀ p, P.Matched p → N.piece h.t p = N.piece h'.t p := by
  intro p
  induction hn : N.rank p using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    intro hp
    have k := e p hp
    unfold tauP at k
    cases hw : w p with
    | none => simpa only [hw] using k
    | some v =>
      simp only [hw] at k
      exact (hP.ordered h h' x v p hh al las hp fun p' a b => ih _ (hn ▸ b) p' rfl a).1 k

theorem values_with {h : G.Hand} (hh : P.Values h) (a : G.Stream) : P.Values (handWith h a) := hh

theorem alike_with {h : G.Hand} {a a' : G.Stream} (e : N.rest (pick a h.t) = N.rest (pick a' h.t)) :
    N.Alike (handWith h a) (handWith h a') :=
  ⟨(known_pick a h.t).trans (known_pick a' h.t).symm, e, rfl, rfl⟩

/-- The rest and the matched pieces fix the hidden stream. -/
theorem eq_of_piece (hP : P.Good N X) {t : G.Sets → G.Stream} {a a' : G.Stream} (e : N.rest (pick a t) = N.rest (pick a' t))
    (k : ∀ p, P.Matched p → N.piece (pick a t) p = N.piece (pick a' t) p) : a = a' := by
  have := (hP.splits (pick a' t)).1 a
  rw [pick_pick, pick_plus] at this
  exact this e k

theorem piece_oneOne (hP : P.Good N X) (t : G.Sets → G.Stream) :
    OneOne (fun a => N.rest (pick a t) = N.rest t) P.Matched fun a => N.piece (pick a t) :=
  ⟨fun _ _ a b k => eq_of_piece hP (a.trans b.symm) k, (hP.splits t).2⟩

theorem tauP_oneOne (hP : P.Good N X) {h : G.Hand} (hh : P.Values h) (x : G.H → G.Priv) (w : G.Place → Option G.Replies) :
    OneOne (fun a => N.rest (pick a h.t) = N.rest h.t) P.Matched fun a => tauP P N x w (handWith h a) :=
  (piece_oneOne hP h.t).of_inj fun a _ b c k => eq_of_piece hP (b.trans c.symm)
    (piece_eq hP (values_with hh a) (alike_with (b.trans c.symm)) rfl k)

/-- A formed place is matched, fixed or bare. -/
theorem formed_cases {p : G.Place} (hp : P.Formed p) : P.Matched p ∨ P.Opens p .fixed ∨ P.Opens p .bare := by
  unfold Program.Formed at hp
  unfold Program.Matched Program.Opens
  cases k : P.role p with
  | input j a => simp only [k] at hp; exact .inl hp
  | kept S φ => exact .inl trivial
  | opened S φ how =>
    cases how with
    | fixed => exact .inr (.inl ⟨S, φ, rfl⟩)
    | covered => exact .inl trivial
    | bare => exact .inr (.inr ⟨S, φ, rfl⟩)
  | _ => simp only [k] at hp

/-- Two runs agree if the true replies of matched places agree on them. -/
theorem run_eq (hP : P.Good N X) {h h' : G.Hand} (hh : P.Values h) (al : N.Alike h h') (las : h.las = h'.las)
    {x : G.H → G.Priv} {named : G.Replies} {r : ℕ}
    (e : ∀ p, P.Matched p → P.truth h x (P.run h x named r) p = P.truth h' x (P.run h' x named r) p) :
    P.run h x named r = P.run h' x named r := by
  have key : ∀ m ≤ r, P.run h x named m = P.run h' x named m := fun m hm => by
    induction m with
    | zero => rfl
    | succ m ih =>
      have ih := ih (by omega)
      funext p
      simp only [Program.run]
      split_ifs with a b
      · rcases formed_cases b with c | c | c
        · rw [← truth_before (run_before (show m ≤ r by omega) (fun _ _ => rfl) a.le h x),
            ← truth_before (run_before (show m ≤ r by omega) (fun _ _ => rfl) a.le h' x)]
          exact e p c
        · exact (hP.unread.1 h h' hh al).1 x x _ _ p c
        · exact (((hP.cancels h h' x named m hh al las) fun q _ _ => congrFun ih q).1 p a.le).1 c
      · rfl
      · exact congrFun ih p
  exact key r le_rfl

theorem run_oneOne (hP : P.Good N X) {h : G.Hand} (hh : P.Values h) (x : G.H → G.Priv) (named : G.Replies) (r : ℕ) :
    OneOne (fun a => N.rest (pick a h.t) = N.rest h.t) P.Matched
      fun a => P.truth (handWith h a) x (P.run (handWith h a) x named r) :=
  (piece_oneOne hP h.t).of_inj fun a a' b c k => by
    have al : N.Alike (handWith h a) (handWith h a') := alike_with (b.trans c.symm)
    have e := run_eq hP (values_with hh a) al rfl k
    refine eq_of_piece hP (b.trans c.symm) (piece_eq hP (values_with hh a) al rfl (x := x)
      (w := fun _ => some (P.run (handWith h a) x named r)) fun p hp => ?_)
    have := k p hp
    simp only [← e] at this
    exact this

theorem form_congr {k : Kind G.H G.σ} {φ : G.Form k} {h h' : G.Hand} {e : G.Replies}
    (hφ : φ.All fun w => P.wire w none h e = P.wire w none h' e) (c : G.σ → k.P) :
    P.form φ c none h e = P.form φ c none h' e := by
  unfold Program.form Program.linear
  rw [List.map_congr_left fun t ht => by rw [(hφ.1 t ht).1, (hφ.1 t ht).2.1],
    List.map_congr_left (l := φ.lin) fun w hw => by rw [hφ.2 w hw]]

/-- Pieces of loose places move no other true reply. -/
theorem apart_truth (hP : P.Good N X) (ns : ¬ P.Sealed) {h h' : G.Hand} (hh : P.Values h) (al : N.Alike h h')
    (e : ∀ p, P.Matched p → ¬ P.Loose p → N.piece h.t p = N.piece h'.t p) (x : G.H → G.Priv) (v : G.Replies) {p : G.Place}
    (hp : P.Matched p) (hl : ¬ P.Loose p) : P.truth h x v p = P.truth h' x v p := by
  have k := (hP.apart ns h h' v hh al e).1 p
  have k' := (hP.apart ns h h' (P.before (P.round p) v) hh al e).1 p
  cases r : P.role p with
  | input j a => simp only [r] at k; exact k x
  | kept S φ =>
    simp only [r] at k'
    simp only [Program.truth, r, form_congr k'.1, k'.2]
  | opened S φ how =>
    simp only [r] at k'
    simp only [Program.truth, r, form_congr k'.1, k'.2]
  | loose S φ w => exact absurd ⟨S, φ, w, r⟩ hl
  | _ => simp only [Program.truth, r]

/-- True replies off loose places fix the pieces off loose places. -/
theorem apart_piece (hP : P.Good N X) (ns : ¬ P.Sealed) {h h' : G.Hand} (hh : P.Values h) (al : N.Alike h h')
    (las : h.las = h'.las) {x : G.H → G.Priv} {w : G.Place → Option G.Replies}
    (e : ∀ p, P.Matched p → ¬ P.Loose p → tauP P N x w h p = tauP P N x w h' p) :
    ∀ p, P.Matched p → ¬ P.Loose p → N.piece h.t p = N.piece h'.t p := by
  obtain ⟨a, ha, hm⟩ := (hP.splits h.t).2 fun p => if P.Loose p then N.piece h.t p else N.piece h'.t p
  have al₁ : N.Alike h (handWith h a) := ⟨(known_pick a h.t).symm, ha.symm, rfl, rfl⟩
  have al₂ : N.Alike (handWith h a) h' := ⟨(known_pick a h.t).trans al.1, ha.trans al.2.1, al.2.2.1, al.2.2.2⟩
  have off (p : G.Place) (hp : P.Matched p) (hl : ¬ P.Loose p) : N.piece (handWith h a).t p = N.piece h'.t p :=
    (hm p hp).trans (if_neg hl)
  have key := piece_eq hP hh al₁ rfl (x := x) (w := fun p => if P.Loose p then none else w p) fun p hp => by
    by_cases hl : P.Loose p
    · simp only [tauP, if_pos hl]
      exact ((hm p hp).trans (if_pos hl)).symm
    · have k := e p hp hl
      simp only [tauP, if_neg hl] at k ⊢
      rw [k]
      cases w p with
      | none => exact (off p hp hl).symm
      | some v => exact (apart_truth hP ns (values_with hh a) al₂ off x v hp hl).symm
  exact fun p hp hl => (key p hp).trans (off p hp hl)

end SeedEngine.Proof.Game.Swap
