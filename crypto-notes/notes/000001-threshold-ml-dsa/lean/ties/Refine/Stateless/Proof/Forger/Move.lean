import Refine.Stateless.Proof.Forger.Points
import Refine.Stateless.Proof.GameTop
/-! # A session for attempts is answered alike under both seals, or the guess holds -/
noncomputable section
namespace Refine.Stateless.Code.Forger
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open Refine.Nunatak.Code (Holder)
open nunatak_stateless (Abort)

variable {J : Party} {M : Names} {d : Drawn} {S : Holder} {pair : Party → Fin 32 → Fin 256} {y mu : Bytes} {N : Notes} {s : Listing}
  {e : Party}
/-- The guess is the holder's tag on a point that the table lacks. -/
def Hits (J : Party) (M : Names) (S : Holder) (N : Notes) (g : Point × Bytes) : Prop :=
  g.1 ∉ points J M N.made ∧ S.mac M.mac g.1.1 g.1.2.1 g.1.2.2 = some g.2
/-- An honest giver did not report the offered fact. -/
def New (J : Party) (N : Notes) (mu : Bytes) (s : Listing) (e : Party) (x : Offered) : Prop :=
  ∃ o ∈ (if x.proof.isLeft then [e.val] else s.others e), o ≠ J ∧ (o, mu, x.fact) ∉ N.made
variable (K : Keyed J d S.keys) (H : Sound J N.made) (m : mu.length = 64) (v : s.Valid) (hJ : e ≠ J)
  (he : e = s.model.E₁ ∨ e = s.model.E₂)
include v he in
theorem others_two : ∃ o o', s.others e = [o, o'] ∧ o < 4 ∧ o' < 4 ∧ o ≠ e ∧ o' ≠ e := by
  obtain ⟨-, r₁, r₂⟩ := v.roles
  obtain ⟨a, b, c, x, y, z, -⟩ := v
  rcases he with rfl | rfl
  · exact ⟨s.D, s.E₂, by simp [Listing.others, r₁, x, z.symm], a, c, r₁ ▸ x, r₁ ▸ z.symm⟩
  · exact ⟨s.D, s.E₁, by simp [Listing.others, r₂, y, z], a, b, r₂ ▸ y, r₂ ▸ z⟩
include K H m v hJ he
theorem tried_cases {x : Offered} (sm : x.fact.Small) :
    let (Z, Z') := (seals M J pair d, byName J M pair (table J M S N.made) y)
    match tried J M N.made mu s e x with
    | none => ¬ New J N mu s e x ∧ (Z'.Holds mu s e x ↔ Z.Holds mu s e x)
    | some g => New J N mu s e x ∧ (Z.Holds mu s e x → Hits J M S N g) ∧ (y = g.2 → ¬ Z'.Holds mu s e x) := by
  have j : e.val ≠ J.val := fun z => hJ (Fin.ext z)
  obtain ⟨f, c | ⟨c, c'⟩⟩ := x <;> dsimp only [tried, New, Seals.Holds]
  · obtain ⟨a, b, b'⟩ := cookie_vals (pair := pair) (made := N.made) (y := y) (mu := mu) (f := f) K e.2 j
    by_cases h : (e.val, mu, f) ∈ N.made
    · rw [if_pos h, b (cookie_mem h)]
      exact ⟨by simp [h], .rfl⟩
    · rw [if_neg h]
      have n := cookie_new (M := M) H e.2 m sm h
      exact ⟨⟨e, by simp, j, h⟩, fun z => ⟨n, z ▸ a⟩, fun z w => b' n (w.symm.trans z.symm)⟩
  · obtain ⟨o, o', eo, l, l', n, n'⟩ := others_two v he
    have quiet {o : ℕ} (l : o < 4) (n : o ≠ e.val) (h : o = J.val ∨ (o, mu, f) ∈ N.made) :
        (byName J M pair (table J M S N.made) y).directed mu e o e f = (seals M J pair d).directed mu e o e f := by
      by_cases x : o = J.val
      · exact mac_own (.inr rfl) n (.inl x)
      · exact (mac_vals K (.inr rfl) l e.2 n x j).2.1 (mac_mem (h.resolve_left x) e.2 n.symm j)
    have loud {o : ℕ} (l : o < 4) (n : o ≠ e.val) (h : ¬ (o = J.val ∨ (o, mu, f) ∈ N.made)) :
        Hits J M S N (macAt M o e mu f, (seals M J pair d).directed mu e o e f) ∧
        (byName J M pair (table J M S N.made) y).directed mu e o e f ≠ y :=
      have p := mac_new (M := M) (e := e) H l m sm fun z => h (.inr z)
      have q := mac_vals (pair := pair) (made := N.made) (y := y) (mu := mu) (f := f) K (.inr rfl) l e.2 n (fun z => h (.inl z)) j
      ⟨⟨p, q.1⟩, q.2.2 p⟩
    simp only [eo, List.zip_cons_cons, List.zip_nil_right, List.findSome?_cons, List.findSome?_nil, List.map_cons, List.map_nil,
      List.cons.injEq, and_true, Sum.isLeft, Bool.false_eq_true, if_false]
    by_cases h : o = J.val ∨ (o, mu, f) ∈ N.made
    · rw [if_pos h]
      by_cases h' : o' = J.val ∨ (o', mu, f) ∈ N.made
      · rw [if_pos h', quiet l n h, quiet l' n' h']
        refine ⟨?_, .rfl⟩
        rintro ⟨z, hz, a, b⟩
        rcases List.mem_pair.1 hz with rfl | rfl
        exacts [h.elim a b, h'.elim a b]
      · rw [if_neg h']
        exact ⟨⟨o', by simp, fun z => h' (.inl z), fun z => h' (.inr z)⟩, fun z => z.2 ▸ (loud l' n' h').1,
          fun z w => (loud l' n' h').2 (w.2.symm.trans z.symm)⟩
    · rw [if_neg h]
      exact ⟨⟨o, by simp, fun z => h (.inl z), fun z => h (.inr z)⟩, fun z => z.1 ▸ (loud l n h).1,
        fun z w => (loud l n h).2 (w.1.symm.trans z.symm)⟩
omit K H m v hJ he
variable {a : Rho × Mat} {k : Pair} {n : Named} {key : Party → KeyPiece} {F : Pieces} {κ : Party → Party → TagKey} {b : Book}
theorem takes_quiet {Z l} (f : ¬ Forges J Z N (muAt a (image a.2 k) s) s e l) :
    semB a k J key F κ (takes a (image a.2 k) J Z s e l) N b =
      pure (((ofStep (Z.needed (muAt a (image a.2 k) s) s e l)).map fun _ => (), N), b) := by
  unfold Forges at f
  simp only [takes, semB, sem_bind, sem_get, pure_bind, if_neg f, sem_pure]
  cases Z.needed _ _ _ _ <;> rfl
include K H v hJ he in
/-- One honest evaluator takes its facts alike under both seals, and refuses them if it is the place of a guess that fails. -/
theorem takes_cases {l : List Offered} (sm : ∀ x ∈ l, x.fact.Small) :
    let T (Z : Seals) := semB a k J key F κ (takes a (image a.2 k) J Z s e l) N b
    let (Z, Z') := (seals M J pair d, byName J M pair (table J M S N.made) y)
    match l.findSome? (tried J M N.made (muAt a (image a.2 k) s) s e) with
    | none => ∃ r, T Z = pure ((r, N), b) ∧ T Z' = pure ((r, N), b)
    | some g => y = g.2 → Hits J M S N g ∨ T Z = pure ((.error (some .Fact), N), b) ∧ T Z' = pure ((.error (some .Fact), N), b) := by
  have one (x) (hx : x ∈ l) := tried_cases (M := M) (pair := pair) (y := y) K H (mu_length a (image a.2 k) s) v hJ he (sm x hx)
  dsimp only at one ⊢
  split
  · rename_i z
    replace one (x) (hx : x ∈ l) := List.findSome?_eq_none_iff.1 z x hx ▸ one x hx
    have q (Z) : ¬ Forges J Z N (muAt a (image a.2 k) s) s e l := fun ⟨_, x, hx, w⟩ => (one x hx).1 w
    refine ⟨_, takes_quiet (q _), (takes_quiet (q _)).trans ?_⟩
    simp only [Seals.needed, forall₂_congr fun x hx => (one x hx).2]
  · rename_i g z
    obtain ⟨x, hx, z⟩ := List.exists_of_findSome?_eq_some z
    have := z ▸ one x hx
    intro ey
    have refuse {Z : Seals} (h : ¬ Z.Holds (muAt a (image a.2 k) s) s e x) :
        semB a k J key F κ (takes a (image a.2 k) J Z s e l) N b = pure ((.error (some .Fact), N), b) := by
      rw [takes_quiet fun w => h (w.1 x hx), Seals.needed, if_neg fun w => h (w.1 x hx)]; rfl
    exact (Classical.em _).imp this.2.1 fun h => ⟨refuse h, refuse (this.2.2 ey)⟩
include K H in
theorem attempts_cases (rq₁ rq₂ err) : let g := guess J M a (image a.2 k) N (.attempts rq₁ rq₂ err)
    let R (Z : Seals) := semB a k J key F κ (answer a (image a.2 k) J n Z (.attempts rq₁ rq₂ err)) N b
    (∃ x ∈ g, Hits J M S N x) ∨ ∃ r, R (seals M J pair d) = pure r ∧
      R (byName J M pair (table J M S N.made) (g.elim [] (·.2))) = pure r ∧ r.1.2.made = N.made ∧ r.1.2.forged = N.forged := by
  intro g R
  rcases s₁ : started true rq₁ with _ | ⟨s, l₁⟩
  · exact .inr ⟨((.error none, N), b), by simp [R, answer, s₁, semB], by simp [R, answer, s₁, semB], rfl, rfl⟩
  rcases s₂ : started true rq₂ with _ | ⟨s', l₂⟩
  · exact .inr ⟨((.error none, N), b), by simp [R, answer, s₁, s₂, semB], by simp [R, answer, s₁, s₂, semB], rfl, rfl⟩
  by_cases es : s' = s
  swap
  · exact .inr ⟨((.error none, N), b), by simp [R, answer, s₁, s₂, es, semB], by simp [R, answer, s₁, s₂, es, semB], rfl, rfl⟩
  subst es
  by_cases v : s'.Valid
  swap
  · exact .inr ⟨((.error (some .Order), N), b), by simp [R, answer, s₁, s₂, v, semB], by simp [R, answer, s₁, s₂, v, semB], rfl, rfl⟩
  let T (Z : Seals) (E : Party) (l : List Offered) : Run Unit := if E ≠ J then takes a (image a.2 k) J Z s' E l else pure ()
  let tail := need none (ask (.attempts s'.model)) >>= fun shown =>
    (modify fun N => { N with passed := N.passed ++ [⟨s', err, fun i => ((shown i).getD 0).1⟩] } : Run PUnit) >>=
      fun _ => pure (s'.listed.map fun i => (shown i).getD 0)
  have form (Z) : R Z = semB a k J key F κ (T Z s'.model.E₁ l₁ >>= fun _ => T Z s'.model.E₂ l₂ >>= fun _ => tail) N b := by
    simp only [R, T, tail, answer, s₁, s₂, v, semB, sem_bind, sem_need, sem_pure, pure_bind, not_true, if_false, ne_eq]
    by_cases x₁ : s'.model.E₁ = J <;> by_cases x₂ : s'.model.E₂ = J <;>
      simp only [x₁, x₂, not_true, not_false_eq_true, if_true, if_false, sem_bind, sem_pure, pure_bind, sem_need]
  obtain ⟨r, er, kr⟩ : ∃ r, semB a k J key F κ tail N b = pure r ∧ r.1.2.made = N.made ∧ r.1.2.forged = N.forged := by
    refine Still.out ?_ N b
    refine (Still.need _ (.ask _)).bind fun _ => .bind (.modify ?_) fun _ => .pure _
    exact fun _ => ⟨rfl, rfl⟩
  let one (E : Party) (l : List Offered) := if E = J then none else l.findSome? (tried J M N.made (muAt a (image a.2 k) s') s' E)
  have eg : g = (one s'.model.E₁ l₁).or (one s'.model.E₂ l₂) := by simp only [g, guess, s₁, s₂, Option.bind_some, one]
  have step (E l) (hE : E = s'.model.E₁ ∨ E = s'.model.E₂) (sm : ∀ x ∈ l, x.fact.Small) (y) :
      let (Z, Z') := (seals M J pair d, byName J M pair (table J M S N.made) y)
      match one E l with
      | none => ∃ r, semB a k J key F κ (T Z E l) N b = pure ((r, N), b) ∧ semB a k J key F κ (T Z' E l) N b = pure ((r, N), b)
      | some g => y = g.2 → Hits J M S N g ∨ semB a k J key F κ (T Z E l) N b = pure ((.error (some .Fact), N), b) ∧
          semB a k J key F κ (T Z' E l) N b = pure ((.error (some .Fact), N), b) := by
    by_cases x : E = J
    · simp only [one, T, x, if_true, ne_eq, not_true, if_false]; exact ⟨.ok (), rfl, rfl⟩
    · simp only [one, T, x, if_false, ne_eq, not_false_eq_true, if_true]; exact takes_cases K H v x hE sm
  have c₁ := step _ l₁ (.inl rfl) (started_small s₁) (g.elim [] (·.2))
  have c₂ := step _ l₂ (.inr rfl) (started_small s₂) (g.elim [] (·.2))
  rw [form, form]
  dsimp only at c₁ c₂
  rcases o₁ : one s'.model.E₁ l₁ with _ | g₁ <;> rw [o₁] at c₁ eg
  · obtain ⟨x | x, p, p'⟩ := c₁
    · exact .inr ⟨_, sem_bind_error _ _ _ p, sem_bind_error _ _ _ p', rfl, rfl⟩
    rw [semB, semB, sem_bind_ok _ _ _ p, sem_bind_ok _ _ _ p']
    rcases o₂ : one s'.model.E₂ l₂ with _ | g₂ <;> rw [o₂] at c₂ eg
    · obtain ⟨x | x, q, q'⟩ := c₂
      · exact .inr ⟨_, sem_bind_error _ _ _ q, sem_bind_error _ _ _ q', rfl, rfl⟩
      · exact .inr ⟨r, (sem_bind_ok _ _ _ q).trans er, (sem_bind_ok _ _ _ q').trans er, kr⟩
    · exact (c₂ (by rw [eg]; rfl)).imp (fun h => ⟨g₂, eg, h⟩) fun q =>
        ⟨_, sem_bind_error _ _ _ q.1, sem_bind_error _ _ _ q.2, rfl, rfl⟩
  · exact (c₁ (by rw [eg]; rfl)).imp (fun h => ⟨g₁, eg, h⟩) fun q =>
      ⟨_, sem_bind_error _ _ _ q.1, sem_bind_error _ _ _ q.2, rfl, rfl⟩

end Refine.Stateless.Code.Forger
