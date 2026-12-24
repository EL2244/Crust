import AllLive.Proof.Facts.Steer
import AllLive.Proof.Plan.Box
import Rime.Proof.Box.RenyiEach
import Rime.Proof.Box.Dom
import Rime.Proof.Tools.All
/-! # What one call of the staged games does to the state -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call Content Plan)
open scoped ENNReal

/-! ## Results along the paths that can occur -/
section Paths
variable {Z α β : Type} {V : Z → Type}
def Paths (P : α → Prop) : Prog Z V α → Prop
  | .ret a => P a
  | .draw q k => ∀ b ∈ q.support, Paths P (k b)
  | .ask _ k => ∀ v, Paths P (k v)
theorem Paths.bind {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (h : Paths P p)
    (h' : ∀ a, P a → Paths P' (f a)) : Paths P' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask z k ih => exact fun v => ih v (h v)
theorem Paths.all (p : Prog Z V α) : Paths (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask z k ih => exact ih
theorem Paths.map {P : β → Prop} (p : Prog Z V α) {f : α → β} (h : ∀ a, P (f a)) : Paths P (f <$> p) :=
  (Paths.all p).bind fun a _ => h a
theorem Paths.fixed {P : α → Prop} {p : Prog Z V α} (h : Paths P p) (g : (z : Z) → V z) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; rw [(PMF.mem_support_pure_iff _ _).1 hb]; exact h
  | draw q k ih => intro a ha; obtain ⟨b, hb, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b hb) a ha
  | ask z k ih => exact ih _ (h _)
theorem Paths.lands {P : α → Prop} {p : Prog Z V α} (h : Paths P p) (ν : (z : Z) → PMF (V z)) : Rime.Core.Lands ν P p := by
  intro T
  induction p generalizing T with
  | ret a => intro b hb; rw [lazyT_ret, PMF.mem_support_pure_iff] at hb; subst hb; exact h
  | draw q k ih =>
    intro a ha; rw [lazyT_draw, PMF.mem_support_bind_iff] at ha
    obtain ⟨b, hb, ha⟩ := ha; exact ih b (h b hb) T a ha
  | ask z k ih => intro a ha; obtain ⟨v, T₁, -, -, hv⟩ := path_ask ha; exact ih v (h v) T₁ a hv
end Paths

/-! ## The parts of the code -/
variable {r : Row} (C : Finset r.Party) (qs : ℕ)
abbrev Data (r : Row) := Table × (r.Party → Pair)
abbrev Images (r : Row) := Fin r.K → Vec 6 Fq
def images (l : Level) (A : Mat) : PMF (Images r) := each r.K fun _ => if l = .even then unif _ else (nonceLaw r).map (image A)
def fresh (mu : Dig) : Content r := ⟨mu, fun _ => none, none, false, fun _ => none, fun _ => none⟩
def joined (c : Content r) (i : r.Party) (w : Images r) : Content r := { c with w := update c.w i (some w) }
abbrev May (s : Inner.State r) (c : Content r) (i : r.Party) : Prop := ¬ s.lost ∧ i ∉ C ∧ c.w i = none ∧ Inner.Room qs s.contents i
abbrev Full (c : Content r) : Prop := ¬ c.spoilt ∧ ∀ j ∉ C, (c.w j).isSome
def bitsAt (l : Level) (d : Data r) (A : Mat) (c : Content r) (k : Fin r.K) (ch : Rime.Challenge) : PMF (r.Party → Bool) :=
  each r.N fun j => if j ∈ C then pure true else bit (r := r) l A (d.2 j) ch ((c.w j).elim 0 (· k))
def planAt (l : Level) (d : Data r) (A : Mat) (c : Content r) (k : Fin r.K) (p : Option Pick) : PMF (Plan r) :=
  p.elim (pure ⟨none, fun _ => false, none⟩) fun p => (fun b => (⟨some p, b, none⟩ : Plan r)) <$> bitsAt C l d A c k p.c
def put (s : Inner.State r) (m : ℕ) (c : Content r) : Inner.State r := { s with contents := s.contents.set m c }
def cover (s : Inner.State r) (mu : Dig) (off : r.Wraps) (w : Images r) (o : Fin r.K → Fin 8 → Out) : Inner.Cover :=
  s.set.puts (fun k => Inner.points mu (Inner.cellsAt s.A (off k) (w k))) o
/-- What follows the draw of the images. -/
def afterImages (l : Level) (m : ℕ) (i : r.Party) (off : r.Wraps) (d : Data r) (s : Inner.State r) (c : Content r) (w : Images r) :
    P (Option r.Wraps × Both r) :=
  if Full C (joined c i w) then do
    let o ← sample (unif (Fin r.K → Fin 8 → Out))
    let plan ← sample (each r.K fun k => planAt C l d s.A (joined c i w) k (pickOn (r := r) d.1 s.t (Inner.cellsAt s.A (off k) (w k)) (o k)))
    pure (some fun k => r.cell (w k), d, { put s m { joined c i w with plan := some plan } with set := cover s c.mu off w o })
  else pure (some fun k => r.cell (w k), d, put s m (joined c i w))
def flagged (c : Content r) (i : r.Party) (f : Fin r.K → Bool) : Content r :=
  { c with flags := update c.flags i (some f), spoilt := c.plan.isNone }
def flagsLaw (l : Level) (d : Data r) (A : Mat) (c : Content r) (i : r.Party) (streams : Fin r.K → Option Out) : PMF (Fin r.K → Bool) :=
  match c.plan with
  | some p => pure fun k => (p k).pick.isSome && (p k).bits i
  | none => each r.K fun k => (Inner.steered streams k).elim (pure false) fun ch => bit (r := r) l A (d.2 i) ch ((c.w i).elim 0 (· k))
def wanted (c : Content r) (i : r.Party) (want : Finset (Fin r.K)) : Content r := { c with asked := update c.asked i (some want) }
abbrev Asks (c : Content r) (i : r.Party) (want : Finset (Fin r.K)) : Prop := c.asked i = none ∧ ∃ f ∈ c.flags i, Wanted f want
def sumAt (l : Level) (d : Data r) (s : Inner.State r) (c : Content r) (want : Finset (Fin r.K)) (k : Fin r.K) : PMF (Option (Vec 5 Fq)) :=
  match c.plan.bind fun p => (p k).pick with
  | some p => if k ∈ want ∧ c.Released C k then
      some <$> if l = .real then realSum r C s.A p.c d.2 fun j => (c.w j).elim 0 (· k)
        else idealSum r C s.A p.c (fun j => (c.w j).elim 0 (· k)) s.star s.rest
    else pure none
  | none => pure none
variable {C qs} {l : Level} {m : ℕ} {i : r.Party} {d : Data r} {s : Inner.State r} {c : Content r}
theorem staging_bind (hc : s.contents[m]? = some c) (off : r.Wraps) : staging C qs l (.bind m i off) (d, s) =
    if May C qs s c i then sample (images l s.A) >>= afterImages C l m i off d s c else pure (none, d, s) := by
  simp only [staging, hc]; rfl
theorem staging_flag (hc : s.contents[m]? = some c) (streams : Fin r.K → Option Out) : staging C qs l (.flag m i streams) (d, s) =
    if (c.w i).isSome ∧ c.flags i = none then
      (fun f => (some f, d, put s m (flagged c i f))) <$> sample (flagsLaw l d s.A c i streams) else pure (none, d, s) := by
  simp only [staging, hc]; rfl
theorem staging_respond (hc : s.contents[m]? = some c) (want : Finset (Fin r.K)) : staging C qs l (.respond m i want) (d, s) =
    if Asks c i want then (fun z => (some z, d, put s m (wanted c i want))) <$>
      sample (each r.K (sumAt C l d s (wanted c i want) want)) else pure (none, d, s) := by
  simp only [staging, hc]; rfl
theorem staging_bind_none (hc : s.contents[m]? = none) (off) : staging C qs l (.bind m i off) (d, s) = pure (none, d, s) := by
  simp only [staging, hc]
theorem staging_flag_none (hc : s.contents[m]? = none) (x) : staging C qs l (.flag m i x) (d, s) = pure (none, d, s) := by
  simp only [staging, hc]
theorem staging_respond_none (hc : s.contents[m]? = none) (x) : staging C qs l (.respond m i x) (d, s) = pure (none, d, s) := by
  simp only [staging, hc]
theorem staging_f (y : Bytes) : staging C qs l (.f y) (d, s) = (·, d, s) <$> Inner.look (base (some d.1)) s.set y := by
  simp only [staging, Inner.answer, Functor.map_map]
theorem staging_start (mu : Dig) : staging C qs l (.start mu) (d, s) = pure ((), d, { s with contents := s.contents ++ [fresh mu] }) := rfl

/-! ## Moves -/
def AllPicked (p : Fin r.K → Plan r) : Prop := ∀ k, ∀ y ∈ (p k).pick, Picked y.c
variable (C qs) in
inductive Change (s : Inner.State r) (c : Content r) : Content r → Prop
  | bind i w : May C qs s c i → Change s c (joined c i w)
  | complete i w p : May C qs s c i → Full C (joined c i w) → AllPicked p → Change s c { joined c i w with plan := some p }
  | flag i f : (c.w i).isSome → c.flags i = none → (∀ p ∈ c.plan, ∀ k, f k → (p k).bits i) → Change s c (flagged c i f)
  | respond i want : Asks c i want → Change s c (wanted c i want)
variable (C qs) in
inductive Move (s : Inner.State r) : Inner.State r → Prop
  | same : Move s s
  | start mu : Move s { s with contents := s.contents ++ [fresh mu] }
  | put m c c' set : s.contents[m]? = some c → Change C qs s c c' → Move s { put s m c' with set := set }
theorem picked_pickOn {g : Table} {t X o} {y : Pick} (h : y ∈ pickOn (r := r) g t X o) : Picked y.c := by
  obtain ⟨j, hj, rfl⟩ := Option.mem_map.1 h
  have f := choose_filter hj
  dsimp only at f ⊢
  exact ⟨⟨_, by rw [Table.at]⟩, f⟩
theorem planAt_pick {A k p} {y : Plan r} (h : y ∈ (planAt C l d A c k p).support) : y.pick = p ∧ y.sum = none := by
  cases p with
  | none => rw [(PMF.mem_support_pure_iff _ _).1 h]; exact ⟨rfl, rfl⟩
  | some p => obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact ⟨rfl, rfl⟩
theorem afterImages_moves (hc : s.contents[m]? = some c) (h : May C qs s c i) (off w) :
    Paths (fun y => y.2.1 = d ∧ Move C qs s y.2.2 ∧ ∃ c', c'.w = update c.w i (some w) ∧ y.2.2.contents = s.contents.set m c')
      (afterImages C l m i off d s c w) := by
  unfold afterImages
  split_ifs with h3
  · intro o _ p hp
    refine ⟨rfl, .put m c _ _ hc (.complete i w p h h3 fun k y hy => ?_), _, rfl, rfl⟩
    rw [(planAt_pick (Rime.Core.mem_support_each hp k)).1] at hy
    exact picked_pickOn hy
  · exact ⟨rfl, .put m c _ s.set hc (.bind i w h), _, rfl, rfl⟩
theorem staging_moves (x : Call r) : Paths (fun y => y.2.1 = d ∧ Move C qs s y.2.2) (staging C qs l x (d, s)) := by
  cases x with
  | f y => rw [staging_f]; exact Paths.map _ fun _ => ⟨rfl, .same⟩
  | start mu => exact ⟨rfl, .start mu⟩
  | bind m i off =>
    rcases hc : s.contents[m]? with _ | c
    · rw [staging_bind_none hc]; exact ⟨rfl, .same⟩
    · rw [staging_bind hc]; split_ifs with h
      · refine (Paths.all _).bind fun w _ => ?_
        have := (afterImages_moves (l := l) (d := d) hc h off w).bind (f := pure) (P' := fun y => y.2.1 = d ∧ Move C qs s y.2.2)
          fun y hy => ⟨hy.1, hy.2.1⟩
        rwa [bind_pure] at this
      · exact ⟨rfl, .same⟩
  | flag m i streams =>
    rcases hc : s.contents[m]? with _ | c
    · rw [staging_flag_none hc]; exact ⟨rfl, .same⟩
    · rw [staging_flag hc]; split_ifs with h
      · intro f hf
        refine ⟨rfl, .put m c _ s.set hc (.flag i f h.1 h.2 fun p hp k hk => ?_)⟩
        simp only [flagsLaw, Option.mem_def.1 hp] at hf
        rw [(PMF.mem_support_pure_iff _ _).1 hf] at hk
        exact (Bool.and_eq_true_iff.1 hk).2
      · exact ⟨rfl, .same⟩
  | respond m i want =>
    rcases hc : s.contents[m]? with _ | c
    · rw [staging_respond_none hc]; exact ⟨rfl, .same⟩
    · rw [staging_respond hc]; split_ifs with h
      · exact Paths.map _ fun _ => ⟨rfl, .put m c _ s.set hc (.respond i want h)⟩
      · exact ⟨rfl, .same⟩
end AllLive.Proof.Steps
