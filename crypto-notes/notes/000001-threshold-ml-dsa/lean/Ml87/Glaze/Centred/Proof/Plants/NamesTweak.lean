import Ml87.Glaze.Centred.Proof.Plants.NamesTools
-- A copy of `Glaze.Centred.Proof.Plants.NamesTweak` at the constants of ML-DSA-87.
/-! # The name of a key: calls that the levels 4 and 5 answer alike -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)}
variable {σ : Type} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {H : (x : Ext D R) → σ → PMF (x.Ans × σ)} {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n₀ : Numbers}
  {Qr Q n : ℕ} {X : Fin R → Full Γ} {κ : Fin R → PairKeys Γ.ρ} {m m' : Mach π D R} {b b' : Notes π Γ.ρ} {TL TR TL' TR' : Table π Γ R₀}

/-- The deals with the pair keys `κ`. -/
def rekey (X : Fin R → Full Γ) (κ : Fin R → PairKeys Γ.ρ) : Fin R → Full Γ := fun k => (((X k).1.1, (X k).1.2.1, κ k), (X k).2)
theorem known_rekey (k) : known U (shows C U (rekey X κ) k) = known U (shows C U X k) := by
  have g (o : Option (Party Γ.ρ)) (f : Deal Γ.ρ → Pair) : (o.bind (shows C U (rekey X κ) k).2.2).elim 0 (f ·.1) = (o.bind (shows C U X k).2.2).elim 0 (f ·.1) := by
    cases o <;> simp only [shows, early, rekey, Option.bind_none, Option.bind_some]; split <;> rfl
  exact congrArg₂ Deal.mk (funext fun V => g _ (·.piece V)) (funext fun G => congrArg (ite _ _) (g _ (·.estimate G)))
theorem planted_rekey (k sid coins salt) : planted (π := π) U sid coins salt (shows C U (rekey X κ) k) = planted U sid coins salt (shows C U X k) := by
  funext root y; cases y <;> simp only [planted, known_rekey] <;> rfl
variable (π D R) in
/-- The parts of the state in which the levels differ. -/
structure Extra where (stored : Party Γ.ρ → Stored D) (keyed : Dig → Option (Fin R)) (asked : Set Record) (named : Set Dig)
def tweak (m : Mach π D R) (a : Extra D R) : Mach π D R := { m with stored := a.stored, keyed := a.keyed, asked := a.asked, named := a.named }
variable {a : Extra D R} {j : ℕ}
/-- The calls that read no record, pair key or stored key. -/
def Plain : Inner π Γ → Prop
  | .ora _ | .act _ _ (.ora _) | .act _ _ (.open _) | .act _ _ (.store ..) | .act _ _ (.session ..) => False
  | _ => True
theorem asking_tweak (hj : j = 4 ∨ j = 5) (c x) : asking C j c x (tweak m a) = (fun r => (r.1, tweak r.2 a)) <$> asking C 4 c x m := by
  cases x <;> rcases hj with rfl | rfl <;> simp [asking, tweak]
theorem agreeing_tweak (hj : j = 4 ∨ j = 5) (i r out l) :
    agreeing C U j (rekey X κ) i r out l (tweak m a) = (fun r => (r.1, tweak r.2 a)) <$> agreeing C U 4 X i r out l m := by
  have : ¬ j ≤ 2 := by omega
  simp only [agreeing, this, if_false, show ¬ 4 ≤ 2 by omega]
  rw [show (fun k => known U (shows C U (rekey X κ) k)) = _ from funext known_rekey]
  split <;> simp [tweak]
theorem numbering_tweak (hj : j = 4 ∨ j = 5) (sid cms) : numbering C U j (rekey X κ) sid cms (tweak m a) = (tweak · a) <$> numbering C U 4 X sid cms m := by
  have : 3 ≤ j := by omega
  unfold numbering
  by_cases h : m.Full C sid cms ∧ m.number sid = none ∧ m.count < R
  · rw [dif_pos h, dif_pos (by exact h)]
    simp only [this, if_true, map_bind, Functor.map_map, show 3 ≤ 4 by omega]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))
    rw [planted_rekey]; rfl
  · rw [dif_neg h, dif_neg (by exact h)]; rfl
theorem answer_tweak (hj : j = 4 ∨ j = 5) {y : Inner π Γ} (hy : Plain y) :
    answer test C U j z (rekey X κ) y (tweak m a) = (fun r => (r.1, tweak r.2 a)) <$> answer test C U 4 z X y m := by
  have j1 : 1 ≤ j := by omega
  have j2 : 2 ≤ j := by omega
  have j3 : 3 ≤ j := by omega
  have j4 : 4 ≤ j := by omega
  have j5 : j ≤ 5 := by omega
  have n2 : ¬ j ≤ 2 := by omega
  have n0 : j ≠ 0 := by omega
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  · simp [answer]
  · exact hy.elim
  · exact asking_tweak hj c x
  rotate_left
  · rfl
  · simp [answer, j5]
  cases x with
  | ora | «open» | store | session => exact hy.elim
  | describe => exact asking_tweak hj _ .describe
  | verify | load => rfl
  | toss | deal | take | greet | meet | commit => simp [answer, acting, j2, j4, n0]
  | sign => simp [answer, acting, tweak]
  | coin r =>
    simp only [answer, acting, j2, if_true, map_bind, show 2 ≤ 4 by omega, bind_assoc, pure_bind, Functor.map_map]
    refine congrArg _ (funext fun c => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))
    exact (congrArg _ (numbering_tweak (m := { m with opened := _ }) hj ..)).trans (Functor.map_map ..)
  | draw r coins =>
    simp only [answer, acting, j1, j3, j5, n2, if_true, if_false, map_bind, show 1 ≤ 4 by omega, show 3 ≤ 4 by omega, show 4 ≤ 5 by omega, show ¬ 4 ≤ 2 by omega]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))
    show (m.number r.sid).elim _ _ = _
    cases m.number r.sid <;> rfl
  | agree => exact agreeing_tweak hj ..
  | check r agree =>
    simp only [answer, acting, Functor.map_map]
    rw [← serve_abs (tweak · a) (fun l m => (agreeing_tweak hj i r false l).symm), Functor.map_map]
/-- The notes after such a call. -/
def grow (a : Extra D R) : Inner π Γ → Extra D R | .ask _ (.coins kid _) => { a with named := insert kid a.named } | _ => a
theorem after_tweak {y : Inner π Γ} (hy : Plain y) (r : y.Ans) : (tweak m a).after C y r = tweak (m.after C y r) (grow a y) := by
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  any_goals rfl
  · exact hy.elim
  · cases x <;> rfl
  cases x with
  | ora | «open» | store | session => exact hy.elim
  | meet => simp only [Mach.after]; split <;> rfl
  | _ => rfl

/-! ## These calls are calm -/
variable {s : Prop}
theorem calm_safe {y : Chan π Γ} (h : s → ¬ Warm R₀ y) : Calm R₀ s (safe y : Code π D R _) := .call (by simp only [heat]; rw [if_neg fun c => h c.1 c.2])
theorem calm_hash (y) : Calm R₀ s (offer (.inl y) : Code π D R _) := .call le_rfl
theorem calm_stopIf (P v) : Calm R₀ s (stopIf P v : Code π D R _) := .ite (.map _ (.call le_rfl)) trivial
theorem calm_write (y : Ora₅ π Γ.ρ) (v) (h : ¬ Hot (R₀ := R₀) (.pub y)) : Calm R₀ s (write y v : Code π D R _) := calm_safe fun _ ⟨x, c, e⟩ =>
  e (update_of_ne (fun d => by subst d; exact h c) ..)
theorem calm_fetch (i cm) (y : Use Γ.ρ) (h : s → ¬ Hot (π := π) (R₀ := R₀) (.cell 0 y)) : Calm R₀ s (fetch C i cm y : Code π D R _) :=
  .ite (calm_safe h) (.next (calm_safe (y := .root ..) fun _ => id) fun _ => by cases y <;> exact calm_safe (y := .pub _) h)
theorem calm_asking (hj : j ≤ 5) (c x) : Calm R₀ s (asking C j c x m) := by
  cases x with
  | coins => simp only [asking, show ¬ 6 ≤ j by omega, if_false, Option.elim_none]; exact .map _ (.register ..)
  | _ => exact .map _ (.register ..)
theorem calm_agreeing (i r out l) : Calm R₀ s (agreeing C U j X i r out l m) :=
  .ite (.map _ (calm_fetch _ _ _ fun _ => id)) (.ite (.map _ (calm_fetch _ _ _ fun _ => id)) (.map _ (.cell ..)))
theorem calm_numbering (sid cms) : Calm R₀ s (numbering C U j X sid cms m) := by
  unfold numbering; split
  · refine .next (calm_safe (y := .peek) fun _ => id) fun T => .ite (.next (.sample _) fun _ => .next ?_ fun _ => .map _ (calm_safe fun _ ⟨y, c, e⟩ => ?_)) trivial
    · exact .across 0 (fun G => .ite trivial (.elim trivial fun _ => .map _ (calm_safe (y := .root ..) fun _ => id))) le_rfl
    · cases y <;> first | exact c | exact e rfl
  · trivial
theorem calm_answer {y : Inner π Γ} (hy : Plain y) : Calm R₀ s (answer test C U 4 z X y m) := by
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  · exact .map _ (calm_hash y)
  · exact hy.elim
  · exact calm_asking (by omega) c x
  rotate_left
  · trivial
  · refine .map _ ?_
    rw [if_pos (by omega), ← show _ = accepts (fun b => offer (.inl (.inl (.inl b)))) _ _ _ _ by simpa only [via_call] using via_accepts' (fun b => (offer (.inl (.inl (.inl b))) : Code π D R _)) call ..]
    exact .via (c := fun _ => 0) (fun b => calm_hash _) (.free _)
  cases x with
  | ora | «open» | store | session => exact hy.elim
  | describe => exact calm_asking (j := 4) (by omega) _ .describe
  | verify | load => trivial
  | toss | commit => exact .map _ (.sample _)
  | deal | greet => exact .next (calm_stopIf ..) fun _ => .map _ (calm_safe fun _ => id)
  | take | meet => exact .map _ (calm_safe fun _ => id)
  | sign => exact .map _ (.closed _)
  | coin r =>
    simp only [answer, acting, show 2 ≤ 4 by omega, if_true, pure_bind]
    exact .next (.sample _) fun _ => .next (calm_write (.coin ..) _ id) fun _ => .next (calm_stopIf ..) fun _ => .map _ (calm_numbering ..)
  | draw r coins =>
    exact .next (calm_safe (y := .pub (.toss ..)) fun _ => id) fun _ => .next (calm_safe (y := .pub (.matrix _)) fun _ => id) fun _ =>
      .next (calm_stopIf ..) fun _ => .elim trivial fun _ => trivial
  | agree r l => exact calm_agreeing (j := 4) i r true l
  | check => exact .map _ (.quiet _ (fun _ _ => calm_agreeing ..) m)

end Glaze.Game.Generated.Plants.Naming
