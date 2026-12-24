import Shamir.Protocol.CompleteLive
import Shamir.Protocol.CompleteStop
import Shamir.Protocol.Place
import Rep3.Protocol.Check
import Rep3.Protocol.Complete
/-! Honest members finish. -/
namespace Faest.Shamir.Live
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
variable {n N : Nat} {h : List (Action n)} {E : Setting n} {ident : Bits} {input : Fin n → Input}

section
variable {G : Committee n} {F : Full G} {C P D} (g : F.Good C P D)
include g

theorem plan_valid {r q p ps b} (e : F.op r = .verify q p ps b) : p.Valid ps := by
  obtain ⟨a, c, x, -, -, rfl, rfl, -⟩ := g.place e
  exact g.plan x

theorem not_bad (hs : StateStep) (he : ExactStep) (hh : F.AllHonest) (a) : ¬ F.Coll a ∧ ¬ F.Uncert a ∧ ¬ F.Miss a :=
  have st := hs n G F C P D g hh
  ⟨fun ⟨r, i, j, _, _, _, ne, _⟩ => ne ((st r).published i j),
   fun ⟨r, _, _, _, _, _, _, _, e, _, x⟩ => x ⟨_, (st r).valid e.1, fun _ _ => rfl⟩,
   fun ⟨r, q, p, ps, b, i, e, _, t, x⟩ => x (by simpa using (he n G F C P D g hh r q p ps b i e).z t)⟩

omit g in
theorem reach_of (hh : F.AllHonest) (a) {r} (l : r ≤ F.path.length) (x : ∀ t, t < r → ∀ i, F.passes t i = true) (i) : F.reach a r i := by
  induction r generalizing i with
  | zero => exact hh i
  | succ r ih =>
    have ih := ih (by omega) fun t y => x t (by omega)
    exact ⟨ih i, l, x r (by omega) i, fun j _ => by rw [hh j]; exact ih j⟩

/-- The first test that fails is that of a step V1, at all members. -/
theorem first (hs : StateStep) (he : ExactStep) (hv : ValueStep) (hh : F.AllHonest) {r} (l : r ≤ F.path.length)
    (x : ∀ t, t < r → ∀ i, F.passes t i = true) :
    (∀ i, F.passes r i = true) ∨ (∀ i, F.passes r i = false) ∧ ∃ q p b, F.op r = .toss q p 0 b ∧ ∀ i, p.stops ((F.state (r + 1) i).tosses q 0) = true := by
  have st := hs n G F C P D g hh
  have ps := (st r).passes
  by_cases t : ∃ q p b, F.op r = .toss q p 0 b
  · obtain ⟨q, p, b, e⟩ := t
    simp only [e] at ps
    by_cases y : ∃ i, p.stops ((F.state (r + 1) i).tosses q 0) = true
    · obtain ⟨i, y⟩ := y
      have this (j : Fin n) : p.stops ((F.state (r + 1) j).tosses q 0) = true := by rw [(st (r + 1)).tosses j i]; exact y
      exact .inr ⟨fun j => by rw [ps, this]; rfl, q, p, b, e, this⟩
    · exact .inl fun i => by rw [ps]; simpa using fun z => y ⟨i, z⟩
  refine .inl fun i => ?_
  rw [ps]
  split
  · rename_i e; exact absurd ⟨_, _, _, e⟩ t
  · rename_i q p ps b e
    have nb := not_bad g hs he hh F.sent
    have v := (hv n G F C P D g).verify F.sent r q p ps b i (by rw [e]; rfl) (reach_of hh _ l x i) nb.1 nb.2.1
    exact decide_eq_true ((Three.checkStep p ps (plan_valid g e)).complete _ _ v.2.2.2.1 (he n G F C P D g hh r q p ps b i e))
  · rfl

end

/-- The end of a run whose coins are known. -/
theorem outcome (hs : StateStep) (he : ExactStep) (hv : ValueStep) (ha : AgreeStep) (I : Inst n) (hc : ∀ i, E.corrupt i = false)
    (hI : E.corrupt = I.corrupt) (hN : ∀ o, (I.path o).length + 2 ≤ N) (f : Fair ident input N h) (τ : I.Ω) {sent} (sb : Sub (sentOf h) sent)
    (coins : BitVec I.P.coins) {o F} (ho : o = I.P.run (I.inputs input sent) coins)
    (hF : F = I.full τ input sent (I.G.roles.only I.corrupt o)) (hk : F.HasCoins coins.getLsbD) :
    ((∀ i, (play E I.G.ids (I.real τ input) h).status i = .stopped) ∧
      ∃ r q p b, r < F.path.length ∧ F.op r = .toss q p 0 b ∧ ∀ i, p.stops ((F.state (r + 1) i).tosses q 0) = true) ∨
    ∀ i, (play E I.G.ids (I.real τ input) h).status i = .output (I.G.roles.only (· = i) o) := by
  have g : F.Good I.C I.P I.D := hF ▸ I.good ..
  have hh : F.AllHonest := fun i => by rw [hF]; exact (congrFun hI i).symm.trans (hc i)
  have nb := not_bad g hs he hh sent
  have e := ha n I E h τ input sent coins hI
  simp only [← ho, ← hF] at e
  rw [e sb hk fun b => b.elim nb.1 (·.elim nb.2.1 nb.2.2)]
  let ok (r : Nat) : Bool := (List.finRange n).all (F.passes r)
  have all {r} : ok r = true ↔ ∀ i, F.passes r i = true := by simp [ok]
  have late (r) (l : F.path.length ≤ r) (i) : F.passes r i = true := by
    rw [((hs n _ F _ _ _ g hh) r).passes, show F.op r = .take [] by simp [Full.op, opAt, l]]
  have lk := lock_script F ok F.path 0 fun s _ x i => by
    by_cases l : s ≤ F.path.length
    · rcases first g hs he hv hh l (fun t y => all.1 (x t (Nat.zero_le _) y)) with y | y
      · rw [y, all.2 y]
      · rw [y.1]; exact (Bool.eq_false_iff.2 fun z => by have := all.1 z i; simp [y.1] at this).symm
    · rw [late s (by omega), all.2 (late s (by omega))]
  have len : F.path.length + 2 ≤ N := by rw [hF]; exact hN _
  have st := play_ends (ids := I.G.ids) (body := F.body) hc lk f (by omega)
  split at st
  · exact .inr fun i => by simp only [withOutput, st]
  · rename_i no
    refine .inl ⟨fun i => by simp only [withOutput, st], ?_⟩
    refine Classical.byContradiction fun z => no ?_
    have this (r : Nat) : r ≤ F.path.length → ∀ t, t < r → ∀ i, F.passes t i = true := by
      induction r with
      | zero => exact fun _ t y => absurd y (Nat.not_lt_zero t)
      | succ r ih =>
        intro l t y
        have ih := ih (by omega)
        rcases Nat.lt_succ_iff_lt_or_eq.1 y with y | rfl
        · exact ih t y
        · exact (first g hs he hv hh (by omega) ih).resolve_right fun ⟨_, q, p, b, w⟩ => z ⟨t, q, p, b, l, w⟩
    exact List.all_eq_true.2 fun t m => all.2 (this _ (Nat.le_refl _) t (by simpa using m))

/-- The real world with the instance of its identifier. -/
def inst (G : Committee n) (P : Program) (C : Choice n) (D : Nat) (laws : G.scheme.Laws) (valid : C.Valid G P D) : Inst n :=
  ⟨G, P, C, D, laws, valid, fun _ => false, by simp [Members.size], fun _ _ _ => false⟩

theorem fair_joined (f : Fair ident input N h) (i) : joined h i = some (ident, input i) := by
  obtain ⟨start, _, rfl, j, _⟩ := f
  simp [joined_append, j]

theorem real_eq (hs : SetupStep) (I : Inst n) {choice : Bits → Choice n} (hc : ∀ i, E.corrupt i = false) (hI : ∀ i, I.corrupt i = false)
    (hC : choice ident = I.C) (f : Fair ident input N h) (σ) :
    E.real (protocol I.G I.P.inputs choice) I.G.ids (cut I.G.ids I.D σ) h = play E I.G.ids (I.real σ input) h := by
  rw [(hs n E I.G.ids h).real]
  refine congrArg (play E I.G.ids · h) (funext fun i => ?_)
  have e : identOf E.corrupt h = ident := by
    cases n with
    | zero => exact i.elim0
    | succ n => simp [identOf, List.finRange_succ, hc, fair_joined f]
  have s : streamsAfter E I.G.ids (cut I.G.ids I.D σ) h i = I.streams σ i := by
    funext s; simp [streamsAfter, Setting.streams, Inst.streams, hidden, hc, hI]
  rw [e, s, inputOf, fair_joined f]
  simp only [protocol, Inst.real, hC]; rfl

theorem inputs_eq (I : Inst n) (hc : ∀ i, I.corrupt i = false) (input sent) : I.inputs input sent = I.G.roles.inputs I.P input := by
  unfold Inst.inputs; simp [hc]

end Live
open Live

theorem finishes_of (hs : StateStep) (he : ExactStep) (hv : ValueStep) (ha : AgreeStep) (hu : SetupStep) (hk : CoupleStep) : Finishes := by
  intro n G P choice D ident laws valid
  obtain ⟨N, hN⟩ := bounded_path (choice ident) P.inputs
  refine ⟨N, fun input h f E σ hc => ?_⟩
  let I := inst G P (choice ident) D laws valid
  obtain ⟨Ψ, reg, k⟩ := hk n I input (sentOf h) nofun
  obtain ⟨⟨c, τ⟩, rfl⟩ := Faest.Rep3.Three.Live.onto (β := I.Ω) reg σ
  dsimp only
  rw [show E.real (protocol G P.inputs choice) G.ids (cut G.ids D (Ψ (c, τ))) h = _ from real_eq hu I hc (fun _ => rfl) rfl f (Ψ (c, τ))]
  refine (outcome hs he hv ha I hc (funext hc) (fun _ => hN _) f _ (fun _ _ => List.prefix_rfl) c rfl rfl (k c τ).1).imp And.left fun x => ⟨c, ?_⟩
  rwa [inputs_eq I fun _ => rfl] at x

theorem stopStep (hs : StateStep) (he : ExactStep) (hv : ValueStep) (ha : AgreeStep) (hu : SetupStep) : StopStep := by
  intro n I E choice ident input N h σ c hI hc hC hN f F hk i st
  have hc' (i) : E.corrupt i = false := (congrFun hI i).trans (hc i)
  rw [real_eq hu I hc' hc hC f] at st
  rcases outcome hs he hv ha I hc' hI hN f σ (fun _ _ => List.prefix_rfl) c rfl rfl hk with ⟨_, r, q, p, b, _, e, x⟩ | x
  · refine ⟨r, q, p, b, i, e, ?_⟩
    have := (hs n _ F _ _ _ (I.good ..) hc r).passes i
    rw [show F.op r = _ from e] at this
    rw [this]; exact congrArg (!·) (x i)
  · rw [x i] at st; cases st

end Faest.Shamir
