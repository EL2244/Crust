import ExactSeeds.SlotBatch.Proof.Joined.KeysEndsTools
/-! # Many keys: the game for one key against the forger that guesses -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash real)
open scoped ENNReal

namespace Ends
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (rho : Rho) (t : Vec 6 Fq) (k : ℕ)
/-- The state of the step that plants, from the list of names. -/
def counted (d : Desk S × Tape S) : (Prep.Key.State S.E × ℕ × Option S.E.Dg) × Tape S := ((d.1.1, d.1.2.length, d.1.2[k]?), d.2)
theorem base_plants (z : Ask S) (d : Desk S × Tape S) :
    (base (some (rho, standIn t)) k z d).map (fun r => (r.1, counted k r.2)) =
      under (ro (Hash.law S.E)) (plants rho t k) z (counted k d) := by
  obtain ⟨⟨⟨s, v⟩, l⟩, T⟩ := d
  refine under_abs (ro (Hash.law S.E)) (k := stepWith (some (rho, standIn t)) k) (k' := plants rho t k)
    (fun d : Desk S => (d.1, d.2.length, d.2[k]?)) ?_ T
  rcases z with c | c
  · simp only [stepWith, plants, Functor.map_map]
  · simp only [stepWith, plants]
    by_cases h : ∃ rid, c = .draw rid ∧ v rid = none ∧ ∃ R ∈ s.records rid, R.Joined
    · by_cases e : l.length = k
      · have : (l ++ [h.choose])[k]? = some h.choose := by rw [← e]; simp
        simp only [dif_pos h, if_pos e, Functor.map_map, this, List.length_append, List.length_singleton]
      · have : (l ++ [h.choose])[k]? = l[k]? := by
          rcases Nat.lt_or_gt_of_ne e with c | c
          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none c.le]
          · exact List.getElem?_append_left c
        simp only [dif_pos h, if_neg e, Functor.map_map, this, List.length_append, List.length_singleton]
    · simp only [dif_neg h, Functor.map_map]

variable (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool) (s : Pair)
/-- The parties of the game for one key, which start at the first call. -/
abbrev late := lazily (oneKey (J := S.J (S.K.expandA rho)) H C (rho, S.K.expandA rho) s) Setup.World.start
theorem cast_eq {rho' : Rho} (e : rho' = rho) (y : G.H → G.Wires) (x : (S.J (S.K.expandA rho')).Calls) (u) :
    (single S H C cap strong rho s).cast e y x u = lawWith (late rho H C s) (handOn rho e y x) u := by
  subst e; rfl
/-- The state of the reduction and of the game for one key, from the state of the host `right`. -/
def sight (y : Upper S × Field (worlds S H C cap strong) (single S H C cap strong rho s)) :
    (S.Bench × S.Worlds) × Option (S.J (S.K.expandA rho)).World :=
  ((⟨y.1.1, y.1.2, (counted k y.2.1).1, y.2.1.2⟩, y.2.2.1), y.2.2.2)
theorem down_right (c : S.Down) (y : Upper S × Field (worlds S H C cap strong) (single S H C cap strong rho s)) :
    (under (lowOn (worlds S H C cap strong) (single S H C cap strong rho s) t k) upper c y).map
        (fun r => (r.1, sight rho k H C cap strong s r.2)) =
      under (late rho H C s) (sorts rho t k H C) c (sight rho k H C cap strong s y) := by
  obtain ⟨u, d, w, o⟩ := y
  rcases c with c | ⟨kid, key, x⟩
  · have e := upper_engine (lowOn (worlds S H C cap strong) (single S H C cap strong rho s) t k) (·.1) (·.2) _ k
      (fun z u => by simp only [lowOn, PMF.map_comp]; rfl) c u (d, w, o)
    have e' := congrArg (PMF.map fun r => (r.1, sight rho k H C cap strong s (r.2.1, r.2.2))) e
    rw [PMF.map_comp, PMF.map_comp] at e'
    refine e'.trans ?_
    have a := lawWith_abs (h := base (some (rho, standIn t)) k) (counted k) (base_plants rho t k) (layers c u) d
    have b := (lawWith_keeps (late rho H C s) (Hash.law S.E) ((layers c u).serve (plants rho t k) (counted k d).1) d.2 o).trans
      (congrArg (PMF.map _) ((lawWith_serve _ _ _ _).trans (congrArg (PMF.map _) a.symm)))
    refine ext_mean fun φ => Eq.symm ((mean_map _ _ _).trans ((mean_lawWith_map _ _ _ _ _).trans
      ((mean_lawWith_map _ _ _ _ _).trans ((congrArg (mean · _) b).trans ?_))))
    simp only [mean_map]
    rfl
  · simp only [under, upper, lowOn, sorts, sight, counted, lawWith_map, lawWith_call, PMF.map_comp]
    by_cases e : kid.2.1 = rho ∧ kid.2.2 = t ∧ d.1.2[k]? = some kid.1
    · have n : Bench.named (⟨u.1, u.2, (d.1.1, d.1.2.length, d.1.2[k]?), d.2⟩ : S.Bench) = (namedOn d.1 kid.1).getD 0 := by
        funext l
        simp only [Bench.named, namedOn, e.2.2, Option.bind_some]
        cases (d.1.1.1.records kid.1).bind (·.first) <;> rfl
      simp only [dif_pos e, n, cast_eq]
      refine ext_mean fun φ => (mean_map _ _ _).trans ((mean_map _ _ _).trans (Eq.symm ((mean_map _ _ _).trans
        ((mean_lawWith_map _ _ _ _ _).trans ?_))))
      rfl
    · erw [dif_neg e, dif_neg e]
      refine ext_mean fun φ => (mean_map _ _ _).trans ((mean_map _ _ _).trans ((mean_map _ _ _).trans (Eq.symm
        ((mean_map _ _ _).trans ((mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_map _ _ _ _ _).trans
          ((mean_lawWith_sample _ _ _ _).trans ?_)))))))
      rfl

/-- The game for one key, as a run of its parties from a first state. -/
theorem mean_play {J : Setup Γ G} (a : Rho × Mat) {α : Type} (B : J.Caller α) (φ : α → J.State → ℝ≥0∞) :
    mean ((real J.X).law (Setup.play H C a s B)) (fun r => φ r.1 r.2) =
      mean Setup.World.start fun w => mean (lawWith (oneKey H C a s) B w) fun r => φ r.1 r.2.1.1 := by
  have one (hid : G.Streams) (u) : lawWith (oneKey H C a s) B (u, hid) = (lawWith (under (under (real J.X).answer (keeps G.uniform))
      (Setup.host H C a s (Setup.reads C hid))) B u).map fun r => (r.1, r.2, hid) :=
    (lawWith_abs (fun u => (u, hid)) (fun _ _ => rfl) B u).symm
  rw [Env.mean_law]
  simp only [Setup.World.start, bind, pure, mean_bind, mean_pure, one, mean_map]
  refine congrArg _ (funext fun σ => (mean_lawWith_sample_seq _ _ _ _ _).trans (congrArg _ (funext fun hid => ?_)))
  exact (mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans (mean_lawWith_serve _ _ _ _ _ _))
theorem start_state {J : Setup Γ G} : ∀ w ∈ (Setup.World.start (J := J)).support, w.1.1 = .start J := by
  intro w hw
  simp only [Setup.World.start, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hw
  obtain ⟨_, -, _, -, rfl⟩ := hw
  rfl
theorem mean_guess (r : ℕ) (B : S.Forger) (φ : Bytes × Sig → (S.J (S.K.expandA rho)).State → ℝ≥0∞) :
    mean ((real (S.J (S.K.expandA rho)).X).law (Setup.play H C (rho, S.K.expandA rho) s (guess H C r B ((rho, S.K.expandA rho), t))))
        (fun z => φ z.1 z.2) =
      mean (unif (Fin (r + 1))) fun k => mean (lawWith (right (worlds S H C cap strong) C (single S H C cap strong rho s) t k) B
        (Right.start _ _)) fun z => φ z.1.2 (Option.elim z.2.2.2.2.2 (.start _) (·.1.1)) := by
  rw [mean_play, mean_lazily _ _ _ _ start_state _ φ, guess, dif_pos rfl]
  refine (mean_lawWith_sample_seq _ _ _ _ _).trans (congrArg _ (funext fun k => ?_))
  refine (mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_)
  have a := lawWith_abs (sight rho k H C cap strong s) (down_right rho t k H C cap strong s) (B.serve (parties C) (memory₀ S))
    (Right.start (worlds S H C cap strong) (single S H C cap strong rho s)).2
  refine (congrArg (mean · _) a.symm).trans ((mean_map _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_))
  rfl
end Ends
open Ends

theorem guessIs : GuessIs := by
  intro Γ G S H C cap r strong B
  choose ok eq using fun pk m σ => show ∃ P : Prop, accepts (World.plain H S.K.expandA).hash 55 pk m σ = pure P from ⟨_, rfl⟩
  have e (k : Rho × Mat → (World.plain H S.K.expandA).Prog Prop) :
      (World.plain H S.K.expandA).matrix >>= k = sample (unif Rho) >>= fun rho => k (rho, S.K.expandA rho) := rfl
  have iff (pk m σ) : accepts (LowerBounds.Exact.fixedHash H) 55 pk m σ = pure True ↔ ok pk m σ := by
    rw [show accepts (LowerBounds.Exact.fixedHash H) 55 pk m σ = pure (ok pk m σ) from eq pk m σ]
    exact ⟨fun h => (Prog.ret.inj h) ▸ trivial, fun h => congrArg _ (eq_true h)⟩
  simp only [game, e, eq, map_pure, bind_pure_comp, Env.law_sample_seq, Env.law_map, Env.law_sample, ← mean_ind_true, mean_bind,
    mean_map]
  rw [← mean_sum, ← mean_mul]
  refine congrArg _ (funext fun rho => ?_)
  rw [← mean_sum, ← mean_mul]
  refine congrArg _ (funext fun s => ?_)
  refine (congrArg _ (mean_guess rho _ H C cap strong s r B fun y st =>
    ind (ok (.of (rho, S.K.expandA rho) (image (S.K.expandA rho) s)) y.1 y.2 ∧ st.attempts C ≤ cap ∧
      if strong then ¬ st.Given H C (rho, S.K.expandA rho) s y.1 y.2 else ¬ st.Signed C y.1))).trans ?_
  rw [mean_unif, Fintype.card_fin, ENNReal.mul_div_cancel (by simp) (by simp), ← Fin.sum_univ_eq_sum_range]
  simp only [single, iff]
end ExactSeeds.SlotBatch.Joined.Proof.Keys
