import Graupel.Keygen.Joins.Proof.Flat.Tied
import Graupel.Flat.Tamper.Seeds.Main
/-! # The flat form after key generation: the claims -/
noncomputable section
namespace Graupel.Flat.Tamper.Joins
open Classical Finset Function Common Common.Threshold Graupel.Keygen.Joins
open Graupel.Tamper (mm mb bm Short)
open Graupel.Flat.Witness (Conf random_mono)
open Seeds (Blind turned)
open IdealKeygen.Written (keysAt)
attribute [local irreducible] Short

/-! ## Private oracles move out of a game -/
section
variable {Q Z P σ α β : Type} {R : Q → Type} {V : Z → Type} {W : P → Type} (ν : (z : P) → PMF (W z))
theorem kept_left (p : Prog Z V α) (t) : (p.via fun z => call (R := Two V W) (Sum.inl z)).serve (keeps ν) t = (·, t) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem aside_seq (p : Prog Z V α) (f : α → Prog (Z ⊕ P) (Two V W) β) :
    (p >>= fun a => aside ν (f a)) = aside ν ((p.via fun z => call (Sum.inl z)) >>= f) := by
  simp only [aside, serve_seq, kept_left, bind_map_left, _root_.map_bind]
theorem aside_serve (h : (x : Q) → σ → Prog Z V (R x × σ)) (h' : (x : Q ⊕ P) → σ → Prog (Z ⊕ P) (Two V W) (Two R W x × σ))
    (left : ∀ x v, h' (.inl x) v = (h x v).via fun z => call (Sum.inl z)) (right : ∀ z v, h' (.inr z) v = (·, v) <$> call (Sum.inr z))
    (φ : α × σ → Prog Z V β) (p : Prog (Q ⊕ P) (Two R W) α) (t v) : ((p.serve (keeps ν) t).serve h v >>= fun r => φ (r.1.1, r.2)) =
      Prod.fst <$> (p.serve h' v >>= fun r => (φ r).via fun z => call (Sum.inl z)).serve (keeps ν) t := by
  induction p generalizing t v with
  | ret a => exact Eq.symm ((congrArg _ (kept_left ν _ t)).trans ((mm ..).trans (id_map _)))
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b t v)
  | ask x k ih =>
    have e : (Prog.ask x k).serve h' v = h' x v >>= fun r => (k r.1).serve h' r.2 := rfl
    rw [e, LawfulMonad.bind_assoc, serve_seq]
    rcases x with x | z
    · rw [left, kept_left, bind_map_left, _root_.map_bind]
      exact (LawfulMonad.bind_assoc (h x v) _ _).trans (bind_congr fun r => ih r.1 t r.2)
    · rw [right]
      simp only [serve_map, serve_call, bind_map_left, Prog.serve, keeps]
      cases t z with
      | some y => exact ih y t v
      | none => exact congrArg (Prog.draw _) (funext fun y => ih y _ v)
end

/-! ## The first draws -/
abbrev Parts := Pair × Gamma × (Fin 5 → LockSecret) × rowsSk.Sec × rowsOk.Sec × rowsSk.R × rowsOk.R
def parts (a : rowsSk.R) (a' : rowsOk.R) : PMF Parts := do
  let s ← testedKey; let Γ ← roundedGamma (gammaCentre s); let g ← each 5 fun _ => lockSecret
  let sk ← rowsSk.secret; let ok ← rowsOk.secret
  let b ← rowsSk.body a sk (payloadSk sk s Γ); let b' ← rowsOk.body a' ok (payloadOk sk s.1 g ok)
  pure (s, Γ, g, sk, ok, b, b')
def keysOf (ρ seed : Key) (A : Mat) (a : rowsSk.R) (a' : rowsOk.R) (y : Parts) : Keys :=
  ⟨⟨⟨ρ, image A y.1, seed, y.2.2.2.2.2.1, y.2.2.2.2.2.2⟩, A, a, a'⟩, y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1⟩
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {D : Type} (ρ u : Key)
def started (t : Table) (κ : Keys) (z : Party → RQ) (K : Party × Party → Key) : Given E × Conf F T N :=
  let y := begin F T N C t (Flat.dealt F T N t (fun i => ringElement κ.ok + z i) K); (y.1, ⟨y.2.1, y.2.2, κ⟩)
/-- The first step of the flat game, for given seeds. -/
def front : Prog Oracle Oracle.Ans (Given E × Conf F T N) := do
  let up (z : Fixed) : Prog Oracle Oracle.Ans z.Ans := call (Sum.inl (Sum.inr z))
  let M ← up (.expandA ρ); let a ← up (.halvesSk u); let a' ← up (.halvesOk u)
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let g ← sample (each 5 fun _ => lockSecret)
  let sk ← sample rowsSk.secret; let ok ← sample rowsOk.secret
  let b ← sample (rowsSk.body a sk (payloadSk sk s Γ)); let b' ← sample (rowsOk.body a' ok (payloadOk sk s.1 g ok))
  let t ← expand up F.name ⟨ρ, image M s, u, b, b'⟩
  let z ← sample (zeroShares T); let K ← sample (unif (Party × Party → Key))
  pure (started F T N C t (keysOf ρ u M a a' (s, Γ, g, sk, ok, b, b')) z K)
theorem fixed_front {Z β : Type} {V : Z → Type} {G : (z : Z) → V z} {f : (z : Oracle) → z.Ans} {up : (z : Oracle) → Prog Z V z.Ans}
    (e : ∀ p : Prog Oracle Oracle.Ans (Given E × Conf F T N), fixed G (p.via up) = fixed f p) (k : Given E × Conf F T N → Prog Z V β) :
    fixed G ((front F T N C ρ u).via up >>= k) = (parts (f (.inl (.inr (.halvesSk u)))) (f (.inl (.inr (.halvesOk u))))).bind fun y =>
      let κ := keysOf ρ u (f (.inl (.inr (.expandA ρ)))) (f (.inl (.inr (.halvesSk u)))) (f (.inl (.inr (.halvesOk u)))) y
      (zeroShares T).bind fun z => (unif (Party × Party → Key)).bind fun K => fixed G (k (started F T N C
        ⟨κ.table, f (.inl (.inr (.wMatrix (F.name κ.table.toPublished)))), f (.inl (.inr (.zMatrix u)))⟩ κ z K)) := by
  rw [Hop.fixed_bind, e]
  simp only [parts, bind, pure, PMF.bind_bind, PMF.pure_bind]
  iterate 9 refine (PMF.bind_bind ..).trans (congrArg (PMF.bind _) (funext fun _ => ?_))
  exact PMF.pure_bind ..
theorem fixed_keys {β : Type} (g : Wide) (s : Key) (k : Keys → Both β) : fixed g ((keysAt ρ s).via beside.up >>= k) =
    (parts (g (.inl (.halvesSk s))) (g (.inl (.halvesOk s)))).bind fun y =>
      fixed g (k (keysOf ρ s (g (.inl (.expandA ρ))) (g (.inl (.halvesSk s))) (g (.inl (.halvesOk s))) y)) := by
  simp only [parts, bind, pure, PMF.bind_bind, PMF.pure_bind]
  rfl

theorem chance_front (win : Goal (scheme F T N) (Forgery types)) (A : Keygen.Adversary ideal F T N) : Keygen.chance ideal F T N C win A =
    (Env.random Oracle.dist).Pr (sample (unif Key) >>= fun ρ => sample (unif Key) >>= fun u => front F T N C ρ u >>= fun y =>
      (A (Keygen.hide y.1)).serve (Keygen.answer ideal F T N C) (false, false, y.2) >>= fun r =>
        (fun won => r.2.2.1 ∧ Short r.2.2.2.shared ∧ won) <$> win r.1 r.2.2.2) := rfl

/-! ## The step to the game of the flat form -/
attribute [local irreducible] spread front
variable {F T N C} (B : Ideal.Adversary (later F T N C D))
def leftTail (κ : Keys) (K : Party × Party → Key) : Both Prop :=
  (B (IdealKeygen.fill 0 κ.table)).serve (leftHost F T N C K) (.choosing κ, (signing F T N C D).init) >>= fun r =>
    (r.2.1.Passes T N C ∧ ·) <$> (signing F T N C D).last r.1 r.2.2
def leftAt (s : Key) : Both Prop := (keysAt ρ s).via beside.up >>= fun κ => sample (unif (Party × Party → Key)) >>= leftTail B κ
def verdict (r : Forgery types × Now F T N) : Prog Oracle Oracle.Ans Prop :=
  (fun won => r.2.2.1 ∧ Short r.2.2.2.shared ∧ won) <$> unpadded (rehashed F) T N r.1 r.2.2.2
def rightTail (y : Given E × Conf (rehashed F) T N) : Prog (Oracle ⊕ Graupel.Oracle) (Two Oracle.Ans Graupel.Oracle.Ans) Prop :=
  let t := (Keygen.hide y.1).1; let s := spread t.ρ t.seed
  (B (IdealKeygen.seeded s t.toTable)).serve (rightHost s t.seed F T N C) ((.choosing, ∅), false, false, y.2) >>= fun r =>
    (verdict (r.1, r.2.2)).via fun z => call (Sum.inl z)
def rightAt : Prog (Oracle ⊕ Graupel.Oracle) (Two Oracle.Ans Graupel.Oracle.Ans) Prop :=
  (front (rehashed F) T N C ρ u).via (fun z => call (Sum.inl z)) >>= rightTail B
theorem left_eq : Ideal.chance T N C _ B = (Env.random (laws Graupel.Oracle.dist Oracle.dist)).Pr
    (sample (unif Key) >>= fun ρ => sample (unif Key) >>= fun u => leftAt ρ B (spread ρ u)) := by
  refine (chance_over T N C (ρ := beside) (fun _ => rfl) B).trans ((congrArg _ (via_self _)).trans ?_)
  have e : Ideal.game T N C (signing F T N C D) beside.up seeds (Ideal.Adversary.unover B) =
      sample (unif Key) >>= fun ρ => sample (seeds ρ) >>= fun s => leftAt ρ B s := by
    simp only [Ideal.game, Ideal.play, leftAt, LawfulMonad.bind_assoc, Ideal.Adversary.unover]
    exact Eq.trans (bind_congr fun κ => bind_congr fun K => congrArg (· >>= _) (serve_via ..)) rfl
  rw [e]
  exact (Prog.Same.right _ fun ρ => Prog.Same.sample_map _ _ _).pr _
theorem right_eq : Keygen.chance ideal (rehashed F) T N C (unpadded _ T N) (staged B) = (Env.random Oracle.dist).Pr
    (sample (unif Key) >>= fun ρ => sample (unif Key) >>= fun u => aside Graupel.Oracle.dist (rightAt ρ u B)) := by
  refine (chance_front ..).trans (congrArg _ (bind_congr fun ρ => bind_congr fun u => Eq.trans (bind_congr fun y => ?_) (aside_seq ..)))
  refine ((congrArg (· >>= _) (serve_map ..)).trans (bind_map_left ..)).trans ((aside_serve _ _ (lower F T N C) (fun _ _ => rfl)
    (fun _ _ => rfl) verdict ..).trans (congrArg (fun p => Prod.fst <$> Prog.serve _ p _) ?_))
  rw [serve_map, serve_serve_pair, bind_map_left, bind_map_left]
  rfl
theorem fixed_wide {α : Type} (g : Wide) (s : Key) (p : Prog _ _ α) :
    fixed g (p.via fun z => back s u z <$> call (placed s u z)) = fixed (wideOf g s u) p := fixed_renamed ..
theorem tail_eq (y : Given E × Conf (rehashed F) T N) (t : Key → Graupel.Table) (e : (Keygen.hide y.1).1.ρ = ρ) (e' : (Keygen.hide y.1).1.seed = u)
    (view : ∀ s, IdealKeygen.seeded s (Keygen.hide y.1).1.toTable = t s) : rightTail B y =
      (B (t (spread ρ u))).serve (rightHost (spread ρ u) u F T N C) ((.choosing, ∅), false, false, y.2) >>= fun r =>
        (verdict (r.1, r.2.2)).via fun z => call (Sum.inl z) := by
  subst e e'
  exact congrArg (fun t => (B t).serve _ _ >>= _) (view _)
theorem tail_le (blind : Blind E) (g : Wide) (s : Key) (κ : Keys) (e : κ.table.ρ = ρ) (e' : κ.table.seed = u) (seed : spread ρ u = s) (W z K) :
    fixed g (leftTail B (reseeded s κ) K) True ≤ fixed (wideOf g s u)
      (rightTail B (started (rehashed F) T N C ⟨κ.table, W, flatOf g (.inl (.inr (.zMatrix s)))⟩ κ z K)) True := by
  rw [tail_eq ρ u B (started (rehashed F) T N C ⟨κ.table, W, _⟩ κ z K) (fun s => IdealKeygen.fill 0 (reseeded s κ).table) e e' fun _ => rfl,
    seed]
  exact serve_le g (wideOf g s u) (h := leftHost F T N C K) (h' := rightHost s u F T N C) (tied_step u blind)
    (φ := fun r => (r.2.1.Passes T N C ∧ ·) <$> (signing F T N C D).last r.1 r.2.2)
    (φ' := fun r => (verdict (r.1, r.2.2)).via fun z => call (Sum.inl z)) (tied_last u) _ _ _
    (.choosing ⟨rfl, rfl, rfl, rfl, (congrArg₂ spread e e').trans seed, fun _ => ⟨_, _, _, rfl⟩⟩)
attribute [local irreducible] leftTail rightTail started parts wideOf
theorem at_le (blind : Blind E) : (Env.random (laws Graupel.Oracle.dist Oracle.dist)).Pr (leftAt ρ B (spread ρ u)) ≤
    (Env.random Oracle.dist).Pr (aside Graupel.Oracle.dist (rightAt ρ u B)) := by
  have : ∀ z : Graupel.Oracle ⊕ Oracle, Countable (Two Graupel.Oracle.Ans Oracle.Ans z) := by
    rintro (z | z)
    · cases z <;> infer_instance
    · exact inferInstanceAs (Countable z.Ans)
  generalize seed : spread ρ u = s
  refine le_of_le_of_eq (random_mono _ fun g => ?_) ((pr_renamed (placed s u) (back s u) (placed_inj s u) (placed_law s u) _).trans
    (pr_aside ..).symm)
  have sk : turned s u (flatOf g) (.inl (.inr (.halvesSk u))) = g (.inl (.halvesSk s)) :=
    congrArg (fun y => g (.inl (.halvesSk y))) (Equiv.swap_apply_right ..)
  have ok : turned s u (flatOf g) (.inl (.inr (.halvesOk u))) = g (.inl (.halvesOk s)) :=
    congrArg (fun y => g (.inl (.halvesOk y))) (Equiv.swap_apply_right ..)
  have zm : turned s u (flatOf g) (.inl (.inr (.zMatrix u))) = flatOf g (.inl (.inr (.zMatrix s))) :=
    congrArg (fun y => flatOf g (.inl (.inr (.zMatrix y)))) (Equiv.swap_apply_right ..)
  have right := fixed_front (rehashed F) T N C ρ u (fixed_left g s u) (rightTail B)
  rw [sk, ok, zm] at right
  refine (congrArg (fun p : PMF Prop => p True) (fixed_keys ρ g s _)).trans_le (le_of_le_of_eq ?_
    (congrArg (fun p : PMF Prop => p True) ((fixed_wide u g s _).trans right).symm))
  exact bind_le fun y _ => le_bind fun z => bind_le (μ := unif _) fun K _ => tail_le ρ u B blind g s (keysOf ρ u _ _ _ y) rfl rfl seed _ z K
theorem pr_draws {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} {E : Env Z V} {E' : Env Z' V'} (μ : PMF α) {f : α → Prog Z V Prop}
    {f' : α → Prog Z' V' Prop} (h : ∀ w, E.Pr (f w) ≤ E'.Pr (f' w)) : E.Pr (sample μ >>= f) ≤ E'.Pr (sample μ >>= f') := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [Env.law_sample_seq, ← mean_ind_true, mean_bind]
  refine mean_mono _ fun w _ => ?_
  rw [mean_ind_true, mean_ind_true, ← Env.ofReal_pr, ← Env.ofReal_pr]
  exact ENNReal.ofReal_le_ofReal (h w)

/-! ## Counts -/
theorem calls_serve {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (one : ∀ x s, Law.Calls c' (h x s) (c x).toNat) (p : Prog Q R α) : ∀ n s, Law.Calls c p n → Law.Calls c' (p.serve h s) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun n s u y m => ih y n s (u y m)
  | ask y k ih =>
    intro n s u
    have := Hop.calls_add (one y s) fun r => ih r.1 _ r.2 (u.2 r.1)
    rwa [Nat.add_sub_cancel' u.1] at this
theorem staged_calls (c : Keygen.Call ideal (rehashed F) T N → Bool) (c' : Ideal.Call (later F T N C D) → Bool)
    (one : ∀ s u x k, Law.Calls (Sum.elim c fun _ => false) (relay F T N C s u x k) (c' x).toNat) {n} (h : ∀ t, Law.Calls c' (B t) n) (y) :
    Law.Calls c (staged B y) n := by
  refine Law.calls_map.2 (calls_serve (c := Sum.elim c fun _ => false) ?_ _ _ _ (Law.calls_map.2 (calls_serve (one _ _) _ _ _ (h _))))
  rintro (x | z) t
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simp only [keeps]
    split
    exacts [trivial, fun _ _ => trivial]
theorem staged_step : Staged := fun E F T N C D B blind => by
  refine ⟨(left_eq B).trans_le ((pr_draws _ fun ρ => pr_draws _ fun u => at_le ρ u B blind).trans_eq (right_eq B).symm), fun qH M h y =>
    ⟨staged_calls B _ _ (fun s u x k => ?_) (fun t => (h t).1) y, staged_calls B _ _ (fun s u x k => ?_) (fun t => (h t).2) y⟩⟩
  all_goals
    obtain ⟨k, l⟩ := k
    rcases x with (⟨i, run, x⟩ | ((z | _ | _ | _ | _ | _) | z)) | z | ch | d | i
    · refine Law.calls_map.2 ?_
      by_cases m : i ∈ l
      · exact (if_pos m).symm ▸ ⟨le_rfl, fun _ => trivial⟩
      · exact (if_neg m).symm ▸ trivial
    iterate 7 exact ⟨le_rfl, fun _ => trivial⟩
    · cases z <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · cases k
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩, trivial]
    · cases k <;> trivial

/-! ## The bound -/
theorem collides_le (A : Keygen.Adversary ideal (rehashed F) T N) :
    collides (rehashed F) T N C A ≤ collision F ((toCollision ideal (rehashed F) T N C).run A ()) := by
  refine le_of_eq (congrArg odds ?_)
  have same {x : HashInput E} (h : Seeds.Plain (.hash x)) : (rehashed F).hash x = F.hash x := by
    cases x <;> first | rfl | exact h.elim
  have := Seeds.found_clean ideal (rehashed F) T N C A
  generalize (toCollision ideal (rehashed F) T N C).run A () = p at this
  induction p with
  | ret o => exact congrArg Prog.ret (decide_eq_decide.2 (exists_congr fun x => and_congr_right fun m => by
      rw [same (this x m).1, same (this x m).2]))
  | draw q k ih => exact congrArg _ (funext fun b => ih b (this b))
  | ask z k ih => exact z.elim
theorem unforgeable_of (carries : Graupel.Keygen.Links.Joins.Own.Carries) : Unforgeable := fun E F T N C ε blind pos right R J loads => by
  by_cases s : Graupel.Keygen.Program.Sized T N C
  swap; · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h s
  refine carries T N C R J loads _ _ _ fun B qH M counted => ?_
  obtain ⟨step, counts⟩ := staged_step E F T N C _ B blind
  have top := unforgeable_after_ideal_keygen E (rehashed F) T N C ε _ qH M s.2.1 s.2.2.1 s.2.2.2 pos right (counts qH M counted)
  have below := step.trans ((public_counts_after_change E _ T N C _ List.mem_cons_self).2 ..)
  have h := collides_le (C := C) (staged B)
  have up (n m c : ℝ) : bound n ε (Tamper.outer (rehashed F) T N C (staged B)) m c ≤ bound n ε (advantage (prf F)
      ((toPrf ideal (rehashed F) T N C).run (staged B) ()) + collision F ((toCollision ideal (rehashed F) T N C).run (staged B) ())) m c := by
    unfold bound Tamper.outer
    exact add_le_add_left (add_le_add_left (add_le_add_right h _) _) _
  exact le_csSup ⟨_, fun _ m => m.1⟩ ⟨(below.trans top.1).trans (up ..), (below.trans top.2).trans (up ..)⟩
end Graupel.Flat.Tamper.Joins
