import ExactSeeds.Filter.Proof.Guess
import ExactSeeds.Proof.GameAsks
/-! # The reduction above the stock signer, and its calls -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset ExactSeeds.Proof
open Common hiding law
open Online (Setting Log)
open ExactSeeds.Proof.Detach (val_ret val_draw val_ask law_serve)
open ExactSeeds.Proof.Last (Signed raise raise_serve via_simulate via_allFail via_opening oracle_inr)
open LowerBounds.Exact (law Plain fixedHash law_bind law_pure law_map law_sample stockOracle)
open scoped ENNReal

section Via
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (hash : Bytes → Prog Q R Out)
  (S : Setting) (ρ : Row) (t : Vec 6 Fq) (mu : Bytes) (named : Named S.f)
theorem via_opens (a k u sig) : (opens (Q := Q) (R := R) S t named a k u sig).via g = opens S t named a k u sig := by
  simp only [opens, via_map, via_opening]
theorem via_thinned (flip L) : (thinned hash S ρ flip L t mu).via g = thinned (fun x => (hash x).via g) S ρ flip L t mu := by
  simp only [thinned, via_bind, via_sample, via_ite, via_map, via_allFail, via_pure, via_simulate]
theorem via_refusing : (refusing hash S ρ t mu named).via g = refusing (fun x => (hash x).via g) S ρ t mu named := by
  simp only [refusing, via_bind, via_sample, via_challengeOf', via_pure, via_ite, via_map, via_opens]
theorem via_accepted (A : Mat) (σ : Sig) : (accepted hash S A t named σ).via g = accepted (fun x => (hash x).via g) S A t named σ := by
  simp only [accepted, via_bind, via_opens]
end Via

variable (H : Bytes → Out) (e : Rho → Mat) (S : Setting) (ρ : Row) (L : ℕ) (a : Rho × Mat) (s : Pair)
/-- The simulated attempt above the signer, with the signer's log. -/
def topLogged (m : Bytes) (n : Named S.f) (log : Log) : Plain (View × Log) := do
  let t := image a.2 s
  let mu := LowerBounds.Exact.muOf H a t m
  let zero ← firstSome (thinned (fixedHash H) S ρ cutCoin L t mu) 520
  let al ← if zero = some true then (fun x => (x, (m, x) :: log)) <$> Stock.sign (fixedHash H) 55 (L + 1) a s m else pure (none, log)
  (·, al.2) <$> al.1.elim ((·.getD (0, .refusedW)) <$> firstSome (refusing (fixedHash H) S ρ t mu n) 800) (accepted (fixedHash H) S a.2 t n)
/-- The reduction's answer at a message. -/
def asking (m : Bytes) (n : Named S.f) : Prog (Empty ⊕ Bytes) Signed View := do
  simulated (fun x => raise (fixedHash H x)) S ρ L a.2 (image a.2 s) (← digest (fun x => raise (fixedHash H x)) (.of a (image a.2 s)) m) n
    (call (R := Signed) (.inr m))
theorem top_served (m : Bytes) (n : Named S.f) (log : Log) : (asking H S ρ L a s m n).serve (stockOracle H e L a s) log = topLogged H S ρ L a s m n log := by
  have key (mu) (o : Option Sig) : o.elim ((·.getD (0, Outcome.refusedW)) <$> firstSome (refusing (fun x => raise (fixedHash H x)) S ρ (image a.2 s) mu n) 800)
      (accepted (fun x => raise (fixedHash H x)) S a.2 (image a.2 s) n) = raise (o.elim ((·.getD (0, Outcome.refusedW)) <$>
        firstSome (refusing (fixedHash H) S ρ (image a.2 s) mu n) 800) (accepted (fixedHash H) S a.2 (image a.2 s) n)) := by
    cases o <;> simp only [Option.elim, raise, via_map, via_firstSome, via_refusing, via_accepted]
  have th (mu) : firstSome (thinned (fun x => raise (fixedHash H x)) S ρ cutCoin L (image a.2 s) mu) 520 =
      raise (firstSome (thinned (fixedHash H) S ρ cutCoin L (image a.2 s) mu) 520) := by simp only [raise, via_firstSome, via_thinned]
  have dg : digest (fun x => raise (fixedHash H x)) (.of a (image a.2 s)) m = pure (LowerBounds.Exact.muOf H a (image a.2 s) m) := rfl
  simp only [asking, dg, pure_bind, simulated, key, th, topLogged, serve_seq, raise_serve, bind_map_left]
  refine congrArg _ (funext fun zero => ?_)
  split
  · simp only [serve_seq, serve_call, raise_serve, bind_map_left, oracle_inr]
  · simp only [raise_serve, pure_bind]
/-- The capped simulation as a way to show views. -/
def seeCapped : See S := fun _ m n => law (simulated (fixedHash H) S ρ L a.2 (image a.2 s) (LowerBounds.Exact.muOf H a (image a.2 s) m) n
  (stockSigner H L a.2 s (LowerBounds.Exact.muOf H a (image a.2 s) m)))
theorem topLogged_fst (y m n log) : (law (topLogged H S ρ L a s m n log)).map Prod.fst = seeCapped H S ρ L a s y m n := by
  rw [← law_map, seeCapped]
  simp only [topLogged, simulated, map_bind]
  refine congrArg _ (congrArg _ (funext fun zero => ?_))
  split <;> simp only [map_bind, bind_map_left, Functor.map_map, id_map', pure_bind]
  rfl
theorem topLogged_log (m n log) : ∀ r ∈ (law (topLogged H S ρ L a s m n log)).support,
    r.2 = log ∨ r.2 = (m, none) :: log ∨ r.2 = (m, r.1.sig) :: log := by
  refine leaves_support ?_
  unfold topLogged
  generalize Stock.sign (fixedHash H) 55 (L + 1) a s m = sg
  refine leaves_seq _ fun zero => ?_
  dsimp only
  split
  · rw [bind_map_left]
    refine leaves_seq _ fun x => ?_
    cases x with
    | none => exact leaves_map_all _ fun _ => .inr (.inl rfl)
    | some σ => exact factor_leaves_map (leaves_seq _ fun _ => leaves_map_all _ fun _ => .inr (.inr rfl))
  · rw [pure_bind]
    exact leaves_map_all _ fun _ => .inl rfl
/-- The host of the reduction. -/
def above := host S ρ a.2 (fun y : Empty => call (R := Signed) (.inl y)) (fun _ => short ρ.r 3) fun _ => asking H S ρ L a s
/-- The same above the signer, on both states. -/
def joint (x : Empty ⊕ Ask S.f) (u : State × Log) : Plain (Answer S x × State × Log) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (above H S ρ L a s x u.1).serve (stockOracle H e L a s) u.2
theorem joint_other (see : See S) {x : Ask S.f} {u : State × Log} (h : ¬ ∃ i msg n y, x = .top i msg n ∧ u.1.attempts[i]? = some (y, .ready)) :
    law (joint H e S ρ L a s (.inr x) u) = (step S ρ a.2 (fun _ => short ρ.r 3) see (.inr x) u.1).map fun o => (o.1, o.2, u.2) := by
  have : above H S ρ L a s (.inr x) u.1 = raise (host S ρ a.2 (fun y => call y) (fun _ => short ρ.r 3) (fun y m n => sample (see y m n)) (.inr x) u.1) := by
    rcases x with (_ | i) | i | ⟨i, m, nm⟩ | i
    · simp only [above, host, raise, via_bind, via_sample, via_pure]
    all_goals
      rcases e : u.1.attempts[i]? with _ | ⟨y, _ | _ | _ | _⟩ <;> simp only [above, host, e, raise, via_bind, via_sample, via_pure, via_ite]
    exact absurd ⟨_, _, _, _, rfl, by assumption⟩ h
  rw [joint, this, raise_serve, Functor.map_map, law_map]; rfl
theorem joint_top {i msg n y} {u : State × Log} (h : u.1.attempts[i]? = some (y, .ready)) : law (joint H e S ρ L a s (.inr (.top i msg n)) u) =
    (law (topLogged H S ρ L a s msg n u.2)).map fun r => (some r.1.1, put u.1 i (y, .shown msg r.1.2 0) [(msg, none)], r.2) := by
  simp only [joint, above, host, h, serve_map, top_served, Functor.map_map, law_map]; rfl
/-- A win against the second log is a win against the log of the signer. -/
theorem ghost_le_stock (strong : Bool) (v : Bytes × Sig → PMF Prop) (p : Driver S (Bytes × Sig)) (st : State) (g l : Log)
    (h : ∀ z ∈ l, z.1 ∈ g.map Prod.fst ∧ (z.2 ≠ none → z ∈ g)) :
    Detach.val (ghost S ρ a.2 (fun _ => short ρ.r 3) (seeCapped H S ρ L a s)) (fun r => mean (v r.1) fun b => ind (b ∧ Last.fresh strong r.1 r.2.2)) p (st, g) ≤
      Detach.val (fun x u => law (joint H e S ρ L a s x u)) (fun r => mean (v r.1) fun b => ind (b ∧ Last.fresh strong r.1 r.2.2)) p (st, l) := by
  induction p generalizing st g l with
  | ret o =>
    rw [val_ret, val_ret]
    refine mean_mono _ fun b _ => ind_mono fun c => ⟨c.1, ?_⟩
    cases strong
    · intro m
      obtain ⟨z, hz, e⟩ := List.mem_map.1 m
      exact c.2 (e ▸ (h z hz).1)
    · exact fun m => c.2 ((h _ m).2 nofun)
  | draw d k ih => rw [val_draw, val_draw]; exact mean_mono _ fun b _ => ih b st g l h
  | ask x k ih =>
    rcases x with z | x; · exact z.elim
    rw [val_ask, val_ask]
    by_cases c : ∃ i msg n y, x = .top i msg n ∧ st.attempts[i]? = some (y, .ready)
    · obtain ⟨i, msg, n, y, rfl, c⟩ := c
      rw [ghost_top _ _ _ _ _ c, joint_top H e S ρ L a s c, ← topLogged_fst H S ρ L a s y msg n l, mean_map, mean_map, mean_map]
      refine mean_mono _ fun r hr => ih _ _ _ _ fun z hz => ?_
      have old (hz : z ∈ l) : z.1 ∈ ((msg, r.1.sig) :: g).map Prod.fst ∧ (z.2 ≠ none → z ∈ (msg, r.1.sig) :: g) :=
        ⟨List.mem_cons_of_mem _ (h z hz).1, fun n => List.mem_cons_of_mem _ ((h z hz).2 n)⟩
      rcases topLogged_log H S ρ L a s msg n l r hr with q | q | q <;> rw [q] at hz
      · exact old hz
      · rcases List.mem_cons.1 hz with rfl | hz
        exacts [⟨List.mem_cons_self .., fun n => absurd rfl n⟩, old hz]
      · rcases List.mem_cons.1 hz with rfl | hz
        exacts [⟨List.mem_cons_self .., fun _ => List.mem_cons_self ..⟩, old hz]
    · rw [ghost_other _ _ _ _ _ c, joint_other H e S ρ L a s _ c, mean_map, mean_map]
      exact mean_mono _ fun o _ => ih _ _ _ _ h

/-! ## Calls -/

section Calls
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} {o : Q → Bool} {k k' : ℕ}
theorem host_calls {A : Mat} {up : (y : Q₀) → Prog Q R (R₀ y)} {hand : Hand} {see : Vec 5 ℤ → Bytes → Named S.f → Prog Q R View}
    (hup : ∀ y, (up y).Calls o k') (hsee : ∀ y m n, (see y m n).Calls o k) (x : Q₀ ⊕ Ask S.f) (st : State) :
    (host S ρ A up hand see x st).Calls o (k * (match x with | .inr (.top ..) => true | _ => false).toNat + k' * x.isLeft.toNat) := by
  rcases x with y | (_ | i) | i | ⟨i, m, n⟩ | i
  · exact (hup y).map.mono (by simp)
  · exact fun _ _ => trivial
  all_goals
    rcases e : st.attempts[i]? with _ | ⟨y, _ | _ | _ | _⟩ <;> simp only [host, e] <;> first
      | trivial | (split <;> first | trivial | exact fun _ _ => trivial) | simpa using (hsee _ _ _).map
theorem pays_of_calls {α : Type} {p : Prog Q R α} {n : ℕ} (h : p.Calls o n) : Pays o (fun _ => 0) p n := by
  induction p generalizing n with
  | ret a => exact Nat.zero_le _
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem simulated_calls {hash : Bytes → Prog Q R Out} (hh : ∀ x, (hash x).Calls o k) (A t mu n) {signer : Prog Q R (Option Sig)} {j : ℕ}
    (hs : signer.Calls o j) : (simulated hash S ρ L A t mu n signer).Calls o (520 * ((2 * (L - 1) + 4) * k) + (j + 1600 * k)) := by
  have sim : (LowerBounds.Exact.simulate hash t mu).Calls o (2 * k) := Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ =>
    Prog.Calls.bind_le (b := 0) (Prog.Calls.challengeOf hh _ _) (fun _ => Prog.Calls.pure _ _) le_rfl
  have op (a c u sig m) : (opens (Q := Q) (R := R) S t n a c u sig).Calls o m := Prog.Calls.map (Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _)
  have th : (thinned hash S ρ cutCoin L t mu).Calls o ((2 * (L - 1) + 4) * k) := by
    refine Prog.Calls.sample_bind fun b => Prog.Calls.ite ?_ (Prog.Calls.sample_bind fun i => Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.ite ?_ ?_))
    · refine Prog.Calls.bind_le (b := 1 * (2 * k) + (L - 1) * (2 * k)) sim (fun v => Prog.Calls.ite (Prog.Calls.pure _ _)
        (Prog.Calls.bind (allFail_calls hh t mu 1) fun _ => Prog.Calls.ite (Prog.Calls.bind_le (b := 0) (allFail_calls hh t mu _)
          (fun _ => Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.sample _ _).map) le_rfl) (Prog.Calls.sample _ _).map)) (le_of_eq (by ring))
    · exact Prog.Calls.bind_le (b := 0) sim (fun v => Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.sample _ _).map)
        (Nat.mul_le_mul_right _ (by omega))
    · refine Prog.Calls.bind_le (b := 0) (allFail_calls hh t mu i) (fun v => Prog.Calls.ite (Prog.Calls.sample _ _).map (Prog.Calls.pure _ _)) ?_
      rw [add_zero, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by have := i.2; omega)
  have rf : (refusing hash S ρ t mu n).Calls o (2 * k) := Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) (Prog.Calls.challengeOf hh _ _)
    (fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.ite (Prog.Calls.ite (Prog.Calls.ite (Prog.Calls.pure _ _) (op _ _ _ _ _).map) (Prog.Calls.pure _ _))
      (Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.ite (Prog.Calls.pure _ _)
        (Prog.Calls.ite (Prog.Calls.pure _ _) (op _ _ _ _ _).map))))) le_rfl
  have last (x : Option Sig) : (x.elim ((·.getD (0, Outcome.refusedW)) <$> firstSome (refusing hash S ρ t mu n) 800) (accepted hash S A t n)).Calls o (1600 * k) := by
    cases x with
    | none => exact (Prog.Calls.firstSome rf 800).map.mono (le_of_eq (by ring))
    | some σ => exact Prog.Calls.bind_le (b := 0) (hh _) (fun _ => op _ _ _ _ _) (by omega)
  refine Prog.Calls.bind (Prog.Calls.firstSome th 520) fun z => ?_
  dsimp only
  split
  · exact Prog.Calls.bind hs last
  · exact (last none).mono (by omega)
end Calls
theorem asks : Asks := fun W S ρ L Q Qs B hB pk => by
  refine (Prog.Calls.map (Prog.Calls.serve (k := 1) (fun x st => (host_calls S ρ (k := 1) (k' := 0) (fun y => Prog.Calls.call_zero rfl _)
    (fun _ m n => ?_) x st).mono (by rcases x with _ | _ | _ | _ | _ <;> simp)) (hB pk).2 _)).mono (by simp)
  exact Prog.Calls.bind_le (Prog.Calls.digest (k := 0) (fun x => LowerBounds.Exact.up_calls W (W.hash x) 0) _ _) (fun _ => simulated_calls S ρ L
    (k := 0) (fun x => LowerBounds.Exact.up_calls W (W.hash x) 0) _ _ _ _ (Prog.Calls.call_one _)) (by simp)
theorem hashes : Hashes := fun W S ρ L Q Qs n B hh hL hB hn pk => by
  have up (x) := (LowerBounds.Exact.up_hashes W (hh x)).of_le (o₁ := Sum.isLeft) fun y => by cases y <;> simp
  refine (Prog.Calls.map (serve_pays_two (φ := fun _ => 0) (k := 1040 * L + 2643) (k' := 1) (fun x st => pays_of_calls
    ((host_calls S ρ (k := 1040 * L + 2643) (k' := 1) (fun y => Prog.Calls.call_one _) (fun _ m n => ?_) x st).mono
      (by rcases x with _ | _ | _ | _ | _ <;> simp))) (hB pk).2 (hn pk) _)).mono (by simp)
  exact Prog.Calls.bind_le (Prog.Calls.digest up _ _) (fun _ => simulated_calls S ρ L up _ _ _ _ (Prog.Calls.call_zero rfl 0)) (by omega)
end ExactSeeds.Filter.Proof
