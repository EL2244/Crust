import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftPlan
import Ml87.Glaze.Centred.Game.Proof.Sessions.CountsStage
import Ml87.Glaze.Centred.JointTest.Proof.Ends
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftEndsCalls` at the constants of ML-DSA-87.
/-! # Under a shifted key: the calls of the simulators, and the forger as one simulator around the other -/
noncomputable section
namespace Glaze.Game.Generated.Ending
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Glaze.Game.Sess
open Finset hiding image
variable {Γ : Setting} {α : Type}

/-! ## The filled adversary -/
/-- The shift is free. -/
def lateWeight (h o b : ℕ) : Late (scheme Γ) → ℕ | .inl x => moveWeight h o b x | .inr _ => 0
theorem costs_filling (hρ : Γ.Δ.OnRows) {h o b : ℕ} (ha : h ≤ 1) (ho : o ≤ 1) (hb : (honest Γ.ρ h o).Under Γ.ρ b) (M : Model (scheme Γ)) (C x g) :
    Costs (moveWeight h o b) (filling M C x g) (moveWeight 1 1 b x) := by
  rcases x with (x | x) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact Costs.map (Costs.call ha)
  · exact Costs.map (Costs.call ho)
  · exact Costs.ite (Costs.bind_free (Costs.elim (Costs.map (Costs.call le_rfl)) fun s => Costs.sample_bind fun _ => Costs.map
      (costs_obey i (Costs.map (Costs.serve (costs_operate hρ h o _ i) (costs_control hρ hb ..) _)))) fun _ => Costs.pure) Costs.pure
  · exact Costs.pure
  · exact Costs.ite (Costs.map (Costs.call (Nat.zero_le _))) Costs.pure
theorem costs_filled (hρ : Γ.Δ.OnRows) {n : Numbers} {A : Shifter (scheme Γ) α} (hA : Stepping n A) {h o b : ℕ} (ha : h ≤ 1) (ho : o ≤ 1)
    (hb : (honest Γ.ρ h o).Under Γ.ρ b) (C e) : Costs (lateWeight h o b) (fill' C n A e) (1 * n.q + b * n.qM) := by
  refine Costs.map (Costs.serve (c := lateWeight 1 1 b) (fun x g => ?_) (Costs.of_le (fun x => ?_)
    ((Costs.of_marked (hA _).1 1).add (Costs.of_marked (hA _).2 b))) _)
  · have run (x g) : Costs (lateWeight h o b) ((filling (model Γ n.Qa n.Qs) C x g).via fun z => call (R := Late.Reply (scheme Γ)) (.inl z))
        (moveWeight 1 1 b x) := Costs.via (fun _ => Costs.call le_rfl) (costs_filling hρ ha ho hb ..)
    obtain ⟨y, g⟩ := g
    rcases x with x | w <;> rcases y with _ | y
    · cases x with
      | oracle z => exact (run (.oracle z) _).map
      | _ => trivial
    · exact (run ..).map
    · exact Costs.map (Costs.call le_rfl)
    · trivial
  · rcases x with ((x | x) | _ | _ | _) | _ <;> simp [lateWeight, moveWeight, Late.isOracle, Move.isOracle]

/-! ## The simulator of sessions -/
variable (n : Numbers) (U : PieceSet Γ.ρ) (j : Party Γ.ρ)
/-- The weights of the game on attempts, and `s` for the shift. -/
def shiftWeight (h t c s : ℕ) : Bytes ⊕ CoreCall (Γ.test U n.Z) → ℕ
  | .inl _ => h | .inr (.inl x) => coreWeight U n.Z h t c (.inr x) | .inr (.inr _) => s
theorem costs_hash (hρ : Γ.Δ.OnRows) {b : ℕ} (hb : (veiled 1 0 fun _ => 388).Under Γ.ρ b) (o K x g) :
    Costs (shiftWeight n U 1 0 0 0) (simulatingLate n U j o K x g) (lateWeight 1 0 b x) := by
  obtain ⟨y, g⟩ := g
  rcases x with x | w <;> rcases y with _ | y
  · cases x with
    | oracle z => exact Costs.map (Costs.via (fun x => by cases x <;> exact Costs.call le_rfl)
        (costs_simulating U n.Z j 1 0 hρ hb _ _ _ _ _ (.oracle z) _))
    | _ => trivial
  · exact Costs.map (Costs.via (fun x => by cases x <;> exact Costs.call le_rfl) (costs_simulating U n.Z j 1 0 hρ hb ..))
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
theorem pays_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → ℕ} {c' : Q' → ℕ} {a m : ℕ} {P : α → ℕ → Prop}
    {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, Costs c' (h x) (c x)) {p : Prog Q R α} (hp : Pays c p a P) (l : a ≤ m) :
    Pays c' (p.via h) m fun r m => ∃ m' ≤ m, P r m' := by
  induction p generalizing a m with
  | ret x => exact ⟨a, l, hp⟩
  | draw q k ih => exact fun x hx => ih x (hp x hx) l
  | ask x k ih => exact Pays.cost_bind (b := a - c x) (hh x) (by have := hp.1; omega) fun r m e => ih r (hp.2 r) e
/-- A call of an oracle keeps the public states and the pools. -/
theorem pays_oracle (t c Qa Qs k o K z g m) : Pays (coreWeight U n.Z 0 t c) (simulating U n.Z j Qa Qs k o K (.oracle z) g) m
    fun r m' => r.2.2.1 = g.2.1 ∧ r.2.2.2.pools = g.2.2.pools ∧ m ≤ m' := by
  cases z
  · exact ⟨Nat.zero_le _, fun _ => ⟨rfl, rfl, le_rfl⟩⟩
  · exact Pays.map (Pays.elim (fun _ => Pays.map (Pays.sample_bind (f := pure) fun _ => Pays.pure ⟨rfl, rfl, le_rfl⟩))
      fun _ _ => Pays.pure ⟨rfl, rfl, le_rfl⟩)
/-- A budget for the run under a fixed key holds across the shift. -/
theorem costs_budget {t c b : ℕ} (s : ℕ) {I : Log (scheme Γ) × (Party Γ.ρ → Ledger Γ) × Sim Γ → ℕ → Prop}
    (more : ∀ g m m', m ≤ m' → I g m → I g m')
    (step : ∀ k o K x g m, I g m → Pays (coreWeight U n.Z 0 t c) (simulating U n.Z j n.Qa n.Qs k o K x g) m fun r => I r.2)
    (first : ∀ pub (z : Sim Γ), z.pools = (fun _ => none) → I (⟨pub, U.1.toList.map .corrupt⟩, fun _ => {}, z) b) (A a o) :
    Costs (shiftWeight n U 0 t c s) (simulateLate n U j A a o) (s + b) := by
  refine Costs.sample_bind fun K => Costs.bind_free (Pays.costs (Pays.serve (I := fun g m => g.1.elim
    (g.2.2.1 = (fun _ => {}) ∧ g.2.2.2.pools = (fun _ => none) ∧ s + b ≤ m) fun _ => I g.2 m) (fun x g m _ h => ?_) (Runs.all _)
      ⟨rfl, rfl, le_rfl⟩)) fun _ => Costs.pure
  obtain ⟨y, g⟩ := g
  rcases x with x | w <;> rcases y with _ | y
  · cases x with
    | oracle z =>
      refine Pays.map ((pays_via (fun x => by cases x <;> exact Costs.call le_rfl) (pays_oracle n U j t c _ _ _ _ _ z g m) le_rfl).imp ?_)
      rintro r m' ⟨m'', l, e₁, e₂, l'⟩
      exact ⟨e₁.trans h.1, e₂.trans h.2.1, h.2.2.trans (l'.trans l)⟩
    | _ => exact h
  · refine Pays.map ((pays_via (fun x => by cases x <;> exact Costs.call le_rfl) (step _ _ _ x g m h) le_rfl).imp ?_)
    rintro r m' ⟨m'', l, e⟩
    exact more _ _ _ l e
  · obtain ⟨w, l, z⟩ := g
    obtain ⟨rfl, e, le⟩ := h
    exact ⟨le_of_add_le_left le, fun _ => more _ _ _ (Nat.le_sub_of_add_le' le) (first _ z e)⟩
  · exact h
theorem calls_simulated {A} (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (hA : Stepping n A) (C) : (simulateLate n U j (fill' C n A)).Calls n.calls n.moves := by
  intro a o
  obtain ⟨-, -, hm⟩ := row_hidden row
  constructor
  · refine Costs.calls (Costs.of_le (c₂ := shiftWeight n U 1 0 0 0) (fun x => by cases x; exacts [le_rfl, Nat.zero_le _]) ?_)
    refine Costs.sample_bind fun _ => Costs.bind_free (Costs.mono (Costs.serve (costs_hash n U j sized (b := 2 ^ 16) ?_ o _)
      (costs_filled sized hA le_rfl (by omega) ?_ C _) _) ?_) fun _ => Costs.pure
    · simp [Weights.Under, veiled]
    · simp [Weights.Under, honest]
    · unfold Numbers.calls; omega
  · have toss := costs_budget n U j (b := 2 * n.Qa) 0 (I := TossBudget U n.Qa) (fun _ _ _ l h => ⟨h.1, h.2.more l⟩)
      (pays_simulating n.Z j (fun t => (row_hidden (sized t)).2.1) _ _) (fun _ z e => by
        unfold TossBudget; dsimp only; rw [joins_first, e]; exact ⟨by simp, by simp, by simp [Sess.tosses]⟩) (fill' C n A) a o
    have stage := costs_budget n U j (b := #U.1ᶜ * (3 * n.Qa)) 1 (I := StageBudget U n.Qa) (fun _ _ _ l h => ⟨h.1, h.2.1, h.2.2.1.trans l, h.2.2.2⟩)
      (pays_stages U n.Z j sized _ _) (fun _ z e => by
        unfold StageBudget; dsimp only; rw [joins_first]; exact ⟨by simp, fun _ _ _ e => by simp at e, by simp [owes],
          fun _ _ ⟨_, _, e, _⟩ => by simp at e⟩) (fill' C n A) a o
    refine Costs.calls (Costs.of_le (fun x => ?_) ((toss.add stage).mono ?_))
    · rcases x with x | (x | ⟨a, x⟩) | x
      · exact le_rfl
      · exact le_rfl
      · cases x <;> exact le_rfl
      · exact le_rfl
    · have e : #U.1ᶜ ≤ 9 := by rw [card_compl, U.2, Fintype.card_fin]; exact hm
      have := Nat.mul_le_mul_right (3 * n.Qa) e
      unfold Numbers.moves; omega

/-! ## The simulator of attempts -/
section Core
open JointTest.Proof
variable {T : JointTest.Test} (move' : T.Open → Pair → T.Open) (N : JointTest.Test.Counts) (o : T.Open) (a : Rho × Mat)
  (key : Pair → Common.Vec 8 Fq)
theorem spends_late (A : OnLate T α) {q : ℕ} (h : Law.Calls Sum.isLeft A q) (y s) (hs : Capped N s.1.1) :
    Law.Spends (fun _ => true) (A.serve (simLate T move' N o a key) (y, s)) (q + debt N s.1.1) fun _ _ => True := by
  induction A generalizing q y s with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb) y s hs
  | ask x f ih =>
    have up {r y s m q} (hs : Capped N s.1.1) (h : Law.Calls Sum.isLeft (f r) q) (l : q + debt N s.1.1 ≤ m) :=
      spends_mono (P' := fun _ _ => True) (ih r h y s hs) l fun _ _ _ _ _ => trivial
    refine spends_bind ?_
    rcases x with x | c | w
    · have l : 1 ≤ q := h.1
      exact spends_bind (spends_mono (spends_of (calls_read s.2.2 x) (leaves_true _) (q - 1 + debt N s.1.1)) (by omega)
        fun r m m' e z => up hs (h.2 r) (z.1.trans e))
    · rcases y with _ | y
      · exact ih _ (h.2 _) none s hs
      · exact spends_bind (spends_bind (spends_via (Q := Unit) (R := fun _ => Unit) (spends_mono (spends_simulator N y.2 y.1 c s.1 hs q)
          (by omega) fun r m m' e z => spends_bind (spends_mono (spends_of (calls_record y.1.pk r.1.2 s.2) (leaves_true _) (q + debt N r.2.1))
            (by have := z.2; omega) fun t a b e' z' => up (s := (r.2, t)) z.1 (h.2 _) (z'.1.trans e')))))
    · cases y <;> exact ih _ (h.2 _) _ s hs
theorem calls_late {A : Mover T (Bytes × Sig)} {q m : ℕ} (h : A.Calls q m) :
    Law.Calls (fun _ => true) (forgerLate T move' N A o a key) (q + (64 * (N.L + 1) + 2) * N.a) := by
  have := spends_late move' N o a key (A a o) (h a o).1 none ((fun _ => none, 0), [], fun _ => none) fun _ _ => rfl
  simp only [debt, Proof.owed, sum_const, card_range, smul_eq_mul] at this
  rw [mul_comm] at this
  unfold forgerLate
  generalize (A a o).serve _ _ = p at this ⊢
  generalize q + _ = n at this ⊢
  induction p generalizing n with
  | ret a => trivial
  | draw l g ih => exact fun b hb => ih b _ (this b hb)
  | ask y g ih => exact ⟨this.1, fun r => ih r _ (this.2 r)⟩
/-- After the shift, the simulator runs under the key that it named. -/
theorem serve_named {g : (x : Bytes ⊕ T.Call) → OnLate T (Two (fun _ => Out) T.Reply x)}
    (left : ∀ z, g (.inl z) = call (R := Two (fun _ => Out) (CoreReply T)) (.inl z))
    (right : ∀ c, g (.inr c) = call (R := Two (fun _ => Out) (CoreReply T)) (.inr (.inl c)))
    (p : Prog (Bytes ⊕ T.Call) (Two (fun _ => Out) T.Reply) α) (y s) : (p.via g).serve (simLate T move' N o a key) (some y, s) =
      (fun r => (r.1, some y, r.2)) <$> p.serve (simHost (T.bare y.2 N) y.1) s := by
  rw [serve_via]
  refine (serve_abs (some y, ·) (fun x s => ?_) p s).symm
  cases x
  · rw [left, serve_call, simHost, Functor.map_map]; rfl
  · rw [right, serve_call]; rfl
end Core
theorem forger'_eq (C A o a key) :
    forger' C n U j A o a key = forgerLate (Γ.test U n.Z) shift n.counts (simulateLate n U j (fill' C n A)) o a key := by
  refine congrArg (Prog.draw _) (funext fun K => ?_)
  have e := serve_abs (fun g => ((g.1, g.2.1), g.1, g.2.2)) (h := simulating' n U j o a K key) (h' := fun x u =>
    (fun r => (r.1.1, r.1.2, r.2)) <$> (simulatingLate n U j o K x u.1).serve (simLate (Γ.test U n.Z) shift n.counts o a key) u.2)
    (fun x g => ?_) (fill' C n A (early U.1 U.1 (a, o, K))) (none, (⟨0, []⟩, fun _ => {}, {}), (fun _ => none, 0), [], fun _ => none)
  · show (Prog.serve (simulating' n U j o a K key) _ _ >>= _) = _ <$> Prog.serve _ (Prog.serve (simulatingLate n U j o K) _ _ >>= _) _
    rw [serve_seq, serve_serve_pair, ← e, bind_map_left, bind_map_left, _root_.map_bind]
    rfl
  obtain ⟨y, s, t⟩ := g
  rcases x with x | w <;> rcases y with _ | y
  · rcases x with (z | z) | _ | _ | _
    · simp only [simulating', simulatingLate, idle, simulating, via_map, via_call, serve_map, serve_call, simHost, simLate, Functor.map_map]
    · simp only [simulating', simulatingLate, idle, simulating, Sim.ora]
      cases s.2.2.table z <;> rfl
    all_goals rfl
  · simp only [simulating', simulatingLate, serve_map]
    rw [serve_named (T := Γ.test U n.Z) shift n.counts o a key (by exact fun _ => rfl) (by exact fun _ => rfl)]
    simp only [Functor.map_map]
  · rfl
  · rfl
theorem calling : CallingLate := fun Γ _ n C U j A fit _ hA =>
  have h := calls_simulated n U j fit.row fit.sized hA C
  ⟨h, fun o a key => ⟨.of_eq (forger'_eq ..), by rw [forger'_eq]; exact calls_late _ _ _ _ _ h⟩⟩

end Glaze.Game.Generated.Ending
