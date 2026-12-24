import Ml87.ShortLived.Statement.AnsweredQuantum
import Ml87.ShortLived.Proof.QuantumLayer
import Ml87.Common.Hops.Main
-- A copy of `ShortLived.Proof.AnsweredQuantum` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The guess of a left session over the simulated signer, as one layer -/
noncomputable section
namespace ShortLived.Answered
open Common Common.Hop Quantum ShortLived ShortLived.Layers Classical Function
variable {S : Signer}

/-- A step of `skip i`, served by the simulated signer. -/
def bothStep (i : ℕ) (a : Rho × Mat) (p : Fixed) (x : Move S.X S.Off) (t : (Bool × Bool) × Sim) :
    Prg (x.Reply × (Bool × Bool) × Sim) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (skipStep i a x t.1).serve (simStep S a p) t.2
theorem serve_skip (i : ℕ) (a : Rho × Mat) (p : Fixed) (𝒜 : Adversary S) (st : Sim) : (skip i 𝒜 a).serve (simStep S a p) st =
    (fun r => (r.1, r.2.2)) <$> (𝒜 a).serve (bothStep i a p) ((false, false), st) := by
  rw [skip, Common.serve_map, serve_serve_pair, Functor.map_map]
  rfl
theorem bothStep_hash (i a p y) (t : (Bool × Bool) × Sim) : bothStep (S := S) i a p (.hash y) t = (·, t) <$> look t.2.table y := by
  simp only [bothStep, skipStep, Common.serve_map, Common.serve_call, simStep, Functor.map_map]
/-- A step is one of the simulated signer, or it makes no call and leaves the signer as it is. -/
theorem bothStep_cases (i a p) (x : Move S.X S.Off) (t : (Bool × Bool) × Sim) :
    (∃ f : x.Reply → Bool × Bool, bothStep i a p x t = (fun r => (r.1, f r.1, r.2)) <$> simStep S a p x t.2) ∨
      ((bothStep i a p x t).Calls (fun _ => true) 0 ∧ Leaves (fun r => r.2.2 = t.2) (bothStep i a p x t)) := by
  cases x with
  | hash y => exact .inl ⟨fun _ => t.1, by simp only [bothStep, skipStep, Common.serve_map, Common.serve_call, Functor.map_map]⟩
  | key r o =>
    exact .inl ⟨fun y => (t.1.1 || y.isSome, t.1.2), by
      simp only [bothStep, skipStep, Common.serve_map, Common.serve_call, Functor.map_map]⟩
  | «open» k msg g o =>
    simp only [bothStep, skipStep]
    split_ifs
    · exact .inl ⟨fun _ => t.1, by simp only [Common.serve_map, Common.serve_call, Functor.map_map]⟩
    · exact .inr ⟨fun _ => trivial, fun _ => rfl⟩
    · exact .inr ⟨trivial, rfl⟩
  | answer k =>
    simp only [bothStep, skipStep]
    split_ifs
    · exact .inl ⟨fun _ => t.1, by simp only [Common.serve_map, Common.serve_call, Functor.map_map]⟩
    · exact .inr ⟨trivial, rfl⟩
theorem both_calls (i a p) (x : Move S.X S.Off) (t) : (bothStep i a p x t).Calls (fun _ => true) 2 := by
  rcases bothStep_cases i a p x t with ⟨f, e⟩ | ⟨c, -⟩
  · rw [e]; exact (step_calls S a p x t.2).map
  · exact c.mono (Nat.zero_le _)
theorem both_small (i a p) (x : Move S.X S.Off) {t : (Bool × Bool) × Sim} (h : Layers.Small S t.2) :
    Leaves (fun r => Layers.Small S r.2.2) (bothStep i a p x t) := by
  rcases bothStep_cases i a p x t with ⟨f, e⟩ | ⟨-, l⟩
  · rw [e]; exact leaves_fmap (step_small S a p x h)
  · exact leaves_weaken l fun r e => e ▸ h

variable (S) (i : ℕ) {I' α' : Type} (arg : I' → Rho × Mat) (fix : I' → Prg Fixed) (fin : I' → Bytes × List Sig → Sim → Prg α')
/-- `simLayer` under `skip i`. -/
def skipSim : Layer (Rho × Mat) (Move.Reply (X := S.X) (Off := S.Off)) (Bytes × List Sig) I' (fun _ : Bytes => Out) α' where
  σ := (I' × Fixed) × (Bool × Bool) × Sim
  Z := Empty
  V := Nothing
  ν e := e.elim
  first x := up ((fun p => (arg x, (x, p), (false, false), Sim.empty)) <$> fix x)
  host x s := up ((fun r => (r.1, s.1, r.2)) <$> bothStep i (arg s.1.1) s.1.2 x s.2)
  last out s := up (fin s.1.1 out s.2.2)
theorem skipSim_run (𝒜 : Adversary S) : (skipSim S i arg fix fin).run 𝒜 = (simLayer S arg fix fin).run (skip i 𝒜) := by
  funext x
  rw [simLayer_run]
  refine (aside_up_bind ..).trans ((Law.map_bind ..).trans (congrArg _ (funext fun p => ?_)))
  have e := serve_under (Z := Empty) (V := Nothing)
    (fun y (s : (I' × Fixed) × (Bool × Bool) × Sim) => (fun r => (r.1, s.1, r.2)) <$> bothStep (S := S) i (arg s.1.1) s.1.2 y s.2)
    (𝒜 (arg x)) ((x, p), (false, false), .empty)
  rw [serve_const (fun (c : I' × Fixed) y s => bothStep (S := S) i (arg c.1) c.2 y s)] at e
  rw [serve_skip, bind_map_left]
  refine (congrArg (fun u => aside _ (Prog.bind u _)) e).trans ((aside_up_bind ..).trans ((Law.map_bind ..).trans ?_))
  exact congrArg _ (funext fun r => aside_up ..)
theorem host_hash (y) (s : (skipSim S i arg fix fin).σ) :
    (skipSim S i arg fix fin).host (.hash y) s = (·, s) <$> up (look s.2.2.table y) := by
  show up (_ <$> bothStep i (arg s.1.1) s.1.2 (.hash y) s.2) = _
  rw [bothStep_hash]
  exact (congrArg up (Functor.map_map ..)).trans (up_map ..)
theorem readsSkip {c : ℕ → ℕ} (hc : ∀ k, k ≤ c k) :
    (skipSim S i arg fix fin).Reads Move.isHash (fun _ => true) (·.2.2.table) (reading S) c where
  host s x hx := by
    cases x with
    | hash y => exact host_hash S i arg fix fin y s
    | _ => cases hx
  weigh := (reads S arg fix fin hc).weigh
theorem shapedSkip {c : ℕ → ℕ} (hc : ∀ k, k ≤ c k) {n j : ℕ} (hj : 1 ≤ j) (adds : Prop) (h2 : 2 ≤ n)
    (hf : ∀ x, (fix x).Calls (fun _ => true) n) (hl : ∀ x out st, (fin x out st).Calls (fun _ => true) n) :
    Shaped (skipSim S i arg fix fin) Move.isHash (fun _ => true) (·.2.2.table) (fun t => {x | t x ≠ none}.encard ≤ S.cap) c n j
      adds :=
  ⟨reading S, fun s => Layers.Small S s.2.2, readsSkip S i arg fix fin hc,
    ⟨fun x => spends_of (P := fun y : _ × (I' × Fixed) × (Bool × Bool) × Sim => Layers.Small S y.2.2.2) (Layers.calls_up (hf x).map.law)
        (leaves_up (leaves_map _ fun _ => by simp [Layers.Small, Sim.empty])),
      fun x s _ hs => spends_of (P := fun y : _ × (I' × Fixed) × (Bool × Bool) × Sim => Layers.Small S y.2.2.2)
        (Layers.calls_up ((both_calls i _ _ x s.2).mono h2).map.law) (leaves_up (leaves_fmap (both_small i _ _ x hs))),
      fun out s _ => Layers.calls_up (hl _ out s.2.2).law⟩,
    fun s hs => hs.trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (by simp))), fun _ => added_of hj (coded S j)⟩
theorem forwardsSkip : Forwards (skipSim S i arg fix fin) Move.isHash fun _ => true := fun x s hx => by
  cases x with
  | hash y =>
    rw [host_hash]
    unfold look
    cases s.2.2.table y with
    | none => exact .inr ⟨.inl y, rfl, rfl, rfl⟩
    | some v => exact .inl ⟨v, rfl⟩
  | _ => cases hx
theorem solvesSkip [Nonempty α'] {F : Adversary S → I' → Prg α'} {n : ℕ} (h2 : 2 ≤ n)
    (hF : ∀ 𝒜, F 𝒜 = (simLayer S arg fix fin).run 𝒜) (hf : ∀ x, (fix x).Calls (fun _ => true) n)
    (hl : ∀ x out st, (fin x out st).Calls (fun _ => true) n) : Solves (fun 𝒜 => F (skip i 𝒜)) S.cap n :=
  let ⟨ans, r⟩ := (shapedSkip S i arg fix fin (c := id) (fun _ => le_rfl) le_rfl False h2 hf hl).reduction
    (fun 𝒜 => (hF _).trans (skipSim_run S i arg fix fin 𝒜).symm) rfl ⟨fun e => e.elim, fun e => e.elim⟩ small_hash (small_const _)
    (.inr (.inr ⟨forwardsSkip S i arg fix fin, le_rfl⟩))
  ⟨skipSim S i arg fix fin, (·.2.2.table), ans, fun y s => (host_hash S i arg fix fin y s).trans (congrArg _ (up_look _ y)), r⟩

/-! ## The two reductions -/
variable {S} (W : Widths) (w : ℕ)
/-- The last step of `toKey`, on the first `w` signatures. -/
def unsetEnd (x : (Rho × Mat) × Vec 8 Fq) (out : Bytes × List Sig) (st : Sim) : Prg Prop :=
  unsetWith st.table x.1 (out.1, out.2.take w) (st.t.map (·.1))
theorem toKey_run (𝒜 : Adversary S) : (fun x : (Rho × Mat) × Vec 8 Fq => toKey W (cut w 𝒜) x.1 x.2) =
    (simLayer S Prod.fst (keyFix (S := S) W) (unsetEnd w)).run 𝒜 := funext fun x => by
  rw [simLayer_run]
  refine Eq.trans ?_ (Law.bind_assoc ..).symm
  exact congrArg (Prog.bind (ahead S)) (funext fun x => congrArg (Prog.draw _) (funext fun y => serve_cut w _ 𝒜 _ _ _))
theorem calls_unset (t : Bytes → Option Out) (a out k) : (unsetWith t a out k).Calls (fun _ => true) (7 * out.2.length + 2) := by
  cases k with
  | none => trivial
  | some k =>
    exact Prog.Calls.bind_le (calls_list fun s => Prog.Calls.accepts (k := 1) (calls_look t) 75 _ out.1 s) (fun _ =>
      Prog.Calls.bind (calls_list (c := 3 * 1) fun s => (Prog.Calls.recompute (calls_look t) _ out.1 s).map) fun _ =>
        Prog.Calls.bind (b := 0) (Prog.Calls.digest (k := 1) (calls_look t) _ out.1) fun _ => trivial) (by omega)
theorem calls_unsetEnd (x out st) : (unsetEnd w x out st).Calls (fun _ => true) (7 * w + 2) :=
  (calls_unset ..).mono (by have := List.length_take_le w out.2; simp only; omega)
theorem leaves_serve_out {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {T : α → Prop} {p : Prog Q R α} (hp : Leaves T p)
    (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => T r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw d f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (hp r.1) r.2
theorem leaves_skipped {T : Bytes × List Sig → Prop} {𝒜 : Adversary S} (h : ∀ a, Leaves T (𝒜 a)) (a) : Leaves T (skip i 𝒜 a) :=
  leaves_fmap (leaves_serve_out (h a) _ _)
theorem pointwise_step (a) : Law.Pointwise Move.isHash (fun _ => true) 1 (step S a) := fun x s hx => by
  cases x with
  | hash y => exact ⟨call y, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | _ => cases hx
theorem solvers : Solvers := fun S W w i => by
  refine ⟨pointwise_step, fun 𝒜 h => cut_eq w _ (leaves_skipped i h), ?_, ?_⟩
  · exact solvesSkip S i Prod.fst (keyFix (S := S) W) (unsetEnd w) (n := S.cap + 7 * w + 2) (by omega) (toKey_run W w)
      (fun x => (calls_keyFix W x).mono (by omega)) fun x out st => (calls_unsetEnd w x out st).mono (by omega)
  · exact solvesSkip S i Prod.fst (sisFix (S := S) W) (sisEnd w) (n := S.cap + 3 * w + 2) (by omega) (toSis_eq W w)
      (fun x => (calls_sisFix W x).mono (by omega)) fun x out st => (calls_sisEnd w x out st).mono (by omega)
theorem boundQuantum_of (h : BoundRules) : BoundQuantum := fun S W eS μ fit 𝒜 q d k w caps hw =>
  h S W eS μ fit 𝒜.shadow w _ hw ((rulesMeet _ _ _ _ _).2 𝒜 q d k caps)
end ShortLived.Answered
