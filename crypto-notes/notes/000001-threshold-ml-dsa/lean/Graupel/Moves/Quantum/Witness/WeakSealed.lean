import Graupel.Moves.Quantum.Proof.WeakSolve
import Graupel.Moves.Quantum.Witness.Moved
import Graupel.Moves.Quantum.Witness.WeakSealedSpec
import Graupel.Moves.Quantum.Witness.WeakSize
/-! # By weak tests: the advantages and the limit of the raider -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Weak.Control
open Classical Finset Function Common Common.Threshold Graupel.Reshare.Moves.Control Graupel.Reshare.Moves.Control.Paths
open Graupel.Reshare.Moves.Steady.Control Graupel.Reshare.Moves.Steady.Control.Slots
open Adaptive.Tables (Box pick plays cca_eq)
open Adaptive.Tables.Box (symbols hiddenCall exposes wsolver namer wins)
open Quantum (Tree after)
open Quantum.Weak (wreport Shows)
open Graupel.Reshare.Moves.Steady.Weak.Solve (hosted)
open scoped ENNReal

/-! ## Runs that report calls -/
section
variable {Q Q' ι τ σ ρ α : Type} {R : Q → Type} {R' : Q' → Type} {S : Quantum.Regs}
/-- The program is over, or one layer is left whose routines make calls in P alone. -/
def Ending (P : Q → Prop) (t : Tree S Q R Unit) : Prop :=
  t = .ret () ∨ ∃ l f, t = .layer l f (.ret ()) ∧ ∀ x c, Quantum.Puncture.Asks (· = c) (f x) → P c
/-- T runs a tree under the host h up to a call in rest. It outputs nothing, or calls of the tree with the state of that moment. -/
structure Runs (h : (x : Q) → τ → Prog Q' R' (R x × τ)) (rest : τ → Q → Prop) (T : Tree S Q R Unit → τ → ι → Tree S Q' R' (Option (Set Q × τ))) : Prop where
  draw : ∀ {β : Type} p (k : β → _) t i, T (.draw p k) t i = .draw p fun b => T (k b) t i
  ask : ∀ x k t i, T (.ask x k) t i = .ret none ∨ T (.ask x k) t i = .ret (some ({x}, t)) ∨
    ¬ rest t x ∧ ∃ j, T (.ask x k) t i = after (h x t) fun r => T (k r.1) r.2 j
  last : ∀ P p t i ψ, Ending P p → Leaves (fun r => ∀ y ∈ r, y.2 = t ∧ ∀ c ∈ y.1, P c) ((T p t i).shadow ψ)
variable {h : (x : Q) → τ → Prog Q' R' (R x × τ)} {hit test halt rest : τ → Q → Prop} {b : Bool} {w : ℝ}
theorem runs_report : Runs (S := S) h rest fun p t (_ : Unit) => wreport h b hit rest w p t where
  draw _ _ _ _ := rfl
  ask x k t _ := by
    simp only [wreport]
    split_ifs
    exacts [.inr (.inl rfl), .inl rfl, .inl rfl, .inr (.inr ⟨‹_›, (), rfl⟩)]
  last P p t _ ψ := by
    rintro (rfl | ⟨l, f, rfl, a⟩); · exact nofun
    intro o
    match o with
    | 0 => exact (Adaptive.Control.top _).bind fun _ _ => nofun
    | 1 => rintro o _ ⟨⟩; exact ⟨rfl, fun c ⟨_, _, _, _, m⟩ => a _ c m⟩
theorem runs_pick {c : Q → Bool} (a : ∀ t x, rest t x → halt t x) : Runs (S := S) h rest (pick h b c test halt w) where
  draw _ _ _ _ := rfl
  ask x k t i := by
    rw [pick]
    split; · exact .inr (.inl rfl)
    split
    exacts [.inl rfl, .inr (.inr ⟨mt (a t x) ‹_›, _, rfl⟩)]
  last P p t i ψ := by
    rintro (rfl | ⟨l, f, rfl, a⟩); · exact nofun
    rw [pick]
    split
    · rintro o _ ⟨⟩; exact ⟨rfl, fun c ⟨_, _, _, _, m⟩ => a _ c m⟩
    intro o
    match o with
    | 0 => exact (Adaptive.Control.top _).bind fun _ _ => nofun
    | 1 => exact nofun
theorem Runs.after {T : Tree S Q R Unit → τ → ι → _} (a : Runs h rest T) {u : Rule R σ} {u' : Rule R' ρ} {Sim : σ → τ → ρ → Prop} {Good} (no : Good none)
    {p : Prog Q R α} {k : α → Tree S Q R Unit} {ψ s t v i}
    (step : ∀ x s t v, Sim s t v → u.pre x s → Good (some ({x}, t)) ∧
      (¬ rest t x → Walk u' (h x t) v fun y => ∃ s', u.rel x s y.1.1 s' ∧ Sim s' y.1.2 y.2))
    (w : Walk u p s fun y => ∀ t v i, Sim y.2 t v → Trek u' ((T (k y.1) t i).shadow ψ) v Good) (j : Sim s t v) :
    Trek u' ((T (Quantum.after p k) t i).shadow ψ) v Good := by
  induction p generalizing s t v i with
  | ret => exact w t v i j
  | draw q f ih => rw [Quantum.after_draw, a.draw]; exact fun b _ => ih b (w b) j
  | ask x f ih =>
    obtain ⟨good, go⟩ := step x s t v j w.1
    rw [Quantum.after_ask]
    rcases a.ask x (fun r => Quantum.after (f r) k) t i with e | e | ⟨c, _, e⟩ <;> rw [e]
    exacts [no, good, by rw [Quantum.shadow_after]; exact trek_bind ((go c).mono fun y ⟨s', e, j⟩ => ih _ (w.2 _ s' e) j)]
theorem Trek.mono {u : Rule R σ} {p : Prog Q R α} {s} {P P' : α → Prop} (a : Trek u p s P) (l : ∀ y, P y → P' y) : Trek u p s P' := by
  induction p generalizing s with
  | ret => exact l _ a
  | draw q k ih => exact fun b m => ih b (a b m)
  | ask x k ih => exact ⟨a.1, fun r s' e => ih r (a.2 r s' e)⟩
end

section
variable {K G : Type} {RG : G → Type} {M : Box K} [Nonempty K] (A : M.Player RG Unit) (e : M.E)
/-- No other secret equals that of e. -/
def Lone (s : M.State) : Prop := ¬ ∃ e' ≠ e, s.key e' = s.key e
/-- Beside the event clash, the solver P outputs nothing or what a run of A outputs. -/
def Shaped (clash : Prop) (P : Quantum.Attacker (M.EK × M.CT × K) ((G ⊕ M.CT) ⊕ (Fin M.ν → M.E ⊕ K) × M.X)
    (Two (Two RG fun _ => Option K) fun _ => M.Y) (Option (Set (M.Call G) × M.State))) : Prop :=
  ∃ (ι : Type) (T : _ → _ → ι → _), Runs (hosted symbols e) (exposes e) T ∧ ∀ i, ∃ k, P.shadow i = .draw (coinLaw M) k ∧ ∀ z,
    let s := Box.plant e i z
    (clash ∧ ¬ Lone e s) ∨ k z = .ret none ∨ Box.Distinct s.pub ∧ Lone e s ∧ ∀ (u : Rule _ ℕ) v Good,
      (∀ j, Trek u ((T (A.tree s.pub) s j).shadow A.start) v Good) → Trek u (k z) v Good
theorem shaped_tester (b w) : Shaped A e True (wsolver symbols A e b w) := by
  refine ⟨Unit, _, runs_report (hit := hiddenCall) (b := b) (w := w), fun i => ⟨_, rfl, fun z => ?_⟩⟩
  dsimp only
  split_ifs with x y
  exacts [.inl ⟨trivial, not_not.2 x⟩, .inr (.inr ⟨y, x, fun _ _ _ a => a ()⟩), .inr (.inl rfl)]
theorem shaped_reader (b N w) : Shaped A e False (namer symbols A e b N w) := by
  refine ⟨ℕ, _, runs_pick (test := hiddenCall) (halt := fun s c => hiddenCall s c ∨ exposes e s c) (b := b) (w := w) (c := Box.strings) fun _ _ => .inr,
    fun i => ⟨_, rfl, fun z => ?_⟩⟩
  dsimp only
  split_ifs with x
  exacts [.inr (.inl rfl), .inr (.inr ⟨not_not.1 fun y => x (.inr y), fun y => x (.inl ⟨e, y⟩), fun _ _ _ a j _ => a j⟩)]
end

/-! ## The players on the box -/
variable {E : Evaluator} {L : Line} {kem : Kem} {σ : Seeded kem} {n : L.Place → ℕ} {S : Source} {F : Prims E L kem.CT} {r : L.Place}
  {pub : (box L σ n).Public} {e : Slot L n} {back : Bool} {ι : Type}
variable (e) in
abbrev held := hosted (M := box L σ n) (RG := Beside.Ans (L := L) (kem := kem)) symbols e
variable (pub e r) in
/-- The output holds no string beside the capsule of e. -/
def Blank (y : Option (Set ((box L σ n).Call (Beside L kem)) × (box L σ n).State)) : Prop :=
  ∀ z ∈ y, Lone e z.2 ∧ z.2.pub = pub ∧ ∀ c ∈ z.1, (broad r pub e).pre c 0
theorem Blank.loses {y} (a : Blank r pub e y) : ¬ wins e y ∧ ¬ Shows (Box.State.Names e 0) y := by
  constructor
  · rcases y with _ | ⟨X, s⟩; · exact id
    obtain ⟨lone, rfl, b⟩ := a _ rfl
    rintro (w | ⟨c, m, w⟩); · exact lone w
    cases c <;> first | exact w | exact let ⟨_, j, x, u⟩ := w; b _ m j _ x u
  · rintro ⟨z, m, c, i, w⟩
    obtain ⟨-, rfl, b⟩ := a z m
    cases c <;> first | exact w | exact let ⟨j, _, ⟨_, x⟩, u⟩ := w; b _ i j _ x u
variable (apart : Box.Distinct pub)
include apart
theorem held_step (x m s v) (i : Planted pub e m s v ∧ Lone e s) (pre : (broad r pub e).pre x m) : Blank r pub e (some ({x}, s)) ∧ (¬ exposes e s x →
    Walk (floor r pub e) (held e x s) v fun y => ∃ m', (broad r pub e).rel x m y.1.1 m' ∧ Planted pub e m' y.1.2 y.2 ∧ Lone e y.1.2) := by
  obtain ⟨⟨rfl, rfl, coins⟩, lone⟩ := i
  refine ⟨by rintro _ ⟨⟩; exact ⟨lone, rfl, fun c i => by cases i; cases x <;> exact pre⟩, fun go => ?_⟩
  rcases x with ⟨p, x⟩ | ⟨b, c⟩ | e' | b | z
  · exact walk_ite (fun _ => ⟨trivial, fun _ _ u => ⟨v, rfl, ⟨u, rfl, coins⟩, lone⟩⟩) fun _ => ⟨v, rfl, ⟨rfl, rfl, coins⟩, lone⟩
  · simp only [Box.host]
    cases found : Box.pickOne _ with
    | some _ => exact ⟨v, ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, rfl, coins⟩, lone⟩
    | none =>
      refine Walk.map (walk_ite (fun _ => ⟨trivial, fun _ _ u => ⟨v, ⟨rfl, fun p q => ?_⟩, ⟨u, rfl, coins⟩, lone⟩⟩)
        fun own => ⟨v, ⟨rfl, fun p => (own p).elim⟩, ⟨rfl, rfl, coins⟩, lone⟩)
      rw [Box.pickOne, dif_pos ⟨e, p.symm, q.symm⟩] at found
      cases found
  · refine ⟨v, ⟨rfl, fun u => ?_⟩, ⟨rfl, rfl, coins⟩, lone⟩
    have ne : e' ≠ e := fun u => go (.inl (u ▸ rfl))
    exact ne (apart _ _ ((coins e' ne).symm.trans u))
  · exact ⟨v, ⟨rfl, fun u => go (.inr (u ▸ rfl))⟩, ⟨rfl, rfl, coins⟩, lone⟩
  · exact ⟨trivial, fun _ m' u => ⟨m', u, ⟨rfl, rfl, coins⟩, lone⟩⟩
omit apart in
variable (F r) in
/-- B runs a program that keeps the rule, and its last steps read private tables alone. -/
def Mild (B : QuantumAdversary F S) : Prop := ∃ (γ : Type) (A : Moves.Control.Given L kem → Prog (Call F S) (Replies F S) γ) (k : _),
  (∀ y, B.tree y = after (A y) k) ∧ Paced F r A ∧ ∀ (σ : Seeded kem) (n : L.Place → ℕ) (pub : (box L σ n).Public) back c s,
    Ending (∃ z, · = Box.Call.other z) ((k c).serve (Law.nest (new S F).host (Slots.basis S F pub back))
      (fun a s => (fun _ => ()) <$> ((new S F).last a s.1).serve (Slots.basis S F pub back) s.2) s)
attribute [local irreducible] rings shells in
theorem trek_probe {B : QuantumAdversary F S} (mild : Mild F r B) (odd : Classical.arbitrary kem.CT ≠ pub.2 e) {T : _ → _ → ι → _}
    (runs : Runs (held e) (exposes e) T) {s ψ} (i : Planted pub e (2 ^ 26) s (2 ^ 26) ∧ Lone e s) (j) :
    Trek (floor r pub e) ((T ((probe F σ n back B).tree pub) s j).shadow ψ) (2 ^ 26) (Blank r pub e) := by
  obtain ⟨_, A, k, tree, paced, last⟩ := mild
  unfold probe
  erw [Steady.Solve.player_tree]
  refine runs.after (u := broad r pub e) (Sim := fun m s v => Planted pub e m s v ∧ Lone e s) nofun (held_step apart) (walk_bind.2 ?_) i
  have start : Walk (broad r pub e) (closed (rings L kem) : Wider σ n _) (2 ^ 26) fun z => z.2 = 2 ^ 26 ∧ ∀ s r j, (z.1.2 s).sent r j = none := by
    have none' : Only (fun _ => False) (closed (rings L kem) : Wider σ n _) := by unfold closed; exact only_via (fun x : Empty => x.elim) _
    refine Walk.leaves (G := fun k => ∀ s r j, (k.2 s).sent r j = none) (none'.keeps (I := (· = 2 ^ 26)) (fun _ _ => False.elim) rfl) ?_
    exact Adaptive.After.leaves_via' _ Steady.Solve.unsent
  refine start.mono ?_
  rintro ⟨g, _⟩ ⟨rfl, sent⟩
  have sent' (d) : (g.2 d).sent = fun _ _ => none := funext fun _ => funext fun _ => sent ..
  refine (walk_up apart (fun _ => rfl) (fun _ => rfl) (paced e.1 (aim pub e) pub.1 odd)
    ⟨⟨rfl, sent', fun _ => rfl, fun _ d _ _ _ i => (Option.some_ne_none _ (i.symm.trans (sent d _ _))).elim,
      fun _ m => absurd m List.not_mem_nil, fun _ _ i => (Option.some_ne_none _ i.symm).elim⟩, le_rfl⟩).mono fun z ⟨a, u, v⟩ t m j l => ?_
  rw [tree, Slots.serve_after]
  refine runs.after (u := broad r pub e) (Sim := fun m s v => Planted pub e m s v ∧ Lone e s) nofun (held_step apart)
    ((walk_host apart u v).mono fun _ _ t _ j l => trek_leaves floor_pre ((runs.last _ _ t j ψ (last ..)).mono fun y w z m => ?_)) l
  obtain ⟨rfl, w'⟩ := w z m
  exact ⟨l.2, l.1.2.1, fun c i => let ⟨_, e⟩ := w' c i; e ▸ trivial⟩

/-! ## The advantages -/
omit apart
variable {B : QuantumAdversary F S} {γ : ℝ}
attribute [local irreducible] probe Trek in
theorem accepts_le (mild : Mild F r B) (spread : kem.Spread γ) {clash P} (shape : Shaped (M := box L σ n) (probe F σ n back B) e clash P) {φ}
    (no : ∀ pub y, Blank r pub e y → ¬ φ y) (x : σ.Sd) (y : kem.CT × Key) (dk) :
    lazy (laws Spot.law Oracles.dist) ((φ <$> aside (fun _ => unif Key) (P.shadow ((σ.gen x).1, y))).via
      (Adaptive.Tables.oracle (M := box L σ n) dk y.1)) (fun _ => none) True ≤ mean (coinLaw (box L σ n)) fun z =>
        ind (clash ∧ ∃ e' ∈ (univ : Finset (Slot L n)), y.2 = Slots.others e x z e') + ind (y.1 = Classical.arbitrary _) + (2 ^ 26 : ℕ) * .ofReal γ := by
  obtain ⟨_, T, runs, cases⟩ := shape
  obtain ⟨k, drawn, all⟩ := cases ((σ.gen x).1, y)
  rw [drawn]
  refine lazy_draw_le fun z => ?_
  show lazy _ ((_ <$> aside _ (k z)).via _) _ True ≤ _
  let s := Box.plant (M := box L σ n) e ((σ.gen x).1, y) z
  have k₁ : s.key e = y.2 := by simp [s, Box.plant]
  have k₂ (e') (ne : e' ≠ e) : s.key e' = Slots.others e x z e' := by simp [s, Box.plant, Box.deal, Slots.others, ne]
  have p₁ : s.pub.2 e = y.1 := by simp [s, Box.plant]
  have p₂ (e') (ne : e' ≠ e) : (kem.encaps (s.pub.1 e'.1) (s.coins.2 e')).1 = s.pub.2 e' := by simp [s, Box.plant, Box.deal, ne]
  by_cases odd : y.1 = Classical.arbitrary _
  · rw [ind_pos odd]; exact (PMF.coe_le_one ..).trans (le_add_self.trans le_self_add)
  rcases all z with ⟨c, u⟩ | u | ⟨apart, lone, u⟩
  · obtain ⟨e', ne, u⟩ := not_not.1 u
    rw [ind_pos ⟨c, e', mem_univ _, (k₁.symm.trans u.symm).trans (k₂ e' ne)⟩]
    exact (PMF.coe_le_one ..).trans (le_self_add.trans le_self_add)
  · rw [u]; exact (PMF.pure_apply_of_ne _ True fun u => no s.pub none nofun (u.mp trivial)).trans_le zero_le
  refine le_trans (seldom (rare_coins (pub := s.pub) (e := e) (r := r) spread fun b => ?_) (Trek.via (Sim := fun a b => b = a) ?_ (Trek.map (Trek.aside _
    (Trek.mono (u _ _ _ (trek_probe apart mild (fun u => odd (u.trans p₁).symm) runs ⟨⟨rfl, rfl, p₂⟩, lone⟩)) (no _)))) rfl)) le_add_self
  · by_cases u : b = e.1
    · exact ⟨x, by simp [s, Box.plant, Box.deal, u]⟩
    · exact ⟨z.1 b, by simp [s, Box.plant, Box.deal, u]⟩
  · rintro (c | c) _ _ rfl -
    · exact ⟨trivial, fun _ m u => ⟨m, u, rfl⟩⟩
    · simp only [Adaptive.Tables.oracle]; split_ifs <;> exact ⟨_, rfl, rfl⟩
attribute [local irreducible] probe lazy mean PMF.uniformOfFintype in
theorem plays_le (mild : Mild F r B) (pos : 0 ≤ γ) (spread : kem.Spread γ) (even : Even kem γ) (few : Fintype.card (Slot L n) ≤ 2 ^ 16)
    {clash P} (shape : Shaped (M := box L σ n) (probe F σ n back B) e clash P) {φ} (no : ∀ pub y, Blank r pub e y → ¬ φ y) {real : Bool} (i : clash → real) :
    plays (M := box L σ n) (Walk.around L kem) (fun i => φ <$> aside (fun _ => unif Key) (P.shadow i)) real ≤ 2 ^ 27 * γ := by
  unfold plays Env.Pr
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [Env.law_random]
  let G (x u z) := ind (∃ e' ∈ (univ : Finset (Slot L n)), (kem.encaps (σ.gen x).1 u).2 = Slots.others e x z e') +
    ind ((kem.encaps (σ.gen x).1 u).1 = Classical.arbitrary _) + (2 ^ 26 : ℕ) * .ofReal γ
  refine le_trans (lazy_draw_le (g := fun x => mean (unif Key) fun u => mean (coinLaw (box L σ n)) (G x u)) fun x => ?_) (mean_le _ fun x _ => ?_)
  · refine lazy_draw_le fun u => ?_
    refine le_trans (lazy_draw_le (g := fun _ => mean (coinLaw (box L σ n)) (G x u)) fun v => ?_) (mean_const ..).le
    refine (accepts_le mild spread shape no x ((kem.encaps (σ.gen x).1 u).1, if real then (kem.encaps (σ.gen x).1 u).2 else v) (σ.gen x).2).trans (mean_mono _ fun z _ => ?_)
    exact add_le_add_left (add_le_add_left (ind_mono fun ⟨c, a⟩ => by simpa only [i c, if_true] using a) _) _
  rw [mean_comm]
  refine mean_le _ fun z _ => ?_
  rw [mean_add_const, mean_add, ENNReal.ofReal_mul (by positivity)]
  refine (add_le_add_left (add_le_add ((mean_ind_exists_le ..).trans (sum_le_card_nsmul _ _ _ fun e' _ => even_mean even (Slots.seeded x) _))
    (spread_mean spread (Slots.seeded x) _)) _).trans ?_
  rw [nsmul_eq_mul, ← add_one_mul, ← add_mul, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, card_univ]
  gcongr
  exact_mod_cast (by omega : Fintype.card (Slot L n) + 1 + 2 ^ 26 ≤ 2 ^ 27)
variable (mild : Mild F r B) (pos : 0 ≤ γ) (spread : kem.Spread γ) (even : Even kem γ) (few : Fintype.card (Slot L n) ≤ 2 ^ 16)
include mild pos spread even few
attribute [local irreducible] probe wsolver namer plays in
theorem tester_le (b w) : advTester F σ n back B e b w ≤ 2 ^ 27 * γ := by
  have one := plays_le (real := true) mild pos spread even few (shaped_tester (probe F σ n back B) e b w) (fun _ _ a => a.loses.1) fun _ => rfl
  have zero : 0 ≤ plays (M := box L σ n) (Walk.around L kem) (fun i => wins e <$> aside (fun _ => unif Key) ((tester F σ n back B e b w).shadow i)) false := by
    unfold plays; exact Env.pr_nonneg ..
  exact ((Steady.Solve.cca_seeded σ n _ _).symm.trans (cca_eq _)).trans_le ((sub_le_self _ zero).trans one)
attribute [local irreducible] probe wsolver namer plays in
theorem reader_le (b N w) : |advReader F σ n back B e b N w| ≤ 2 ^ 27 * γ := by
  have one (real) := plays_le (real := real) mild pos spread even few (shaped_reader (probe F σ n back B) e b N w) (fun _ _ a => a.loses.2) False.elim
  have zero (real) : 0 ≤ plays (M := box L σ n) (Walk.around L kem) (fun i => Shows (Box.State.Names e 0) <$>
      aside (fun _ => unif Key) ((reader F σ n back B e b N w).shadow i)) real := by
    unfold plays; exact Env.pr_nonneg ..
  exact (congrArg abs ((Steady.Solve.cca_seeded σ n _ _).symm.trans (cca_eq _))).trans_le (abs_sub_le_iff.2
    ⟨(sub_le_self _ (zero false)).trans (one true), (sub_le_self _ (zero true)).trans (one false)⟩)
omit few in
attribute [local irreducible] advTester advReader Priced in
theorem priced (q h s J) : Priced F σ (Moves.Control.twice r) B q h s J (2 ^ 43 * γ) (2 ^ 43 * γ) := by
  have all {f : Slot L (Moves.Control.twice r) → ℝ} (a : ∀ e, f e ≤ 2 ^ 27 * γ) : ∑ e, f e ≤ 2 ^ 43 * γ := by
    refine (sum_le_card_nsmul _ _ _ fun e _ => a e).trans ?_
    have : (Fintype.card (Slot L (Moves.Control.twice r)) : ℝ) ≤ 2 ^ 16 := by exact_mod_cast few_slots
    rw [nsmul_eq_mul, card_univ]; nlinarith
  have test (back b w) := all fun e => tester_le (σ := σ) (e := e) (back := back) mild pos spread even few_slots b w
  have read (back b N w) := all fun e => reader_le (σ := σ) (e := e) (back := back) mild pos spread even few_slots b N w
  exact ((Solve.names S E L kem F σ _ B q h s J).1 _ _).2 fun back =>
    ⟨⟨fun _ _ => test .., test ..⟩, test .., ⟨fun _ _ => ⟨read .., read ..⟩, read .., read ..⟩, read .., read ..⟩
omit mild pos spread even few
theorem mild_classical {A : Adversary F S} (h : Paced F r A) : Mild F r (classical F A) :=
  ⟨_, A, .ret, fun _ => rfl, h, fun _ _ _ _ _ _ => .inl (by rw [Tree.serve, last_ret]; rfl)⟩
theorem mild_probing {A : Adversary F S} (h : Paced F r A) (j) : Mild F r (probing F j A) := by
  refine ⟨_, _, _, fun _ => rfl, paced_spied h j, fun _ _ pub back c s => .inr ⟨_, _, congrArg (Tree.layer _ _)
    (congrArg (after · Tree.ret) (last_ret ..)), fun view _ ⟨x, f, u, v⟩ => ?_⟩⟩
  obtain ⟨z, g, w⟩ := gate_first (pub := pub) s.2 c.2.2 (min c.2.1 j) (max c.2.1 j) view j
  have : Prog.ask x f = _ <$> (_ <$> (((·, s.2) <$> s.2.v.peek (shelled pub s.2) c.2.2 (.base (.gate (min c.2.1 j) (max c.2.1 j) view j))).via
    (widen _ _) >>= _) >>= _) := u.symm
  rw [w] at this
  exact ⟨.inl z, v ▸ by injection this⟩
theorem sealed : Sealed := fun _ _ _ _ _ _ _ _ _ _ _ _ j _ _ _ _ _ pos spread even =>
  ⟨priced (mild_classical paced_raider) pos spread even _ _ _ _, priced (mild_probing paced_raider j) pos spread even _ _ _ _⟩
theorem idle : Idle := fun E L kem σ F S B q h s J => by simpa [slots] using (Solve.names S E L kem F σ 0 B q h s J).2

/-! ## The limit -/
open Graupel.Adaptive.After (leaves_through) in
open Graupel.Adaptive.After.Control (bad_none no_lower no_key no_dealt no_ideal) in
attribute [local irreducible] Leaves Steady.front around probing Adaptive.After.Dealt.table Adaptive.After.Ideal.table in
theorem silent : Sources fun S D table => ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) c d l P msg j rel ε x y q k h M,
    let B := probing F j (raider F S c d l P msg)
    limit F D table B rel ε x y q k h M = bound (k * q + Adaptive.calls (q + h) M) ε (advCollision F B.shadow) x y 0 0 := by
  have all {S : Source} (D : Adaptive.After.Drift S) (table : Bool → Adaptive.After.Caller S → ℝ)
      (zero : ∀ rel B, (∀ i, Leaves Adaptive.Control.Bad (B i)) → table rel B = 0) (E L kem) (F : Prims E L (Kem.CT kem)) (c d l P msg j rel ε x y q k h M) :
      let B := probing F j (raider F S c d l P msg)
      limit F D table B rel ε x y q k h M = bound (k * q + Adaptive.calls (q + h) M) ε (advCollision F B.shadow) x y 0 0 := by
    intro B
    have b (i) : Leaves Adaptive.Control.Bad (Steady.central F B.shadow i) :=
      leaves_through (fun _ h => h) bad_none (leaves_through (fun _ h => h) bad_none (steady_bad fun y => probing_logs (wary_logs y))) i
    unfold limit
    dsimp only
    generalize Steady.central F B.shadow = C at b ⊢
    rw [zero rel C b, (no_lower D b rel).1, (no_lower D b rel).2, no_key D b rel, add_zero, add_zero, mul_zero]
  exact ⟨all _ _ fun rel _ => no_dealt rel, all _ _ fun rel _ => no_ideal rel⟩
set_option exponentiation.threshold 600 in
open Real Graupel.Proof.Two.Flood Graupel.Sizes Steady.Sizes in
/-- The figure, where the rates of the KEM enter by three products. -/
theorem figure {M u J : ℕ} {a δ o : ℝ} (line : L.last ≤ 2 ^ 22) (hM : M ≤ 2 ^ 11) (few : ∑ r, n r ≤ 512) (hu : u ≤ 512) (hJ : J ≤ 16)
    (a0 : 0 ≤ a) (ha : a ≤ 1 / 2 ^ 200) (r₁ : slots n * δ ≤ 1 / 2 ^ 158) (r₂ : (256 * (∑ r, n r : ℕ) : ℝ) ^ 2 * γ ≤ 1 / 2 ^ 200)
    (r₃ : slots n * (256 * (∑ r, n r : ℕ) : ℝ) * γ ≤ 1 / 2 ^ 200) (hash : o ≤ 1 / 2 ^ 200) :
    bound ((1 : ℕ) * (1 : ℕ) + Adaptive.calls (1 + 4) M) (2 ^ (-130.91 : ℝ)) o (beside n u (log 4) J a a 1 1 4) (under n u a a δ γ 1 1 4 M) 0 0 ≤
      2 ^ (-130.8 : ℝ) := by
  have M' : (M : ℝ) ≤ 2 ^ 11 := by exact_mod_cast hM
  have u' : (u : ℝ) ≤ 512 := by exact_mod_cast hu
  have l' : (L.last : ℝ) ≤ 2 ^ 22 := by exact_mod_cast line
  have J' : (J : ℝ) ≤ 16 := by exact_mod_cast hJ
  have f : ((∑ r, n r : ℕ) : ℝ) ≤ 512 := by exact_mod_cast few
  have c : (strings n 4 : ℝ) ≤ 2 ^ 20 := by exact_mod_cast (by unfold strings; omega : strings n 4 ≤ 2 ^ 20)
  have u0 : (0 : ℝ) ≤ u := by positivity
  have l0 : (0 : ℝ) ≤ L.last := by positivity
  obtain ⟨s0, s1⟩ := Steady.Control.slots_le (n := n)
  have k0 := (Sizes.equal_nonneg n).2
  have k1 : equal n ≤ 1 / 2 ^ 224 := by
    have : slots n * (slots n - 1) ≤ 2 ^ 16 * 2 ^ 16 :=
      (mul_le_mul_of_nonneg_left (show slots n - 1 ≤ 2 ^ 16 by linarith) s0).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    unfold equal; linarith
  have ρ : 0 ≤ rate n a 1 1 4 ∧ rate n a 1 1 4 ≤ 1 / 2 ^ 254 := by
    unfold rate; push_cast
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_iff₀ (by linarith)).2 (by linarith)⟩
  have m (i) : 0 ≤ meets L u i ∧ meets L u i ≤ 2 ^ 30 := by
    fin_cases i <;> simp only [meets] <;> constructor <;> simp <;> linarith
  have x₁ (i) : 4 * √((1 : ℕ) * (1 : ℕ) * meets L u i / 2 ^ 256) ≤ 4 * (1 / 2 ^ 113) :=
    mul_le_mul_of_nonneg_left (root (by positivity) (by push_cast; linarith [(m i).2])) (by norm_num)
  have x₂ : Box.reach (log 4) J 1 (a + equal n) ((1 : ℕ) * rate n a 1 1 4) ≤ 1 / 2 ^ 92 := by
    have e : exp (J * log 4) ≤ 2 ^ 32 := by
      rw [exp_nat_mul, exp_log (by norm_num)]; exact (pow_le_pow_right₀ (by norm_num) hJ).trans (by norm_num)
    have e' : exp (-(J * log 4)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg J.cast_nonneg (log_nonneg (by norm_num))))
    have g : J * Quantum.Weak.sigma (log 4) ≤ 16 * 1.3 := mul_le_mul J' (by linarith [Sizes.sigma_four.2]) (by linarith [Sizes.sigma_four.1]) (by norm_num)
    have y₁ : √(a + equal n) ≤ 1 / 2 ^ 99 := root (by positivity) (by linarith)
    have y₂ : √((1 : ℕ) * rate n a 1 1 4) ≤ 1 / 2 ^ 127 := root (by positivity) (by push_cast; linarith [ρ.2])
    rw [Box.reach, Nat.cast_one, sqrt_one]
    rw [Nat.cast_one] at y₂
    refine (add_le_add (mul_le_mul (show _ ≤ (22 : ℝ) by linarith) y₁ (sqrt_nonneg _) (by norm_num))
      (mul_le_mul (show _ ≤ (2 ^ 33 : ℝ) by linarith) y₂ (sqrt_nonneg _) (by norm_num))).trans (by norm_num)
  have X : beside n u (log 4) J a a 1 1 4 ≤ 1 / 2 ^ 90 := by
    refine (add_le_add (sum_le_sum fun i _ => x₁ i) (mul_le_mul_of_nonneg_left x₂ zero_le_two)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin]; norm_num
  have X0 : 0 ≤ beside n u (log 4) J a a 1 1 4 :=
    add_nonneg (by positivity) (mul_nonneg zero_le_two (Adaptive.Tables.reach_nonneg (log_pos (by norm_num)) ..))
  have U : under n u a a δ γ 1 1 4 M ≤ 1 / 2 ^ 156 := by
    have w : ∑ i, meets L u i ≤ 2 ^ 32 := (sum_le_sum fun i _ => (m i).2).trans (by simp; norm_num)
    have b : (((4 : ℕ) : ℝ) + 2 ^ 24 * (M + 1)) * ∑ i, meets L u i ≤ 2 ^ 36 * 2 ^ 32 :=
      mul_le_mul (by push_cast; linarith) w (sum_nonneg fun i _ => (m i).1) (by positivity)
    have y₁ : √(strings n 4 * rate n a 1 1 4) ≤ 1 / 2 ^ 117 := root (by positivity) ((mul_le_mul c ρ.2 ρ.1 (by positivity)).trans (by norm_num))
    have y₂ : √((1 : ℕ) * (1 : ℕ) * rate n a 1 1 4) ≤ 1 / 2 ^ 127 := root (by positivity) (by push_cast; linarith [ρ.2])
    have y := pow_le_pow_left₀ (by positivity) (add_le_add y₁ (mul_le_mul_of_nonneg_left y₂ zero_le_two)) 2
    unfold under
    dsimp only
    rw [mul_assoc 3]
    generalize (√_ + 2 * √_) ^ 2 = z at y ⊢
    generalize (_ + 2 ^ 24 * _) * ∑ i, meets L u i = z' at b ⊢
    have := y.trans (show _ ≤ (1 : ℝ) / 2 ^ 200 by norm_num)
    linarith
  have D₁ : 0 ≤ (1 : ℕ) * (1 : ℕ) + Adaptive.calls (1 + 4) M ∧ (1 : ℕ) * (1 : ℕ) + Adaptive.calls (1 + 4) M ≤ 1.004 * 2 ^ 104 := by
    unfold Adaptive.calls; push_cast; exact ⟨by positivity, by linarith⟩
  have e := Graupel.Adaptive.Sizes.error_le'
  have t := under' (ε := 2 ^ (-130.91 : ℝ)) (U := under n u a a δ γ 1 1 4 M) (y := 1.4803 / 2 ^ 66) D₁.1 (shallow D₁.2) X0 X (by norm_num)
    (by norm_num at e ⊢; linarith)
  have c := le_two (x := -130.8) (-131) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [bound, zero_add] at t ⊢
  refine (add_le_add hash t).trans (le_trans (by norm_num) c)
set_option exponentiation.threshold 300 in
attribute [local irreducible] limit raider probing advCollision Priced Capped bound beside under Adaptive.After.Dealt.table Adaptive.After.Ideal.table in
theorem below : Below := by
  have one {S D table E L kem σ} {F : Prims E L (Kem.CT kem)} {c} {d : Change} {P₀ r} {P : Finset Party} {msg j}
      (mute : ∀ rel ε x y q k h M, let B := probing F j (raider F S c d (calm P₀ r) P msg)
        limit F D table B rel ε x y q k h M = bound (k * q + Adaptive.calls (q + h) M) ε (advCollision F B.shadow) x y 0 0)
      (hash : F.hash = kinds) (none' : d.handle = none) (later : 0 < r) (line : L.last ≤ 2 ^ 22) (spread : kem.Spread (1 / 2 ^ 256))
      (even : Even kem (1 / 2 ^ 256)) (J) (hJ : J ≤ 16) : Low D table σ (probing F j (raider F S c d (calm P₀ r) P msg)) (1794 + P.card)
        (Moves.Control.twice r) 512 J (1 / 2 ^ 213) (2 ^ (-174.8 : ℝ)) (1 / 2 ^ 256) := by
    have few := (card_le_univ P).trans_eq (Fintype.card_fin _)
    have tw := twice_le r
    have f : ((∑ c, Moves.Control.twice r c : ℕ) : ℝ) ≤ 512 := by exact_mod_cast tw
    obtain ⟨s0, s1⟩ := Steady.Control.slots_le (n := Moves.Control.twice r)
    have s : slots (Moves.Control.twice r) ≤ 2 ^ 16 := by linarith
    have N : (256 * (∑ c, Moves.Control.twice r c : ℕ) : ℝ) ≤ 2 ^ 17 := by linarith
    refine ⟨probing_capped (Paths.counted E L kem F S c d P₀ r P msg).2 (.inr (.inl tw)), by unfold strings; omega,
      (show (2 : ℝ) ^ 43 * (1 / 2 ^ 256) = 1 / 2 ^ 213 by norm_num) ▸ priced (mild_probing paced_raider j) (by positivity) spread even _ _ _ _,
      fun rel => (mute ..).trans_le (figure line (by omega) tw le_rfl hJ (by positivity) (by norm_num)
        ((mul_le_mul s Paths.fails_le (by positivity) (by positivity)).trans (by norm_num))
        ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) N 2) (by positivity)).trans (by norm_num))
        ((mul_le_mul_of_nonneg_right (mul_le_mul s N (by positivity) (by positivity)) (by positivity)).trans (by norm_num))
        ((collision_probing ..).trans_le ((Paths.apart _ _ _ _ _ _ _ _ _ _ _ hash none' later).trans (by norm_num))))⟩
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => one (silent.1 _ _ _ _ _ _ _ _ _ _), fun _ _ _ _ _ _ _ _ _ _ _ _ => one (silent.2 _ _ _ _ _ _ _ _ _ _)⟩
set_option exponentiation.threshold 300 in
attribute [local irreducible] limit raider probing advCollision Priced Capped bound beside under Adaptive.After.Dealt.table Adaptive.After.Ideal.table in
theorem small : Small := by
  have one {S D table E L kem σ} {F : Prims E L (Kem.CT kem)} {c d} {P : Finset Party} {msg j δ γ}
      (mute : ∀ rel ε x y q k h M, let B := probing F j (raider F S c d [] P msg)
        limit F D table B rel ε x y q k h M = bound (k * q + Adaptive.calls (q + h) M) ε (advCollision F B.shadow) x y 0 0)
      (line : L.last ≤ 2 ^ 22) (J) (hJ : J ≤ 16) : Low D table σ (probing F j (raider F S c d [] P msg)) (2 + P.card) 0 0 J 0 δ γ := by
    have few := (card_le_univ P).trans_eq (Fintype.card_fin _)
    exact ⟨probing_capped (Paths.counted E L kem F S c d ∅ 0 P msg).1 (.inr (.inr unasked)), by simp [strings], idle ..,
      fun rel => (mute ..).trans_le (figure line (by omega) (by simp) (by omega) hJ le_rfl (by positivity) (by simp [slots]) (by simp) (by simp [slots])
        (((collision_probing ..).trans (Paths.no_collision ..)).trans_le (by positivity)))⟩
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => one (silent.1 _ _ _ _ _ _ _ _ _ _), fun _ _ _ _ _ _ _ _ _ _ _ _ => one (silent.2 _ _ _ _ _ _ _ _ _ _)⟩
theorem after_move : Moved := ⟨sealed, idle, below, small, rated⟩
end Graupel.Reshare.Moves.Steady.Weak.Control
