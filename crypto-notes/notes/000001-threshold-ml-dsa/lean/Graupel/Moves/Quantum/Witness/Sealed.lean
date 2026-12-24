import Graupel.Moves.Quantum.Proof.SolveSlots
import Graupel.Moves.Quantum.Witness.SealedShells
import Graupel.Moves.Quantum.Witness.SealedSpec
/-! # The terms on IND-CCA for the raider after one move, with calls in superposition -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control.Slots
open Classical Finset Function Common Common.Threshold Graupel.Reshare.Moves.Control Graupel.Reshare.Moves.Control.Paths
open Adaptive.Tables (Box)
open Quantum (Tree after)
open Quantum.Puncture (watch)
open Graupel.Reshare.Moves.Steady.Solve (player_tree)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {σ : Seeded kem} {n : L.Place → ℕ} {S : Source} {α β : Type}

/-! ## The players -/
section
variable (F : Prims E L kem.CT) (S)
abbrev old := Moves.players F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) ()
abbrev new := players F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) ()
variable {S}
/-- The calls that A causes at the stores keep the rule for each capsule. -/
def Paced (r : L.Place) (A : Moves.Control.Given L kem → Prog (Call F S) (Replies F S) α) : Prop := ∀ s y ek, Classical.arbitrary kem.CT ≠ y.1 →
  Walk (upper (E := E) s y r ek) ((old S F).first ek) (true, 2 ^ 26) fun z =>
    Walk (upper (E := E) s y r ek) ((A z.1.1).serve (old S F).host z.1.2) z.2 fun _ => True
end
variable {F : Prims E L kem.CT} {r : L.Place}
attribute [local irreducible] Walk moving takes signWith wary in
theorem paced_raider {c d P₀ P msg} : Paced F r (raider F S c d (calm P₀ r) P msg) := fun s y ek odd => by
  have late (q : Player F (Bytes × Sig)) (b w) : (moves F S q).serve (old S F).host (.inr (b, w)) =
      (fun r => (r.1, .inr (b, r.2))) <$> q.serve (playing F fun _ _ _ _ _ => True) w := by
    induction q generalizing w with
    | ret a => rfl
    | draw q f ih => exact congrArg _ (funext fun a => ih a w)
    | ask x f ih => exact (Tamper.bm ..).trans ((bind_congr fun r => ih _ _).trans (Tamper.mb ..).symm)
  rw [raider_calm]
  refine Walk.map (Walk.map ((walk_right (right_dealing _)).mono ?_))
  rintro ⟨g, _⟩ rfl
  unfold around
  rw [toList_empty, takes.eq_1]
  refine walk_bind.2 (Walk.map (Walk.map (walk_drawn fun b => walk_bind.2 (Walk.map (Walk.map (walk_call rfl ?_))))))
  rintro _ _ rfl
  exact (congrArg (Walk _ · _ _) (late _ _ _)).mpr (Walk.map (walk_playing odd (Walk.wary (P := fun _ => True) raider_paced) id le_rfl rfl fun _ => rfl))
theorem paced_spied {A : Adversary F S} (h : Paced F r A) (j) :
    Paced F r fun y => (A y).serve (fun x k => (fun r => (r, seen F j x r k)) <$> call x) (0, 0) := fun s y ek odd => by
  have one (p : Prog (Call F S) (Replies F S) (Bytes × Sig)) (k t a) (w : Walk (upper (E := E) s y r ek) (p.serve (old S F).host t) a fun _ => True) :
      Walk (upper (E := E) s y r ek) ((p.serve (fun x k => (fun r => (r, seen F j x r k)) <$> call x) k).serve (old S F).host t) a fun _ => True := by
    induction p generalizing k t a with
    | ret => trivial
    | draw q f ih => exact fun b => ih b _ _ _ (w b)
    | ask x f ih => exact walk_bind.2 ((walk_bind.1 w).mono fun z => ih _ _ _ _)
  exact (h s y ek odd).mono fun _ => one _ _ _ _

/-! ## The players on the box -/
variable {pub : (box L σ n).Public} {e : Slot L n} {back : Bool}
def coinAt : Beside L kem → Prop | .inl z => coinSpot z | .inr _ => False
variable (pub e r) in
def badAt : (z : Beside L kem) → z.Ans → Prop | .inl z => badSpot (aim pub e) r pub.1 z | .inr _ => fun _ => False
variable (pub e r) in
abbrev broad := boxing pub e (spare coinAt (badAt r pub e))
variable (pub back F S) in
abbrev basis := Solve.low pub back F (new S F) fun z => call (Box.Call.other (Sum.inr z))
theorem walk_widen {p : Boxed σ n α} {m P} (h : Walk (narrow pub e r) p m P) : Walk (broad r pub e) (p.via (widen σ n)) m P :=
  (Walk.via (Sim := fun a b => b = a) (by rintro (_ | _ | _ | _ | _) _ _ rfl a <;> exact ⟨a, fun _ m u => ⟨m, u, rfl⟩⟩) h rfl).mono
    fun ⟨_, _⟩ ⟨_, u, v⟩ => by cases v; exact u
variable (apart : Box.Distinct pub)
include apart
theorem walk_up {up : (y : Door L kem ⊕ Oracles) → Prog (Hatch L kem ⊕ Oracles) (Two Hatch.Reply Oracles.Ans) (Two Door.Reply Oracles.Ans y)}
    (l : ∀ x, up (.inl x) = call (Sum.inl (Sum.inl x))) (l' : ∀ z, up (.inr z) = call (Sum.inr z)) {p : Over L kem α} {a P t m}
    (h : Walk (upper (E := E) e.1 (aim pub e) r pub.1) p a P) (i : Kept pub e r a.1 t ∧ a.2 ≤ m) :
    Walk (broad r pub e) ((p.via up).serve (basis S F pub back) t) m fun z => ∃ a', P (z.1.1, a') ∧ Kept pub e r a'.1 z.1.2 ∧ a'.2 ≤ z.2 := by
  refine (congrArg (Walk _ · _ _) (serve_via ..)).mpr ?_
  refine Walk.serve' (Sim := fun a t m => Kept pub e r a.1 t ∧ a.2 ≤ m) ?_ h i
  rintro (x | z) a t m i pre
  · erw [l]; exact walk_bind.2 (walk_widen (walk_door apart i.1 i.2 pre))
  · erw [l']; exact ⟨trivial, fun _ _ u => ⟨a, rfl, i.1, ((if_neg id).mp u).symm ▸ i.2⟩⟩
theorem walk_host {p : Prog (Call F S) (Replies F S) α} {s a t m} (h : Walk (upper (E := E) e.1 (aim pub e) r pub.1) (p.serve (old S F).host s) a fun _ => True)
    (i : Kept pub e r a.1 t ∧ a.2 ≤ m) : Walk (broad r pub e) (p.serve (Law.nest (new S F).host (basis S F pub back)) (s, t)) m fun _ => True := by
  induction p generalizing s a t m with
  | ret => trivial
  | draw q f ih => exact fun b => ih b (h b) i
  | ask x f ih =>
    replace h := walk_bind.1 h
    refine walk_bind.2 (Walk.map ?_)
    have other up l l' := walk_up (S := S) (F := F) (back := back) (up := up) apart l l' h i
    rcases x with (((_ | z) | _ | _ | _) | _) | _
    any_goals exact (other _ (fun _ => rfl) fun _ => rfl).mono fun z ⟨_, u, v⟩ => ih _ u v
    have look (pre : sentIn z.2 ≠ some (pub.2 e)) (next : ∀ w a', Moves.Control.Paths.coins (aim pub e) r pub.1 z.2 a.2 w a' →
        Walk (upper (E := E) e.1 (aim pub e) r pub.1) ((f w).serve (old S F).host s) (a.1, a') fun _ => True) :
        Walk (broad r pub e) ((shells pub back F (.inr z) t).via (widen σ n)) m fun y =>
          Walk (broad r pub e) ((f y.1.1).serve (Law.nest (new S F).host (basis S F pub back)) (s, y.1.2)) y.2 fun _ => True :=
      walk_widen (Walk.map ((walk_peek i.1 pre).mono fun y u => let ⟨a', v, w⟩ := paid_coins u i.2; ih _ (next _ a' v) ⟨i.1, w⟩))
    rcases s with s | s <;> exact walk_bind.2 (look h.1 fun w a' v => h.2 w (a.1, a') ⟨rfl, v⟩)

/-! ## The watched run -/
omit apart
variable (pub e r) in
abbrev floor := ((spare coinAt (badAt r pub e)).beside fun _ : kem.CT => Option Key).beside
  fun _ : (Fin 1 → Slot L n ⊕ Key) × Twin kem => Key
section
variable {K G : Type} {RG : G → Type} {M : Box K} [Nonempty K]
/-- The host of the reduction for e, and the law of its coins. -/
def solving (e : M.E) := Box.host (M := M) (RG := RG) (R' := Two RG fun _ : M.CT => Option K) Box.State.entry
  (fun b c s => if b = M.dest e then .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K)) else .ret (Box.decaps b c s))
  fun y => call (Sum.inl (Sum.inl y))
def coinLaw (M : Box K) : PMF M.Coins := unif _
theorem solver_cases (A : M.Player RG α) (e i) : ∃ k, (Box.solver A e).tree i = .draw (coinLaw M) k ∧ ∀ z, let s := Box.plant e i z
    (∃ e' ≠ e, s.key e' = s.key e) ∨ k z = .ret .stopped ∨
      Box.Distinct s.pub ∧ k z = watch (solving e) (fun a _ => .ret a) (·.Holds e) (·.Ends e) (A.tree s.pub) s := by
  refine ⟨_, rfl, fun z => ?_⟩
  dsimp only
  split_ifs with a b
  exacts [.inl a, .inr (.inr ⟨b, rfl⟩), .inr (.inl rfl)]
end
variable (e) in
abbrev boxed := solving (M := box L σ n) (RG := Beside.Ans (L := L) (kem := kem)) e
variable (pub e) in
def Planted (m : ℕ) (s : (box L σ n).State) (v : ℕ) : Prop :=
  v = m ∧ s.pub = pub ∧ ∀ e' ≠ e, (kem.encaps (pub.1 e'.1) (s.coins.2 e')).1 = pub.2 e'
theorem floor_pre (x m) : (floor r pub e).pre x m := by rcases x with (_ | _) | _ <;> trivial
include apart
theorem box_step (x m s v) (i : Planted pub e m s v) (pre : (broad r pub e).pre x m) : ¬ s.Holds e x ∧ (¬ s.Ends e x →
    Walk (floor r pub e) (boxed e x s) v fun y => ∃ m', (broad r pub e).rel x m y.1.1 m' ∧ Planted pub e m' y.1.2 y.2) := by
  obtain ⟨rfl, rfl, coins⟩ := i
  rcases x with ⟨p, x⟩ | ⟨b, c⟩ | e' | b | z
  · exact ⟨fun ⟨_, j, a, u⟩ => pre j _ a u, fun _ => walk_ite (fun _ => ⟨trivial, fun _ _ u => ⟨v, rfl, u, rfl, coins⟩⟩) fun _ => ⟨v, rfl, rfl, rfl, coins⟩⟩
  · refine ⟨id, fun _ => ?_⟩
    simp only [boxed, solving, Box.host]
    cases found : Box.pickOne _ with
    | some _ => exact ⟨v, ⟨rfl, fun _ _ => rfl⟩, rfl, rfl, coins⟩
    | none =>
      refine Walk.map (walk_ite (fun _ => ⟨trivial, fun _ _ u => ⟨v, ⟨rfl, fun p q => ?_⟩, u, rfl, coins⟩⟩)
        fun own => ⟨v, ⟨rfl, fun p => (own p).elim⟩, rfl, rfl, coins⟩)
      rw [Box.pickOne, dif_pos ⟨e, p.symm, q.symm⟩] at found
      cases found
  · refine ⟨id, fun go => ⟨v, ⟨rfl, fun u => ?_⟩, rfl, rfl, coins⟩⟩
    have ne : e' ≠ e := fun u => go (.inr (.inl (u ▸ rfl)))
    exact ne (apart _ _ ((coins e' ne).symm.trans u))
  · exact ⟨id, fun go => ⟨v, ⟨rfl, fun u => go (.inr (.inr (u ▸ rfl)))⟩, rfl, rfl, coins⟩⟩
  · exact ⟨id, fun _ => ⟨trivial, fun _ m' u => ⟨m', u, rfl, rfl, coins⟩⟩⟩
attribute [local irreducible] rings shells in
theorem trek_player {B : QuantumAdversary F S} {γ : Type} {A : Moves.Control.Given L kem → Prog (Call F S) (Replies F S) γ} {k}
    (tree : ∀ y, B.tree y = after (A y) k) (paced : Paced F r A) (odd : Classical.arbitrary kem.CT ≠ pub.2 e)
    (last : ∀ c s t ψ v, Trek (floor r pub e) ((watch (boxed e) (fun a _ => .ret a) (·.Holds e) (·.Ends e) ((k c).serve
      (Law.nest (new S F).host (basis S F pub back)) (fun a s => (fun _ => ()) <$> ((new S F).last a s.1).serve (basis S F pub back) s.2) s) t).shadow ψ) v Unfound)
    {s ψ} (i : Planted pub e (2 ^ 26) s (2 ^ 26)) : Trek (floor r pub e) ((watch (boxed e) (fun a _ => .ret a) (·.Holds e) (·.Ends e)
      ((player σ n back F S (new S F) (fun z => call (Box.Call.other (Sum.inr z))) (fun _ _ => ()) B).tree pub) s).shadow ψ) (2 ^ 26) Unfound := by
  erw [player_tree]
  refine watch_after (u := broad r pub e) (box_step apart) (walk_bind.2 ?_) i
  have start : Walk (broad r pub e) (closed (rings L kem) : Wider σ n _) (2 ^ 26) fun z => z.2 = 2 ^ 26 ∧ ∀ s r j, (z.1.2 s).sent r j = none := by
    have none' : Only (fun _ => False) (closed (rings L kem) : Wider σ n _) := by unfold closed; exact only_via (fun x : Empty => x.elim) _
    refine Walk.leaves (G := fun k => ∀ s r j, (k.2 s).sent r j = none) (none'.keeps (I := (· = 2 ^ 26)) (fun _ _ => False.elim) rfl) ?_
    exact Adaptive.After.leaves_via' _ Solve.unsent
  refine start.mono ?_
  rintro ⟨g, _⟩ ⟨rfl, sent⟩
  have sent' (d) : (g.2 d).sent = fun _ _ => none := funext fun _ => funext fun _ => sent ..
  refine (walk_up apart (fun _ => rfl) (fun _ => rfl) (paced e.1 (aim pub e) pub.1 odd)
    ⟨⟨rfl, sent', fun _ => rfl, fun _ d _ _ _ i => (Option.some_ne_none _ (i.symm.trans (sent d _ _))).elim,
      fun _ m => absurd m List.not_mem_nil, fun _ _ i => (Option.some_ne_none _ i.symm).elim⟩, le_rfl⟩).mono fun z ⟨a, u, v⟩ t m j => ?_
  rw [tree, serve_after]
  exact watch_after (u := broad r pub e) (box_step apart) ((walk_host apart u v).mono fun _ _ _ _ _ => last ..) j

/-! ## The advantage -/
omit apart
theorem seeded (x : σ.Sd) : σ.gen x ∈ kem.keygen.support := σ.law ▸ (PMF.mem_support_map_iff ..).2 ⟨x, PMF.mem_support_uniformOfFintype _, rfl⟩
theorem rare_coins {γ : ℝ} (spread : kem.Spread γ) (keys : ∀ s, ∃ x, pub.1 s = (σ.gen x).1) (z) (c : coinAt z) :
    mean (laws Spot.law Oracles.dist z) (fun v => ind (badAt r pub e z v)) ≤ .ofReal γ := by
  rcases z with (_ | _ | _ | _ | ⟨h, x⟩ | _) | _
  all_goals first | exact False.elim c | skip
  cases x
  all_goals first | exact False.elim c | skip
  rename_i j _
  obtain ⟨x, m⟩ := keys (Moves.Control.Paths.place r j)
  simp only [badAt, badSpot, m]
  exact spread_mean spread (seeded x) _
variable (F r) in
/-- B runs a program that keeps the rule, and its last steps find nothing. -/
def Quiet (B : QuantumAdversary F S) : Prop := ∃ (γ : Type) (A : Moves.Control.Given L kem → Prog (Call F S) (Replies F S) γ) (k : _),
  (∀ y, B.tree y = after (A y) k) ∧ Paced F r A ∧ ∀ (σ : Seeded kem) (n : L.Place → ℕ) (pub : (box L σ n).Public) e back c s t ψ v,
    Trek (floor r pub e) ((watch (boxed e) (fun a _ => .ret a) (·.Holds e) (·.Ends e) ((k c).serve (Law.nest (new S F).host (basis S F pub back))
      (fun a s => (fun _ => ()) <$> ((new S F).last a s.1).serve (basis S F pub back) s.2) s) t).shadow ψ) v Unfound
variable (e) in
/-- The secrets that the reduction makes from its own coins. -/
def others (x : σ.Sd) (z : (box L σ n).Coins) (e' : Slot L n) : Key :=
  (kem.encaps ((Box.plant e ((σ.gen x).1, Classical.arbitrary _, 0) z).pub.1 e'.1) (z.2 e')).2
theorem lazy_draw_le {Z δ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {d : PMF δ} {k : δ → Prog Z V Prop} {T g}
    (h : ∀ w, lazy ν (k w) T True ≤ g w) : lazy ν (.draw d k) T True ≤ mean d g := (mean_bind_apply ..).trans_le (mean_mono _ fun w _ => h w)
attribute [local irreducible] player watch Trek in
theorem found_le {B : QuantumAdversary F S} (quiet : Quiet F r B) {γ : ℝ} (spread : kem.Spread γ) (x : σ.Sd) (y : kem.CT × Key)
    {dec : (c : Beside L kem ⊕ kem.CT) → Prog (Beside L kem) Beside.Ans (Two Beside.Ans (fun _ => Option Key) c)}
    (l : ∀ c, dec (.inl c) = call c) (l' : ∀ c, ∃ w, dec (.inr c) = pure w) :
    lazy (laws Spot.law Oracles.dist) (((∃ b, · = Quantum.Puncture.Verdict.found b) <$> aside (fun _ => unif Key) ((Box.solver
      (player σ n back F S (new S F) (fun z => call (Box.Call.other (Sum.inr z))) (fun _ _ => ()) B) e).shadow ((σ.gen x).1, y))).via dec)
      (fun _ => none) True ≤ mean (coinLaw (box L σ n)) fun z => ind (∃ e' ∈ (univ : Finset (Slot L n)), y.2 = others e x z e') +
        ind (y.1 = Classical.arbitrary _) + (2 ^ 26 : ℕ) * .ofReal γ := by
  obtain ⟨T, drawn, all⟩ := solver_cases (player σ n back F S (new S F) (fun z => call (Box.Call.other (Sum.inr z))) (fun _ _ => ()) B) e ((σ.gen x).1, y)
  unfold Quantum.Attacker.shadow
  erw [drawn]
  refine lazy_draw_le fun z => ?_
  show lazy _ ((_ <$> aside _ ((T z).shadow _)).via dec) _ True ≤ _
  let s := Box.plant (M := box L σ n) e ((σ.gen x).1, y) z
  have k₁ : s.key e = y.2 := by simp [s, Box.plant]
  have k₂ (e') (ne : e' ≠ e) : s.key e' = others e x z e' := by simp [s, Box.plant, Box.deal, others, ne]
  have p₁ : s.pub.2 e = y.1 := by simp [s, Box.plant]
  have p₂ (e') (ne : e' ≠ e) : (kem.encaps (s.pub.1 e'.1) (s.coins.2 e')).1 = s.pub.2 e' := by simp [s, Box.plant, Box.deal, ne]
  by_cases odd : y.1 = Classical.arbitrary _
  · rw [ind_pos odd]; exact (PMF.coe_le_one ..).trans (le_add_self.trans le_self_add)
  rcases all z with ⟨e', ne, u⟩ | u | ⟨apart, u⟩
  · rw [ind_pos ⟨e', mem_univ _, (k₁.symm.trans u.symm).trans (k₂ e' ne)⟩]
    exact (PMF.coe_le_one ..).trans (le_self_add.trans le_self_add)
  · rw [u]; exact (PMF.pure_apply_of_ne _ True fun u => let ⟨_, v⟩ := u.mp trivial; nomatch v).trans_le zero_le
  obtain ⟨_, A, k, tree, paced, last⟩ := quiet
  rw [u]
  refine le_trans (seldom (rare_coins (pub := s.pub) (e := e) (r := r) spread fun b => ?_) (Trek.via (Sim := fun a b => b = a) ?_ (Trek.map (Trek.aside _
    (trek_player apart tree paced (fun u => odd (u.trans p₁).symm) (last σ n s.pub e back) ⟨rfl, rfl, p₂⟩))) rfl)) le_add_self
  · by_cases u : b = e.1
    · exact ⟨x, by simp [s, Box.plant, Box.deal, u]⟩
    · exact ⟨z.1 b, by simp [s, Box.plant, Box.deal, u]⟩
  · rintro (c | c) _ _ rfl -
    · rw [l]; exact ⟨trivial, fun _ m u => ⟨m, u, rfl⟩⟩
    · obtain ⟨w, u⟩ := l' c
      rw [u]; exact ⟨_, rfl, rfl⟩
theorem even_mean {γ : ℝ} (h : Even kem γ) {k} (m : k ∈ kem.keygen.support) (c) :
    mean (unif Key) (fun u => ind ((kem.encaps k.1 u).2 = c)) ≤ .ofReal γ :=
  (ENNReal.ofReal_toReal (mean_ind_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal
    ((odds_sample (unif Key) fun u => (kem.encaps k.1 u).2 = c).ge.trans (h k m c)))
attribute [local irreducible] player watch lazy mean PMF.uniformOfFintype Box.solver in
theorem advantage_le {B : QuantumAdversary F S} (quiet : Quiet F r B) {γ : ℝ} (pos : 0 ≤ γ) (spread : kem.Spread γ) (even : Even kem γ)
    (few : Fintype.card (Slot L n) ≤ 2 ^ 16) : Box.advantage (M := box L σ n) (Env.random (laws Spot.law Oracles.dist))
      (player σ n back F S (new S F) (fun z => call (Box.Call.other (Sum.inr z))) (fun _ _ => ()) B) e ≤ 2 ^ 27 * γ := by
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  rw [Env.law_random]
  let G (x u z) := ind (∃ e' ∈ (univ : Finset (Slot L n)), (kem.encaps (σ.gen x).1 u).2 = others e x z e') +
    ind ((kem.encaps (σ.gen x).1 u).1 = Classical.arbitrary _) + (2 ^ 26 : ℕ) * .ofReal γ
  refine le_trans (lazy_draw_le (g := fun x => mean (unif Key) fun u => mean (coinLaw (box L σ n)) (G x u)) fun x => ?_) (mean_le _ fun x _ => ?_)
  · refine lazy_draw_le fun u => ?_
    refine le_trans (lazy_draw_le (g := fun _ => mean (coinLaw (box L σ n)) (G x u)) fun _ => ?_) (mean_const ..).le
    refine found_le quiet spread x (kem.encaps (σ.gen x).1 u) (fun _ => rfl) fun c => ?_
    dsimp only; split_ifs <;> exact ⟨_, rfl⟩
  rw [mean_comm]
  refine mean_le _ fun z _ => ?_
  rw [mean_add_const, mean_add, ENNReal.ofReal_mul (by positivity)]
  refine (add_le_add_left (add_le_add ((mean_ind_exists_le ..).trans (sum_le_card_nsmul _ _ _ fun e' _ => even_mean even (seeded x) _))
    (spread_mean spread (seeded x) _)) _).trans ?_
  rw [nsmul_eq_mul, ← add_one_mul, ← add_mul, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, card_univ]
  gcongr
  exact_mod_cast (by omega : Fintype.card (Slot L n) + 1 + 2 ^ 26 ≤ 2 ^ 27)
theorem few_slots : Fintype.card (Slot L (Moves.Control.twice r)) ≤ 2 ^ 16 := by
  have few : ∑ c, Moves.Control.twice r c ≤ 512 := by
    refine (sum_le_sum (g := fun c => (if c = 0 then 256 else 0) + if c = r then 256 else 0) fun c _ => ?_).trans (by simp [sum_add_distrib])
    unfold Moves.Control.twice; split_ifs <;> simp_all
  rw [Fintype.card_sigma]
  refine (sum_le_sum (g := fun s : Seat L => Moves.Control.twice r s.1) fun s _ => by rw [Fintype.card_fin]; split_ifs <;> omega).trans ?_
  simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
  omega
theorem slots_le {B : QuantumAdversary F S} (quiet : Quiet F r B) {γ : ℝ} (pos : 0 ≤ γ) (spread : kem.Spread γ) (even : Even kem γ) :
    advSlots σ (Moves.Control.twice r) back F S B ≤ 2 ^ 43 * γ := by
  refine (sum_le_card_nsmul _ _ _ fun e _ => advantage_le quiet pos spread even few_slots).trans ?_
  have : (Fintype.card (Slot L (Moves.Control.twice r)) : ℝ) ≤ 2 ^ 16 := by exact_mod_cast few_slots
  rw [nsmul_eq_mul, card_univ]; nlinarith

/-! ## The last steps -/
theorem last_ret (a) (s : (new S F).σ × Shell kem n) : (fun _ => ()) <$> ((new S F).last a s.1).serve (basis S F pub back) s.2 = .ret () := by
  obtain ⟨_ | ⟨_ | _, _⟩, _⟩ := s <;> rfl
theorem quiet_classical {A : Adversary F S} (h : Paced F r A) : Quiet F r (classical F A) :=
  ⟨_, A, .ret, fun _ => rfl, h, fun _ _ _ _ _ _ _ _ _ _ => by rw [Tree.serve, last_ret]; exact nofun⟩
/-- A look at a gate value reads private tables alone. -/
theorem gate_first (t : Shell kem n) (k i j view l) : ∃ z f, t.v.peek (shelled pub t) k (.base (.gate i j view l)) = .ask (.other z) f := by
  unfold Vault.peek
  cases t.v.shown k _ with
  | none => exact ⟨_, _, rfl⟩
  | some h =>
    simp only [Option.elim, shelled]
    split_ifs
    · rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> simp only [tabled, means, secret] <;> (try split_ifs) <;> exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
theorem quiet_probing {A : Adversary F S} (h : Paced F r A) (j) : Quiet F r (probing F j A) := by
  refine ⟨_, _, _, fun _ => rfl, paced_spied h j, fun _ _ pub _ back c s _ _ _ => ?_⟩
  refine watch_layer' (last_ret ..) floor_pre fun view ⟨x, f, u, v⟩ => ?_
  obtain ⟨z, g, w⟩ := gate_first (pub := pub) s.2 c.2.2 (min c.2.1 j) (max c.2.1 j) view j
  have : Prog.ask x f = _ <$> (_ <$> (((·, s.2) <$> s.2.v.peek (shelled pub s.2) c.2.2 (.base (.gate (min c.2.1 j) (max c.2.1 j) view j))).via
    (widen _ _) >>= _) >>= _) := u.symm
  rw [w] at this
  obtain rfl : x = .other (.inl z) := by injection this
  exact v
end Graupel.Reshare.Moves.Steady.Control.Slots
namespace Graupel.Reshare.Moves.Steady.Control
open Classical Common Slots
theorem sealed : Sealed := fun _ _ _ _ _ _ _ _ _ _ _ _ j _ _ pos spread even =>
  ⟨slots_le (quiet_classical paced_raider) pos spread even, slots_le (quiet_probing paced_raider j) pos spread even⟩
theorem evenly : Evenly := fun kem f γ e b spread k m c => by
  obtain ⟨c, rfl⟩ := b.2 c
  refine le_of_eq_of_le (congrArg (fun p => odds (p <$> _)) (funext fun u => decide_eq_decide.2 ?_)) (spread k m c)
  rw [show (kem.encaps k.1 u).2 = _ from congrArg Prod.snd (e k.1 u)]
  exact b.1.eq_iff
end Graupel.Reshare.Moves.Steady.Control
