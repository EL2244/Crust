import Proof.ManyKeys
import Witness.Cost
import Witness.ManyKeys
/-! Small members of the family of Appendix G, with a search for the randomizer, WOTS+C in both modes and few-time keys
that open any two of four secrets, and variants that fall when a condition, a hypothesis or a limit is dropped. -/
open Sylvanite Classical ENNReal
noncomputable section
namespace Upgrade.ManyKeys.Small
open Scheme Key Witness

abbrev Bits (b : ℕ) := Fin (b + 1) → Bool
abbrev Ots := Bool ⊕ Unit
inductive Pos (b : ℕ)
  | link (k : Ots) (c : Fin ((b + 1) * 2)) (j : Fin 2) | leaf (k : Ots) | top
  | secret (k : Bool) (i : Fin 4) | fewLeaf (k : Bool) (i : Fin 4) | fewNode (k : Bool) (i : Fin 2) | fewRoot (k : Bool)
  deriving Fintype
inductive Tw (b : ℕ)
  | step (k : Ots) (c : Fin ((b + 1) * 2)) | ends (k : Ots) | top
  | fewLeaf (k : Bool) (i : Fin 4) | fewNode (k : Bool) (i : Fin 2) | fewRoot (k : Bool)
  deriving Fintype
variable {b : ℕ}
@[reducible] def Tw.ar : Tw b → ℕ
  | step .. | fewLeaf .. => 1
  | ends _ => (b + 1) * 2
  | _ => 2
def Tw.out : Tw b → Pos b
  | step k c => .link k c 1 | ends k => .leaf k | top => .top
  | fewLeaf k i => .fewLeaf k i | fewNode k i => .fewNode k i | fewRoot k => .fewRoot k
def child (n j : Fin 2) : Fin 4 := finProdFinEquiv (n, j)
def Tw.ins : ∀ t : Tw b, Fin t.ar → Pos b
  | step k c, _ => .link k c 0 | ends k, c => .link k c 1 | top, j => .leaf (.inl (j = 1))
  | fewLeaf k i, _ => .secret k i | fewNode k i, j => .fewLeaf k (child i j) | fewRoot k, j => .fewNode k j

abbrev Digest := Bool × Fin 4 × Fin 4
def Opened (d : Digest) (i : Fin 4) : Prop := i = d.2.1 ∨ i = d.2.2
instance (d i) : Decidable (Opened d i) := by unfold Opened; infer_instance
/-- The few-time root from two secrets and the nodes that they leave open. -/
def few (d : Digest) : Plan (Pos b) (Tw b) Tw.ar :=
  .hash (.fewRoot d.1) fun n => if ∃ j, Opened d (child n j) then
    .hash (.fewNode d.1 n) fun j => if Opened d (child n j) then
      .hash (.fewLeaf d.1 (child n j)) fun _ => .given (.secret d.1 (child n j))
    else .given (.fewLeaf d.1 (child n j)) else .given (.fewNode d.1 n)
def opens (d : Digest) : List (Pos b) := (List.finRange 2).flatMap fun n =>
  if ∃ j, Opened d (child n j) then (List.finRange 2).map fun j =>
    if Opened d (child n j) then .secret d.1 (child n j) else .fewLeaf d.1 (child n j)
  else [.fewNode d.1 n]
/-- Two chains for each bit. -/
def bitDigit (y : Bits b) (c : Fin ((b + 1) * 2)) : Fin 2 := if y c.divNat = decide (c.modNat = 0) then 1 else 0

/-- The scheme, with stateful digests in `D` and the digits `dig`. -/
@[reducible] def scheme (b : ℕ) (D : Type) [Fintype D] [Nonempty D] (dig : Bits b → Fin ((b + 1) * 2) → Fin 2) :
    Scheme (Bits b) where
  Pos := Pos b; Tw := Tw b; Ad := Pos b; Seed := Unit; KL := Bool; KF := Unit; Msg := Bool; Str := Bool
  RL := Bits b; RF := Bits b; DL := Digest; DF := D
  counters := 4; tries := 8
  seedV _ := (); seedL := (); seedF := ()
  ar := Tw.ar; out := Tw.out; ins := Tw.ins; rootL := .top; rootF := .leaf (.inr ())
  bind _ _ := .refl _
  ends := .ends; len _ := 1; link := .link; step k c _ := .step k c
  digit _ := dig
  grindL _ := True
  cap | .inl _ => 4 | .inr _ => 1
  accept | .inl _, y => y 0 = true | .inr _, _ => True
  path | .inl k => [⟨.top, if k then 1 else 0⟩] | .inr _ => []
  top | .inl _ => .top | .inr _ => .leaf (.inr ())
  signs := .fewRoot
  allowed d := d.2.1 < d.2.2
  few := few
  opens := opens
  pad d := if d.2.1.val / 2 = d.2.2.val / 2 then [default] else []
  route d := [d.1]
  inner | .secret .. | .fewLeaf .. | .fewNode .. => True | _ => False

theorem isLink {D dig} [Fintype D] [Nonempty D] {p} : (scheme b D dig).IsLink p ↔ ∃ k c j, p = .link k c j := Iff.rfl

/-- The key in which the second stateless one-time key is pruned. -/
@[reducible] def key (b : ℕ) (D : Type) [Fintype D] [Nonempty D] (limit : ℕ) : Key (Bits b) where
  toScheme := scheme b D bitDigit
  dfn
    | .link k c j => if j = 0 then .prf (.link k c j) else .hash (.step k c)
    | .leaf k => if k = .inl true then .prf (.leaf k) else .hash (.ends k)
    | .top => .hash .top
    | .secret k i => .prf (.secret k i)
    | .fewLeaf k i => .hash (.fewLeaf k i) | .fewNode k i => .hash (.fewNode k i) | .fewRoot k => .hash (.fewRoot k)
  rank | .link _ _ j => j | .leaf _ => 2 | .top => 3 | .secret .. => 0 | .fewLeaf .. => 1 | .fewNode .. => 2 | .fewRoot _ => 3
  limit := limit
  out_eq {p t} h := by
    cases p <;> simp only at h <;> (try split_ifs at h) <;> cases h <;> simp only [Tw.out]
    congr; omega
  earlier {p t} i h := by
    cases p <;> simp only at h <;> (try split_ifs at h) <;> cases h <;> simp only [Tw.ins] <;> simp_all [Fin.pos_iff_ne_zero]
  own {p p' a} h h' := by
    cases p <;> simp only at h <;> (try split_ifs at h) <;> cases h <;>
      cases p' <;> simp only at h' <;> (try split_ifs at h') <;> cases h' <;> rfl
  apart {p t} i hp h := by cases p <;> first | exact hp.elim | (cases h <;> simp [isLink, Tw.ins])
  links h := by cases h; rfl
  chains k := by simp [Tw.ar]
  start k c := ⟨_, rfl⟩
  next k c j := by obtain rfl := Subsingleton.elim j 0; exact ⟨rfl, rfl, fun _ => rfl⟩
  last _ _ := rfl
  lower k y y' _ ne := by
    obtain ⟨i, h⟩ := Function.ne_iff.1 ne
    refine ⟨finProdFinEquiv (i, if y' i then 0 else 1), ?_⟩
    have a := finProdFinEquiv.symm_apply_apply (i, if y' i then (0 : Fin 2) else 1)
    simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at a
    simp only [bitDigit, a]
    cases e : y i <;> cases e' : y' i <;> simp_all
  climbs := by
    rintro (k | k)
    · cases k <;> simp [Climbs, Node, isLink, Tw.ins, Tw.out]
    · rfl
  topF _ := rfl
  stacked d _ := ⟨rfl, rfl⟩
  nodes := by simp [Node, isLink]
  fits d _ n := by
    dsimp only; split_ifs
    · refine ⟨rfl, fun j => ?_⟩
      dsimp only; split_ifs
      exacts [⟨rfl, fun _ => ⟨rfl, trivial⟩⟩, ⟨rfl, trivial⟩]
    · exact ⟨rfl, trivial⟩
  reads d p _ := by
    simp only [opens, few, Reads, List.mem_flatMap, List.mem_finRange, true_and, isLink]
    refine ⟨exists_congr fun n => ?_, ?_⟩
    · split_ifs
      · simp only [List.mem_map, List.mem_finRange, true_and, Reads]
        exact exists_congr fun j => by split_ifs <;> simp [Reads, eq_comm]
      · simp [Reads]
    · rintro ⟨n, h⟩ ⟨_, _, _, rfl⟩
      split_ifs at h
      · obtain ⟨j, -, h⟩ := List.mem_map.1 h
        split_ifs at h
      · simp at h

variable {D : Type} [Fintype D] [Nonempty D] {limit : ℕ}
theorem usable_iff (d : Digest) : (key b D limit).Usable d ↔ d.2.1 < d.2.2 ∧ d.1 = false := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ⟨fun t c => ?_, ?_⟩⟩
  · have := (h.2 d.1 (by simp)).1
    cases e : d.1 <;> simp_all [Own, Tw.out]
  · rcases c with rfl | ⟨n, c⟩
    · rfl
    dsimp only at c; split_ifs at c
    swap; · exact c.elim
    rcases c with rfl | ⟨j, c⟩
    · rfl
    dsimp only at c; split_ifs at c
    swap; · exact c.elim
    rcases c with rfl | ⟨_, c⟩
    exacts [rfl, c.elim]
  · simp [h, Live, Own, Tw.out]
instance : Nonempty (key b D limit).Draw := ⟨fun _ => ⟨((false, 0, 1) : Digest), (usable_iff _).2 (by decide)⟩⟩

/-- The key searches for its randomizer. -/
theorem sigma_key : sigma (fun _ : Unit => key b D limit) = 2⁻¹ ^ (b + 1) := by
  have : (∃ d, (key b D limit).Usable d) ∧ ∃ d, ¬ (key b D limit).Usable d :=
    ⟨⟨((false, 0, 1) : Digest), (usable_iff _).2 (by decide)⟩, ((true, 0, 1) : Digest), by rw [usable_iff]; decide⟩
  simp [sigma, this, ENNReal.inv_pow]

/-- Before any stateless signature, no digest is covered. -/
theorem eps_key : eps (fun _ : Unit => key b D 0) ≤ 2 / (Fintype.card (Bits b) : ℝ≥0∞) := by
  refine ex_le_of_le _ fun x _ => max_le le_rfl (iSup_le fun u => ?_)
  rw [exposure, pr_eq_zero fun (d : Digest) _ c => ?_, zero_add, ← one_div]
  · exact ENNReal.div_le_div_right one_le_two _
  have : .secret d.1 d.2.1 ∈ opens (b := b) d := by
    obtain ⟨⟨n, j⟩, e⟩ := finProdFinEquiv.surjective (β := Fin (2 * 2)) d.2.1
    have o : Opened d (child n j) := .inl e
    refine List.mem_flatMap.2 ⟨n, List.mem_finRange _, ?_⟩
    rw [ite_eq_left ⟨j, o⟩]
    exact List.mem_map.2 ⟨j, List.mem_finRange _, by rw [ite_eq_left o]; exact congrArg _ e⟩
  have inv : ∀ {K : Key (Bits b)} {B p}, Follows (K := K) B p → B p ∨ (∃ v, K.dfn p = .const v) ∨ ∃ t, K.dfn p = .hash t :=
    fun h => by cases h <;> aesop
  rcases inv (c.2 _ this) with (h | ⟨j, _⟩) | ⟨_, h⟩ | ⟨_, h⟩
  exacts [h.2 trivial, j.elim0, (nomatch h), (nomatch h)]

theorem grind_one (w : (key b D limit).World) (x) : grind w (.inr ()) x = some (some 0, w.H (.ctr (.inr ()) x 0)) := by
  simp [grind, Grinds, List.finRange_succ]
theorem live : (key b D limit).Live (.inr ()) := ⟨rfl, by simp⟩

/-- Asks for a signature on one message and hands it in for the other. -/
def swapper (σ₀ : (key b D limit).Sig) : Attacker fun _ : Unit => key b D limit :=
  .query ⟨(), .signF () false⟩ fun a => .pure ⟨(), true, a.getD σ₀⟩

/-- The stateful digest must be long: with one digest, an attacker wins without a query. -/
theorem short_digest_falls (σ₀ : (key b Unit limit).Sig) : (swapper σ₀).Cost cost 0 ∧ Pr (game (swapper σ₀)) Wins = 1 := by
  refine ⟨.query _ _ 0 fun _ => .pure _ _, Witness.pr_one fun ⟨⟨f, ok⟩, t⟩ h => ?_⟩
  obtain ⟨w, s, a, e, c⟩ := mem_game h
  rw [swapper, runs_query, runs_pure] at a
  obtain ⟨rfl, rfl⟩ := a
  obtain ⟨σ, g⟩ : ∃ σ, signF (w ()) () false = some σ := ⟨_, by unfold signF signLayer; dsimp only; rw [grind_one]; rfl⟩
  have g' : answer (w ()) [] (.signF () false) = some σ := (ite_eq_left ⟨live, by simp [Used]⟩).trans g
  refine ⟨e.trans ?_, fun ⟨x, hx, d⟩ => by simpa [reply, d, Sigma.ext_iff] using c x hx, ?_⟩
  · simp only [reply, g', Option.getD_some]
    have v := verify_signF (w ()) live g
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 g
    exact v
  · rintro (⟨_, j⟩ | ⟨_, j⟩) <;> simpa [reply, Sigma.ext_iff] using c _ j

/-- Signs with the secret seed. -/
def steal (z : Bits b) : Comp (key b D limit).In (key b D limit).toScheme.Out (key b D limit).Sig := do
  let d ← Comp.ask (R := (key b D limit).toScheme.Out) (.hashF default () true)
  let y ← Comp.ask (R := (key b D limit).toScheme.Out) (.ctr (.inr ()) (.inr d) 0)
  let x ← each fun c => do
    let v ← Comp.ask (R := (key b D limit).toScheme.Out) (.prf z (.link (.inr ()) c 0))
    if bitDigit y c = 0 then pure v else Comp.ask (R := (key b D limit).toScheme.Out) (.hash (.step (.inr ()) c) fun _ => v)
  pure (.stateful () default (some 0, List.ofFn x))
def thief : Attacker fun _ : Unit => key b D limit :=
  .query ⟨(), .demand⟩ fun z => do
    let σ ← (steal (z ())).subst fun i => Comp.ask (R := Answer fun _ : Unit => key b D limit) ⟨(), .query i⟩
    pure ⟨(), true, σ⟩

theorem cost_each {Q R α w k} : ∀ {n} {f : Fin n → Comp Q R α}, (∀ i, (f i).Cost w k) → (each f).Cost w (n * k)
  | 0, _, _ => .pure _ _
  | n + 1, _, h => (h 0).bind' (m := n * k) (fun _ => (cost_each fun i => h i.succ).bind (m := 0) fun _ => .pure _ _) (by ring_nf; rfl)

/-- Without the rule on demands, a few queries win. -/
theorem thief_passes : (thief (b := b) (D := D) (limit := limit)).Cost cost (4 * b + 6) ∧
    Pr (game (thief (b := b) (D := D) (limit := limit)))
      (fun o => o.1.2 = true ∧ ¬ Issued (o.2 o.1.1.1) o.1.1.2.1 o.1.1.2.2) = 1 := by
  refine ⟨.query' (n := 4 * b + 6) (fun z => Comp.Cost.bind (m := 0)
    (Comp.Cost.subst (w := fun _ => 1) (fun i => Comp.Cost.ask (w := cost) _) ?_) fun _ => .pure _ _) (zero_add _).le,
    Witness.pr_one fun ⟨⟨f, ok⟩, t⟩ h => ?_⟩
  · show Comp.Cost _ _ (4 * b + 6)
    refine (Comp.Cost.ask _).bind' (m := 1 + (b + 1) * 2 * 2) (fun d => (Comp.Cost.ask _).bind fun y =>
      Comp.Cost.bind (m := 0) (cost_each (k := 2) fun c => (Comp.Cost.ask _).bind (m := 1) fun v => ?_) fun _ => .pure _ _)
      (by omega)
    split_ifs
    exacts [.pure _ _, .ask _]
  obtain ⟨w, s, a, e, c⟩ := mem_game h
  rw [thief, runs_query] at a
  obtain ⟨⟨σ, s'⟩, a', k⟩ := runs_bind.1 a
  clear a
  obtain ⟨rfl, rfl⟩ := runs_pure.1 k
  obtain ⟨d, l, e', g⟩ := runs_queries w () _ _ _ a'
  let y := (w ()).H (.ctr (.inr ()) (.inr ((w ()).H (.hashF default () true))) 0)
  have r : Ret (w ()).H (steal ((w ()).seed ())) (.stateful () default (some 0, List.ofFn fun c =>
      val (w ()) (.link (.inr ()) c (bitDigit y c)))) := by
    refine (Ret.ask _ _).bind ((Ret.ask _ _).bind ((ret_each fun c => (Ret.ask _ _).bind ?_).bind rfl))
    have z := val_prf (w ()) (p := .link (.inr ()) c 0) rfl
    split_ifs with h
    · rw [show bitDigit y c = 0 from h, z]; rfl
    · rw [show bitDigit y c = 1 from Fin.eq_one_of_ne_zero _ h, val_hash (w ()) (p := .link (.inr ()) c 1) rfl]
      exact (congrArg (fun v => Ret (w ()).H _ ((w ()).H (.hash (.step (.inr ()) c) fun _ => v))) z).mpr (Ret.ask _ _)
  obtain rfl : σ = _ := (PMF.mem_support_pure_iff _ _).1 (r ▸ d)
  refine ⟨e.trans ?_, ?_⟩
  · refine @decide_eq_true _ (_) (layerP_sign (w ()) live ?_)
    rw [signLayer, grind_one, Option.map_some, order, List.map_append, List.map_ofFn]
    exact congrArg some (Prod.ext rfl (List.append_nil _))
  · have only : ∀ x ∈ t (), x.1 = .demand ∨ x.1 = .pub ∨ ∃ i, x.1 = .query i := fun x hx => (c x hx).elim (fun j => by
      exact (List.mem_append.1 (e' ▸ j :)).elim (fun j => .inr (.inr (g x j))) fun j => .inl (by
        obtain rfl : x = ⟨.demand, _⟩ := List.mem_singleton.1 (by simpa only [reply, Function.update_self] using j)
        rfl)) .inr
    rintro (⟨_, j⟩ | ⟨_, j⟩) <;> simpa using only _ j

/-- Without the order on digits (condition 3), a signature fits every message. -/
theorem flat_digits_fall (H pk m m' r l) :
    verifyP (S := scheme b D fun _ _ => 0) H pk m (.stateful () r l) = verifyP H pk m' (.stateful () r l) := by
  obtain ⟨_ | c, x⟩ := l
  · simp [verifyP, layerP, digitsP, Grinds]
  · simp only [verifyP, layerP, digitsP, Grinds, ite_true, true_and]
    by_cases h : c.val < 1 <;> simp only [h, ite_true, ite_false]
    all_goals rfl

/-- After one stateless signature, its own digest is covered. -/
theorem eps_one (h : 0 < limit) : 32⁻¹ ≤ eps (fun _ : Unit => key b D limit) := by
  refine (ex_const (uniform (∀ _ : Unit, (key b D limit).Draw)) _).ge.trans (ex_le _ fun x => le_max_of_le_right ?_)
  refine le_iSup_of_le () (le_add_right ?_)
  refine le_trans ?_ (Privacy.Pr_mono _ (E := (· = (x () ⟨0, h⟩).1)) fun d _ e =>
    ⟨e ▸ (x () ⟨0, h⟩).2, fun p m => .base (.inr ⟨⟨0, h⟩, e ▸ m⟩)⟩)
  rw [Privacy.Pr_eq_tsum, tsum_eq_single (x () ⟨0, h⟩).1] <;> simp +contextual

/-- Asks for a stateless signature on one message and hands it in for the other. -/
def borrower (σ₀ : (key b D limit).Sig) : Attacker fun _ : Unit => key b D limit :=
  .query ⟨(), .signL false⟩ fun a => .pure ⟨(), true, a.1.getD σ₀⟩

private theorem val_congr {V} {K : Key V} {w w' : K.World} (s : w'.seed = w.seed)
    (h : ∀ t x, w'.H (.hash t x) = w.H (.hash t x)) (h' : ∀ z a, w'.H (.prf z a) = w.H (.prf z a)) (p) :
    val w' p = val w p := by
  induction p using (measure K.rank).wf.induction with | _ p ih => ?_
  cases e : K.dfn p with
  | const v => rw [val_const _ e, val_const _ e]
  | prf a => rw [val_prf _ e, val_prf _ e, s, h']
  | hash t => rw [val_hash _ e, val_hash _ e, h]; congr 2; exact funext fun i => ih _ (K.earlier i e)

/-- An event whose images under finitely many injections cover everything is not rare. -/
private theorem pr_cover {Ω G : Type} [Finite Ω] [Nonempty Ω] [Fintype G] (T : G → Ω → Ω) (inj : ∀ g, (T g).Injective)
    {E : Ω → Prop} (h : ∀ ω, ∃ g, E (T g ω)) : 1 ≤ Fintype.card G * Pr (uniform Ω) E := by
  calc 1 = Ex (uniform Ω) fun _ => 1 := (ex_const _ _).symm
    _ ≤ Ex (uniform Ω) fun ω => ∑' g, if E (T g ω) then 1 else 0 := ex_le _ fun ω => by
      obtain ⟨g, e⟩ := h ω
      exact le_trans (by simp [e]) (ENNReal.le_tsum g)
    _ = _ := by
      rw [ex_tsum, pr_eq_ex]
      simp only [fun g => ex_inj (inj g) fun ω => if E ω then 1 else 0]
      simp

private def good : Digest := (false, 0, 1)
/-- Exchanges two answers of the stateless message hash for each message, and of each bit of the counter hash. -/
private def turn (g : Digest × Digest × Bool) (w : (key b D limit).World) : (key b D limit).World :=
  ⟨w.seed, fun
    | .hashL r m => Equiv.swap (if m then g.2.1 else g.1) good (w.H (.hashL r m))
    | .ctr k x c => fun j => Equiv.swap g.2.2 true (w.H (.ctr k x c) j)
    | .hash t x => w.H (.hash t x) | .prf s a => w.H (.prf s a) | .prfL s m j => w.H (.prfL s m j)
    | .prfF s p m => w.H (.prfF s p m) | .hashF r p m => w.H (.hashF r p m)⟩

/-- The first randomizer gives both messages one usable digest, and the first counter is accepted. -/
private def Lucky (w : (key b D limit).World) : Prop :=
  (∀ m, digestL w m (w.H (.prfL (w.seed ()) false 0)) = good) ∧
    w.H (.ctr (.inl false) (.inl (val w (.fewRoot false))) 0) 0 = true

/-- The limit on signatures is needed: one stateless signature lets an attacker win without a query, with a probability
that does not fall with the length of the hashes. -/
theorem one_request_wins (h : 0 < limit) (σ₀ : (key b D limit).Sig) :
    (borrower σ₀).Cost cost 0 ∧ 2⁻¹ ^ 11 ≤ Pr (game (borrower σ₀)) Wins := by
  refine ⟨.query _ _ 0 fun _ => .pure _ _, ?_⟩
  have one := pr_cover (Ω := Unit → (key b D limit).World) (fun g w u => turn g (w u)) (E := fun w => Lucky (w ()))
    (fun g => Function.Involutive.injective fun w => funext fun u => congrArg (World.mk _) (funext fun i => by
      cases i <;> simp [turn])) fun w =>
    ⟨(digestL (w ()) false ((w ()).H (.prfL ((w ()).seed ()) false 0)),
      digestL (w ()) true ((w ()).H (.prfL ((w ()).seed ()) false 0)),
      (w ()).H (.ctr (.inl false) (.inl (val (w ()) (.fewRoot false))) 0) 0), fun m => by
        cases m <;> exact Equiv.swap_apply_left _ _, by
        beta_reduce
        rw [val_congr (w' := turn _ (w ())) (w := w ()) rfl (fun _ _ => rfl) fun _ _ => rfl]
        exact Equiv.swap_apply_left (α := Bool) _ _⟩
  have two : Pr (uniform (Unit → (key b D limit).World)) (fun w => Lucky (w ())) ≤ Pr (game (borrower σ₀)) Wins := by
    rw [game, pr_bind_ex, pr_eq_ex]
    refine ex_le _ fun w => ?_
    split_ifs with l
    swap; · exact zero_le
    refine (Witness.pr_one fun ⟨⟨f, ok⟩, t⟩ m => ?_).ge
    obtain ⟨s, a, e, c⟩ := mem_play (w := w) m
    rw [borrower, runs_query, runs_pure] at a
    obtain ⟨rfl, rfl⟩ := a
    have u : (key b D limit).Usable good := (usable_iff _).2 (by decide)
    have r : search (w ()) false = some ((w ()).H (.prfL ((w ()).seed ()) false 0)) := by
      rw [search, List.ofFn_succ]
      exact List.find?_cons_of_pos (decide_eq_true (l.1 false ▸ u))
    obtain ⟨σ, g⟩ : ∃ σ, finishL (w ()) ((w ()).H (.prfL ((w ()).seed ()) false 0)) good = some σ := by
      have := l.2
      simp [finishL, good, signLayer, grind, Grinds, List.finRange_succ, this]
    have g' : answer (w ()) [] (.signL false) = (some σ, false) := by
      simp only [answer, count, List.countP_nil, h, ite_true, r, l.1, g]
    refine ⟨e.trans ?_, fun ⟨x, hx, d⟩ => by simpa [reply, d, Sigma.ext_iff] using c x hx, ?_⟩
    · simp only [reply, g', Option.getD_some]
      exact verify_finishL (w ()) (l.1 true ▸ u) ((l.1 true).symm ▸ g)
    · rintro (⟨_, j⟩ | ⟨_, j⟩) <;> simpa [reply, Sigma.ext_iff] using c _ j
  refine le_trans ?_ two
  rw [← ENNReal.inv_pow, ← one_div]
  exact ENNReal.div_le_of_le_mul' (by norm_num at one ⊢; exact one)

private theorem verify_cost (pk m σ) : (verify (S := (key b D limit).toScheme) pk m σ).QBound (2 * b + 13) := by
  cases σ with
  | stateless r o ls =>
    refine (Comp.Cost.ask (w := fun _ => 1) _).bind' (m := 2 * b + 12)
      (fun d => Comp.Cost.bind (m := 0) ?_ fun _ => .pure _ _) (by omega)
    split_ifs
    swap; · exact .pure _ _
    refine (cost_obind (cost_root ..) fun y => cost_layers (a := 2 * b + 5) (fun k x l => ?_) ..).mono
      (show _ ≤ 2 * b + 12 from ?_)
    · exact (cost_layer (S := (key b D limit).toScheme) _ x l fun _ _ => rfl).mono (by simp [Tw.ar]; omega)
    · simp only [few, size, Tw.ar, Fin.sum_univ_two, apply_ite size, Finset.sum_const_zero, List.length_singleton]
      split_ifs <;> omega
  | stateful p r l =>
    refine (Comp.Cost.ask (w := fun _ => 1) _).bind' (m := 2 * b + 12)
      (fun d => Comp.Cost.bind (m := 0) ?_ fun _ => .pure _ _) (by omega)
    exact (cost_layer _ _ l fun _ _ => rfl).mono (by simp [Tw.ar]; omega)

/-- With the limit 0 and long stateful digests, the probability of winning falls with the length of the hashes. -/
theorem no_request_holds (A : Attacker fun _ : Unit => key b (Bits b) 0) (q : ℕ) (c : A.Cost cost q) :
    Pr (game A) Wins ≤ (q + (2 * b + 13) : ℕ) * (3 * 2⁻¹ ^ (b + 1)) := by
  replace c : (play A).Cost cost (q + (2 * b + 13)) := c.bind fun f => (Comp.Cost.ask (w := cost) _).bind'
    (fun _ => Comp.Cost.bind (m := 0) (Comp.Cost.subst (w := fun _ => 1) (fun _ => Comp.Cost.ask (w := cost) _)
      (verify_cost ..)) fun _ => .pure _ _) (zero_add _).le
  have none : ∀ {α} w (c : Comp _ (Answer fun _ : Unit => key b (Bits b) 0) α) s, ∀ o ∈ (runs w c s).support,
      ¬ Abandoned (s ()) → ¬ Abandoned (o.2 ()) := fun w c => by
    induction c with
    | pure a => intro s _ h; rw [runs_pure.1 h]; exact id
    | sample p k ih => intro s o h; obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact ih b s o h
    | query i k ih =>
      intro s o h n
      refine ih _ _ o (runs_query i k ▸ h) fun ⟨m, σ, e⟩ => ?_
      obtain ⟨⟨⟩, i⟩ := i
      simp only [reply, Function.update_self, List.mem_cons] at e
      rcases e with e | e
      · obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
        simpa [answer] using congrArg Prod.snd (eq_of_heq e)
      · exact n ⟨m, σ, e⟩
  refine (many_keys A _ (fun _ => ⟨le_rfl, le_rfl⟩) c).trans ?_
  rw [pr_eq_zero (E := Abandons) fun o m ⟨_, a⟩ =>
    let ⟨w, _, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m; none w _ _ o m (by simp [Abandoned]) a, add_zero, sigma_key]
  refine mul_le_mul_right ((add_le_add_right eps_key _).trans_eq ?_) _
  simp [div_eq_mul_inv, ENNReal.inv_pow]; ring
end Small

/-- A value that the verifier takes and does not read (against condition 5) can be changed. -/
theorem unread_falls {V : Type} [Inhabited V] {S : Scheme V} (H : ∀ i, S.Out i) {pl : S.P} {ord p x} (pad v v')
    (n : ¬ S.Reads p pl) (h : p ∉ ord) (l : ord.length = x.length) :
    Scheme.rootP H pl (ord ++ [p]) pad (x ++ v :: pad) = Scheme.rootP H pl (ord ++ [p]) pad (x ++ v' :: pad) := by
  have at' : ∀ v, Scheme.place (ord ++ [p]) (x ++ v :: pad) p = v := fun v => by
    have : (ord.zip x).lookup p = none := List.lookup_eq_none_iff.2 fun e he => by
      simpa using fun k : p = e.1 => h (k ▸ (List.of_mem_zip he).1)
    simp [Scheme.place, List.zip_append l, List.lookup_append, this]
  have off : ∀ q ≠ p, Scheme.place (ord ++ [p]) (x ++ v :: pad) q = Scheme.place (ord ++ [p]) (x ++ v' :: pad) q := fun q k => by
    simp [Scheme.place, List.zip_append l, List.lookup_append, List.lookup_cons, beq_eq_false_iff_ne.2 k]
  have ev : ∀ pl : S.P, ¬ S.Reads p pl → Scheme.evalP H (Scheme.place (ord ++ [p]) (x ++ v :: pad)) pl =
      Scheme.evalP H (Scheme.place (ord ++ [p]) (x ++ v' :: pad)) pl := fun pl => by
    induction pl with
    | given q => exact fun n => off q (Ne.symm n)
    | hash t k ih => exact fun n => congrArg (fun x => H (.hash t x)) (funext fun i => ih i fun r => n ⟨i, r⟩)
  simp only [Scheme.rootP, ev pl n, List.map_append, List.map_singleton, at', List.append_assoc, List.singleton_append,
    List.map_congr_left fun q hq => off q (by rintro rfl; exact h hq), List.append_left_inj]

/-- At its limit a key refuses stateless requests, a request counts whether or not it was answered, and a one-time key
that was asked once refuses. -/
theorem requests_refused {V : Type} {K : Key V} (w : K.World) (s : K.Past) :
    (∀ m, K.limit ≤ Key.count s → Key.answer w s (.signL m) = (none, false)) ∧
    (∀ m a, Key.count (⟨.signL m, a⟩ :: s) = Key.count s + 1) ∧
    ∀ p m m' a, ⟨.signF p m, a⟩ ∈ s → Key.answer w s (.signF p m') = none :=
  ⟨fun _ h => ite_eq_right (Nat.not_lt.2 h), fun _ _ => by simp [Key.count],
    fun _ m _ _ e => ite_eq_right fun h => h.2 ⟨_, e, m, rfl⟩⟩

/-- SHRINCS's digits leave room for `reuse_forges`: a third accepted string lies above the lower of two others in each place. -/
theorem reuse_digits {n tree} (p) : ∃ y₁ y₂ y, y ≠ y₁ ∧ y ≠ y₂ ∧
    (∀ z ∈ [y₁, y₂, y], (Shrincs.shrincs n tree).accept (.inr p) z) ∧ ∀ j,
    (Shrincs.shrincs n tree).digit (.inr p) y₁ j ≤ (Shrincs.shrincs n tree).digit (.inr p) y j ∨
      (Shrincs.shrincs n tree).digit (.inr p) y₂ j ≤ (Shrincs.shrincs n tree).digit (.inr p) y j := by
  refine ⟨⟨0x78787878787878787878787878787878, by norm_num⟩, ⟨0x87878787878787878787878787878787, by norm_num⟩,
    ⟨0x77887788778877887788778877887788, by norm_num⟩, by simp, by simp, ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨show Shrincs.digitSum _ = 240 by decide, show Shrincs.digitSum _ = 240 by decide,
      show Shrincs.digitSum _ = 240 by decide⟩
  · show ∀ j : Fin 32, Shrincs.fin 16 (Shrincs.base2b _ 128 4 j) ≤ Shrincs.fin 16 (Shrincs.base2b _ 128 4 j) ∨
      Shrincs.fin 16 (Shrincs.base2b _ 128 4 j) ≤ Shrincs.fin 16 (Shrincs.base2b _ 128 4 j)
    decide
end Upgrade.ManyKeys
