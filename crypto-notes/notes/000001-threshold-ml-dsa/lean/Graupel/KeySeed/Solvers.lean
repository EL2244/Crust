import Graupel.KeySeed.Quantum
import Graupel.Proof.Release.Solvers
open Common.Hop Graupel.Lock Graupel.Proof Graupel.Proof.Sign Graupel.Solver Graupel.Reductions
/-! # The seeded key: quantum programs for the reductions -/
noncomputable section
namespace Graupel.KeySeed
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends onBelow)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Solver (oracles messages own_messages Lifts)
open Graupel.Solver (shaped_profile Counted)
theorem probe_mass {I Q α : Type} {R : Q → Type} {a : α} : Quantum.mass (probe I R a).start = 1 := by
  show ∑ z : (Fin 1 → Key) × (Fin 1 → Key × Digest) × Unit, ‖(if z.2.1 = 0 then 1 / 2 ^ 128 else 0 : ℂ)‖ ^ 2 = 1
  have e (z : (Fin 1 → Key × Digest)) : ‖(if z = 0 then 1 / 2 ^ 128 else 0 : ℂ)‖ ^ 2 = if z = 0 then 1 / 2 ^ 256 else 0 := by
    split_ifs <;> norm_num
  simp only [Fintype.sum_prod_type, e, Fintype.sum_unique, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num
theorem each_zero {Q β : Type} {R : Q → Type} {c : Q → Bool} : ∀ n (p : Fin n → Prog Q R β), (∀ j, Law.Calls c (p j) 0) → Law.Calls c (each n p) 0
  | 0, _, _ => trivial
  | n + 1, _, w => zero_bind (w 0) fun _ => zero_bind (each_zero n _ fun j => w j.succ) fun _ => trivial
theorem layer_zero {Q α : Type} {R : Q → Type} {c : Q → Bool} {S : Quantum.Regs} (l) (r : S.X → Prog Q R S.V) (a : α) (ψ)
    (w : ∀ x, Law.Calls c (r x) 0) : Law.Calls c ((Quantum.Tree.layer l r (.ret a)).shadow ψ) 0 :=
  zero_bind (Law.calls_map.2 (each_zero _ _ fun _ => w _)) fun _ => trivial
theorem sends_zero {I Q α : Type} {R : Q → Type} {c : Q → Bool} (B : Quantum.Attacker I Q R α) (l r a) (e : ∀ i, B.tree i = .layer l r (.ret a))
    (w : ∀ x, Law.Calls c (r x) 0) (i) : Law.Calls c (B.shadow i) 0 := by
  unfold Quantum.Attacker.shadow; rw [e]; exact layer_zero l r a _ w
theorem seed_silent {Q : Type} {R : Q → Type} (c : Q → Bool) (ξ : Key) :
    Law.Calls (Sum.elim c fun _ => false) (call (R := Two R Expand.Ans) (Sum.inr (Expand.seed ξ))) 0 := ⟨le_rfl, fun _ => trivial⟩
attribute [local irreducible] Law.Calls in
theorem probe_silent {I Q α : Type} {R : Q → Type} (o : Q → Bool) (a : α) (i) :
    Law.Calls (Sum.elim (!o ·) fun _ => false) ((probe I R a).shadow i) 0 :=
  sends_zero (probe I R a) univ (fun ξ : Key => call (Sum.inr (Expand.seed ξ))) a (by intro _; rfl) (seed_silent _) i
attribute [local irreducible] Law.Calls in
theorem quantumMet : QuantumMet := by
  refine ⟨fun _ _ _ _ M x s u => ?_, fun _ F T N C => ⟨fun x s u => ?_, fun x s u => ?_⟩, fun I Q α R o i a =>
    ⟨⟨probe_mass, fun _ => ⟨fun ξ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_fin 1).le, le_rfl, trivial⟩⟩,
    fun h => absurd (h.2 i).2.1 (show ¬ #(univ : Finset (Fin 1)) ≤ 0 by decide), fun h => absurd ((h.2 i).1 (0 : Key)).2.1 (by decide),
    probe_silent o a i⟩⟩
  all_goals
    rcases x with z | _ | _ | _ <;> cases u
    exact ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩

/-! ## The layer with finite answers -/
section
variable {I Q α I' Q' α' I'' Q'' α'' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V' : Z' → Type}
theorem up_dist (z : Expand) : (Box.dist z).map (Box.up z) = z.dist := by
  cases z
  · exact PMF.map_id _
  · refine ext_mean fun g => ?_
    show mean (PMF.map _ (unif (_ × _))) g = mean (PMF.bind (PMF.map _ _) fun a => PMF.bind (PMF.map _ _) fun b => PMF.pure (a, b)) g
    simp only [mean_map, mean_bind, mean_pure, mean_unif_prod]
    rfl
theorem walk (p : Prog (Q ⊕ Expand) (Two R Expand.Ans) α) (T : (z : Expand) → Option (Box z)) :
    Alike (Prod.fst <$> ((p.serve (privately I α R).host ()).bind fun r => .ret r.1).serve (keeps Box.dist) T)
      (Prod.fst <$> p.serve (keeps Expand.dist) fun z => (T z).map (Box.up z)) := by
  induction p generalizing T with
  | ret a => exact .refl _
  | draw l k ih => exact Alike.draw l fun b _ => ih b T
  | ask x k ih =>
    rcases x with x | z
    · exact .ask x fun r => ih r T
    · show Alike (Prod.fst <$> (keeps Box.dist (.inr z) T).bind fun r =>
          (((k (Box.up z r.1)).serve (privately I α R).host ()).bind fun r => .ret r.1).serve (keeps Box.dist) r.2)
        (Prod.fst <$> (keeps Expand.dist (.inr z) fun z => (T z).map (Box.up z)).bind fun r => (k r.1).serve (keeps Expand.dist) r.2)
      unfold keeps
      cases h : T z with
      | some v => simp only [h, Option.map_some]; exact ih _ T
      | none =>
        simp only [h, Option.map_none]
        rw [← up_dist z]
        refine Alike.map (Box.dist z) (Box.up z) fun v _ => ?_
        have e : (fun y => (update T z (some v) y).map (Box.up y)) = update (fun y => (T y).map (Box.up y)) z (some (Box.up z v)) := by
          funext y; by_cases w : y = z
          · subst w; simp
          · simp [update_of_ne w]
        have := ih (Box.up z v) (update T z (some v))
        rw [e] at this
        exact this
theorem privately_run (A : Searcher R I α) (i : I) : Alike ((privately I α R).run A i) (unseeded A i) := walk (A i) fun _ => none
theorem run_alike (L : Layer I R α I' R' α') {A A' : I → Prog Q R α} (h : ∀ i, Alike (A i) (A' i)) (i) : Alike (L.run A i) (L.run A' i) :=
  Alike.fmap (Alike.serve_left (Alike.bind_right (L.first i) fun y : I × L.σ =>
    Alike.bind_left (Alike.serve_left (h y.1) L.host y.2) fun r => L.last r.1 r.2) (keeps L.ν) fun _ => none) Prod.fst
/-- A layer below keeps this likeness. -/
theorem below {L : Layer I R α I' R' α'} {A P} (h : ∀ i, Alike (L.run A i) (P i)) (L' : Layer I' R' α' I'' R'' α'') (i) :
    Alike ((L.comp L').run A i) (L'.run P i) := by
  rw [composes]; exact run_alike L' h i
theorem pr_alike (W : Env Q R) {p p' : Prog Q R Prop} (h : Alike p p') : W.Pr p = W.Pr p' := by
  simp only [Env.Pr, Env.law, h.lawWith_eq]
theorem lattices_alike {B B' : Ladder.KeyOnly .rom} (h : ∀ k, Alike (B k) (B' k)) : advLattices B = advLattices B' :=
  congrArg₂ (· + ·) (congrArg₂ (· - ·)
    (pr_alike _ (Alike.bind_right _ fun _ => Alike.bind_right _ fun _ => Alike.bind_left (h _) _))
    (pr_alike _ (Alike.bind_right _ fun _ => Alike.bind_right _ fun _ => Alike.bind_left (h _) _)))
    (pr_alike _ (Alike.bind_right _ fun _ => Alike.bind_right _ fun _ => Alike.bind_left (Alike.bind_left (h _) _) _))
theorem lwe_alike {D D' : Generator.Blocks.Teller} (h : Alike D D') : advLwe D = advLwe D' := by
  have e (r) : Alike (Generator.Blocks.toLwe r D) (Generator.Blocks.toLwe r D') := by
    rw [← Standard.layers.2 r D, ← Standard.layers.2 r D']
    exact Alike.fmap (run_alike _ (fun _ => h) _) _
  unfold advLwe Generator.lweRamp
  simp only [fun r W => pr_alike W (e r)]
theorem renamed {P P' P'' : I → Prog Q R α} (h : ∀ i, Alike (P i) (P' i)) (e : P'' = P') (i) : Alike (P i) (P'' i) := e ▸ h i
theorem profile (o : Q → Bool) : (privately I α R).Profile (Sum.elim o fun _ => true) o (max · 1) := by
  rintro (x | z) s u
  exacts [⟨call (Sum.inl x), rfl, fun k => ⟨u, le_max_left .., fun _ => trivial⟩⟩,
    ⟨Box.up z <$> call (Sum.inr z), rfl, fun k => ⟨le_max_right .., fun _ => trivial⟩⟩]

/-! ## Codes -/
theorem Coded.of_card {o : Q → Bool} (n : ℕ) (h : ∀ x, o x → Finite (R x) ∧ Nat.card (R x) ≤ n) : Coded R o := by
  have e (x) (u : o x) : Nonempty (R x ↪ Fin (n + 1)) := by
    have := (h x u).1
    have := Fintype.ofFinite (R x)
    exact Function.Embedding.nonempty_of_card_le (by rw [← Nat.card_eq_fintype_card, Fintype.card_fin]; exact (h x u).2.trans n.le_succ)
  exact ⟨n, fun x v => if u : o x then (e x u).some v else 0, fun x u a b w => (e x u).some.injective
    (((dif_pos u).symm.trans w).trans (dif_pos u))⟩
theorem Coded.card {o : Q → Bool} (h : Coded R o) : ∃ n, ∀ x, o x → Finite (R x) ∧ Nat.card (R x) ≤ n :=
  let ⟨n, _, inj⟩ := h
  ⟨n + 1, fun x u => ⟨.of_injective _ (inj x u), (Nat.card_le_card_of_injective _ (inj x u)).trans_eq (Nat.card_zmod _)⟩⟩
theorem Coded.two {o : Q → Bool} {o' : Q' → Bool} (a : Coded R o) (b : Coded R' o') : Coded (Two R R') (Sum.elim o o') :=
  let ⟨n, a⟩ := a.card; let ⟨m, b⟩ := b.card
  .of_card (max n m) fun | .inl x, u => ⟨(a x u).1, le_max_of_le_left (a x u).2⟩ | .inr x, u => ⟨(b x u).1, le_max_of_le_right (b x u).2⟩
theorem Coded.none : Coded R fun _ => false := ⟨0, fun _ _ => 0, nofun⟩
/-- All answers have a code. -/
abbrev Small (V : Z → Type) : Prop := Coded V fun _ => true
theorem Small.two (a : Small V) (b : Small V') : Small (Two V V') := by
  convert Coded.two a b using 2 with z
  cases z <;> rfl
theorem Small.among (l : List Type) (fin : ∀ β ∈ l, Finite β) (h : ∀ z, V z ∈ l) : Small V :=
  .of_card (l.map Nat.card).sum fun z _ => ⟨fin _ (h z), List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (h z))⟩
theorem Small.const (β : Type) [fin : Finite β] : Small fun _ : Z => β := .of_card (Nat.card β) fun _ _ => ⟨fin, le_rfl⟩
theorem Small.comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} (a : Small L.V) (b : Small L'.V) : Small (L.comp L').V := a.two b
theorem small_box : Small Box := .among [Key × Digest, Vec 5 (Fin 9) × Vec 6 (Fin 9)]
  (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, nofun⟩ <;> infer_instance) (by rintro (_ | _) <;> simp only [List.mem_cons, true_or, or_true])
end
theorem small_oracle : Small Oracle.Ans :=
  .among [Out, Mat, rowsSk.R, rowsOk.R, Digest × Digest, Digest, Seed, Streams, Digest × Rounded, Opener, LockMatrix, ResponseShare]
    (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> infer_instance)
    fun z => by cases z <;> simp only [List.mem_cons, true_or, or_true]
theorem small_prf : Small PrfCall.Ans :=
  .among [Vec 6 Fq, ValueShare, LockShare, ResponseShare, Key, Opener, Fin (5 * 256) → NoiseBytes, Fin (6 * 256) → NoiseBytes,
      Fin 1 → NoiseBytes, LockPlace → NoiseBytes]
    (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> infer_instance)
    fun ⟨_, x⟩ => by
      rcases x with ⟨_, _, m, _⟩ | _ | ⟨_, _, u, _⟩
      · cases m <;> simp only [List.mem_cons, true_or, or_true]
      · simp only [List.mem_cons, true_or, or_true]
      · cases u <;> simp only [List.mem_cons, true_or, or_true]
theorem small_fixed : Small (Sign.Fixed.Ans engine.toEngine) := .among [Mat, engine.toEngine.main.R, engine.toEngine.sub.R]
  (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, nofun⟩ <;> infer_instance)
  fun z => by cases z <;> simp only [List.mem_cons, true_or, or_true]
theorem small_label : Small Sign.Label.Ans := .among [Dig, Seed, Streams]
  (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, nofun⟩ <;> infer_instance)
  fun z => by cases z <;> simp only [List.mem_cons, true_or, or_true]
theorem small_base : Small Sign.Base.Ans := .among [Out, Fine]
  (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, nofun⟩ <;> infer_instance)
  fun z => by cases z <;> simp only [List.mem_cons, true_or, or_true]
theorem small_inner : Small Sign.Inner.Ans := small_base.two (.const LockMatrix)
theorem small_nothing : Small Nothing := .of_card 0 fun x _ => x.elim
theorem further {I Q α : Type} {R : Q → Type} {f : Layer I R α _ _ _} {g : Layer I R α _ _ _} {f' : Layer I (Two R Expand.Ans) α _ _ _}
    {g' : Layer I (Two R Expand.Ans) α _ _ _} {A : Searcher R I α} (u : ∀ k, Common.Alike (f'.run A k) (f.run (unseeded A) k))
    (v : Common.Alike (g'.run A ()) (g.run (unseeded A) ())) (sf : Small f'.V) (sg : Small g'.V) : Further f g f' g' A :=
  ⟨(lattices_alike u).symm, (lwe_alike v).symm, Coded.two (Small.const Out) (sf.comp small_nothing),
    Coded.two (Small.const Out) (sf.comp small_nothing), fun _ => Coded.none.two (sg.comp small_nothing)⟩
theorem transferLifted : TransferLifted := fun Q I α R o B q d h m caps sends => by
  refine ⟨privately_run _, fun c => c.two small_box, fun a => ?_⟩
  have own := own_zero (privately I α R) (o := Sum.elim o fun _ => true) (c := oracles o) (fun _ => trivial)
    (fun | .inl x, _, u => ⟨by simpa using u, fun _ => trivial⟩ | .inr _, _, u => (u rfl).elim) (fun _ _ => trivial) B.shadow
  simpa using Proof.Solver.lifts (N := h) (m := m) (profile o) caps own
    (fun i => ((privately_run _ i).calls_iff _).2 (Law.calls_map.2 (aside_calls _ _ m _ (sends i)))) a (by simp)

/-! ## The reductions at a true release -/
open Graupel.Proof.Whole (Pays byMark costs_map)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem paysP {α : Type} (w : Move (scheme F T N) → ℕ) (e : ℕ) : Pays (privately (Given E) α (Moves F T N)) w e (Whole.sided w e) 0 0 :=
  ⟨fun _ => trivial, fun | .inl _, _ => costs_map (Whole.costs_call _ le_rfl)
                         | .inr _, _ => costs_map (costs_map (Whole.costs_call _ le_rfl)), fun _ _ => trivial⟩
theorem profileP {α : Type} :
    (privately (Given E) α (Moves F T N)).Profile (Sum.elim Move.isOracle fun _ => true) Move.isOracle (max · 1) :=
  profile _
theorem run_central (A i) : Alike ((central F T N C).run A i) (Release.central F T N C (unseeded A) i) :=
  below (below (below (below (below (privately_run A) _) _) _) _) _ i
theorem run_tableless (A i) : Alike ((tableless F T N C).run A i) (Release.tableless F T N C (unseeded A) i) :=
  below (run_central F T N C A) _ i
theorem run_fresh (A i) : Alike ((freshBlocks F T N C).run A i) (Release.freshBlocks F T N C (unseeded A) i) :=
  below (run_tableless F T N C A) _ i
theorem small_central : Small (central F T N C).V := by
  have : Finite (setup E T N C).Share := inferInstanceAs (Finite RQ)
  exact ((((small_box.comp (small_oracle.two small_prf)).comp (.const Unit)).comp
    (.among [Dig, Dig × Rounded] (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, nofun⟩ <;> infer_instance)
      (by rintro (_ | _); exacts [List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self]))).comp (.const _)).comp (.const Unit)
theorem small_tableless : Small (tableless F T N C).V := (small_central F T N C).comp small_fixed
theorem small_fresh : Small (freshBlocks F T N C).V := (small_tableless F T N C).comp small_label
theorem small_rows : Small ((central F T N C).comp Release.toOpening).V ∧ Small ((central F T N C).comp Release.toCircular).V ∧
    Small ((tableless F T N C).comp (Release.toBlocks caps engine)).V ∧ (∀ m, Small (((freshBlocks F T N C).comp
      (Release.toLock caps engine)).comp (reduction (Sign.setup caps engine) m)).V) ∧ Small (forger F T N C).V :=
  have top := (small_inner.two small_label).two small_fixed
  ⟨(small_central F T N C).comp top, (small_central F T N C).comp top, (small_tableless F T N C).comp (small_inner.two small_label),
    fun _ => ((small_fresh F T N C).comp (.const Unit)).comp small_inner, (small_fresh F T N C).comp small_inner⟩
theorem rate {w : Move (scheme F T N) → ℕ} {e k : ℕ} (u : ∀ x, x.isOracle = false → w x ≤ k) (x : Move (scheme F T N) ⊕ Expand)
    (hx : ¬ Sum.elim Move.isOracle (fun _ => true) x) : Whole.sided w e x ≤ k := by
  rcases x with x | z
  exacts [u x (by simpa using hx), (hx rfl).elim]
variable {A : Searcher (Moves F T N) (Given E) (Forgery types)} {M : ℕ} (sends : Sends (Sum.elim Move.isOracle fun _ => true) A M)
include sends
theorem counted_central : Counted (central F T N C) (Sum.elim Move.isOracle fun _ => true) Sign.Call.isOra A 2 (6000000 * (M + 2)) ∧
    (central F T N C).Own (Sum.elim Move.isOracle fun _ => true) (messages Sign.Call.isOra) A (14336 * (M + 2) + 262) ∧
    (central F T N C).Profile (Sum.elim Move.isOracle fun _ => true) Sign.Call.isOra fun k => max (max (max k 2) 1) 1 := by
  obtain ⟨a, b, e, -⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  have f := Release.Solver.tallied T N C (E := E)
  have w := Graupel.pays_toWide (F := F) (T := T) (N := N) (C := C) (d := 2) (g := 50752) (e := 1)
  rw [show rateBelow (E := E) (T := T) (N := N) (C := C) 2 50752 = byMark Wide.Call.isOra 2 50752 from rfl] at w
  have pays := (((((paysP F T N _ 1).comp w).comp (a.pays (d := 2) (d' := 2) (g := 396) (k := 50752) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 265) (k := 396) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 134) (k := 265) le_rfl le_rfl (by norm_num))).comp
    (f.pays (d := 1) (d' := 1) (g := 1) (k := 134) le_rfl le_rfl (by norm_num))
  have prof := Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profileP F T N)
    (profile_toWide (F := F) (T := T) (N := N) (C := C))) a.1) b.1) e.1) f.1
  have told0 : (privately (Given E) (Forgery types) (Moves F T N)).Own _ (messages Move.isOracle) A M :=
    (paysP F T N (byMark Move.isOracle 0 1) 0).own sends (k := 1) (rate F T N fun x hx => by simp [byMark, hx])
      (by rintro (y | y); exacts [by cases u : y.isOracle <;> simp [Whole.sided, byMark, u], le_rfl]) (by omega)
  have := own_messages f.1 f.2.2.1 (own_messages e.1 e.2.2.1 (own_messages b.1 b.2.2.1 (own_messages a.1 a.2.2.1
    (own_messages profile_toWide (tallied_toWide (F := F) (T := T) (N := N) (C := C)).2.2.1 told0))))
  exact ⟨⟨⟨_, prof, rfl⟩, pays.own sends (k := 6000000) (rate F T N fun x hx => by simp [hx])
    (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl]) (by omega)⟩,
    (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ (by omega) this, prof⟩
omit sends
attribute [local irreducible] Law.Calls
theorem lifted : KeySeed.Lifted := fun E F T N C B q d h M caps' sends => by
  have sends' : Sends (Sum.elim Move.isOracle fun _ => true) B.shadow M := fun i => by
    convert sends i using 2; rename_i x; cases x <;> rfl
  have under : Sends Move.isOracle (unseeded B.shadow) M := fun i => (transfer _ _ _ _ _ _ (atRelease F T N C) B.shadow).2 _ M i (sends i)
  obtain ⟨pCore, mid, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  have pGen := Release.blocks_shaped caps engine
  have pLock := Release.lock_shaped caps engine
  have pF := LastMessage.forger_shaped caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  obtain ⟨one, told, prof⟩ := counted_central F T N C sends'
  have two : Counted (tableless F T N C) _ _ _ _ _ := one.comp told (shaped_profile pCore.1) rfl pCore.1.2
  have told2 : (tableless F T N C).Own _ _ _ _ := own_messages (shaped_profile pCore.1) pCore.2 told
  have three : Counted (freshBlocks F T N C) _ _ _ _ _ := two.comp told2 (shaped_profile mid.1) rfl mid.1.2
  have told3 : (freshBlocks F T N C).Own _ _ _ _ := own_messages (shaped_profile mid.1) mid.2 told2
  simp only [zero_mul, add_zero, one_mul] at three told3
  have four := three.comp told3 (shaped_profile pLock.1) rfl pLock.1.2
  have told4 := own_messages (shaped_profile pLock.1) pLock.2 told3
  have a := one.comp told (shaped_profile Release.opening_shaped) rfl Release.opening_shaped.2
  have b := one.comp told (shaped_profile Release.circular_shaped) rfl Release.circular_shaped.2
  have g : Counted ((tableless F T N C).comp (Release.toBlocks caps engine)) _ _ _ _ _ := two.comp told2 (shaped_profile pGen) rfl pGen.2
  have e (m) := four.comp told4 (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  have f : Counted (forger F T N C) _ _ _ _ _ := three.comp told3 (shaped_profile pF) rfl pF.2
  have u : Counted ((privately ..).comp (Release.toPrf F T N C)) _ (fun _ => false) B.shadow 1 (2 ^ 14 * (M + 2)) :=
    ⟨⟨_, Pass.profile_comp (profileP F T N) (Release.profile_toPrf F T N C), rfl⟩, ((paysP F T N _ 1).comp
      (Release.pays_toPrf F T N C (d := 1) (e := 0))).own (k := 2 ^ 14) sends' (rate F T N fun x hx => by simp [hx])
      (by rintro (_ | _) <;> simp) (by omega)⟩
  have v : Counted ((privately ..).comp (toCollision F T N C)) _ (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, Pass.profile_comp (profileP F T N) (profile_toCollision F T N C), rfl⟩, ((paysP F T N _ 1).comp
      (pays_toCollision F T N C (d := 1))).own (k := 2 ^ 15) sends' (rate F T N fun x hx => by simp [hx])
      (by rintro (_ | _) <;> simp) (by omega)⟩
  have ru := below (privately_run B.shadow) (Release.toPrf F T N C)
  have ra := below (run_central F T N C B.shadow) Release.toOpening
  have rb := below (run_central F T N C B.shadow) Release.toCircular
  have rg := below (run_tableless F T N C B.shadow) (Release.toBlocks caps engine)
  have re (m) := below (below (run_fresh F T N C B.shadow) (Release.toLock caps engine)) (reduction (Sign.setup caps engine) m)
  have pro : (forger F T N C).Profile (Sum.elim Move.isOracle fun _ => true) (fun _ => true) (max · 2) :=
    profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp prof (shaped_profile pCore.1)) (shaped_profile mid.1))
      (shaped_profile pF)) fun k => by omega
  have blocks : Asks (((tableless F T N C).comp (Release.toBlocks caps engine)).run B.shadow ()) (2 ^ 64) :=
    ((rg ()).calls_iff _).2 (Release.asks_blocks F T N C _)
  obtain ⟨sa, sb, sg, se, sf⟩ := small_rows F T N C
  have rf := renamed (below (run_fresh F T N C B.shadow) (LastMessage.toForger caps engine)) (Release.Solver.run_forger ..)
  refine ⟨⟨ru, Coded.none.two (small_box.comp small_oracle), u.row caps' (by omega) fun i =>
      ((ru i).calls_iff _).2 (Release.asks_prf F T N C _ M under)⟩,
    ⟨below (privately_run _) _, Coded.none.two (small_box.comp (small_oracle.two small_prf)),
      v.row caps' (by omega) fun _ => Graupel.Solver.calls_closed _⟩,
    ⟨renamed ra (Release.Solver.run_opening ..), Coded.none.two sa, a.row caps' (by omega) fun i => ((ra i).calls_iff _).2 (Release.opening_asks _)⟩,
    ⟨renamed rb (Release.Solver.run_circular ..), Coded.none.two sb, b.row caps' (by omega) fun i => ((rb i).calls_iff _).2 (Release.circular_asks _)⟩,
    ⟨renamed rg (Release.Solver.run_generator ..), Coded.none.two sg, g.row caps' (by omega) fun i => ((rg i).calls_iff _).2 (Release.asks_blocks F T N C _)⟩,
    fun m => ⟨renamed (re m) (Release.Solver.run_lock ..), Coded.none.two (se m),
      (e m).row caps' (by omega) fun i => ((re m i).calls_iff _).2 (lock_asks _ m _)⟩,
    ⟨rf, Coded.two (Small.const Out) sf,
      f.row caps' (by omega) fun _ => _root_.Common.calls_none _⟩,
    fun a n m => by simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a pro caps' (by decide),
    Standard.solved caps' ⟨_, by omega, f⟩ pro ⟨_, by omega, g⟩ blocks,
    further rf (renamed rg (Release.Solver.run_generator ..) ()) sf sg⟩
end Graupel.KeySeed
