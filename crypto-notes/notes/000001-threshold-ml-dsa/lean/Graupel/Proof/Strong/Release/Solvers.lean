import Graupel.Proof.Release.Solvers
import Graupel.Proof.StrongCorollaries
import Graupel.Proof.Strong.Release.Counts
import Graupel.Proof.Strong.Release.Picks
import Graupel.Statement.Strong.Release.Costs
open Common.Hop Graupel.Lock Graupel.Proof Graupel.Proof.Sign Graupel.Solver Graupel.Reductions
/-! # Graupel: the counts of the reductions for the strong and one-more forms at a true release -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends onBelow)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Whole (Pays byMark costs_map)
open Graupel.Proof.Solver (oracles messages own_messages)
open Graupel.Solver (shaped_profile Counted)
open Graupel.OneMore (packing packed packs)
section
open Common.Law (Calls)
variable (C : Caps) (E : Two.Sign.Engine)
theorem forger_shaped : Shaped (toForger C E) Sign.Call.isOra (fun _ => true) (·.1.2.2) (max · 1) (fun _ => True) 66 := by
  have out (z : Sign.Inner) : Calls (Sum.elim (fun _ => true) fun _ => true) (Sign.outer z) 1 := by
    rcases z with (_ | _) | _ <;> exact calls_one _
  exact pointed_shaped (Sign.Once.forger_shaped C E) fun o s n => Law.calls_map.2 (Law.calls_mono
    (calls_choose n _ (Boxed.calls_read s.2.2 out) o) (by decide))
end
section
open Graupel.Proof.Solver (spends_right)
variable {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {o : Q → Bool} {o' : Q' → Bool}
  {o'' : Q'' → Bool} {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {c' : ℕ → ℕ} {left : L'.σ → ℕ → ℕ} {M k : ℕ}
  (pr : L'.Profile o' o'' c') (one : c' 1 ≤ 1) (bd : L'.Budget o' (oracles o'') left M k)
include pr one bd
theorem spends_budget {Z β : Type} {V : Z → Type} {p : Prog (Q' ⊕ Z) (Two R' V) β} {P P' : β → ℕ → Prop} {n m N : ℕ} {t : L'.σ}
    (u : Law.Spends (oracles o') p n P) (v : Law.Spends (messages o') p m P') (l : n + left t m ≤ N) :
    Law.Spends (oracles o'') (p.serve (L'.inner V) t) N fun r j => ∃ n m, P r.1 n ∧ P' r.1 m ∧ n + left r.2 m ≤ j := by
  induction p generalizing n m N t with
  | ret y => exact ⟨n, m, u, v, l⟩
  | draw q g ih => exact fun y hy => ih y (u y hy) (v y hy) l
  | ask y g ih =>
    refine Law.spends_bind.2 ?_
    rcases y with x | z
    · refine spends_right ?_
      have u1 : (o' x).toNat ≤ n := u.1
      have u2 : ∀ r, Law.Spends _ (g r) (n - (o' x).toNat) P := u.2
      have v1 : (!o' x).toNat ≤ m := v.1
      have v2 : ∀ r, Law.Spends _ (g r) (m - (!o' x).toNat) P' := v.2
      cases hx : o' x <;> simp only [hx, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at u1 u2 v1 v2
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' v1
        exact Pass.spends_up (bd.host x t m (by simp [hx])) (by omega) fun r _ j hr lj =>
          ih r.1 (u2 r.1) (v2 r.1) (by rw [Nat.add_sub_cancel]; omega)
      · obtain ⟨f, eq, wf⟩ := pr x t hx
        rw [eq, Law.spends_map]
        exact Law.spends_of_calls (Law.calls_mono (Pass.weigh_plain (wf 1)).calls one) (by omega) fun r j lj =>
          ih r (u2 r) (v2 r) (show n - 1 + left t m ≤ j by omega)
    · have u1 : 1 ≤ n := u.1
      exact ⟨show 1 ≤ N by omega, fun r => ih r (u.2 r) (v.2 r) (show n - 1 + left t m ≤ N - 1 by omega)⟩
/-- The oracle calls of two layers, where those of the lower layer depend on its state. -/
theorem own_budget {A : I → Prog Q R α} {n : ℕ} (u : L.Own o (oracles o') A n) (v : L.Own o (messages o') A M) :
    (L.comp L').Own o (oracles o'') A (n + k) := by
  have mine (p : Prog Q R α) : ∀ s t n m N, L.Mine o (oracles o') p s n → L.Mine o (messages o') p s m → n + left t m ≤ N →
      (L.comp L').Mine o (oracles o'') p (s, t) N := by
    induction p with
    | ret y =>
      exact fun s t n m N u v l => Law.calls_bind.2 ((spends_budget pr one bd (Law.calls_iff.1 u) (Law.calls_iff.1 v) l).imp
        fun r j ⟨_, m, _, _, lj⟩ => Law.calls_iff.2 (spends_right (Law.calls_iff.1
          (Law.calls_mono (bd.last r.1 r.2 m) (by omega)))))
    | draw q g ih => exact fun s t n m N u v l y hy => ih y s t n m N (u y hy) (v y hy) l
    | ask x g ih =>
      intro s t n m N u v l
      unfold Layer.Mine at u v
      show (if o x then _ else _)
      split_ifs at u v ⊢
      · exact fun r => ih r s t n m N (u r) (v r) l
      · exact Law.spends_map.2 ((spends_budget pr one bd u v l).imp fun r j ⟨n, m, u, v, lj⟩ => ih _ _ _ n m j u v lj)
  intro i
  refine Law.spends_bind.2 (spends_right (Pass.spends_up (bd.first i) (by omega) fun y _ j hy lj => ?_))
  exact Law.spends_map.2 ((spends_budget pr one bd (u y.1) (v y.1) (by omega)).imp fun r j ⟨n, m, u, v, lj⟩ =>
    mine _ _ _ n m j u v lj)
end
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}
theorem pays_toPrf : Pays (toPrf F T N C) (fun _ => 1) 0 (fun x => if x.isOracle then 0 else 8960 * 0 + 14504 * 1) (0 * 3) 0 := by
  have p := Graupel.pays_toPrf F T N .opened C (d := 0) (e := 1)
  refine ⟨fun i => costs_map (p.first i), fun x s => costs_map (p.host x s.1), fun f s =>
    costs_map (Whole.costs_via (w := fun _ => 0) (fun _ => Whole.costs_call _ le_rfl) ?_)⟩
  induction beyondGoal F T N s.2 f s.1.1 with
  | ret _ => trivial
  | draw _ _ ih => exact fun b _ => ih b
  | ask _ _ ih => exact ⟨le_rfl, ih⟩
open Graupel.Marked.Up (steps hosting_grows opening_empty) in
/-- The reduction makes at most 2 ^ 15 calls of its own oracles for each message. -/
theorem budget_toPrf (M : ℕ) : (toPrf F T N C).Budget Move.isOracle (oracles fun _ => false)
    (fun s m => 17920 * m + 8960 * steps F T N s.1.1.log + 4) M (2 ^ 15 * (M + 2)) := by
  have pay := Graupel.pays_toPrf F T N .opened C (d := 1) (e := 0)
  have mark : ∀ y : PrfCall ⊕ Oracle, (oracles (fun _ => false) y).toNat ≤ Whole.sided (fun _ => 0) 1 y := by
    rintro (_ | _) <;> exact le_rfl
  refine ⟨fun i => Law.spends_map.2 (Out.Mu.spends_more ((pay.first i).calls mark)
      (P := fun y => steps F T N y.2.1.log = 0 ∧ y.2.1.log.events.length ≤ 128)
      (Text.leaves_then (opening_empty F T N C _) fun _ => id) (by omega) fun y r h e => ?_),
    fun x s m hx => Law.spends_map.2 (Out.Mu.spends_more (((pay.host x s.1).mono (if_neg hx).le).calls mark)
      (P := fun y => steps F T N y.2.1.log ≤ steps F T N s.1.1.log + 1 ∧ y.2.1.log.events.length ≤ s.1.1.log.events.length + 1)
      (by dsimp only [Graupel.toPrf]; exact hosting_grows F T N _ _ x s.1) (by omega) fun y r h e => ?_),
    fun f s m => Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (Up.calls_beyond F T N (c := fun _ => true) (j := 1)
      (fun _ _ _ _ => le_rfl) s.2 f s.1.1) fun _ => calls_one _) (by omega))⟩
  · have := h.1; dsimp only; omega
  · have := h.1; dsimp only; omega
theorem profile_toPrf : (toPrf F T N C).Profile Move.isOracle (fun _ => false) fun _ => 1 :=
  recorded_profile (Graupel.profile_toPrf F T N .opened C) fun x _ _ _ hx => by cases x <;> first | rfl | cases hx
theorem asks_prf (A : Adversary F T N) (M : ℕ) (sends : Sends Move.isOracle A M) :
    Asks ((toPrf F T N C).run A ()) (2 ^ 14 * (M + 2)) :=
  Hop.Pass.sends_layer (profile_toPrf F T N C) ((pays_toPrf F T N C).own (k := 2 ^ 14) sends
    (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)) ()
namespace Solver
variable {Q : Type} {R : Q → Type} (P : Layer (Given E) R α (Given E) (Moves F T N) (Forgery types)) (A : Given E → Prog Q R α)
theorem run_central : (central F T N C P).run A = Release.central F T N C (P.run A) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans
    (congrArg _ (composes ..))))))))
theorem run_tableless : (tableless F T N C P).run A = Release.tableless F T N C (P.run A) :=
  (composes ..).trans (congrArg _ (run_central F T N C P A))
theorem run_fresh : (freshBlocks F T N C P).run A = Release.freshBlocks F T N C (P.run A) :=
  (composes ..).trans (congrArg _ (run_tableless F T N C P A))
theorem run_opening : (opening F T N C P).run A = toOpening.run (Release.central F T N C (P.run A)) :=
  (composes ..).trans (congrArg _ (run_central F T N C P A))
theorem run_circular : (circular F T N C P).run A = toCircular.run (Release.central F T N C (P.run A)) :=
  (composes ..).trans (congrArg _ (run_central F T N C P A))
theorem run_generator : (generator F T N C P).run A = (toBlocks caps engine).run (Release.tableless F T N C (P.run A)) :=
  (composes ..).trans (congrArg _ (run_tableless F T N C P A))
theorem run_lock (m) : (lock F T N C P m).run A = (reduction (Sign.setup caps engine) m).run
    ((toLock caps engine).run (Release.freshBlocks F T N C (P.run A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N C P A))))
theorem run_forger : (forger F T N C P).run A = (toForger caps engine).run (Release.freshBlocks F T N C (P.run A)) :=
  (composes ..).trans (congrArg _ (run_fresh F T N C P A))
theorem names : Names F T N C P A (P.run A) := by
  have a : (keyed F T N C P).run A = _ := composes ..
  have b : (collision F T N C P).run A = _ := composes ..
  simp only [Names, a, b, run_opening, run_circular, run_generator, run_lock, run_forger]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem run_alone (A : StrongAdversary F T N) : (alone F T N).run A = packed F T N 1 (single F T N A) :=
  (composes ..).trans (congrArg _ (Marked.Solver.run_mapping ..))
theorem run_sorted (n) (A : ManyAdversary F T N) : (sorted F T N n).run A = packed F T N n (sifted F T N n A) := composes ..
theorem run_msis (n) (A : ManyAdversary F T N) : (msis F T N C n).run A = (OneMore.toMsis F T N C n).run (sifted F T N n A) := composes ..
theorem named : Named := fun _ F T N C => ⟨fun _ A => names F T N C _ A, fun A => run_alone F T N A ▸ names F T N C _ A,
  fun n A => ⟨run_sorted F T N n A ▸ names F T N C _ A, by rw [run_msis]; rfl⟩⟩
theorem generator_asks : Asks ((generator F T N C P).run A ()) (2 ^ 64) :=
  (congrFun (run_generator F T N C P A) ()).symm ▸ asks_blocks F T N C _

/-- The first layer passes all messages on, and its last step makes n oracle calls. The mark o names the oracle calls. -/
structure Front (o : Q → Bool) (n : ℕ) : Prop where
  pays : ∀ d k e, ∃ w, (∀ x, ¬ o x → w x ≤ k) ∧ Pays P (fun x => if x.isOracle then d else k) e w 0 (d * n)
  profile : P.Profile o Move.isOracle (max · 1)
theorem Front.of {P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types)} {n : ℕ}
    (u : ∀ d k e, Pays P (fun x => if x.isOracle then d else k) e (fun x => if x.isOracle then d else k) 0 (d * n))
    (v : P.Profile Move.isOracle Move.isOracle id) : Front F T N P Move.isOracle n :=
  ⟨fun d k e => ⟨_, fun _ hx => (if_neg hx).le, u d k e⟩, profile_mono v fun _ => le_max_left ..⟩
theorem front_packing (n) : Front F T N (packing F T N n) Move.isOracle (7 * 1 * n) :=
  .of F T N (fun _ _ _ => OneMore.Solver.pays_packing F T N n) (OneMore.Solver.profile_packing F T N n)
theorem front_sorted (n) : Front F T N (sorted F T N n) Move.isOracle (4 * n + 7 * 1 * n) :=
  .of F T N (fun d _ _ => mul_add d _ _ ▸ (Up.pays_sifting F T N n).comp (OneMore.Solver.pays_packing F T N n))
    (Pass.profile_comp (Up.profile_sifting F T N n) (OneMore.Solver.profile_packing F T N n))
theorem front_alone : Front F T N (alone F T N) Move.isOracle (7 * 1 * 1) :=
  .of F T N (fun d _ _ => Nat.zero_add (d * (7 * 1 * 1)) ▸ (Marked.Solver.pays_mapping F T N _).comp (OneMore.Solver.pays_packing F T N 1))
    (Pass.profile_comp (Marked.Solver.profile_mapping F T N _) (OneMore.Solver.profile_packing F T N 1))
variable {P} {o : Q → Bool} {n : ℕ} (f : Front F T N P o n)
include f
theorem profile_central : (central F T N C P).Profile o Sign.Call.isOra fun k => max (max (max k 2) 1) 1 := by
  obtain ⟨a, b, e, -⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  exact Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp f.profile profile_toWide)
    a.1) b.1) e.1) (Release.Solver.tallied T N C (E := E)).1
theorem pays_central : ∃ w, (∀ x, ¬ o x → w x ≤ 16 * 2 + 112 * 50752 + 312 * 1) ∧ Pays (central F T N C P) (byMark Sign.Call.isOra 1 1) 1 w
    (134 + (265 + (396 + (50752 + (3 * 2 + 50752 + 0))))) (max 2 1 * n + 0 + 50752 + 396 + 265 + 134) := by
  obtain ⟨a, b, e, -⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  obtain ⟨w₀, slow, top⟩ := f.pays (max 2 1) (16 * 2 + 112 * 50752 + 312 * 1) 1
  have w := top.comp (Graupel.pays_toWide (F := F) (T := T) (N := N) (C := C) (d := 2) (g := 50752) (e := 1))
  rw [show rateBelow (E := E) (T := T) (N := N) (C := C) 2 50752 = byMark Wide.Call.isOra 2 50752 from rfl] at w
  exact ⟨w₀, slow, (((w.comp (a.pays (d := 2) (d' := 2) (g := 396) (k := 50752) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 265) (k := 396) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 134) (k := 265) le_rfl le_rfl (by norm_num))).comp
    ((Release.Solver.tallied T N C (E := E)).pays (d := 1) (d' := 1) (g := 1) (k := 134) le_rfl le_rfl (by norm_num))⟩
theorem profile_forger : (forger F T N C P).Profile o (fun _ => true) (max · 2) :=
  let ⟨core, mid, _⟩ := Sign.profiles caps engine
  profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_central F T N C f) (shaped_profile core.1))
    (shaped_profile mid.1)) (shaped_profile (forger_shaped caps engine))) fun k => by omega
variable {A} {M : ℕ} (sends : Sends o A M)
include sends
theorem told_front : P.Own o (messages Move.isOracle) A M :=
  let ⟨_, slow, top⟩ := f.pays 0 1 0
  top.own sends slow (by rintro (y | y); exacts [by cases h : y.isOracle <;> simp [h], le_rfl]) (by omega)
theorem sends_front : Sends Move.isOracle (P.run A) M := Pass.sends_layer f.profile (told_front F T N f sends)
theorem counted_central : Counted (central F T N C P) o Sign.Call.isOra A 2 (6000000 * (M + 2) + 2 * n) :=
  let ⟨_, slow, top⟩ := pays_central F T N C f
  ⟨⟨_, profile_central F T N C f, rfl⟩, top.own sends slow (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl])
    (by rw [show max 2 1 = 2 from rfl]; omega)⟩
theorem told_central : (central F T N C P).Own o (messages Sign.Call.isOra) A (2 ^ 14 * (M + 2)) := by
  obtain ⟨a, b, e, -⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  have g := Release.Solver.tallied T N C (E := E)
  have := own_messages g.1 g.2.2.1 (own_messages e.1 e.2.2.1 (own_messages b.1 b.2.2.1 (own_messages a.1 a.2.2.1
    (own_messages profile_toWide (tallied_toWide (F := F) (T := T) (N := N) (C := C)).2.2.1 (told_front F T N f sends)))))
  exact (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ (by omega) this
theorem counted_fresh : Counted (freshBlocks F T N C P) o Sign.Call.isOra A 2 (6000000 * (M + 2) + 2 * n) ∧
    (freshBlocks F T N C P).Own o (messages Sign.Call.isOra) A (2 ^ 14 * (M + 2) + 2 + 2) := by
  obtain ⟨core, mid, -⟩ := Sign.profiles caps engine
  have told := told_central F T N C f sends
  have told2 := own_messages (shaped_profile core.1) core.2 told
  have three := ((counted_central F T N C f sends).comp told (shaped_profile core.1) rfl core.1.2).comp told2
    (shaped_profile mid.1) rfl mid.1.2
  have told3 := own_messages (shaped_profile mid.1) mid.2 told2
  simp only [zero_mul, add_zero, one_mul] at three told3
  exact ⟨three, told3⟩
theorem counted_forger : Counted (forger F T N C P) o (fun _ => true) A 2
    (6000000 * (M + 2) + 2 * n + 66 * (2 ^ 14 * (M + 2) + 2 + 2 + 2)) :=
  (counted_fresh F T N C f sends).1.comp (counted_fresh F T N C f sends).2 (shaped_profile (forger_shaped caps engine)) rfl
    (forger_shaped caps engine).2
attribute [local irreducible] Law.Calls
theorem asked {qH} (calls : ∀ x, Law.Calls o (A x) qH) : Asked F T N C (P.run A) M (qH + 2 * n + 2 ^ 23 * (M + 2)) := by
  refine ⟨asks_prf F T N C _ M (sends_front F T N f sends), opening_asks _, circular_asks _, asks_blocks F T N C _,
    fun m => lock_asks _ m _, fun x => ?_⟩
  rw [← run_forger]
  exact Law.calls_mono (calls_layer (k := 2) (profile_forger F T N C f) (by decide) (Proof.Solver.own_weaker
    (by rintro (_ | _) _ <;> rfl) (counted_forger F T N C f sends).2) calls x) (by omega)
theorem few {qH} (calls : ∀ x, Law.Calls o (A x) qH) :
    Standard.Few (forger F T N C P) (generator F T N C P) A (qH + (2 ^ 23 * (M + 2) + 2 * n)) :=
  Standard.few ⟨_, by omega, counted_forger F T N C f sends⟩ (profile_forger F T N C f) calls (generator_asks F T N C P A)
omit sends
theorem rows {B : Quantum.Attacker (Given E) Q R α} {q d h : ℕ} (caps' : B.Caps o 1 q d h)
    (sends : Sends o B.shadow M) : Rows F T N C P B q d h M (2 ^ 23 * (M + 2) + 2 * n) := by
  obtain ⟨pCore, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  have pGen := blocks_shaped caps engine
  have pLock := lock_shaped caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have one := counted_central F T N C f sends
  have told := told_central F T N C f sends
  have two : Counted (tableless F T N C P) _ _ _ _ _ := one.comp told (shaped_profile pCore.1) rfl pCore.1.2
  have told2 : (tableless F T N C P).Own _ _ _ _ := own_messages (shaped_profile pCore.1) pCore.2 told
  obtain ⟨three, told3⟩ := counted_fresh F T N C f sends
  have four := three.comp told3 (shaped_profile pLock.1) rfl pLock.1.2
  have told4 := own_messages (shaped_profile pLock.1) pLock.2 told3
  have a : Counted (opening F T N C P) _ _ _ _ _ := one.comp told (shaped_profile opening_shaped) rfl opening_shaped.2
  have b : Counted (circular F T N C P) _ _ _ _ _ := one.comp told (shaped_profile circular_shaped) rfl circular_shaped.2
  have g : Counted (generator F T N C P) _ _ _ _ _ := two.comp told2 (shaped_profile pGen) rfl pGen.2
  have e (m) : Counted (lock F T N C P m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  obtain ⟨_, slow, top⟩ := f.pays 1 0 1
  have u : Counted (keyed F T N C P) o (fun _ => false) B.shadow 1 (n + 2 ^ 15 * (M + 2)) :=
    ⟨⟨_, Pass.profile_comp f.profile (profile_toPrf F T N C), rfl⟩, own_budget (profile_toPrf F T N C) le_rfl
      (budget_toPrf F T N C M) (top.own sends slow (by rintro (y | y); exacts [by cases h : y.isOracle <;> simp [h], le_rfl]) (by omega)) (told_front F T N f sends)⟩
  obtain ⟨_, slow', top'⟩ := f.pays 1 (8960 * 1 + 14504 * 1) 1
  have v : Counted (collision F T N C P) o (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2) + n) :=
    ⟨⟨_, Pass.profile_comp f.profile (profile_toCollision F T N C), rfl⟩, (top'.comp (pays_toCollision F T N C (d := 1))).own
      sends slow' (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩
  refine ⟨u.row caps' (by omega) ?_, v.row caps' (by omega) fun _ => Graupel.Solver.calls_closed _,
    a.row caps' (by omega) ?_, b.row caps' (by omega) ?_, g.row caps' (by omega) fun _ => generator_asks F T N C P _,
    fun m => (e m).row caps' (by omega) ?_, (counted_forger F T N C f sends).row caps' (by omega) fun _ => _root_.Common.calls_none _,
    fun a n m => ?_, Standard.solved caps' ⟨_, by omega, counted_forger F T N C f sends⟩ (profile_forger F T N C f)
      ⟨_, by omega, g⟩ (generator_asks F T N C P _)⟩
  · rw [keyed, composes]; exact fun _ => asks_prf F T N C _ M (sends_front F T N f sends)
  · rw [run_opening F T N C P B.shadow]; exact fun _ => opening_asks _
  · rw [run_circular F T N C P B.shadow]; exact fun _ => circular_asks _
  · rw [run_lock F T N C P B.shadow]; exact fun _ => lock_asks _ m _
  · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forger F T N C f) caps'
      (by decide)
omit f
theorem twice (n : ℕ) : 14 * n = 2 * (7 * 1 * n) ∧ 22 * n = 2 * (4 * n + 7 * 1 * n) := by omega
theorem lifted : Lifted := fun _ F T N C _ _ h M => by
  refine ⟨fun n _ c s => (twice n).1 ▸ rows F T N C (front_packing F T N n) c s, fun _ c s => rows F T N C (front_alone F T N) c s,
    fun n B c s => ⟨(twice n).2 ▸ rows F T N C (front_sorted F T N n) c s, fun a => ?_⟩⟩
  have u : Counted (msis F T N C n) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 14 * (M + 2) + 11 * n) :=
    ⟨⟨_, Pass.profile_comp (Up.profile_sifting F T N n) (OneMore.Solver.profile_toMsis F T N C n), rfl⟩,
      ((Up.pays_sifting F T N n).comp (OneMore.Solver.pays_toMsis F T N C n (d := 1))).own (k := 2 ^ 14) s (fun x hx => by simp [hx])
        (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩
  simpa only [one_mul] using u.row (own := 2 ^ 23 * (M + 2) + 22 * n) c (by omega)
    (run_msis F T N C n B.shadow ▸ OneMore.Solver.asks_msis F T N C n (Up.sends_sifted F T N n s)) a
theorem fewer : Few := fun _ F T N C _ _ =>
  ⟨fun n _ b => (twice n).1 ▸ few F T N C (front_packing F T N n) (fun x => (b x).2) fun x => (b x).1,
    fun _ b => few F T N C (front_alone F T N) (fun x => (b x).2) fun x => (b x).1,
    fun n _ b => (twice n).2 ▸ few F T N C (front_sorted F T N n) (fun x => (b x).2) fun x => (b x).1⟩
theorem _root_.Graupel.Release.Marks.costs : Costs := fun _ F T N C _ _ =>
  ⟨fun _ n b => ⟨OneMore.Solver.asks_msis F T N C n fun x => (b x).2,
    (twice n).1 ▸ asked F T N C (front_packing F T N n) (fun x => (b x).2) fun x => (b x).1⟩,
  fun A b => ⟨OneMore.Solver.asks_msis F T N C 2 (Marked.Solver.sends_both F T N fun x => (b x).2),
    run_alone F T N A ▸ asked F T N C (front_alone F T N) (fun x => (b x).2) fun x => (b x).1⟩,
  fun A n b => ⟨OneMore.Solver.asks_msis F T N C n (Up.sends_sifted F T N n fun x => (b x).2),
    run_sorted F T N n A ▸ (twice n).2 ▸ asked F T N C (front_sorted F T N n) (fun x => (b x).2) fun x => (b x).1⟩⟩
end Solver
end Graupel.Release.Marks
