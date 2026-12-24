import Refine.Glaze.Proof.Pairs.Split
import Common.Hops.Proof.ExpandA.Exact
/-! # Masks at honest pairs -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Names (Naming ind avg_le avg_add avg_const avg_comm)
open Common (avg lazy Tab)
open scoped ENNReal
variable {Y : Setup} {α β : Type} {K : KeyTable Y} (a : Common.Rho × Common.Mat) (d : Deal Y.ρ) (B : Adversary Y.S (Forgery (types Y.G)))

theorem lazy_of_fixed {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V α}
    (h : ∀ g, fixed g p = fixed g p') : lazy ν p (fun _ => none) = lazy ν p' fun _ => none := by
  letI : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  haveI : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  ext x
  simp only [Common.Threshold.Witness.lazy_eq_lintegral, h]
instance (z : Y.Point ⊕ MaskAt) : Countable (Split Y z) := by cases z <;> infer_instance

/-! ## Names that meet -/
def namedLaw : (c : Named Y) → PMF (Named.Ans Y c) | .inl z => biased z | .inr z => biased z.1
def Met₇ (K : KeyTable Y) (S : Tab (Named.Ans Y)) : Prop := (∃ z, S (.inl z) ≠ none ∧ ∃ n, HonestName Y n ∧ keyAt z = some (keyOfName K n)) ∨
  ∃ n n', n ≠ n' ∧ HonestName Y n ∧ HonestName Y n' ∧ keyOfName K n = keyOfName K n'
theorem aparted_cases (z : Y.Point) : aparted z = ⟨.inl z, fun v => v⟩ ∨
    ∃ k ct n, z = .inl (.inr (.inl (.inl (.mask k ct n)))) := by
  unfold aparted; split
  exacts [.inr ⟨_, _, _, rfl⟩, .inl rfl]
theorem real_le (hN : Y.ρ.N ≤ 20) {φ : Prop → ℝ≥0∞} (one : ∀ x, φ x ≤ 1) : avg (lazy biased (realGame K a d B) fun _ => none) φ ≤
    avg (lazy (Common.laws biased (maskLaw Y)) ((namedGame K a d B).via (twoTables K).run) fun _ => none) φ +
      Names.mean namedLaw (namedGame K a d B) (fun _ => none) fun _ S => ind (Met₇ K S) := by
  rw [lazy_of_fixed biased (real_joint a d B hN)]
  have cross {S : Tab (Named.Ans Y)} {z} {z' : {z : Y.Point // Hon z}} (h : S (.inl z) ≠ none) (e : z = (rekey (keyOfName K) z'.1).1) : Met₇ K S := by
    obtain ⟨n, hn, hon⟩ := z'.2
    exact .inl ⟨z, h, n, hon, by rw [e, rekey_key, hn]; rfl⟩
  have both {S : Tab (Named.Ans Y)} {z z' : {z : Y.Point // Hon z}} (n : z ≠ z') (e : (rekey (keyOfName K) z.1).1 = (rekey (keyOfName K) z'.1).1) : Met₇ K S := by
    obtain ⟨m, hm, hon⟩ := z.2
    obtain ⟨m', hm', hon'⟩ := z'.2
    have := congrArg keyAt e
    rw [rekey_key, rekey_key, hm, hm'] at this
    exact .inr ⟨m, m', fun x => n (Subtype.ext (rekey_inj e (by rw [hm, hm', x]))), hon, hon', Option.some.inj this⟩
  refine Names.renamed (joint K) (twoTables K) (fun c => ?_) (fun c => ?_) (fun S c v h => ?_) (fun S c c' n h h' e => ?_) one _
  · cases c
    exacts [(PMF.map_id _).symm, rekey_law ..]
  · rcases c with z | z
    · show biased z = (Common.laws biased (maskLaw Y) (aparted z).1).map (aparted z).2
      rcases aparted_cases z with e | ⟨_, _, _, rfl⟩
      · rw [e]; exact (PMF.map_id _).symm
      · exact (PMF.map_id _).symm
    · exact rekey_law ..
  · refine h.imp_left fun ⟨z, hz, r⟩ => ⟨z, ?_, r⟩
    by_cases x : Sum.inl z = c
    · subst x; simp
    · rwa [update_of_ne x]
  have left {z : Y.Point} {y} (e : (aparted z).1 = .inl y) : z = y := by
    rcases aparted_cases z with x | ⟨_, _, _, rfl⟩
    · rw [x] at e; exact Sum.inl.inj e
    · cases e
  rcases c with z | z <;> rcases c' with z' | z' <;> rcases e with e | e
  · exact (n (congrArg _ e)).elim
  · refine (n (congrArg _ ?_)).elim
    rcases aparted_cases z' with x | ⟨_, _, _, rfl⟩
    · exact left (e.trans (congrArg (·.1) x))
    · rcases aparted_cases z with x | ⟨_, _, _, rfl⟩
      · cases (congrArg (·.1) x).symm.trans e
      · cases e; rfl
  exacts [cross h e, cross h (left e), cross h' e.symm, cross h' (left e.symm), both (fun x => n (congrArg _ x)) e,
    both (fun x => n (congrArg _ x)) (Sum.inl.inj e)]

/-! ## The chance that names meet -/
def mixed (p : KeyTable Y × KeyTable Y) : KeyTable Y := fun i l => if i ∉ Y.C ∧ l ∉ Y.C then p.2 i l else p.1 i l
theorem named_mixed (hN : Y.ρ.N ≤ 20) (K K' : KeyTable Y) : namedGame (mixed (K, K')) a d B = namedGame K a d B := by
  have t : tagged (mixed (K, K')) = tagged K := funext fun z => by
    by_cases h : Hon z
    · rw [tagged_hon _ h, tagged_hon _ h]
    · rw [tagged_not _ h, tagged_not _ h, rekey_congr (r' := keyOfName K) fun n hn => ?_]
      by_cases x : ∃ y, nameOf (Y := Y) y = n
      · obtain ⟨y, rfl⟩ := x
        rw [key_name hN, key_name hN]
        exact if_neg fun c => h ⟨_, hn, _, c.1, _, c.2, rfl⟩
      · rw [keyOfName, keyOfName, extend_apply' _ _ _ x, extend_apply' _ _ _ x]
  have i : inputOf (S := Y.S) Y.C (dealtAt a d (mixed (K, K'))) = inputOf (S := Y.S) Y.C (dealtAt a d K) := by
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [inputOf, dealtAt, dealt]
    split
    · congr 7
      funext l
      refine if_neg fun c => ?_
      rcases le_total i l with o | o
      exacts [c.1 (by rwa [min_eq_left o]), c.2 (by rwa [max_eq_left o])]
    · rfl
  have h : hostNamed (mixed (K, K')) = hostNamed K := funext fun x => funext fun c => by cases x <;> simp only [hostNamed, t]
  rw [namedGame, namedGame, t, i, h]
theorem met_le (hN : Y.ρ.N ≤ 20) {q : ℕ} (hB : ∀ x, Common.Law.Calls (·.isOracle) (B x) q) :
    avg (Common.unif (KeyTable Y)) (fun K => Names.mean namedLaw (namedGame K a d B) (fun _ => none) fun _ S => ind (Met₇ K S)) ≤
      (400 * (q + 2 ^ 10) : ℕ) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let s (p : KeyTable Y × KeyTable Y) := (mixed p, mixed p.swap)
  have inv : Involutive s := fun p => Prod.ext (funext₂ fun i l => by simp only [s, mixed, Prod.fst_swap, Prod.snd_swap]; split <;> rfl)
    (funext₂ fun i l => by simp only [s, mixed, Prod.fst_swap, Prod.snd_swap]; split <;> rfl)
  rw [← Names.redraw inv.toPerm]
  refine (avg_le fun K _ => ?_).trans (avg_const _ _).le
  simp only [Involutive.coe_toPerm, s, named_mixed a d B hN, Names.mean]
  rw [avg_comm]
  refine (avg_le fun r hr => ?_).trans (avg_const _ _).le
  let E : Finset B32 := insert 0 (Finset.univ.image fun x : Party Y.ρ × Party Y.ρ => K x.1 x.2)
  let o : Named Y → Bool := fun | .inl z => decide (∃ k ∈ keyAt z, k ∉ E) | _ => false
  have free {γ : Type} (p : OnPoints Y γ) : Common.Law.Calls o (p.via (tagged K).run) 0 :=
    Common.Ladder.law_calls_of_calls (c_via (o := fun _ => false) (fun z => c_map (c_call (by
      by_cases h : Hon z
      · rw [tagged_hon K h]
      · rw [tagged_not K h]
        refine (congrArg Bool.toNat (decide_eq_false ?_)).le
        rintro ⟨k, hk, n⟩
        rw [rekey_key] at hk
        obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 hk
        by_cases x : ∃ y, nameOf (Y := Y) y = m
        · obtain ⟨y, rfl⟩ := x
          exact n (by rw [key_name hN]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
        · exact n (by rw [keyOfName, extend_apply' _ _ _ x]; exact Finset.mem_insert_self ..)))) p 0 (c_none p))
  have calls : Common.Law.Calls o (namedGame K a d B) (1 * q) := Common.Hop.calls_add (m := 0) (calls_serve (fun x c => by
    cases x
    case oracle => exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    all_goals exact free _) _ _ _ (hB _)) fun _ => free _
  obtain ⟨F, card, hF⟩ := Names.few _ _ _ calls r hr
  let E' := E ∪ F.image fun | .inl z => (keyAt z).getD 0 | _ => 0
  refine (avg_le (y := fun K' => ind ((∃ i l, K' i l ∈ E') ∨ ∃ x y : Party Y.ρ × Party Y.ρ, x ≠ y ∧ K' x.1 x.2 = K' y.1 y.2)) fun K' _ => ?_).trans
    ((Names.named E').trans ?_)
  · have hon {i l} (hi : i ∉ Y.C) (hl : l ∉ Y.C) : keyOfName (mixed (K, K')) (nameOf (i, l)) = K' i l := (key_name hN _).trans (if_pos ⟨hi, hl⟩)
    by_cases m : Met₇ (mixed (K, K')) r.2
    swap; · exact (if_neg m).le.trans zero_le
    refine (if_pos m).le.trans (if_pos ?_).ge
    rcases m with ⟨z, hz, _, ⟨i, hi, l, hl, rfl⟩, e⟩ | ⟨_, _, n, ⟨i, hi, l, hl, rfl⟩, ⟨i', hi', l', hl', rfl⟩, e⟩
    · rw [hon hi hl] at e
      refine .inl ⟨i, l, Finset.mem_union.2 (or_iff_not_imp_left.2 fun x => ?_)⟩
      exact Finset.mem_image.2 ⟨_, (hF _ hz (decide_eq_true ⟨_, e, x⟩)).resolve_left fun y => y rfl, by simp only [e, Option.getD_some]⟩
    · exact .inr ⟨(i, l), (i', l'), fun x => n (congrArg _ x), by rwa [hon hi hl, hon hi' hl'] at e⟩
  · have c1 : E'.card ≤ 401 + q := (Finset.card_union_le ..).trans (add_le_add ((Finset.card_insert_le ..).trans (by
      have := Finset.card_image_le (s := Finset.univ) (f := fun x : Party Y.ρ × Party Y.ρ => K x.1 x.2)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
      nlinarith)) (Finset.card_image_le.trans (by omega)))
    have c2 := Nat.pow_le_pow_left hN 2
    have c4 := Nat.pow_le_pow_left hN 4
    rw [show (Fintype.card B32 : ℝ≥0∞) = 2 ^ 256 by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num, Fintype.card_fin]
    exact mul_le_mul_left (Nat.cast_le.2 (by nlinarith)) _

end Refine.Glaze.Play
