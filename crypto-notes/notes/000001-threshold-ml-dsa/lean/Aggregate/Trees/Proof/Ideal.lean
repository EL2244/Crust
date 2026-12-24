import Aggregate.Trees.Proof.Pick
import Aggregate.Trees.Proof.Zero
import Aggregate.Trees.Statement.Ideal
open Aggregate.Iop.CompileOuter Aggregate.Iop.Fidelity.OneMessage Aggregate.Iop.Fields Aggregate.Iop.InnerGame Aggregate.Iop.KeyLists Aggregate.Iop.Oracle Aggregate.Reader Compressed

/-! # One bound for depth 0: proofs -/

noncomputable section
namespace Aggregate.Tree
open Classical Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Tree.Rec
open Aggregate.Iop.Fidelity.Shown (sorts)
open Aggregate.Iop.Fidelity.PinsTie (doms)
open Aggregate.Iop.Fields (K E4)

/-- The first word of a start cell, which parts folds from the two classes of inner proofs. -/
def lead (st : Start Shown.sorts) : Option K := (st.msg.1.reverse.headD []).head?
theorem lead_inner {c : Size} (hc : c ∈ sizes) {ch} (h : (innerGame c).runs ch) :
    lead ch.start = some (Fields.word (c.inner.vk.headD 0)) := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h.1
  obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨ha, y', hy', rfl⟩ := kindOf_mem hk
  obtain rfl := List.mem_singleton.1 hy'
  have cap : 17 ≤ (kindOf c).atCap := by
    show 17 ≤ _ + 2928 + 4
    omega
  obtain ⟨t, ht⟩ := ha.2.1
  have vk : ∃ r, (kindOf c).cls.before.take 7 = c.inner.vk.headD 0 :: r := by
    simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := vk
  rw [lead, ← Pinned.first_call _ cap, ← ht, hr]
  rfl
theorem lead_fold {keys tables ch} (h : (foldGame keys tables).runs ch) : ∃ J ≤ 8, lead ch.start = some (Fields.word J) := by
  obtain ⟨f, ⟨-, b, own, -, ls, -, e⟩, -⟩ := h
  exact ⟨f.J, b, by rw [lead, e]; rfl⟩

theorem zero_meets' [Fintype Shown.sorts.Val] : Meets zeroSystem zeroNums := by
  have dig := (uniform ([] : List (OneMessage.System Unit)) doms).1
  have m := zero_meets
  have none (p : Shown.sorts.Val → Prop) (h : ∀ u, ¬ p u) : Compressed.chance {u | p u} = 0 := by
    rw [show {u | p u} = ∅ from Set.eq_empty_of_forall_notMem h]; simp [Compressed.chance]
  refine ⟨m.keys, m.inside, m.lemmaL,
    fun D j _ => le_trans (b := Compressed.chance {u | (Shown.base doms).dig u = 0}) (chance_mono fun u hu => ?_) (dig 0),
    m.inner, fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
    fun D c _ _ => ⟨?_, .inr ⟨by simp [System.count, zeroSystem], by simp [System.count, zeroSystem]⟩⟩,
    fun E c j a b hj => (m.removal E c j a b hj).trans (by simp [zeroSystem])⟩
  · obtain ⟨c, h, e⟩ := hu
    obtain ⟨v, hv, z⟩ := h.2.1
    have hv : D.put j u j = some v := (show c = j from e) ▸ hv
    obtain rfl : u = v := by simpa [DB.put] using hv
    exact z
  · simp only [System.count, zeroSystem, zeroNums, and_true, Set.setOf_mem_eq]
    exact (Set.encard_singleton c).trans_le (by norm_num)

theorem hits_classical {Mem : Type} [Fintype Mem] [Fintype (Cell Shown.sorts)] [Fintype Shown.sorts.Val] {k}
    (A : Prog (Cell Shown.sorts) Shown.sorts.Val Mem k) (ψ) (d n : ℕ) (hA : A.Caps 0 d n) (hψ : mass ψ = 1) :
    A.prob ψ HitsZero ≤ n / 2 ^ 448 := by
  have dig := (uniform ([] : List (OneMessage.System Unit)) doms).1 0
  have h := Prog.mean_le_potential (fun D => if HitsZero D then 1 else 0) (fun _ _ => ((1 / 2 ^ 448 : ℚ) : ℝ))
    (fun _ D => if HitsZero D then 1 else 0) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ D c _ => ?_) A ψ hA
  · have l := lucky_le_calls (luck := fun _ _ => 1 / 2 ^ 448) (κ := 1 / 2 ^ 448) (by positivity) (fun _ _ => le_rfl) hA hψ
    rw [if_neg (fun ⟨_, _, _, _, x, _⟩ => by cases x), mul_zero, add_zero] at h
    exact h.trans (l.trans_eq (by push_cast; ring))
  by_cases hD : HitsZero D
  · rw [if_pos hD]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun u _ => by split_ifs <;> norm_num).trans ?_
    rw [Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _)
  rw [if_neg hD, add_zero]
  unfold Compressed.chance at dig
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at dig
  have three := sum_ite_mem_eq_ncard {u : Shown.sorts.Val | (Shown.base doms).dig u = 0} (1 : ℝ)
  refine (Finset.sum_le_sum fun u _ => ?_).trans (three.trans_le ?_)
  · by_cases x : HitsZero (D.put c u)
    · obtain ⟨s, l, w, v, a, z⟩ := x
      by_cases e : Cell.hash s l w = c
      · subst e
        obtain rfl : u = v := by simpa [DB.put] using a
        refine le_trans (by split_ifs <;> norm_num) (if_pos z).ge
      · exact absurd ⟨s, l, w, v, by rwa [DB.put, Function.update_of_ne e] at a, z⟩ hD
    · rw [if_neg x]; split_ifs <;> norm_num
  · rw [mul_one, mul_comm]; exact_mod_cast dig

theorem Proof.idealDepthZero : IdealDepthZero := by
  intro keys tables hk Mem _ _ _ k A ψ q d n hA hψ
  let G : Option Bool → Game Shown.sorts
    | none => foldGame keys tables | some true => innerGame ⟨8, 8⟩ | some false => innerGame ⟨10, 10⟩
  let s (st : Start Shown.sorts) : Option Bool := if lead st = some (Fields.word (inner8.vk.headD 0)) then some true else
    if lead st = some (Fields.word (inner10.vk.headD 0)) then some false else none
  have sh : Shares G (Shown.base doms) := by rintro (_ | _ | _) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have m8 : (⟨8, 8⟩ : Size) ∈ sizes := .head _
  have m10 : (⟨10, 10⟩ : Size) ∈ sizes := .tail _ (.head _)
  have R : ∀ i, Oracle.Rules (G i) InnerGame.nums := by
    rintro (_ | _ | _)
    exacts [fold_rules hk, rules_with (uniform _ doms) (ok_at m10 rfl), rules_with (uniform _ doms) (ok_at m8 rfl)]
  have ne {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : some (Fields.word a) ≠ some (Fields.word b) :=
    fun e => h (word_injOn ha hb (Option.some.inj e))
  have v8 : inner8.vk.headD 0 = 0x16bbb0e1c05cfaf4 := rfl
  have v10 : inner10.vk.headD 0 = 0x077b807cce26cd47 := rfl
  have names : ∀ i ch, (G i).runs ch → s ch.start = i := by
    rintro (_ | _ | _) ch h
    · obtain ⟨J, hJ, e⟩ := lead_fold h
      simp only [s, e, v8, v10]
      rw [if_neg (ne (by omega) (by norm_num) (by omega)), if_neg (ne (by omega) (by norm_num) (by omega))]
    · have e : lead ch.start = some (Fields.word (inner10.vk.headD 0)) := lead_inner m10 h
      simp only [s, e, v8, v10, if_true]
      rw [if_neg (ne (by norm_num) (by norm_num) (by norm_num))]
    · exact if_pos (lead_inner m8 h)
  have sub : ∀ D, BadZero keys tables D → (Oracle.pick G (Shown.base doms) s).Miss D ∨ HitsZero D := by
    rintro D (x | ⟨c, hc, x⟩ | x)
    · exact .inl (pick_miss sh none (names none) x)
    · simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      exacts [.inl (pick_miss sh (some true) (names (some true)) x), .inl (pick_miss sh (some false) (names (some false)) x),
        .inl (pick_miss sh (some false) (names (some false)) x)]
    · exact .inr x
  have one := ideal_of (pick_rules (s := s) sh none R) A ψ q d n hA hψ
  have split := (A.prob_mono_event_acc ψ sub).trans (A.prob_or ψ _ _)
  refine ⟨fun hq => split.trans (add_le_add (one.1 hq) (hits_classical A ψ d n (hq ▸ hA) hψ)),
    fun a e ha he => split.trans (add_le_add (one.2 a e ha he) ?_)⟩
  have ok : zeroNums.Ok := ⟨InnerGame.nums_ok.2.2.1.trans' (mul_nonneg (by norm_num) InnerGame.nums_ok.2.1),
    InnerGame.nums_ok.2.1, InnerGame.nums_ok.2.2.1, le_rfl, le_rfl⟩
  have pp : ∀ D, HitsZero D → ∀ D', D.Within D' → zeroSystem.PP D' := fun D ⟨s, l, w, u, hu, z⟩ D' hw =>
    (_root_.em _).imp_right fun h => ⟨h, _, u, hw _ _ hu, z⟩
  refine ((A.prob_mono_event_acc ψ pp).trans (Flow.lift _ _ Mem k _ _ (fun _ _ => zeroNums.κ) A ψ q d n a e zero_meets'
    (define_rows _ _ _ _ zero_meets' ok) ok (fun _ D' j _ h => zero_meets'.last D' j h) hA hψ ha he)).trans ?_
  have luck : A.lucky ψ (fun _ _ => zeroNums.κ) ≤ n / 2 ^ 448 :=
    (lucky_le_calls ok.1 (fun _ _ => le_rfl) hA hψ).trans (le_of_eq (by simp [zeroNums]; ring))
  generalize A.lucky ψ (fun _ _ => zeroNums.κ) = x at luck
  generalize zeroNums = N
  have amp0 (κ : ℝ) : 0 ≤ amp N q d n κ := by unfold amp r0; positivity
  have a1 := amp0 N.κ
  have a2 := amp0 0
  unfold yBound r0
  gcongr

theorem linked_mono {T} {G : Game T} {D D' : DB (Cell T) T.Val} (hw : D.Within D') : ∀ ch, G.Linked D ch → G.Linked D' ch ∧ ch.vals D = ch.vals D'
  | .first _, _ => ⟨trivial, rfl⟩
  | .next ch k m, ⟨a, u, hu, e⟩ => ⟨⟨(linked_mono hw ch a).1, u, hw _ _ hu, e⟩, by
      simp only [Chain.vals, (linked_mono hw ch a).2, hu, hw _ _ hu]⟩
theorem miss_mono' {T} {G : Game T} {D D' : DB (Cell T) T.Val} (hw : D.Within D') : G.Miss D → G.Miss D' := by
  rintro (⟨c, c', u, u', a, b, d, e⟩ | ⟨r, ⟨⟨l, ru, nm, lf, op⟩, u, hu, acc⟩, nh⟩)
  · exact .inl ⟨c, c', u, u', a, hw _ _ b, hw _ _ d, e⟩
  · refine .inr ⟨r, ⟨⟨(linked_mono hw _ l).1, ru, ⟨nm.1, fun i ρ hρ => ?_⟩, lf, fun p ws hp => ?_⟩, u, hw _ _ hu, (linked_mono hw _ l).2 ▸ acc⟩, nh⟩
    · obtain ⟨x, v, hv, y⟩ := nm.2 i ρ hρ
      exact ⟨x, v, hw _ _ hv, y⟩
    · obtain ⟨dg, ⟨lab, v, s, hv, e⟩, y⟩ := op p ws hp
      exact ⟨dg, ⟨lab, v, s, hw _ _ hv, e⟩, y⟩
theorem bad_mono keys tables {D D'} (hw : DB.Within D D') : BadZero keys tables D → BadZero keys tables D' := by
  rintro (x | ⟨c, hc, x⟩ | ⟨s, l, w, u, hu, z⟩)
  exacts [.inl (miss_mono' hw x), .inr (.inl ⟨c, hc, miss_mono' hw x⟩), .inr (.inr ⟨s, l, w, u, hw _ _ hu, z⟩)]
theorem bad_empty keys tables : ¬ BadZero keys tables (fun _ => none) := by
  rintro ((⟨_, _, _, _, _, h, _⟩ | ⟨_, ⟨_, _, h, _⟩, _⟩) | ⟨_, _, (⟨_, _, _, _, _, h, _⟩ | ⟨_, ⟨_, _, h, _⟩, _⟩)⟩ | ⟨_, _, _, _, h, _⟩) <;> cases h
theorem Proof.zeroBad : ZeroBad := ⟨fun F absent J f b hf ha h o n k w _ hD => bad_mono _ _ hD
  ((zeroShown F absent J f b hf ha h o n k w).imp_right (Or.imp_left fun x => ⟨_, size_mem _, x⟩)), bad_empty⟩

/-! ## Printed wins -/

/-- The seven words that a node holds of a salt. -/
def heldWords (σ : Salt) (i : Fin 7) : ℕ := (cleared i ((wordsOf (List.ofFn σ)).getD i 0)).val
theorem held_build {F T l} {σ : Salt} (hl : l.length ≤ 16384) (i : Fin 7) :
    ((saltOf (build F T l σ)).getD i 0).val = heldWords σ i := by
  have := i.2
  rw [saltOf, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, build_at hl,
    List.getD_append _ _ _ _ (by simp [-List.ofFn_succ, salt_words]; omega), List.getD_append_right _ _ _ _ (by simp),
    show 8 + i - _ = i.val by simp, heldWords]
theorem held_card (Y : Finset (Fin 7 → ℕ)) (X : Finset Salt) (hX : ∀ σ ∈ X, heldWords σ ∈ Y) :
    X.card ≤ Y.card * 32 := by
  rw [← Finset.card_range 32, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun σ => (heldWords σ, ((wordsOf (List.ofFn σ)).getD 5 0).val % 32))
    (fun σ h => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hX σ h, Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))⟩))
    fun σ _ τ _ e => ?_
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  refine List.ofFn_injective (MessageClaim.chunks8_inj 56 _ _ List.length_ofFn List.length_ofFn
    (List.map_injective_iff.2 (fun _ _ => BitVec.eq_of_toFin_eq) ?_))
  change wordsOf _ = wordsOf _
  refine List.ext_getElem (by rw [salt_words, salt_words]) fun i h1 h2 => ?_
  have hi : i < 7 := salt_words σ ▸ h1
  have := congrFun e1 ⟨i, hi⟩
  simp only [heldWords, cleared] at this
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]
  refine Fin.ext ?_
  split_ifs at this with h5
  · subst h5
    have a := ((wordsOf (List.ofFn σ)).getD 5 0).2
    have b := ((wordsOf (List.ofFn τ)).getD 5 0).2
    simp only [KeyLists.wd, Fin.val_ofNat] at this
    omega
  · exact this

open Common Aggregate.Descent in
theorem listed_le {Γ : Scheme} {Place : Type} {D : DigestScheme Place} {F : Form Γ D} {S : Shape} {Named : Type}
    (run : F.Held → Named → S.Run) (E : Descent.Out S → Prop) (X : Finset F.Salt) (Z : F.Player (Move S Named)) (q : ℕ)
    (ht : ∀ h m, E (out run h m) → ∃ x ∈ h.lists, x.2 ∈ X) (hq : ∀ z K T s, (Z.plays z K T s).Calls (fun _ => true) q) :
    pr (Descent.law run Z) E ≤ q * (X.card / Fintype.card F.Salt) := by
  rw [Descent.law, Descent.Proof.pr_map, Descent.Proof.pr_law]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]
  simp only [ENNReal.ofReal_natCast, challenge, bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw]
  refine (wp_mono _ fun a => mean_le D.world fun z _ => mean_le (unif F.Salt) fun s _ => ?_).trans (wp_const _ _).le
  exact le_trans (wp_mono _ fun r => ind_mono fun h => ht _ _ h)
    ((Descent.Proof.salts_le X _ q [] (hq _ _ _ _)).trans (by simp [ind]))

theorem Proof.printed : Printed := by
  intro F₀ J f b Y q j F Z hq
  obtain ⟨X, hX⟩ : ∃ X : Finset Salt, ∀ σ, σ ∈ X ↔ heldWords σ ∈ Y :=
    ⟨(Set.toFinite {σ | heldWords σ ∈ Y}).toFinset, fun _ => Set.Finite.mem_toFinset _⟩
  refine (listed_le (F := scheme F J f b) _ _ X Z q (fun h m w => ?a) hq).trans
    (mul_le_mul_of_nonneg_left ?b (Nat.cast_nonneg q))
  case a =>
    obtain ⟨⟨-, ⟨⟨⟨reg, -⟩, taken, -⟩, pub, -⟩, -⟩, mem⟩ := w
    have : heldWords m.1.salt ∈ Y := by
      refine (funext fun i => ?_ : _ = heldWords m.1.salt) ▸ mem
      refine (congrArg (fun p : Size × List ℕ => p.2.getD (14 + i) 0) pub).trans ?_
      exact ((pub_parts List.length_ofFn List.length_ofFn (by simp [saltOf])).1 i i.2).2.trans (held_build taken.1 i)
    rcases reg with reg | reg <;> exact ⟨_, reg, (hX _).2 this⟩
  have c : Nat.card Salt = 32 * 2 ^ 443 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul, show 32 = 2 ^ 5 from rfl, ← pow_add]
  rw [Fintype.card_eq_nat_card, show Nat.card (scheme F J f b).Salt = _ from c, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right _ (held_card Y X fun _ h => (hX _).1 h)).trans_eq (Nat.mul_assoc ..)

end Aggregate.Tree
