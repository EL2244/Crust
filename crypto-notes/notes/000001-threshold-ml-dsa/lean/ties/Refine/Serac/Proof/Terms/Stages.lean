import Refine.Serac.Proof.Terms.Base
/-! # Top, stages and Mask, for both kinds -/
noncomputable section
namespace Refine.Serac.Terms.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open Refine.NunatakCores (block deg slotE slotOf)
open Common (Bytes Vec)
open Refine.Serac.Proof Refine.SeedEngine.Proof
open _root_.SeedEngine (signed)
open _root_.MoulinCores (Place)
variable {π : Model} {sh : key.Share} {c : π.Crew} {S : ℕ} {j : π.Party} (layer : List Bytes) (d : Bytes)

/-! ## Elements of E -/
def Of (m : ℕ) (y : K) : Prop := ∃ a < 2 ^ m, inE m a = y
theorem Of.mul {m x y} (h : Degree m) (hx : Of m x) (hy : Of m y) : Of m (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, -, rfl⟩ := hy
  exact ⟨_, Rings.mulE_lt h ha b, Rings.inE_mulE h a b⟩
theorem Of.sub {m x y} (hx : Of m x) (hy : Of m y) : Of m (x - y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a ^^^ b, Nat.xor_lt_two_pow ha hb, by rw [sub_K, Rings.inE_xor]⟩
theorem Of.inverse {m x} (h : Degree m) (hx : Of m x) : Of m (Ring.inverse x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, e⟩ := Rings.inverse_inE h ha
  exact ⟨b, hb, e.symm⟩
theorem of_weight {m n U : ℕ} {a : K} (h : Degree m) (hn : n < 2 ^ m) (hU : U < 2 ^ n) {j : ℕ} (hj : j < n) (ha : Of m a) :
    Of m (weight (pointE m) a U j) := by
  refine prod_induction _ _ (fun _ _ => .mul h) ⟨1, Nat.one_lt_two_pow (by have := h.bounds; omega), digits_one _⟩ fun l hl => ?_
  have lt : l < n := by
    by_contra c
    have := (mem_members.1 (mem_of_mem_erase hl)).2
    rw [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at this
    exact absurd this (by simp)
  exact .mul h (ha.sub ⟨l + 1, by omega, rfl⟩) (.inverse h (.sub ⟨j + 1, by omega, rfl⟩ ⟨l + 1, by omega, rfl⟩))
theorem of_lane (m w : ℕ) (l : List U64) (i : ℕ) : Of m (lane m w l i) := by
  refine ⟨Nat.ofBits fun c : Fin m => bit l (64 * (c * w) + i), Nat.ofBits_lt_two_pow _, ?_⟩
  rw [inE, digits_eq _ (Nat.ofBits_lt_two_pow _)]
  exact sum_congr rfl fun c hc => by rw [Nat.testBit_ofBits_lt _ _ (mem_range.1 hc)]
theorem cast_bit (a : ℕ) : (a : ZMod 2) = (a.testBit 0).toNat := by
  rw [← ZMod.natCast_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one a with e | e <;> simp [e]
theorem pr_eq {p} (M : Tools p π) (h : Degree (deg p.cores)) {y : K} (hy : Of (deg p.cores) y) : M.prK y = (pr (deg p.cores) y).toNat := by
  obtain ⟨a, ha, rfl⟩ := hy
  rw [M.back.1 a ha, pr, coords_inE h ha, cast_bit]
theorem bit_foldl (l : List ℕ) (g : ℕ → ℕ) (n i : ℕ) : (((l.foldl (fun n a => n ^^^ g a) n).testBit i).toNat : ZMod 2) =
    (n.testBit i).toNat + (l.map fun a => (((g a).testBit i).toNat : ZMod 2)).sum := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Nat.testBit_xor, ← add_assoc]
    cases n.testBit i <;> cases (g a).testBit i <;> rfl
theorem toNat_one (b : Bool) : decide ((b.toNat : ZMod 2) = 1) = b := by cases b <;> rfl
theorem toNat_decide (x : ZMod 2) : ((decide (x = 1)).toNat : ZMod 2) = x := by revert x; decide
theorem filter_at {α : Type} (l : List α) (τ : α → Bool) {b : ℕ} (hb : b < l.length) (h : τ l[b]) :
    (l.filter τ)[((l.take b).filter τ).length]? = some l[b] ∧ (l.filter τ).take ((l.take b).filter τ).length = (l.take b).filter τ := by
  have e : l.filter τ = (l.take b).filter τ ++ l[b] :: (l.drop (b + 1)).filter τ := by
    conv_lhs => rw [← List.take_append_drop b l, List.drop_eq_getElem_cons hb, List.filter_append, List.filter_cons_of_pos h]
  constructor <;> rw [e] <;> simp
/-- Openers are signers. -/
theorem openers_sub (h : At π sh c S j) (i : Place) : π.openers c (π.slot i) ⊆ π.signers c := (h.models.ok.openers c _).1
theorem sum_openers {β : Type} [AddCommMonoid β] (h : At π sh c S j) (i : Place) (g : π.Party → β) :
    ∑ l ∈ (π.openers c (π.slot i)).erase j, g l = ∑ l ∈ (π.signers c).erase j, if l ∈ π.openers c (π.slot i) then g l else 0 := by
  rw [← sum_filter]
  exact sum_congr (by ext l; simp only [mem_erase, mem_filter]; exact ⟨fun a => ⟨⟨a.1, openers_sub h i a.2⟩, a.2⟩, fun a => ⟨a.1.1, a.2⟩⟩) fun _ _ => rfl
theorem other_of (h : At π sh c S j) {l : ℕ} (hl : l ∈ (padsOf sh layer S d).others) :
    ∃ lt : l < π.N, (⟨l, lt⟩ : π.Party) ∈ π.signers c ∧ (⟨l, lt⟩ : π.Party) ≠ j := by
  obtain ⟨hl, ne⟩ := List.mem_filter.1 hl
  obtain ⟨lt, m⟩ := lt_of_listed (is_signers h.share.group.row h.models h.crew) hl
  exact ⟨lt, m, fun e => by simp [← e, padsOf, ← h.me] at ne⟩
theorem sum_pads {β : Type} [AddCommMonoid β] (h : At π sh c S j) (g : π.Party → β) :
    ∑ l ∈ (π.signers c).erase j, g l = ((padsOf sh layer S d).others.map (entry g)).sum := by
  rw [sum_others (is_signers h.share.group.row h.models h.crew), h.me]; rfl

theorem top_core (h : At π sh c S j) (M : Tools sh.group.profile π) (a : attempts.Attempt) (y : Sym2 π.Party → Place × Fin 4 → ZMod 2)
    (hy : Padded c j y (TopPad sh layer S d)) : let p := sh.group.profile
    topMessage sh layer S d a = writeTop sh S fun e => let O := π.openers c (π.slot e.1)
      if j ∈ O then M.prK (M.ptsK.weight (slotE p.cores (slotOf p.cores (block p.cores) (e.1.val % block p.cores))) O j *
        lane (deg p.cores) 24 (a.w.val[e.2.val]!).val e.1.val) + ∑ l ∈ O.erase j, signed j l (y s(j, l) e) else 0 := by
  intro p
  have hp : Row p := h.share.group.row
  have z : stages p * block p.cores = 1536 := hp.cores.block_eq.1
  have sizes : π.N = N p := h.models.sizes.1
  rw [topMessage, writeTop, ← List.zipIdx_map_fst 0 (own sh S), List.flatMap_map, List.zipIdx_map_fst]
  refine List.flatMap_congr fun ⟨x, b⟩ hx => congrArg _ ?_
  obtain ⟨hb, rfl⟩ : ∃ hb : b < (own sh S).length, (own sh S)[b] = x := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hx)
  obtain ⟨mem, opens⟩ := List.mem_filter.1 (List.getElem_mem hb)
  generalize ex : (own sh S)[b] = x at *
  refine Nat.eq_of_testBit_eq fun i => ?_
  dsimp only
  rw [Nat.testBit_mod_two_pow, topOn, Nat.testBit_ofBits]
  split
  swap
  · simp [*]
  rename_i hi
  have size := blocks_size hp x mem
  have within := blocks_within hp x mem
  have k := Nat.mod_lt i (show 0 < x.2.1 by omega)
  have s0 : 0 < stages p := hp.stages.1
  have st := Nat.mod_lt (i / x.2.1) s0
  have e4 : i / x.2.1 / stages p < 4 := by
    rw [Nat.div_lt_iff_lt_mul s0, Nat.div_lt_iff_lt_mul (by omega)]; exact hi
  have l6 : i / x.2.1 % stages p * block p.cores + x.1 + i % x.2.1 < 6 * 256 := by
    have := Nat.mul_le_mul_right (block p.cores) (Nat.succ_le_of_lt st)
    rw [Nat.succ_mul, z] at this
    omega
  have at' := blockAt_eq hp mem (i / x.2.1 % stages p) k
  have is := is_openers hp h.models h.crew ⟨_, l6⟩
  rw [entry₂_of_lt _ l6 e4, if_pos ((is.2.2 j).2 (by rw [at', h.me]; exact opens)), decide_eq_true hi, Bool.true_and, ← toNat_one (Nat.testBit _ _),
    bit_foldl, weightK M is, at', sum_openers h, sum_pads layer d h, pr_eq M hp.cores.degree.1, topBits, Nat.testBit_ofBits, dif_pos hi, h.me]
  · congr 3
    refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
    obtain ⟨lt, m, ne⟩ := other_of layer d h hl
    rw [entry_of_lt _ lt, topPad, getElem!_pos _ b hb, ex]
    have iff := is.2.2 ⟨l, lt⟩
    rw [at'] at iff
    by_cases o : x.2.2.testBit l
    · obtain ⟨f1, f2⟩ := filter_at (own sh S) (·.2.2.testBit l) hb (by rw [ex]; exact o)
      have pad := congrArg (·.testBit i) (hy _ m ne _ _ f1)
      simp only [common, f2, ex, Nat.testBit_mod_two_pow, topOn, Nat.testBit_ofBits, dif_pos hi, decide_eq_true hi, Bool.true_and] at pad
      rw [if_pos o, if_pos (iff.2 o), ← pad, toNat_decide, entry₂_of_lt _ l6 e4, SeedEngine.signed]
      split
      exacts [rfl, (CharTwo.neg_eq _).symm]
    · rw [if_neg o, if_neg (mt iff.1 o)]; simp
  · have dg := hp.cores.degree
    have sl := hp.cores.slotOf_lt (n := block p.cores) (.inr rfl) ((i / x.2.1 % stages p * block p.cores + x.1 + i % x.2.1) % block p.cores)
    refine .mul dg.1 (of_weight (n := π.N) dg.1 (by rw [sizes, N]; omega) (at' ▸ is.2.1) j.2 ?_) (of_lane ..)
    rw [NunatakCores.slotE]
    split
    exacts [⟨0, Nat.two_pow_pos _, digits_zero _⟩, ⟨_, by dsimp only; omega, rfl⟩]

theorem pad_blocks (t : Tape) (σ : ℤ) (τ : Part → Bool) (A B : Part → List Fq) (os : List Part) (hA : ∀ x ∈ os, (A x).length = x.2.1) (i e : ℕ)
    (h : ((os.filter τ).mapM fun x => padQ t 1 (.replicate x.2.1 0)) i = some ((os.filter τ).map B, e)) :
    ((os.zip (os.map A)).mapM fun x => if τ x.1 then padQ t σ x.2 else (pure x.2 : Draws _)) i =
      some (os.map fun x => if τ x then List.zipWith (fun v y => v + σ • y) (A x) (B x) else A x, e) := by
  induction os generalizing i with
  | nil => cases h; rfl
  | cons x os ih =>
    have ih := ih fun y hy => hA y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, List.zip_cons_cons, List.mapM_cons, List.map_cons]
    cases hτ : τ x
    · rw [List.filter_cons_of_neg (by simp [hτ])] at h
      have := ih i h
      simp only [pure] at this
      simp [Bind.bind, StateT.bind, pure, StateT.pure, this]
    · rw [List.filter_cons_of_pos hτ, List.mapM_cons, List.map_cons] at h
      simp only [Bind.bind, StateT.bind, pure, StateT.pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at h
      obtain ⟨⟨u, k⟩, h1, ⟨v, k'⟩, h2, ⟨rfl, rfl⟩, rfl⟩ := h
      have := ih k h2
      simp only [pure] at this
      simp [Bind.bind, StateT.bind, pure, StateT.pure, padQ_eq t σ (A x), hA x (by simp), h1, this]
theorem foldlM_map {ι β γ : Type} [AddCommMonoid β] (l : List ι) (φ : β → γ) (step : γ → ι → Option γ) (g : ι → β)
    (h : ∀ i ∈ l, ∀ x, step (φ x) i = some (φ (x + g i))) (x : β) : l.foldlM step (φ x) = some (φ (x + (l.map g).sum)) := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp [List.foldlM_cons, h a (by simp), ih (fun i hi => h i (by simp [hi])), add_assoc]

theorem stage_core (h : At π sh c S j) (s : ℕ) (hs : s < stages sh.group.profile) (rest : List Fq) (hr : rest.length = block sh.group.profile.cores)
    (y : Sym2 π.Party → Vec 6 Fq) (hy : Padded c j y (StagePad sh layer S d s)) (m : Vec 6 Fq)
    (hm : ∀ i : Place, i.val / block sh.group.profile.cores = s → j ∈ π.openers c (π.slot i) →
      m i = weight pointQ 0 (blockAt sh.group.profile S i.val).2.2 sh.me.val * rest[i.val % block sh.group.profile.cores]! +
        ∑ l ∈ (π.openers c (π.slot i)).erase j, signed j l (y s(j, l) i)) :
    stageMessage sh layer S d s rest = some (writeStage sh S s m) := by
  have hp := h.share.group.row
  have z := hp.cores.block_eq
  generalize ep : sh.group.profile = p at hs hr hm hp z
  have place : ∀ x ∈ own sh S, ∀ k < x.2.1, s * block p.cores + x.1 + k < 6 * 256 ∧ blockAt p S (s * block p.cores + x.1 + k) = x ∧
      (s * block p.cores + x.1 + k) / block p.cores = s ∧ (s * block p.cores + x.1 + k) % block p.cores = x.1 + k := fun x hx k hk => by
    have mem : x ∈ blocks p S := ep ▸ (List.mem_filter.1 hx).1
    have within := blocks_within hp x mem
    have := Nat.mul_le_mul_right (block p.cores) (Nat.succ_le_of_lt hs)
    rw [Nat.succ_mul, z.1] at this
    refine ⟨by omega, blockAt_eq hp mem s hk, ?_, ?_⟩
    · rw [add_assoc, mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    · rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have same : ∀ m m' : Vec 6 Fq, ∀ x ∈ own sh S, (∀ k < x.2.1, ∀ lt, m ⟨s * block p.cores + x.1 + k, lt⟩ = m' ⟨_, lt⟩) →
      lowOn sh s x m = lowOn sh s x m' := fun m m' x hx e => List.map_congr_left fun k hk => by
    have lt := (place x hx k (List.mem_range.1 hk)).1
    rw [ep, entry_of_lt _ lt, entry_of_lt _ lt, e k (List.mem_range.1 hk)]
  have is := fun i => is_openers (ep ▸ hp) h.models h.crew i
  let m₀ : Vec 6 Fq := fun i => weight pointQ 0 (blockAt p S i.val).2.2 sh.me.val * rest[i.val % block p.cores]!
  have start : ((own sh S).map fun x => ((rest.drop x.1).take x.2.1).map (weight pointQ 0 x.2.2 sh.me.val * ·)) =
      (own sh S).map fun x => lowOn sh s x m₀ := List.map_congr_left fun x hx => by
    have within := blocks_within hp x (ep ▸ (List.mem_filter.1 hx).1)
    refine List.ext_getElem (by simp [lowOn]; omega) fun k h1 h2 => ?_
    obtain ⟨lt, at', -, md⟩ := place x hx k (by simpa [lowOn] using h2)
    have hk : k < x.2.1 := by simpa [lowOn] using h2
    simp only [lowOn, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, ep, entry_of_lt _ lt, m₀, at', md]
    rw [getElem!_pos rest _ (by omega)]
  rw [stageMessage]
  dsimp only
  rw [start, foldlM_map _ (fun m => (own sh S).map fun x => lowOn sh s x m) _
    (entry fun l i => if l ∈ π.openers c (π.slot i) then signed j l (y s(j, l) i) else 0), ← sum_pads layer d h, Option.map_some, writeStage,
    List.flatMap_def]
  · refine congrArg (fun v => some (qBytes (List.flatten v))) (List.map_congr_left fun x hx => same _ _ x hx fun k hk lt => ?_)
    obtain ⟨-, at', dv, -⟩ := place x hx k hk
    rw [hm _ dv (((is _).2.2 j).2 (by rw [ep, at', h.me]; exact (List.mem_filter.1 hx).2)), sum_openers h, Pi.add_apply, Finset.sum_apply]
  · intro l hl m
    obtain ⟨lt, mem, ne⟩ := other_of layer d h hl
    have pad := hy _ mem ne
    rw [StagePad, StateT.run', Option.map_eq_map, Option.map_eq_some_iff] at pad
    obtain ⟨⟨v, e⟩, h1, h2⟩ := pad
    dsimp only at h2
    rw [StateT.run', pad_blocks _ _ (·.2.2.testBit l) _ (fun x => lowOn sh s x (y s(j, ⟨l, lt⟩))) _ (fun x _ => by simp [lowOn]) 0 e (h2 ▸ h1),
      entry_of_lt _ lt]
    refine congrArg some (List.map_congr_left fun x hx => ?_)
    have iff : ∀ k < x.2.1, ∀ lt', (⟨l, lt⟩ : π.Party) ∈ π.openers c (π.slot ⟨s * block p.cores + x.1 + k, lt'⟩) ↔ x.2.2.testBit l :=
      fun k hk lt' => by rw [(is _).2.2, ep, (place x hx k hk).2.1]
    split
    · refine List.ext_getElem (by simp [lowOn]) fun k h1 h2 => ?_
      have hk : k < x.2.1 := by simpa [lowOn] using h2
      simp only [lowOn, List.getElem_zipWith, List.getElem_map, List.getElem_range, ep, entry_of_lt _ (place x hx k hk).1, Pi.add_apply,
        if_pos ((iff k hk _).2 ‹_›), signed_eq, NunatakCores.Pads.sign, padsOf, h.me]
      congr
    · exact same _ _ x hx fun k hk lt' => by rw [Pi.add_apply, if_neg (mt (iff k hk lt').1 ‹_›), add_zero]

theorem mask_core (h : At π sh c S j) (point : Fp) (y : Sym2 π.Party → Fp) (hy : Padded c j y (MaskPad sh layer S d)) :
    maskMessage sh layer S d point = some (pBytes [weight pointP 0 S sh.me.val * point + ∑ l ∈ (π.signers c).erase j, signed j l (y s(j, l))]) := by
  have is := is_signers h.share.group.row h.models h.crew
  rw [maskMessage, foldlM_add _ _ (entry fun l => signed j l (y s(j, l))), sum_others is, h.me, mul_comm]
  · rfl
  · intro l hl x
    obtain ⟨hl, ne⟩ := List.mem_filter.1 hl
    obtain ⟨lt, m⟩ := lt_of_listed is hl
    have := hy _ m fun e => by simp [← e, padsOf, ← h.me] at ne
    rw [MaskPad, Option.map_eq_some_iff] at this
    obtain ⟨z, hz, e⟩ := this
    rw [hz, entry_of_lt _ lt, signed_eq, ← e, h.me]
    simp only [NunatakCores.Pads.sign, padsOf, Option.map_some, zsmul_eq_mul]
    congr

theorem ofFn_map_get {α β : Type} [Inhabited α] (l : List α) {n : ℕ} (h : l.length = n) (φ : α → β) :
    List.ofFn (fun i : Fin n => φ l[i.val]!) = l.map φ := by
  subst h
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp
theorem forms_holds : Forms := by
  intro π sh M n b a x u κ w p hs hk hu
  refine ⟨?_, fun y μ hy i hi hx => ?_⟩
  · have hg := hs.gamma.1
    have e1 := ofFn_map_get u hu inSix
    have e2 := ofFn_map_get (resPs sh.gamma.val) (n := 128) (by rw [resPs, List.length_map, hg]) inSix
    have d : ∀ a b : List Fp, dot (a.map inSix) (b.map inSix) = inSix (dot b a) := fun a b => by
      rw [dot, dot, List.zipWith_comm, List.zipWith_map, inSix, map_list_sum, List.map_zipWith]
      simp only [map_mul, mul_comm, inSix]
    rw [statistic, inSix_add, inSix_add, ← d, ← d, ← e1, ← e2, ← masked_spread _ _ _ fun i => inSix (resPs sh.gamma.val)[i]!, ← hk]
    rfl
  · have z := (show Row p from hs.group.row).cores.block_eq
    have lt : i.val % block p.cores < y.points.val.length := by rw [hy.points.1]; exact Nat.mod_lt _ (by omega)
    obtain ⟨t, ht⟩ := z.2.1
    have div := Nat.div_add_mod i.val (block p.cores)
    have e : (sh.s2.val.drop (y.stage.val * (block p.cores / 256)))[i.val % block p.cores / 256]! = sh.s2.val[i.val / 256]! := by
      rw [List.getElem!_drop, ← hi]
      congr 1
      generalize i.val % block p.cores = r at *
      generalize i.val / block p.cores = s at *
      rw [← div, ht, Nat.mul_div_cancel_left _ (by norm_num), mul_assoc, Nat.mul_add_div (by norm_num), mul_comm]
    have e' : i.val % block p.cores % 256 = i.val % 256 := Nat.mod_mod_of_dvd _ z.2.1
    change inF (x i) - 16 * Common.scale (chal w) (fun l : Fin (6 * 256) => inF (plain sh.s2.val l.val)) i = _
    rw [scale_plain, hx, restOf, NunatakCores.shifted, getElem!_pos (List.mapIdx _ _) _ (by simpa using lt), List.getElem_mapIdx, e, e', resQ,
      getElem!_pos (List.map res _) _ (by simpa using lt), List.getElem_map, show (16 : F) = inF 16 from (map_ofNat (AdjoinRoot.of _) 16).symm,
      ← inF_mul, ← inF_sub]
    congr 1
    ring

end Refine.Serac.Terms.Proof
