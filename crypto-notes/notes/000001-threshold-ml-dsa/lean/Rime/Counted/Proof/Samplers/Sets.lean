import Rime.Counted.Proof.Library.BytesPack
import Rime.Counted.Proof.Samplers.Base
open Cost Rime.Encoding
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Finset Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Pair q)
open Cost.Data (code)
open Rime.Counted.Library.Programs (Le)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' n : ℕ}

theorem bit_setNo (S : Finset (Fin n)) (i : ℕ) : (setNo S).testBit i = decide (∃ h : i < n, ⟨i, h⟩ ∈ S) := by
  have e : setNo S = ∑ j ∈ S.map Fin.valEmbedding, 2 ^ j := by rw [sum_map]; rfl
  have := congrArg (i ∈ ·) (toFinset_bitIndices_sum_two_pow (S.map Fin.valEmbedding))
  simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_map, Fin.valEmbedding_apply, eq_iff_iff] at this
  rw [e, Bool.eq_iff_iff, this, decide_eq_true_iff]
  exact ⟨fun ⟨j, h, e⟩ => e ▸ ⟨j.2, h⟩, fun ⟨h, g⟩ => ⟨_, g, rfl⟩⟩
theorem setNo_lt (S : Finset (Fin n)) : setNo S < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i h => by rw [bit_setNo]; simp; omega
instance injSets : Inj (Sets n k) := ⟨fun S S' e => Subtype.ext (by
  have : setNo S.1 = setNo S'.1 := num.inj e
  ext i; have h := bit_setNo S.1 i; rw [this, bit_setNo] at h; simpa using h.symm)⟩
instance smallSets [h : Fact (n ≤ 5)] : _root_.Cost.Small (Sets n k) 6 := ⟨fun S => Nat.succ_le_succ (Nat.size_le.2
  ((setNo_lt S.1).trans_le (Nat.pow_le_pow_right two_pos h.out)))⟩
instance [h : Fact (n ≤ 5)] : Tight (Sets n k) 6 := ⟨Small.out⟩
theorem mem_sets (C : Sets n k) : C ∈ sets n k := by
  refine List.mem_filterMap.2 ⟨setNo C.1, List.mem_range.2 (setNo_lt _), ?_⟩
  have : (univ.filter fun i : Fin n => (setNo C.1).testBit i) = C.1 := by ext i; simp [bit_setNo]
  simp only [this, C.2, dif_pos]
theorem nodup_sets : (sets n k).Nodup := by
  refine List.Pairwise.filterMap _ (fun _ _ r => r) (List.nodup_range.pairwise_of_forall_ne fun a ha b hb e x hx y hy h => e ?_)
  simp only at hx hy
  split_ifs at hx hy
  have k := congrArg Subtype.val ((Option.some.inj hx).trans (h.trans (Option.some.inj hy).symm))
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases c : i < n
  · have := congrArg ((⟨i, c⟩ : Fin n) ∈ ·) k; simpa using this
  · rw [Nat.testBit_lt_two_pow ((List.mem_range.1 ha).trans_le (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.testBit_lt_two_pow ((List.mem_range.1 hb).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
theorem length_sets (h : n ≤ 5) : (sets n k).length ≤ 10 := by
  refine nodup_sets.length_le_card.trans ?_
  rw [Fintype.card_subtype, ← powerset_univ, ← powersetCard_eq_filter, card_powersetCard, card_univ, Fintype.card_fin]
  exact (Nat.choose_le_choose k h).trans ((Nat.choose_le_middle k 5).trans (by decide))
theorem sum_sets [AddCommMonoid β] {d : Fintype (Sets n k)} (f : Sets n k → β) : ∑ C ∈ @univ _ d, f C = ((sets n k).map f).sum := by
  rw [← List.sum_toFinset _ nodup_sets]; exact sum_congr (by ext C; simp [mem_sets]) fun _ _ => rfl
theorem sets_made (n k : ℕ) : Made 71 fun c => n ≤ 5 → ∀ E v, Ev E v (sets n k) (many (sized 6) 10) c 71 := by
  by_cases h : n ≤ 5
  · have : Fact (n ≤ 5) := ⟨h⟩
    have p : many (sized 6) 10 (sets n k) (code (sets n k)) := (many_code fun x _ => ⟨rfl, Small.out x⟩).le (length_sets h)
    have s := (code_of_many p).2; have := length_sets (k := k) h
    exact ⟨quote (code (sets n k)), fun _ E v => ⟨_, _, run_quote E v _, p, by omega⟩, by rw [size_quote]; omega⟩
  · exact ⟨.id, fun g => absurd g h, by decide⟩
variable [h5 : Fact (n ≤ 5)]
instance evSets : Ev E v (sets n k) (many (sized 6) 10) (sets_made n k).code 71 := (sets_made n k).spec h5.out E v
instance evParts {G : Setting} [h : Fact (G.n ≤ 5)] : Ev E v (pieceSets G) (many (sized 6) 10) (sets_made G.n (G.t - 1)).code 71 := evSets
instance evAllSets {p : Sets n k → Prop} [h : Ev E v (∀ C ∈ sets n k, p C) (sized a) c m] : Ev E v (∀ C, p C) (sized 2) c m :=
  h.test (by simp [mem_sets])

omit h5 in
instance evStar {x : Caps} [h : Fact (x.ρ.n ≤ 5)] : Ev E v x.U (sized 6) (cst 5 (setNo x.U.1)) 6 :=
  (ev_cst (N := 31) (Nat.le_of_lt_succ ((setNo_lt _).trans_le (Nat.pow_le_pow_right two_pos h.out))) (by decide)).as
    fun _ p => ⟨p.1, p.1 ▸ Small.out x.U⟩
omit h5 in
instance evLeader {x : Caps} [h : Fact (x.ρ.n ≤ 5)] : Ev E v x.dl (sized 4) (cst 3 x.dl) 4 :=
  (ev_cst (N := 5) (x.dl.2.le.trans h.out) (by decide)).as fun _ p => ⟨p.1, p.1 ▸ fin_size (b := 3) (by have := h.out; omega) x.dl⟩

section
variable {i j : Fin n} {T T' : Finset (Fin n)}
omit h5 in
theorem mem_bit : (setNo T / 2 ^ i.val % 2 ^ 1 = 1) ↔ i ∈ T := by
  have := bit_setNo T i; rw [Nat.testBit_eq_decide_div_mod_eq] at this; simpa using this
theorem member_made : Made 20 fun c => ∀ E (s i : ℕ) u w, sized 6 s u → sized 4 i w →
    Ev E (pair u w) (s / 2 ^ i % 2 ^ 1 = 1) (sized 2) c 40 :=
  ⟨_, fun E s i u w p p' => by
    have : Has _ s u := ⟨p⟩; have : Has _ i w := ⟨p'⟩
    exact Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem party_size (i : Fin n) : (code i).size ≤ 4 := Nat.succ_le_succ (Nat.size_le.2 (by have := h5.out; omega))
instance evMember {S : Sets n k} [h : Ev E v S (sized a) c m] [h' : Ev E v i (sized b) c' m'] :
    Ev E v (i ∈ S.1) (sized 2) (.comp member_made.code (.pair c c')) (m + m' + 1 + 40 + 1) :=
  (h.via h' fun u w p p' => member_made.spec E _ _ u w ⟨p.1, p.1 ▸ Small.out S⟩ ⟨p'.1, p'.1 ▸ party_size i⟩).test mem_bit
instance evCorrupt {W : World n} [h' : Ev E v i (sized b) c' m'] :
    Ev E v (i ∈ W.C) (sized 2) (.comp member_made.code (.pair (cst 5 (setNo W.C)) c')) (6 + m' + 1 + 40 + 1) :=
  have l : setNo W.C ≤ 31 := Nat.le_of_lt_succ ((setNo_lt _).trans_le (Nat.pow_le_pow_right two_pos h5.out))
  ((ev_cst l (by decide)).via h' fun u w p p' => member_made.spec E _ _ u w (sized_le (by rw [wd_eq]; decide) (upto_sized p))
    ⟨p'.1, p'.1 ▸ party_size i⟩).test mem_bit
omit h5
instance evHonest {G : Setting} {i : Party G} [h : Ev E v (¬ i ∈ G.W.C) (sized a) c m] : Ev E v (Honest i) (sized a) c m := h
variable {d : ∀ a b : Fin n, PLift (Decidable (a = b))}
instance evErase [h : Ev E v (¬ i = j ∧ i ∈ T) (sized a) c m] : Ev E v (i ∈ @erase _ (fun a b => (d a b).down) T j) (sized 2) c m :=
  h.test (@mem_erase _ (fun a b => (d a b).down) ..).symm
instance evSdiff [h : Ev E v (i ∈ T ∧ ¬ i ∈ T') (sized a) c m] :
    Ev E v (i ∈ @SDiff.sdiff _ (@Finset.instSDiff _ fun a b => (d a b).down) T T') (sized 2) c m :=
  h.test (@mem_sdiff _ (fun a b => (d a b).down) ..).symm
class Chosen (T : Finset (Fin n)) : Prop where
instance [Chosen T] : Chosen (@erase _ (fun a b => (d a b).down) T j) := ⟨⟩
instance : Chosen (@SDiff.sdiff _ (@Finset.instSDiff _ fun a b => (d a b).down) T T') := ⟨⟩
theorem sum_mem [AddCommMonoid β] (f : Fin n → β) : ∑ j ∈ T, f j = ∑ j, if j ∈ T then f j else 0 := by
  rw [← sum_filter]; simp
instance evSumMem [AddCommMonoid β] {f : Fin n → β} {r} [Chosen T] [h : Ev E v (∑ j, if j ∈ T then f j else 0) r c m] :
    Ev E v (∑ j ∈ T, f j) r c m := sum_mem f ▸ h
end

section
variable {f : Sets n k → α} {r r' : _root_.Cost.Rep α}
theorem bySets_of_code [Data α] (h : ∀ C, r (f C) (code (f C))) : bySets r f (code f) :=
  (many_code fun x e => by obtain ⟨C, -, rfl⟩ := List.mem_map.1 e; exact h C).le (by simpa using length_sets h5.out)
omit h5 in
theorem Samplers.many_exact [Data α] (s : ∀ x w, r x w → w = code x) : ∀ {l : List α} {w}, many r b l w → w = code l
  | [], _, h => many_nil.1 h
  | x :: l, _, h => by obtain ⟨u, t, rfl, g, g'⟩ := h.split; rw [s _ _ g, many_exact s g']; rfl
export Rime.Counted.Samplers (many_exact)
omit h5 in
theorem many_mem : ∀ {l : List α} {w}, many r b l w → ∀ x ∈ l, ∃ u, r x u
  | y :: l, _, h, x, e => by
    obtain ⟨u, t, rfl, g, g'⟩ := h.split
    rcases List.mem_cons.1 e with rfl | e
    exacts [⟨u, g⟩, many_mem g' x e]
variable [Data α] {P : α → Prop}
instance subSets : _root_.Cost.Sub (exact : _root_.Cost.Rep (Sets n k → α)) (bySets exact) := ⟨fun _ _ h => h ▸ bySets_of_code fun _ => rfl⟩
instance subOnSets : _root_.Cost.Sub (onSets P : _root_.Cost.Rep (Sets n k → α)) (bySets (coded P)) := ⟨fun _ _ h => h.1 ▸ bySets_of_code fun C => ⟨rfl, h.2 C⟩⟩
instance subSizedSets : _root_.Cost.Sub (sized a : _root_.Cost.Rep (Sets n k → α)) (bySets (sized a)) := ⟨fun f _ h => h.1 ▸ bySets_of_code fun C =>
  ⟨rfl, (part_le (List.mem_map_of_mem (mem_sets C))).trans (h.1 ▸ h.2)⟩⟩
instance (priority := 440) evSetsExact [h : Ev E v f exact c m] : Ev E v f (bySets exact) c m := h.into
instance (priority := 440) evSetsOn [h : Ev E v f (onSets P) c m] : Ev E v f (bySets (coded P)) c m := h.into
instance (priority := 440) evSetsSized [h : Ev E v f (sized a) c m] : Ev E v f (bySets (sized a)) c m := h.into
omit h5
instance subOnExact : _root_.Cost.Sub (onSets P : _root_.Cost.Rep (Sets n k → α)) exact := ⟨fun _ _ h => h.1⟩
instance subSetsExact [s : _root_.Cost.Sub r exact] : _root_.Cost.Sub (bySets r : _root_.Cost.Rep (Sets n k → α)) exact := ⟨fun _ _ h => many_exact s.out h⟩
instance subSetsOn [s : _root_.Cost.Sub r (coded P)] : _root_.Cost.Sub (bySets r : _root_.Cost.Rep (Sets n k → α)) (onSets P) := ⟨fun f _ h =>
  ⟨many_exact (fun x w g => (s.out x w g).1) h, fun C => let ⟨_, g⟩ := many_mem h _ (List.mem_map_of_mem (mem_sets C)); (s.out _ _ g).2⟩⟩
omit [Data α]
instance (priority := 300) evBySets [h : Ev E v ((sets n k).map f) (many r 10) c m] : Ev E v (fun C => asIs (f C)) (bySets r) c m :=
  h.as fun _ => id
theorem setsIn_made (n k : ℕ) : Made 200 fun c => n ≤ 5 → ∀ (α : Type) E (r : _root_.Cost.Rep α) (f : Sets n k → α) w, bySets r f w →
    Ev E w f (table r) c 900 := by
  apply Exists.intro
  refine ⟨fun h5 α E r f w p => ?_, ?_⟩
  · have : Fact (n ≤ 5) := ⟨h5⟩
    refine Ev.le (Ev.comp (m' := 1) (c' := .snd) (e := ()) (r := fun _ s => table r f s.snd)
      (Ev.walk (c'' := .pair (.comp .snd (.comp .fst (.comp .snd .fst))) (ap .put (.comp .snd (.comp .snd .fst))
          (.pair .snd (.comp .fst (.comp .fst (.comp .snd .fst)))))) (m'' := 50) (x := ()) (s₀ := fun _ s => s = pair w (num 0))
        (fun d s => ∃ t, sets n k = d ++ t ∧ many r 10 (t.map f) s.fst ∧ ∀ C ∈ d, r (f C) (s.snd.get (code C).path))
        evSets (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E w () _ (.pair .id (.num 0)) 3) (fun _ e => e ▸ ⟨_, rfl, p, by simp⟩)
        (fun d y t e u s g ⟨t', e', g₁, g₂⟩ => ?_) fun s ⟨_, _, _, g⟩ C => g C (mem_sets C)) fun _ g => ⟨_, _, rfl, g, le_rfl⟩)
      (by decide +kernel)
    obtain rfl : t' = y :: t := List.append_cancel_left (e'.symm.trans e)
    obtain ⟨a, b, e₁, g₃, g₄⟩ := g₁.split
    refine ⟨pair s.fst.snd (s.snd.put u.path s.fst.fst), _, rfl, ⟨t, by simp [e], by rw [e₁]; exact g₄, fun C hC => ?_⟩, ?_⟩
    · change r _ ((s.snd.put u.path s.fst.fst).get _)
      rw [g.1, get_put, e₁]
      split_ifs with e₂
      · rw [Inj.out e₂]; exact g₃
      · exact g₂ C (by simpa [show C ≠ y from fun e₃ => e₂ (e₃ ▸ rfl)] using hC)
    · have := g.2; simp only [fst, snd]; omega
  · exact Sized.out.trans (by decide +kernel)
include h5 in
instance (priority := 340) evSetsIn [h : Ev E v f (bySets r) c m] : Ev E v f (table r) (.comp (setsIn_made n k).code c) (m + 900 + 1) :=
  h.comp ((setsIn_made n k).spec h5.out α E r f)
theorem setsOut_made (n k : ℕ) : Made 200 fun c => n ≤ 5 → ∀ (α : Type) E (r : _root_.Cost.Rep α) (f : Sets n k → α) w, table r f w →
    Ev E w f (bySets r) c 1000 :=
  ⟨_, fun h5 α E r f w p => by
    have : Fact (n ≤ 5) := ⟨h5⟩; have : Has _ f w := ⟨p⟩
    exact Ev.le (evBySets (f := f) (h := inferInstance)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
include h5
theorem Ev.setsOut (h : Ev E v f (table r) c m) : Ev E v f (bySets r) (.comp (setsOut_made n k).code c) (m + 1000 + 1) :=
  h.comp ((setsOut_made n k).spec h5.out α E r f)
instance (priority := 1100) evUpdateSets {d : ∀ a b : Sets n k, PLift (Decidable (a = b))} {C : Sets n k} {y : α} {r''}
    [h : Ev E v f (table r) c m] [h' : Ev E v C (sized b) c' m'] [h'' : Ev E v y r' c'' m''] [j : Join r r' r''] :
    Ev E v (@Function.update _ _ (fun a b => (d a b).down) f C y) (bySets r'')
      (.comp (setsOut_made n k).code (ap .put c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + 2 * b + 1 + 1000 + 1) :=
  Ev.setsOut inferInstance
end
end Rime.Counted
