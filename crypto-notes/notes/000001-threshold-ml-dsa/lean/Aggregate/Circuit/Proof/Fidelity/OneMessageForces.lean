import Aggregate.Circuit.Proof.Fidelity.InnerWords
import Aggregate.Circuit.Proof.Fidelity.OneMessageForcesSteps
open Aggregate.Iop.Fidelity.OneMessage Aggregate.Iop.Fields Aggregate.Iop.Inner.Tables Aggregate.Iop.MessageClaim Aggregate.Iop.OneMessageInner

open Finset hiding val
open Classical

namespace Aggregate.Iop.Fidelity.Top

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

open Aggregate.Iop.Fidelity.Shown.End in
theorem word_bits (k : K) : Fields.word (BitVec.ofNat 64 (Ran.num k)).toNat = k := by
  obtain ⟨w, hw, rfl⟩ := exists_word k
  rw [num_word hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]

theorem wide_words_length (m : List Octet) : (OneMessage.words m).length = 27 := by
  simp only [OneMessage.words, selWords, List.length_map, List.length_append, List.length_take,
    List.length_replicate, List.length_singleton]
  omega

theorem sizes_congr {Z Z' : Statement} (h1 : Z.pins = Z'.pins) (h2 : Z.ids₁ = Z'.ids₁)
    (h3 : Z.M.n = Z'.M.n) (h4 : Z.M.hc = Z'.M.hc) (h5 : Z.M.kappa = Z'.M.kappa) (h6 : Z.M.kept = Z'.M.kept) :
    Ran.sizes Z = Ran.sizes Z' := by
  simp only [Ran.sizes, trees, proofTree, Rm.ids₂, Rm.ids₃, h1, h2, h3, h4, h5, h6, List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def]

theorem sizes_rm (a : Inner.Pins) (t : Tabs) (i bm bm' : Finset ℕ) (s s' : ℕ) (l l' m m') :
    Ran.sizes ⟨a, t.rm β bm s, i, l, m⟩ = Ran.sizes ⟨a, t.rm β bm' s', i, l', m'⟩ :=
  sizes_congr rfl rfl rfl rfl rfl rfl

theorem wide_msg (h : Head) (m R) (j i : ℕ) : (OneMessageInner.wide h m R).msg j i =
    if j < (OneMessageInner.wide h m R).M.s then sw m i else 0 := rfl

theorem forces_wide (hT : PinnedTablesStmt) (hL : InnerStmt) : ForcesWideStmt := by
  intro R _ _ X φ lb σ P G p Y c salt rd sm sl sb so Cz key lanes com bitmap sg T hc hi htag hpad hcl hsp
    hvk hbe hZ s g
  have fits : ∀ bm n cl m, n < 2 ^ (c.pins.n + 1) → (OneMessageInner.wide (c.head clearAt bm n cl) m 0).Fits :=
    fun bm n cl m hn => (hT _ hc c.ids₁ (OneMessageInner.wide (c.head clearAt bm n cl) m 0).l n
      (OneMessageInner.wide (c.head clearAt bm n cl) m 0).msg hn (filter_subset _ _) hi).1
  have go := fun bm n cl m hn => hL R X φ lb σ P G p Y c _ salt rd false sm sl sb so Cz key lanes [] com
    bitmap T (fits bm n cl m hn) (hZ bm n cl m).1 (hZ bm n cl m).2.1 ((hZ bm n cl m).2.2 (fits bm n cl m hn)) s g
  obtain ⟨g0, a1, -, a2, a3, a4, a5, a6, a7, a8, a9, a10, -, hmsg, -⟩ := go [] 0 [] [] (by positivity)
  have A := (hZ [] 0 [] []).1
  have hn : p.n = c.pins.n := A.front.1
  have hcap : p.capLog = c.pins.capLog := A.front.2.2.1
  generalize (verify X.O salt p Y lanes [] com bitmap s).1 = r at *
  refine ⟨g0, fun a ha => a1 a (by simp only [List.mem_append] at ha ⊢; tauto), a10, fun m hm => ?_⟩
  have last := (go (bitmap.map (vk σ)) _ (runOf X φ σ p rd r.rest).clear m (hn ▸ a8)).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs : Ran.sizes (OneMessageInner.wide (c.head clearAt [] 0 []) [] 0) = Ran.sizes ((c.head clearAt
      (bitmap.map (vk σ)) (runOf X φ σ p rd r.rest).s (runOf X φ σ p rd r.rest).clear).on [] 0) :=
    sizes_rm c.pins _ c.ids₁ _ _ _ _ _ _ _ _
  have t := A.trees.2.2.2.2
  rw [hs] at a9 t
  refine ⟨hn ▸ a8, by rw [List.length_map, a4, hn], by rw [List.length_map, a3, hcap], a2, hcl ▸ a5,
    hsp ▸ a6, ?_, a9, ?_⟩
  · have e := congrArg (·[1]?) t
    simp only [List.getElem?_map, List.getElem?_take, List.getElem?_cons_succ, List.getElem?_cons_zero,
      show (1 : ℕ) < 4 by norm_num, if_true, Option.map_eq_some_iff] at e
    obtain ⟨tr, e1, e2⟩ := e
    exact ⟨tr, e1, by rw [a7, e2]⟩
  · intro a₀ Row _ wd e he ho
    have word : ∀ l : List (Lc R), (∀ a ∈ l, IsWord σ a) → ∀ i < l.length,
        ev σ (l.getD i []) = algebraMap K R ((l.map (vk σ)).getD i 0) := fun l h i hi => by
      rw [getD_vk, List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
    have ll : lanes.length = 27 := by rw [← wide_words_length m, ← hm, List.length_map]
    have lc : r.rest.1.clear.length = 2928 := by simpa only [runOf, List.length_map] using a5
    have := last ?_ (by simp only [OneMessageInner.wide, Ran.Class.head, Tabs.rm]) ?_ ?_ Row wd e he ho
    · have e0 : OneMessage.first c m (com.map (vk σ)) (bitmap.map (vk σ)) (runOf X φ σ p rd r.rest) =
          opening0 p (lanes.map (vk σ)) (com.map (vk σ)) (bitmap.map (vk σ))
            (Fields.word (runOf X φ σ p rd r.rest).s) (([] : List (Lc R)).map (vk σ))
            (runOf X φ σ p rd r.rest).clear (runOf X φ σ p rd r.rest).spare := by
        rw [OneMessage.first, opening0, hbe, hpad, hm, List.append_assoc p.vk, List.take_left' hvk,
          List.drop_left' hvk]
        simp only [List.map_cons, List.map_nil, List.append_assoc, List.length_append,
          List.length_map, List.length_cons, List.length_replicate, a3, a4, a5,
          Nat.add_sub_cancel, List.nil_append, List.cons_append]
        congr 4
        omega
      simp only [a₀]
      rw [Ran.started, e0, htag, a7, Nat.mul_div_cancel_left _ (by norm_num : 0 < 7), ← hn]
      exact this
    · intro i hi'
      show i ∈ c.indices (bitmap.map (vk σ)) ↔ _
      rw [Ran.Class.indices, mem_filter, mem_range, getD_vk]
      exact and_iff_right hi'
    · refine ⟨fun i => (r.rest.1.clear.map (vk σ)).getD i 0, ⟨lc, fun i hi => word _
        (fun a ha => a1 a (List.mem_append_right _ ha)) i (by rw [lc]; exact hi)⟩, fun k hk x hx hcx => ?_⟩
      show Fields.word ((clearAt k x).elim 0 fun a =>
        BitVec.ofNat 64 (Ran.num ((r.rest.1.clear.map (vk σ)).getD a 0))).toNat = _
      simp only [IsClear, mem_union, mem_Icc] at hcx
      simp only [clearAt, mem_Icc]
      by_cases h1 : x / 16 < 15
      · rw [if_pos (by omega), if_pos h1]; exact word_bits _
      · rw [if_neg (by omega), if_neg h1]
        by_cases h2 : k < 11
        · rw [if_pos (by omega), if_pos h2]; exact word_bits _
        · rw [if_neg (by omega), if_neg h2]; simp [Fields.word]
    · rw [hmsg rfl]
      refine ⟨sw m, ⟨ll, fun i hi => ?_⟩, fun _ _ _ => wide_msg _ _ _ _ _⟩
      rw [word _ (fun a ha => a1 a (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl ha))))) i (by rw [ll]; exact hi), hm]
      have hl : i < (selWords m).length := by
        rw [← List.length_map (f := fun w : W => Fields.word w.toNat)]; exact (wide_words_length m).symm ▸ hi
      simp only [OneMessage.words, sw, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]

end Aggregate.Iop.Fidelity.Top
