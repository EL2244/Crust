import Aggregate.Circuit.Proof.Fidelity.TranscriptAll
import Aggregate.Circuit.Proof.Fidelity.VerifierTop
import Aggregate.Inner.Proof.GameBase.Mv
import Aggregate.Inner.Proof.TablesBase.ned
open Aggregate.Iop.Fields

open Finset hiding val
open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Top

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {σ : ℕ → K}

theorem word_num (k : K) : word (Ran.num k) = k ∧ Ran.num k < 2 ^ 64 := by
  have h := words_read.2.2.2 k
  rw [Ran.num, dif_pos h]
  exact ⟨h.choose_spec.2.symm, h.choose_spec.1⟩

theorem digest_head (c : Ran.Class) (bm s ρ) {cw : List (Lc R)} (hl : cw.length = 2928)
    (hw : ∀ a ∈ cw, IsWord σ a) : IsDigest σ ((c.head clearAt bm s (cw.map (vk σ))).on ρ 0) cw := by
  refine ⟨fun i => (cw.map (vk σ)).getD i 0, ⟨hl, fun i hi => ?_⟩, fun k hk x hx hc => ?_⟩
  · dsimp only
    rw [getD_vk, List.getD_eq_getElem _ _ (hl ▸ hi)]; exact hw _ (List.getElem_mem _)
  · have e : ∀ a, word (BitVec.ofNat 64 (Ran.num a)).toNat = a := fun a => by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_num a).2, (word_num a).1]
    simp only [IsClear, mem_union, mem_Icc] at hc
    show word ((clearAt k x).elim 0 fun a =>
      BitVec.ofNat 64 (Ran.num ((cw.map (vk σ)).getD a 0))).toNat = _
    simp only [clearAt, mem_Icc]
    by_cases h1 : 7 ≤ x / 16 ∧ x / 16 ≤ 14
    · rw [if_pos h1, if_pos (by omega), Option.elim_some, e]
    by_cases h2 : k < 11
    · rw [if_neg h1, if_pos ⟨by omega, h2⟩, if_neg (by omega), if_pos h2, Option.elim_some, e]
    · rw [if_neg h1, if_neg (fun h => h2 h.2), if_neg (by omega), if_neg h2]; simp [word]

theorem head_s (c : Ran.Class) (bm s cl ρ) : ((c.head clearAt bm s cl).on ρ 0).M.s = s := rfl

theorem forces_of (L : InnerStmt) : ForcesStmt := by
  intro R _ _ X φ lb σ P G p Y c salt rd sm sl sb so Cz key digest com bitmap sg T hc hids htag hpad
    hclear hspare hbefore H s g
  have fits : ∀ bm s cl ρ, s < 2 ^ (c.pins.n + 1) → ((c.head clearAt bm s cl).on ρ 0).Fits :=
    fun bm s cl ρ hs => (pinned_tables _ hc c.ids₁ ((c.head clearAt bm s cl).on ρ 0).l s _ hs
      (filter_subset _ _) hids).1
  have one := fun bm s' cl ρ hs => L R X φ lb σ P G p Y c _ salt rd true sm sl sb so Cz key [] digest com
    bitmap T (fits bm s' cl ρ hs) (H bm s' cl ρ).1 (H bm s' cl ρ).2.1
    ((H bm s' cl ρ).2.2 (fits bm s' cl ρ hs)) s g
  have hn : p.n = c.pins.n := (H [] 0 [] []).1.front.1
  have hcap : p.capLog = c.pins.capLog := (H [] 0 [] []).1.front.2.2.1
  obtain ⟨g0, -, -, -, -, -, -, -, -, hs, -⟩ := one [] 0 [] [] (by positivity)
  refine ⟨g0, ?_⟩
  generalize (verify X.O salt p Y [] digest com bitmap s).1 = r at one hs ⊢
  revert r
  as_aux_lemma =>
  intro r one hs v t claim
  have at' := fun ρ => (one (v bitmap) t.s t.clear ρ (hn ▸ hs)).2
  obtain ⟨ws, ld, c0, lc, lb', lcl, lsp, lc1, -, hop, hcl, hmsg, -⟩ := at' []
  obtain ⟨m1, m2, m3, m4⟩ := hmsg rfl
  have ld : digest.length = 7 := by simpa using ld
  have wc : ∀ a ∈ r.rest.1.clear, IsWord σ a := fun a ha => ws a (List.mem_append_right _ ha)
  have zo : vals φ σ r.slot = t.left.zo := by simp only [t, runOf, m1, leftOf, Option.getD_some]
  have zc : vals φ σ r.row = t.left.zc := by simp only [t, runOf, leftOf, m4]
  have mv : val φ σ r.value = t.left.Mv := by simp only [t, runOf, m1, leftOf, Option.getD_some]
  have m0 : Ran.started X sg (word c.tag) (c.first (v com) (v bitmap) (v digest) t) (t.cap 1) =
      ((Mach.init X sg (word p.tag)).absorbAll X (opening0 p (v []) (v com) (v bitmap)
        (word t.s) (v digest) t.clear t.spare)).digests X p.cap1 (t.cap 1) := by
    rw [Ran.started, htag, lc1, Nat.mul_div_cancel_left _ (by omega)]
    congr 2
    simp only [opening0, Ran.Class.first, hbefore, hpad, v, List.map_append,
      List.length_append, List.length_map, List.length_replicate, List.length_cons, List.length_nil,
      lc, lb', ld, show t.clear.length = 2928 from lcl]
    simp [Nat.add_assoc]
  refine ⟨fun a ha => ws a (List.mem_append_left _ (by simpa using ha)), hcl, ⟨m2, zo⟩, ⟨m3, zc⟩, mv,
    hn ▸ hs, (List.length_map _).trans (hn ▸ lb'), (List.length_map _).trans ld,
    (List.length_map _).trans (hcap ▸ lc), c0, hclear ▸ lcl, hspare ▸ lsp, ?_, hop,
    fun ρ Row _ wd e hmm he hold => ?_⟩
  · obtain ⟨a, e, h⟩ := (cap_sizes (H (v bitmap) t.s t.clear []).1).1
    exact ⟨a, e, h ▸ lc1⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, run⟩ := at' ρ
    rw [m0, ← hn]
    refine run (fun i hi => ?_) (head_s c _ _ _ ρ) (digest_head c _ _ ρ ((List.length_map _).symm.trans lcl) wc) ?_
      Row wd e he hold
    · show i ∈ c.indices (v bitmap) ↔ _
      rw [Ran.Class.indices, mem_filter, mem_range, getD_vk]
      exact and_iff_right hi
    · rw [m1]
      refine ⟨_, _, ⟨hn ▸ m2, fun _ _ => rfl⟩, ⟨m3, fun _ _ => rfl⟩, ?_⟩
      rw [mm_eq, ← zo, ← zc, ← mv] at hmm
      exact hmm.symm

end Aggregate.Iop.Fidelity.Top
