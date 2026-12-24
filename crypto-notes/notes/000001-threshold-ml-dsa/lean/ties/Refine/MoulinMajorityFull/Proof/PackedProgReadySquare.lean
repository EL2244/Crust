import Refine.MoulinMajorityFull.Proof.PackedProgReadyBlocks
import Refine.MoulinMajorityFull.Proof.PackedProgReadyView
open Common Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : moulin_majority_full.packed.program.Packed}

theorem before_ge {f : ℕ → ℕ} : ∀ {s : ℕ}, (∀ i < s, 0 < f i) → s ≤ before f s
  | 0, _ => Nat.zero_le _
  | s + 1, h => by
    rw [before_succ]
    have := before_ge (s := s) fun i hi => h i (by omega)
    have := h s (by omega)
    omega

theorem Is.square_pairs (h : Is c t seat keeps V vq cov γ n mw ms) (hnext : c.next.val = c.named.val.length) :
    ∀ sh < c.reveals.val.length, (c.reveals.val[sh]?.map (·.kind)) = some .Square →
      ((c.wide.claims.val[sh]?).map (·.per.val)) = some 1 := by
  intro sh hsh hk
  rw [List.getElem?_eq_getElem hsh] at hk
  simp only [Option.map_some, Option.some.injEq] at hk
  have hp := placed_get 0 c.reveals.val hsh
  have hmem : (0 + before (fun s => ((c.reveals.val[s]?).map (·.covers.val.length)).getD 0) sh, c.reveals.val[sh]) ∈
      (placed 0 c.reveals.val).filter fun p => p.2.kind ∈ [.Square, .Mixed, .Nx, .Tie] :=
    List.mem_filter.2 ⟨List.mem_of_getElem? hp, by simp [hk]⟩
  rw [← h.boarded, hnext, List.take_length] at hmem
  obtain ⟨e, he, heq⟩ := List.mem_map.1 hmem
  simp only [Prod.mk.injEq] at heq
  have hek : e.2.1.kind = .Square := by rw [heq.2, hk]
  obtain ⟨hh, ht⟩ := h.squares
  have he0 : e.1.val = 0 := by
    cases hN : c.named.val with
    | nil => rw [hN] at he; simp at he
    | cons a l =>
      rw [hN] at he hh
      simp only [List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hh
      rcases List.mem_cons.1 he with rfl | hl
      · exact hh.1
      · have := ht e (by rw [hN]; exact hl); exact absurd hek this
  have hb0 : before (fun s => ((c.reveals.val[s]?).map (·.covers.val.length)).getD 0) sh = 0 := by
    have := heq.1; omega
  have hpos : ∀ i < sh, 0 < ((c.reveals.val[i]?).map (·.covers.val.length)).getD 0 := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := h.records
    have hi' : i < c.reveals.val.length := by omega
    have e3 := congrArg (fun l => l[i]?) h3
    simp only [List.getElem?_map, List.getElem?_take, List.getElem?_eq_getElem hi'] at e3
    rw [List.getElem?_eq_getElem hi']
    simp only [Option.map_some, Option.getD_some]
    split_ifs at e3 with hl
    · obtain ⟨r, hr, hre⟩ : ∃ r, c.wide.claims.val[i]? = some r ∧ r.len.val = c.reveals.val[i].covers.val.length := by
        cases hc : c.wide.claims.val[i]? with
        | none => rw [hc] at e3; simp at e3
        | some r => rw [hc] at e3; simp at e3; exact ⟨r, rfl, e3⟩
      rw [← hre]; exact h1 r (List.mem_of_getElem? hr)
    · omega
  have hs0 : sh = 0 := by have := before_ge hpos; omega
  subst hs0
  have := h.headPer
  rw [List.head?_eq_getElem?] at this
  exact this

theorem Is.square_view (h : Is c t seat keeps V vq cov γ n mw ms) (hnext : c.next.val = c.named.val.length) (m : Prog)
    (ys : ℕ → Fp) : ∀ sh < (viewOf c m ys).shows, (viewOf c m ys).kind sh = .square → 0 < (viewOf c m ys).pairs sh := by
  intro sh hsh hsq
  simp only [viewOf] at hsh hsq ⊢
  rw [List.getElem?_eq_getElem hsh] at hsq
  simp only [Option.map_some, Option.getD_some] at hsq
  have hk : (c.reveals.val[sh]?.map (·.kind)) = some .Square := by
    rw [List.getElem?_eq_getElem hsh]
    simp only [Option.map_some, Option.some.injEq]
    cases hkind : c.reveals.val[sh].kind <;> rw [hkind] at hsq <;> simp_all [kdOf]
  rw [h.square_pairs hnext sh hsh hk]
  simp
end Refine.MoulinMajorityFull.Packed
