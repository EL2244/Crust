import Refine.MoulinMajorityFull.Proof.PackedProgSendLandCtx
import MoulinMajority.Proof.Packed.ProgJoin
import MoulinMajority.Proof.Packed.ShapeReads
open Common MoulinMajority MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority

variable {G : Setup} {t : MoulinMajority.Task G}

theorem read_plain {N : ℕ} {x : Affine} (hx : x ∈ plainSub t N) {V V' : Dealt}
    (h : ∀ e < N, V' false e = V false e) : MoulinMajority.read V' x = MoulinMajority.read V x :=
  hx V V' fun e he _ => h e he

theorem evalP_plain {N : ℕ} {y : SlotRelation} (hp : PairsIn (plainSub t N) y.pairs) (hl : y.l ∈ plainSub t N)
    {V V' : Dealt} (h : ∀ e < N, V' false e = V false e) : evalP V' y = evalP V y := by
  unfold evalP
  congr 1
  · refine List.map_congr_left fun z hz => ?_
    rw [read_plain (hp z hz).1 h, read_plain (hp z hz).2 h]
  · exact read_plain hl h

theorem shows_agree (ht : Ok t) (r : Broadcast G) {V V' : Dealt} {n e : ℕ} (hV : Agrees t n V V') (h3 : 3 ≤ e)
    (hen : e ≤ n) (he11 : e ≤ 11) : (showsAt t r e).map (evalP V') = (showsAt t r e).map (evalP V) := by
  have F := ht.facts
  have hN : ∀ j < place t false e, V' false j = V false j := fun j hj =>
    hV false j (lt_of_lt_of_le hj (place_mono t false hen))
  have hp3 : place t false 3 ≤ place t false e := place_mono t false h3
  have hc1 : (count t false).1 = rest t false + start t 11 + 24 := by simp [count]
  rw [place_3] at hp3
  have hsm : ∀ m, m < start t 11 → plainValue t m ∈ plainSub t (place t false e) := fun m hm =>
    a_plain hm (by omega)
  refine List.map_congr_left fun y hy => ?_
  unfold showsAt at hy
  split_ifs at hy with he3 he11'
  · simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    have hj' : j < start t 11 := lt_of_lt_of_le hj Prog.roots_le
    refine evalP_plain (t := t) (fun z hz => ?_) (Submodule.zero_mem _) hN
    simp only [List.mem_singleton] at hz; subst hz
    exact ⟨hsm j hj', hsm j hj'⟩
  · unfold less at hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨hl0, hp, -⟩ := F.leading_in r (by simp; omega) y hy
      exact evalP_plain (t := t) hp (by rw [hl0]; exact Submodule.zero_mem _) hN
    · simp only [List.mem_map] at hy
      obtain ⟨⟨x, j⟩, hxj, rfl⟩ := hy
      have hjl := List.mem_zipIdx hxj
      have hx : x ∈ claimsAt t e := by
        have := List.mem_zipIdx' hxj; rw [this.2]; exact List.getElem_mem _
      obtain ⟨hv, hp⟩ := F.claims_in coins_prof (n := e) (by simp; omega) x hx
      have hlen := claims_len F coins_prof (n := e) (by simp; omega)
      rw [if_neg (by omega)] at hlen
      have hjz : j < zeroed t e := by simp at hjl; omega
      have hs := MoulinMajority.Packed.start_succ (t := t) (n := e) h3
      have hsm2 : start t (e + 1) ≤ start t 11 := MoulinMajority.Packed.start_mono (by omega)
      exact evalP_plain (t := t) hp (Submodule.sub_mem _ hv (hsm _ (by omega))) hN
  · simp only [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have he : e = 11 := by omega
    subst he
    obtain ⟨hv, hp⟩ := F.claims_in coins_prof (n := 11) (by simp) x hx
    exact evalP_plain (t := t) hp hv hN

theorem LandCtx.hev {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
    {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
    {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
    {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
    {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
    {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
    {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
    {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    ∀ e, 3 ≤ e → e ≤ n → (showsAt t (γ 3) e).map (evalP V') = (showsAt t (γ 3) e).map (evalP V) :=
  fun e h3 hen => shows_agree ctx.hI0.okT (γ 3) ctx.hV h3 hen (by have := ctx.hn; omega)

end Refine.MoulinMajorityFull.Packed
