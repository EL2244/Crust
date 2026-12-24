import QuantumRewinding.MainBound
import QuantumRewinding.MerkleArgument
/-! A prover with one opening for each position loses nothing to the hash, however many collisions the hash has. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding
open Classical

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section one
variable {Ω Pl Vv Str Dg : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
theorem endG_one {pl : Finset Pl} {ch : Chains Pl Vv Str Dg} {Θ : Pl → Vv → F →ₗ[ℂ] F} {Ψ : Pl → E →ₗ[ℂ] F}
    {T : Pl → F →ₗ[ℂ] F} (o : ∀ p, Orth (Θ p)) (u : ∀ p m m', Θ p m ≠ 0 → Θ p m' ≠ 0 → m = m') (l : ℕ) (x : E) :
    Game.diff (endG pl ch Θ Ψ T l) x = 0 := by
  simp only [Game.diff, endG, Prog.ex_meas]
  refine sum_eq_zero fun z _ => ?_
  split_ifs
  swap; · simp
  by_cases e : ∃ m, Θ z.1 m ≠ 0
  swap; · simp [not_exists.1 e, fun m => not_not.1 (not_exists.1 e m)]
  obtain ⟨m, e⟩ := e
  have s : ∀ t : Finset Vv, ∑ a ∈ t, Θ z.1 a = if m ∈ t then Θ z.1 m else 0 := fun t => by
    rw [← sum_ite_eq' t m fun _ => Θ z.1 m]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with c
    exacts [by rw [c], by_contra fun n => c (u _ _ _ n e)]
  simp only [s, mem_filter, mem_univ, true_and]
  rw [sum_eq_single (ch.lk m l) (fun a _ ne => by simp [ne.symm]) (by simp), if_pos rfl]
  split_ifs
  · rw [comp_apply, ((o _).proj m).ap, sub_self]
  · simp
theorem Supply.ggame_one {S : Supply E F Ω Pl Vv} {ch : Chains Pl Vv Str Dg} {H ν c dp}
    (u : ∀ ω ∈ S.s, ∀ ω' ∈ S.s, ∀ p ∈ S.opens ω, p ∈ S.opens ω' → S.val ω p = S.val ω' p) (l j : ℕ) :
    ∀ μ tb x, Game.diff (S.ggame ch H ν c dp l j μ tb) x = 0 := by
  induction j with
  | zero =>
    intro μ tb x
    have : ∀ e y, Game.diff (S.glast ch H ν c l μ tb e) y = 0 := fun e =>
      endG_one (fun p => amp_orth (amp_orth (S.Th_orth μ tb p))) (fun p m m' a a' => by
        obtain ⟨ω, b, d, rfl⟩ := Supply.Th_amp_amp a
        obtain ⟨ω', b', d', rfl⟩ := Supply.Th_amp_amp a'
        exact u ω b ω' b' p d d') l
    rw [Supply.ggame]; split_ifs
    · simp only [Game.diff_after, this, Prog.ex_zero]
    · exact Game.diff_stop _
  | succ j ih =>
    intro μ tb x
    rw [Supply.ggame]; split_ifs
    · simp only [Game.diff_after, ih, Prog.ex_zero]
    · exact Game.diff_stop _
end one

namespace Arg
variable {A : Arg E}
/-- Every message of the transcript is one that the prover can send. -/
def poss (m : A.Ms) (ω : A.Tr) : Prop := A.K0 m ≠ 0 ∧ ∀ i < A.r, A.K i m ω ≠ 0
variable (A) in
/-- Two accepted transcripts that the prover can send, and that agree before round i, open string i alike. -/
def Binds : Prop := ∀ m ω ω' i p, poss m ω → poss m ω' → ext i ω ω' → acc m ω → acc m ω' →
  p ∈ opens m i ω → p ∈ opens m i ω' → A.op m ω i p = A.op m ω' i p
def reach (i : ℕ) (s : A.St) : Prop := A.K0 s.1 ≠ 0 ∧ ∀ j < i, A.K j s.1 s.2.2 ≠ 0
theorem rest_ne (m : A.Ms) (ω : A.Tr) (n : ℕ) : ∀ i, A.rest m ω n i ≠ 0 → ∀ j, i ≤ j → j < i + n → A.K j m ω ≠ 0 := by
  induction n with
  | zero => intro i _ j a b; omega
  | succ n ih =>
    intro i ne j a b z
    rcases a.eq_or_lt with rfl | a
    · exact ne (by rw [rest, step, z, smul_zero, comp_zero])
    · exact ih (i + 1) (fun e => ne (by rw [rest, e, zero_comp])) j a (by omega) z
/-- The transcripts that the prover can send, among all transcripts. -/
def incl (m : A.Ms) : Reg {ω // poss m ω} E →ₗ[ℂ] Reg A.Tr E := col fun ω => if p : poss m ω then cmp ⟨ω, p⟩ else 0
theorem incl_ap (m : A.Ms) (y ω) : incl m y ω = if p : poss m ω then y ⟨ω, p⟩ else 0 := by
  rw [incl, col_ap]; split_ifs <;> rfl
variable (h : A.Hyp)
/-- The supply of round i, on the transcripts that the prover can send. -/
def narrow (i : ℕ) (s : A.St) : Supply E (Reg {ω // poss s.1 ω} E) A.Tr A.Pos A.Vv where
  J := col fun ω => if ext i s.2.2 ω.1 then A.rest s.1 ω.1 (A.r - i) i else 0
  V ω := blk fun ω' => if ω'.1 = ω then 1 else 0
  s := (cov i s).filter (poss s.1)
  pl := A.pl i
  opens := opens s.1 i
  val ω := A.op s.1 ω i
  con x := by
    refine le_trans ?_ ((supply h i s).con x)
    simp only [supply, col_norm]
    rw [← sum_subtype (univ.filter (poss s.1)) (by simp)
      fun ω => ‖(if ext i s.2.2 ω then A.rest s.1 ω (A.r - i) i else 0) x‖ ^ 2]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  orth := ⟨fun ω => blk_proj fun _ => Proj.one.ite _, fun ω ω' ne => by
    rw [blk_mul]
    refine (congrArg blk (funext fun x => ?_)).trans blk_zero
    split_ifs with a b
    · exact absurd (a.symm.trans b) ne
    all_goals simp⟩
  sub := (supply h i s).sub
theorem narrow_wide {i : ℕ} (hi : i < A.r) {s : A.St} (r : reach i s) : (narrow h i s).Wide (supply h i s) (incl s.1) where
  iso := gram_eq Proj.one fun y => by
    rw [reg_norm, Module.End.one_apply, reg_norm y]
    exact (Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun ω n => by
      rw [incl_ap, dif_neg (by simpa using n)]; simp) fun ω => by rw [incl_ap, dif_pos ω.2]).symm
  J := by
    ext1 y; ext1 ω
    rw [comp_apply, incl_ap]
    split_ifs with p
    · rfl
    · show (if ext i s.2.2 ω then A.rest s.1 ω (A.r - i) i else 0) y = 0
      split_ifs with e
      swap; · rfl
      rw [show A.rest s.1 ω (A.r - i) i = 0 from by_contra fun ne => p ⟨r.1, fun j hj => by
        by_cases c : j < i
        · rw [h.loc j s.1 s.2.2 ω fun a b => e a (by omega)]; exact r.2 j c
        · exact rest_ne _ _ _ _ ne j (by omega) (by omega)⟩]
      rfl
  pl := rfl
  opens := rfl
  val := rfl
  sub := filter_subset _ _
  V ω m y := by
    have k : ω ∈ (narrow h i s).s ↔ poss s.1 ω := ⟨fun a => (mem_filter.1 a).2, fun a => mem_filter.2 ⟨m, a⟩⟩
    simp only [k]
    ext1 ω'
    by_cases a : poss s.1 ω <;> by_cases e : ω' = ω <;> by_cases b : poss s.1 ω' <;>
      simp_all [narrow, supply, incl_ap]
variable {ζ : ℝ} {J C : ℕ} {n : ℕ → ℕ} (par : ∀ i < A.r, GPar 0 (ζ / A.r) (A.pl i).card (min A.t (A.pl i).card) J (n i) C)
include par
theorem narrow_ok {i : ℕ} (hi : i < A.r) (s : A.St) :
    FillIn.GOk { fin h ζ J C n i s with S := narrow h i s } (fun _ => A.h) A.k :=
  have o := fin_ok h par hi s
  have m : ∀ ω ∈ (narrow h i s).s, ω ∈ cov i s := fun _ a => (mem_filter.1 a).1
  ⟨o.pos, o.le, o.par, o.places, fun ω a => o.opens ω (m ω a), o.chains.len, fun ω a => o.chains.link ω (m ω a),
    fun ω a ω' a' => o.chains.inj ω (m ω a) ω' (m ω' a')⟩
theorem pre_poss (ψ : E) : ∀ i ≤ A.r, ∀ a, (pre h ζ J C n i).K a ψ ≠ 0 → reach i ((pre h ζ J C n i).out a) ∧ ∀ j < i, ∀ p v,
    ((pre h ζ J C n i).out a).2.1 j p = some v → ∃ ω, poss ((pre h ζ J C n i).out a).1 ω ∧
      ext j ((pre h ζ J C n i).out a).2.2 ω ∧ acc ((pre h ζ J C n i).out a).1 ω ∧
      p ∈ opens ((pre h ζ J C n i).out a).1 j ω ∧ A.op ((pre h ζ J C n i).out a).1 ω j p = v
  | 0, _, m, ne => ⟨⟨fun z => ne (by show A.K0 m ψ = 0; rw [show A.K0 m = 0 from z]; rfl), fun _ => nofun⟩, fun _ => nofun⟩
  | i + 1, hi, ⟨a, b, y⟩, ne => by
    let s := (pre h ζ J C n i).out a
    have ne1 : (fin h ζ J C n i s).gfill.K b ((pre h ζ J C n i).K a ψ) ≠ 0 := fun z =>
      ne ((congrArg (A.step i s.1 (upd s.2.2 i y)) z).trans (map_zero _))
    obtain ⟨r, ih⟩ := pre_poss ψ i (by omega) a fun z => ne1 (by rw [z, map_zero])
    have x : ∀ j ≤ i, ∀ ω, ext j s.2.2 ω → ext j (upd s.2.2 i y) ω := fun j hj ω e k hk =>
      (e k hk).trans (if_neg (by omega)).symm
    refine ⟨⟨r.1, fun j hj => ?_⟩, fun j hj p v e => ?_⟩
    · show A.K j s.1 (upd s.2.2 i y) ≠ 0
      by_cases c : j < i
      · exact fun z => r.2 j c ((h.loc j s.1 s.2.2 (upd s.2.2 i y) fun k hk => if_neg (by omega)).symm.trans z)
      · obtain rfl : j = i := by omega
        exact fun z => ne (show A.step j s.1 (upd s.2.2 j y) _ = 0 by rw [step, z, smul_zero]; rfl)
    change Function.update s.2.1 i ((fin h ζ J C n i s).gfill.out b) j p = some v at e
    change ∃ ω, poss s.1 ω ∧ ext j (upd s.2.2 i y) ω ∧ acc s.1 ω ∧ p ∈ opens s.1 j ω ∧ A.op s.1 ω j p = v
    by_cases c : j = i
    · subst c
      rw [Function.update_self] at e
      have q : (fin h ζ J C n j s).gfill = FillIn.gfill { fin h ζ J C n j s with S := narrow h j s } :=
        (narrow_wide h hi r).gfill _ _ _ _
      have k : ∀ b x, (fin h ζ J C n j s).gfill.K b x ≠ 0 → (narrow h j s).ent ((fin h ζ J C n j s).gfill.out b) := by
        rw [q]; exact (narrow_ok h par hi s).ent
      obtain ⟨ω, a, o, z⟩ := k b _ ne1 p v e
      have a := mem_filter.1 a
      have a' := (mem_filter.1 a.1).2
      exact ⟨ω, a.2, x _ le_rfl _ a'.1, a'.2.1, o, z⟩
    · rw [Function.update_of_ne c] at e
      obtain ⟨ω, a1, a2, a3⟩ := ih j (by omega) p v e
      exact ⟨ω, a1, x j (by omega) ω a2, a3⟩
theorem Binds.game (b : A.Binds) {i : ℕ} (hi : i < A.r) (j l : ℕ) (ψ : E) : Game.diff (cgame h ζ J C n i j l) ψ = 0 := by
  rw [(cgame_spec h par hi j l).2, Arg.game, Game.diff_after]
  refine sum_eq_zero fun a _ => ?_
  by_cases z : (pre h ζ J C n i).K a ψ = 0
  · simp [z, Game.diff, Prog.ex]
  have r := (pre_poss h par ψ i hi.le a z).1
  generalize (pre h ζ J C n i).out a = s at r
  have o := narrow_ok h par hi s
  refine (((narrow_wide h hi r).ggame o.chains (small par hi).1 (dp := dpStd (n i) C) (fun μ tb y hμ =>
    ((narrow h i s).gdeph Pos.zero le_rfl o.le (dpStd_ok (par i hi).two C) (by positivity) (par i hi).res hμ tb).wt_le y)
    l j _ (fun _ => none) (small par hi).2).2 _).trans (Supply.ggame_one (fun ω a ω' a' p o o' => ?_) _ _ _ _ _)
  have a := mem_filter.1 a; have a' := mem_filter.1 a'
  have c := (mem_filter.1 a.1).2; have c' := (mem_filter.1 a'.1).2
  exact b _ ω ω' i p a.2 a'.2 (fun k hk => (c'.1 k hk).trans (c.1 k hk).symm) c.2.1 c'.2.1 o o'
theorem Binds.coll (b : A.Binds) (ψ : E) : (pre h ζ J C n A.r).pr coll ψ = 0 := by
  refine sum_eq_zero fun a _ => ?_
  by_cases z : (pre h ζ J C n A.r).K a ψ = 0
  · simp [z]
  obtain ⟨r, k⟩ := pre_poss h par ψ _ le_rfl a z
  refine if_neg fun ⟨i, p, v, l, ⟨e, _, ac, rd⟩, ne, _⟩ => ne ?_
  obtain ⟨ω, a1, a2, a3, a4, rfl⟩ := k i (h.reads _ _ _ _ _ rd).1 p v e
  rw [b _ _ ω i p r a1 a2 ac a3 (mem_filter.2 ⟨mem_univ _, rd⟩) a4]
end Arg

theorem IOP.committer_binds {I : IOP} {Dg : Type} [Fintype Dg] [Inhabited Dg] (h : Dg × Dg → Dg) (dec : Dg × Dg → I.Sym)
    (enc : I.Sym → Dg × Dg) (hd : ∀ a, dec (enc a) = a) (x : I.X) {F : I.Coins → I.Strs} (c : I.Causal F) :
    (compile h dec (committer h enc x F)).Binds := by
  intro m ω ω' i p a a' e _ _ o o'
  have t : ∀ ω : I.Tr Dg, Arg.poss (A := compile h dec (committer h enc x F)) m ω → ω = honest h enc x F fun j => (ω j).1 :=
    fun ω a => funext fun j => Prod.ext rfl (by_contra fun n => a.2 j j.2 ((dif_pos j.2).trans (if_neg n)))
  obtain rfl : m = msg h enc x F 0 default := by_contra fun n => a.1 (if_neg n)
  have k := c i (fun j => (ω j).1) (fun j => (ω' j).1) fun j hj => congrArg Prod.fst (e j hj).symm
  have o := (@mem_filter _ _ (_) _ _).1 o; have o' := (@mem_filter _ _ (_) _ _).1 o'
  rw [t ω a] at o ⊢; rw [t ω' a'] at o' ⊢
  refine (compile_hyp h dec _).canon _ _ _ i p fun l hl => ?_
  exact (opening_honest h enc x F _ i p (reads_congr _ (syms_honest h dec enc hd x F _) o.2) l (Nat.le_of_lt_succ hl)).trans
    (k ▸ (opening_honest h enc x F _ i p (reads_congr _ (syms_honest h dec enc hd x F _) o'.2) l (Nat.le_of_lt_succ hl)).symm)

end QuantumRewinding
