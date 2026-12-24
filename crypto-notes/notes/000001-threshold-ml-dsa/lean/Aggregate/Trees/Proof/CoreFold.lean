import Aggregate.Circuit.Proof.Fidelity.FoldRows
import Aggregate.Circuit.Proof.Fidelity.Transcript
import Aggregate.Trees.Statement.Core
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Transcript

/-! # The fold with a round for each coordinate: the rows force the listing -/

open Finset Classical
namespace Aggregate.Tree.Core
open Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.ClaimFold
open Aggregate.Iop.Fidelity.Fold hiding rounds steps
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}

theorem order_facts (J : ℕ) : (folding J).order.map Fin.val = foldOrder Rec.stack ∧ (folding J).order.Nodup ∧
    (folding J).order.toFinset = univ := by
  have e : (folding 0).order.map Fin.val = foldOrder Rec.stack ∧ (folding 0).order.Nodup ∧
    (folding 0).order.toFinset = univ := by decide +kernel
  exact e

theorem prod_all {p q : Fin 45 → E4} (g : ℕ → E4) (hg : ∀ k : Fin 45, g (45 - 1 - k) = p k + q k + 1) :
    ((List.range 45).map g).prod = eqOn univ p q := by
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range, ← prod_range_reflect,
    ← Fin.prod_univ_eq_prod_range (fun k => g (45 - 1 - k)), eqOn]
  exact prod_congr rfl fun k _ => by rw [hg]; ring

theorem spec_foldBody (St : Steps X σ) (key : List (Lc R)) (claims : List (Claim R)) :
    let P (j : Fin claims.length) (k : Fin 45) := Walk.val φ σ (claims[j].1.getD k [])
    let v (j : Fin claims.length) := Walk.val φ σ claims[j].2
    SpecT X σ (foldBody X.O Rec.stack key claims) fun m _ m' =>
      (∀ a ∈ key, IsWord σ a) ∧ (∀ i, 23 ≤ i → i < 32 → σ (stmt i) = 0) ∧
      ((∀ c ∈ claims, c.1.length = 45) → ∃ ls, Spelled X φ P v ls ∧
          Runs X (foldTree (folding claims.length).order.toFinset (folding claims.length).fix
            (folding claims.length).order P v) (Fold.steps X φ 45)
            ((pieces ls).foldl (fun m ws => (m.absorbAll X ws).boundary X)
              ((m.absorbAll X (X.wd claims.length :: key.map (vk σ))).boundary X))
            (acc X φ σ 45) m') := by
  intro P v
  unfold foldBody
  refine monoT (bindE (St.absorb _) fun _ => bindE
    (seq_moves _ (fun a _ b => (IsWord σ a ∧ b = vk σ a) ∧ True) (fun m b => m.absorb X b) key
      fun a _ => monoT (St.absorb a) fun _ _ _ _ h => ⟨_, ⟨⟨h.1, rfl⟩, trivial⟩, h.2⟩)
    fun _ => bindE St.boundary fun _ => bindE
      (seq_moves _ _ (fun m (b : List (List K) × (Mach K → Mach K)) => b.2 m) claims fun c _ =>
        spec_list St _ (asList c))
    fun lists => flushT (bindE St.chal fun g => bindE (liftT (spec_powers g _)) fun t =>
      bindE (spec_rounds St φ _ t) fun x => bindE St.readE fun w => bindE St.boundary fun _ =>
        liftT (spec_last Rec.stack _ _ g x.1 lists))) ?_
  rintro m _ m' h1 ⟨_, _, ⟨-, rfl⟩, us, _, ⟨kw, hu, hk, rfl⟩, _, _, rfl, lists, mo, ⟨bs, hl, hb, emo⟩,
    g, _, ⟨eg, sg, vg⟩, t, m₁, ⟨vt, rfl⟩, x, m₂, ⟨xl, hx⟩, w, _, ⟨e, le, vw, rfl⟩, _, _, rfl,
    ⟨⟨hacc, hpad⟩, hfin⟩, rfl⟩
  replace hk := (split_zip (p := fun a b => IsWord σ a ∧ b = vk σ a) (q := fun _ _ => True) hu hk).1
  have ek : kw = key.map (vk σ) := by
    clear emo hu; induction hk with
    | nil => rfl
    | cons a _ ih => simp [a.2, ih]
  refine ⟨fun a ha => ?_, hpad, fun hlen => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact (List.forall₂_iff_get.1 hk).2 i hi (by have := hk.length_eq; omega) |>.1
  obtain ⟨b1, b2⟩ := split_zip
    (p := fun c (b : List (List K) × (Mach K → Mach K)) => (asList c).length = vars Rec.stack + 1 →
      List.Forall₂ (Limbs X σ) (asList c) b.1 ∧ b.2 = fun m => afterList X m b.1)
    (q := fun c a => (asList c).length = vars Rec.stack + 1 → List.Forall₂ (Same σ) (asList c) a) hl hb
  have al : ∀ c ∈ claims, (asList c).length = vars Rec.stack + 1 := fun c hc => by
    simp [asList, hlen c hc, vars, Rec.stack]
  have bl := b1.length_eq
  have g1 (j : Fin claims.length) := (List.forall₂_iff_get.1 b1).2 j j.2 (j.2.trans_eq bl)
    (al _ (List.get_mem _ _))
  have g2 (j : Fin claims.length) := same_getD ((List.forall₂_iff_get.1 b2).2 j j.2 (j.2.trans_eq hl.symm)
    (al _ (List.get_mem _ _)))
  have g3 (j : Fin claims.length) := asList_getD (hlen _ (List.get_mem claims j))
  let ls (j : Fin claims.length) := (bs.get ⟨j, j.2.trans_eq bl⟩).1
  have els : List.ofFn ls = bs.map Prod.fst :=
    List.ext_getElem (by simp [bl]) fun i _ _ => by simp [ls]
  refine ⟨ls, fun j => ?_, ?_⟩
  · have e : (List.ofFn (P j)).reverse ++ [v j] = (asList claims[j]).map (Walk.val φ σ) := by
      have := hlen _ (List.getElem_mem j.2)
      rw [asList, List.map_append, List.map_reverse]
      congr 2
      refine List.ext_getElem (by simpa using this.symm) fun i a b => ?_
      simp only [List.length_map] at b
      rw [List.getElem_ofFn, List.getElem_map]
      exact congrArg (Walk.val φ σ) (List.getD_eq_getElem _ _ b)
    rw [e, List.forall₂_map_left_iff]
    exact (g1 j).1.imp fun _ _ h => ⟨h.1, congrArg φ h.2⟩
  have start : (pieces ls).foldl (fun m ws => (m.absorbAll X ws).boundary X)
      ((m.absorbAll X (X.wd claims.length :: key.map (vk σ))).boundary X) = mo := by
    rw [emo, fold_moves (X := X) _ _ fun b hb => ?_, pieces, els, ek, vk_eq (ev_const h1 _)]; · rfl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    exact (g1 ⟨i, hi.trans_eq bl.symm⟩).2
  obtain ⟨d1, d2, d3⟩ := down_getD (fun k => (((foldOrder Rec.stack).zip x.2).lookup k).getD []) w [] 45
  have hv : vars Rec.stack = 45 := rfl
  rw [hv] at hacc hfin vt
  rw [d3] at hacc
  have eQ : (acc X φ σ 45).1 =
      upd (fill (folding claims.length).fix ClaimFold.bit fun _ => 0) (folding claims.length).order (x.2.map (Walk.val φ σ)) := by
    funext k
    rw [upd_eq _ _ _ _ (order_facts _).2.1, (order_facts _).1]
    have e := d1 k k.2
    rw [show ∀ o : Option (Lc R), o.elim (fill (folding claims.length).fix ClaimFold.bit (fun _ => 0) k) (Walk.val φ σ) =
      Walk.val φ σ (o.getD []) from fun o => by cases o <;> simp [fill, More.Fold.fix, Walk.val], ← e, Walk.val,
      ← hacc _ (by omega), ev_accAt]; rfl
  have ev' : (acc X φ σ 45).2 = el X φ e := by
    rw [el, ← vw, ← d2, ← hacc _ (by omega), ev_accAt]; rfl
  have eg' : el X φ (eg ++ ahead X [] m₁) = φ (ev σ g) := by simp [ahead, squeezes, el, vg]
  have ord : (folding claims.length).order.length = 45 := by
    rw [← List.length_map (f := Fin.val), (order_facts _).1]; rfl
  rw [start]
  refine .draw (ws := eg) (m₁ := m₁) (by simp [squeezes, sg]) ?_
  have et : batch (φ (ev σ g)) v = Walk.val φ σ t := by
    rw [Walk.val, vt, ← List.length_map (f := ev σ)]
    refine (batch_eq φ _ _ v (by simp [hl]) fun j => ?_).symm
    rw [List.map_map, List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_map]
    exact congrArg φ ((g2 j _).trans (congrArg _ (g3 j).2))
  rw [eg', afterGamma, et]
  refine hx _ _ _ _ P _ _ _ _ ord (.msg e (by simp [lens, Op.len, le]) ?_)
  have last : el X φ e * ClaimFold.weight (folding claims.length).order.toFinset (φ (ev σ g)) P (acc X φ σ 45).1 = Walk.val φ σ x.1 := by
    rw [Walk.val, ← hfin, map_mul, mul_comm, ← ev', batch_eq φ _ _
      (fun j => eqOn (folding claims.length).order.toFinset (P j) (acc X φ σ 45).1) (by simp [hl]) fun j => ?_, ev_accAt]; · rfl
    rw [List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_map, map_list_prod, List.map_map]
    rw [(order_facts _).2.2]
    refine prod_all _ fun k => ?_
    simp only [Function.comp, map_add, map_one]
    rw [ev_accAt, show lists[j.val] = lists.get ⟨j, j.2.trans_eq hl.symm⟩ from rfl, g2, (g3 j).1 k k.2]; rfl
  rw [← eQ, Circuit.Rounds.Prot.check, if_pos last, ← ev']
  simp only [absorbs, Op.run, Op.len, List.range_succ, List.range_zero, List.nil_append,
    List.foldl_cons, List.foldl_nil, mul_zero, mul_one, List.drop_zero, List.take_of_length_le le.le]
  exact .ret _ _

theorem fold_rows : FoldStmt := by
  intro R _ _ X φ σ level key claims _
  refine (spec_need _).bind fun _ => (spec_need _).bind fun _ => (spec_needK _).bind fun _ =>
    (spec_scope (spec_snd (spec_foldBody (φ := φ) Transcript.steps key claims) _)).mono ?_
  rintro t h1 ⟨_, hk, hpad, hr⟩ hlv hJ hc
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  obtain ⟨lv, hlv⟩ := hlv level (by simp)
  obtain ⟨ls, h2, h3⟩ := hr hc.2
  refine ⟨hc.2, ?_, hpad, ⟨?_, of_decide_eq_true hJ⟩, ls, h2, ?_⟩
  · simpa [IsWord, vk_eq hlv, hlv] using hk
  · cases claims with
    | nil => simp at hc
    | cons => simp
  · have e : ev σ (add X.O level (one X.O)) = algebraMap K R (lv + 1) := by rw [ev_add, ev_one h1, hlv]; simp
    rw [Transcript.steps.start _ _ h1 (isWord_of e), vk_eq e] at h3
    simp only [salt, vk_eq (ev_var _)] at h3
    rw [vk_eq hlv]
    exact h3

end Aggregate.Tree.Core
