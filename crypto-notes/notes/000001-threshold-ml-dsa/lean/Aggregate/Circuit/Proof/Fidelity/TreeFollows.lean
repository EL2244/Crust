import Aggregate.Circuit.Proof.Fidelity.WalkRules
import Aggregate.Circuit.Statement.Fidelity.GadgetMeaning
import Aggregate.Circuit.Statement.Fidelity.LinkMeaning
open Aggregate.Iop.Inner

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Follow

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk

variable {K : Type} [Fintype K] [Nonempty K]

theorem map_uniform_of_bij {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → β) (hf : Function.Bijective f) :
    (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := by
  classical
  ext b
  obtain ⟨a, rfl⟩ := hf.2 b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_eq_single a, if_pos rfl,
    PMF.uniformOfFintype_apply, Fintype.card_of_bijective hf]
  intro a' ha'
  rw [if_neg fun h => ha' (hf.1 h.symm)]

theorem law_bij {w : ℕ} {C : Type} [Fintype C] [Nonempty C] (dec : List K → C)
    (h : Function.Bijective fun v : Fin w → K => dec (List.ofFn v)) :
    Law w dec (PMF.uniformOfFintype C) := map_uniform_of_bij _ h

variable {R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  (X : Model K R) (φ : R →ₐ[K] E)

omit [Fintype K] [Nonempty K] in
theorem getD_ofFn {m : ℕ} (w : Fin m → K) (j : ℕ) (hj : j < m) : (List.ofFn w).getD j 0 = w ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]

def elemOf (w : Fin 4 → K) : E := φ (elem X (List.ofFn w))

omit [Fintype K] [Nonempty K] in
theorem elem_bij (lb : R → ℕ → R) (hL : Laws X lb) (hφ : Function.Bijective φ) :
    Function.Bijective (elemOf X φ) := by
  refine hφ.comp ⟨fun w w' h => ?_, fun r => ?_⟩
  · have hz : ∑ p ∈ range 4, algebraMap K R ((fun p => (List.ofFn w).getD p 0 -
        (List.ofFn w').getD p 0) p) * X.O.y p = 0 := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h
    funext j
    have := X.free _ hz j j.2
    rwa [getD_ofFn w j j.2, getD_ofFn w' j j.2, sub_eq_zero] at this
  · choose k hk using fun l : Fin 4 => hL.limbK r l l.2
    refine ⟨k, ?_⟩
    show ∑ p ∈ range 4, algebraMap K R ((List.ofFn k).getD p 0) * X.O.y p = r
    conv_rhs => rw [← hL.limbSum r]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p < 4 := Finset.mem_range.1 hp
    rw [getD_ofFn k p hp', ← hk]

omit [Fintype K] [Nonempty K] [Field K] in
theorem block_eq {n : ℕ} (v : Fin (n * 4) → K) (i : Fin n) :
    ((List.ofFn v).drop (4 * i)).take 4 = List.ofFn fun j : Fin 4 => v (finProdFinEquiv (i, j)) := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    congr 1; ext; simp [finProdFinEquiv]; ring

omit [Fintype K] [Nonempty K] in
theorem elems_bij (lb : R → ℕ → R) (hL : Laws X lb) (hφ : Function.Bijective φ) (n : ℕ) :
    Function.Bijective fun v : Fin (n * 4) → K => fun i : Fin n => elems X φ (List.ofFn v) i := by
  have h1 : Function.Bijective fun v : Fin (n * 4) → K => fun i : Fin n => fun j : Fin 4 =>
      v (finProdFinEquiv (i, j)) :=
    ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl K)).trans (Equiv.curry _ _ _)).bijective
  have h2 : Function.Bijective fun f : Fin n → Fin 4 → K => fun i => elemOf X φ (f i) :=
    ⟨fun f g h => funext fun i => (elem_bij X φ lb hL hφ).1 (congrFun h i),
      fun y => ⟨fun i => Function.surjInv (elem_bij X φ lb hL hφ).2 (y i),
        funext fun i => Function.surjInv_eq _ _⟩⟩
  convert h2.comp h1 using 1
  funext v i
  simp only [Function.comp, elems, elemOf, block_eq]

variable [Fintype E]

theorem law_vec (lb : R → ℕ → R) (hL : Laws X lb) (hφ : Function.Bijective φ) (n : ℕ) :
    Law (n * 4) (fun ws => vec n (elems X φ ws)) (PMF.uniformOfFintype (Fin n → E)) :=
  law_bij _ (elems_bij X φ lb hL hφ n)

theorem law_first (lb : R → ℕ → R) (hL : Laws X lb) (hφ : Function.Bijective φ) :
    Law (1 * 4) (fun ws => first (elems X φ ws)) (PMF.uniformOfFintype E) :=
  law_bij _ ((Equiv.funUnique (Fin 1) E).bijective.comp (elems_bij X φ lb hL hφ 1))

theorem law_pair (lb : R → ℕ → R) (hL : Laws X lb) (hφ : Function.Bijective φ) :
    Law (2 * 4) (fun ws => pair (elems X φ ws)) (PMF.uniformOfFintype (E × E)) :=
  law_bij _ ((piFinTwoEquiv fun _ => E).bijective.comp (elems_bij X φ lb hL hφ 2))

omit [Field K] [Fintype E] in
theorem fo_check {S : Type} {p : Prot S} {ss : List (Step K)} {b : Prop} {d : Decidable b}
    (h : b → Follows p ss) : Follows (@Prot.check _ b d p) ss := Follows.check b h

omit [Fintype E] in
theorem fo_msg {S M : Type} {k : M → Prot S} {ss} (n : ℕ) (close : Bool) (parse : (ℕ → E) → M)
    (h : ∀ a, Follows (k a) ss) : Follows (.send M k) (msgE X φ n close parse :: ss) :=
  Follows.msg _ _ h

omit [Fintype E] in
theorem fo_draw {S C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {ss} (n : ℕ)
    (parse : (ℕ → E) → C) (hl : Law (n * 4) (fun ws => parse (elems X φ ws)) (PMF.uniformOfFintype C))
    (h : ∀ c, Follows (k c) ss) : Follows (draw C k) (drawE X φ n parse :: ss) :=
  Follows.draw _ _ _ (by simpa [List.sum_replicate] using hl) h

omit [Field K] [Fintype E] in
theorem law_prod {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] {a b : ℕ}
    {f : List K → A} {g : List K → B} (hf : Law a f (PMF.uniformOfFintype A))
    (hg : Law b g (PMF.uniformOfFintype B)) :
    Law (a + b) (fun ws => (f (ws.take a), g (ws.drop a))) (PMF.uniformOfFintype (A × B)) := by
  have prod : ∀ (α β : Type) [Fintype α] [Nonempty α] [Fintype β] [Nonempty β],
      PMF.uniformOfFintype (α × β) = (PMF.uniformOfFintype α).bind fun x =>
        (PMF.uniformOfFintype β).map (Prod.mk x) := by
    intro α β _ _ _ _
    classical
    ext ⟨x, y⟩
    rw [PMF.bind_apply, tsum_eq_single x, PMF.map_apply, tsum_eq_single y, if_pos rfl]
    · simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
      exact ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))
    · intro y' h; rw [if_neg fun e => h (Prod.mk.inj e).2.symm]
    · intro x' h
      rw [PMF.map_apply]
      exact mul_eq_zero_of_right _
        (ENNReal.tsum_eq_zero.2 fun y' => if_neg fun e => h (Prod.mk.inj e).1.symm)
  unfold Law at hf hg ⊢
  rw [← map_uniform_of_bij (fun p : (Fin a → K) × (Fin b → K) => Fin.append p.1 p.2)
    (Fin.appendEquiv a b).bijective, PMF.map_comp, prod, prod, ← hf, ← hg, PMF.map_bind, PMF.bind_map]
  congr 1; funext x
  simp only [Function.comp_def, PMF.map_comp, List.ofFn_fin_append]
  congr 1; funext y
  rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]

omit [Fintype E] in
theorem fo_drawL {S C D : Type} [Fintype C] [Nonempty C] [Fintype D] [Nonempty D]
    {k : C × D → Prot S} {ss} (n : ℕ) (parse : (ℕ → E) → C) (later : List ℕ) (dec : List K → D)
    (hl : Law (n * 4) (fun ws => parse (elems X φ ws)) (PMF.uniformOfFintype C))
    (hd : Law later.sum dec (PMF.uniformOfFintype D)) (h : ∀ c, Follows (k c) ss) :
    Follows (draw (C × D) k) (drawL X φ n parse later dec :: ss) := by
  refine Follows.draw _ _ _ ?_ h
  rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_comm 4 n]
  exact law_prod hl hd

end Aggregate.Iop.Fidelity.Follow

namespace Aggregate.Iop.Fidelity.Follow

open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Fintype K] [Nonempty K] [Field R] [Algebra K R] [Field E]
  [Fintype E] [Algebra K E] (X : Model K R) (φ : R →ₐ[K] E) (lb : R → ℕ → R) (hL : Laws X lb)
  (hφ : Function.Bijective φ)

omit [Field K] [Fintype K] [Nonempty K] in
theorem times_succ (n : ℕ) (ss : List (Step K)) : times (n + 1) ss = ss ++ times n ss := by
  rw [times, times, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

omit [Field K] [Fintype K] [Nonempty K] in
@[simp] theorem times_zero (ss : List (Step K)) : times 0 ss = [] := rfl

omit [Field K] [Field E] [Fintype E] [Algebra K E] in
theorem fo_overAt (round : E → E → Prot (E × E)) (rs : List (Step K))
    (hr : ∀ p c, Follows (round p c) rs) :
    ∀ (ks : List ℕ) (st : E × (ℕ → E)), Follows (Trees.overCoords round ks st) (times ks.length rs)
  | [], _ => Follows.ret _
  | k :: ks, st => by
    rw [Trees.overCoords, List.length_cons, times_succ]
    exact (hr _ _).bind fun o => fo_overAt round rs hr ks _

omit [Field K] [Field E] [Fintype E] [Algebra K E] in
theorem fo_over (round : E → E → Prot (E × E)) (rs : List (Step K))
    (hr : ∀ p c, Follows (round p c) rs) (ks : List ℕ) (st : E × (ℕ → E)) {n : ℕ}
    (h : ks.length = n) : Follows (Trees.overCoords round ks st) (times n rs) :=
  h ▸ fo_overAt round rs hr ks st

include hL hφ

theorem fo_eqRound (d : ℕ) (p c : E) : Follows (Trees.eqRound d p c) (roundS X φ d (vec d)) :=
  fo_msg X φ d false (vec d) fun _ => fo_draw X φ 1 first (law_first X φ lb hL hφ) fun _ => .ret _

theorem fo_plainRound (c : E) : Follows (Trees.plainRound c) (roundS X φ 2 pair) :=
  fo_msg X φ 2 false pair fun _ => fo_draw X φ 1 first (law_first X φ lb hL hφ) fun _ => .ret _

theorem fo_eqRoundDiff (p c : E) : Follows (Trees.eqRoundDiff p c) (roundS X φ 2 pair) :=
  fo_msg X φ 2 false pair fun _ => fo_draw X φ 1 first (law_first X φ lb hL hφ) fun _ => .ret _

theorem fo_layerEnd2 (c : E) : Follows (Trees.layerEnd2 c) (roundS X φ 2 pair) :=
  fo_msg X φ 2 false pair fun _ => fo_draw X φ 1 first (law_first X φ lb hL hφ) fun _ =>
    fo_check fun _ => .ret _

theorem fo_layerEnd4 (c : E) : Follows (Trees.layerEnd4 c) (fourS X φ) :=
  fo_msg X φ 4 false (vec 4) fun _ => fo_draw X φ 2 (vec 2) (law_vec X φ lb hL hφ 2) fun _ =>
    fo_check fun _ => .ret _

theorem fo_polyRound (d : ℕ) (c : E) : Follows (Trees.polyRound d c) (polyS X φ d) :=
  fo_msg X φ d false _ fun _ => fo_draw X φ 1 first (law_first X φ lb hL hφ) fun _ => .ret _

theorem fo_plainRounds (n : ℕ) (c : E) :
    Follows (Trees.plainRounds n c) (times n (roundS X φ 2 pair)) :=
  fo_over _ _ (fun _ c => fo_plainRound X φ lb hL hφ c) _ _ List.length_range

theorem fo_eqRoundsD (d n : ℕ) (st : E × (ℕ → E)) :
    Follows (Trees.overCoords (Trees.eqRound d) (List.range n) st) (times n (roundS X φ d (vec d))) :=
  fo_over _ _ (fo_eqRound X φ lb hL hφ d) _ _ List.length_range

theorem fo_layer (nr np a : ℕ) (st : E × (ℕ → E)) (hnr : 3 ≤ nr) :
    Follows (Trees.layer nr np a st) (layerS X φ nr np a) := by
  have hl : (Trees.layerCoords nr np).length = nr + np := by simp [Trees.layerCoords]; omega
  unfold Trees.layer layerS
  refine (fo_over _ _ (fo_eqRound X φ lb hL hφ _) _ st hl).bind fun o => ?_
  split_ifs
  · exact (fo_layerEnd2 X φ lb hL hφ _).map _
  · exact (fo_layerEnd4 X φ lb hL hφ _).map _

theorem fo_layersFrom (nr : ℕ) (hnr : 3 ≤ nr) :
    ∀ (as : List ℕ) (np : ℕ) (st : E × (ℕ → E)),
      Follows (Trees.layersFrom nr as np st) (layersS X φ nr as np)
  | [], _, _ => .ret _
  | a :: as, np, st => (fo_layer X φ lb hL hφ nr np a st hnr).bind fun _ =>
      fo_layersFrom nr hnr as (np + a) _

theorem fo_dense (nr np h : ℕ) (st : E × (ℕ → E)) (hnr : 3 ≤ nr) :
    Follows (Trees.dense nr np h st) (denseS X φ nr np h) :=
  fo_layersFrom X φ lb hL hφ nr hnr _ _ _

theorem fo_bot (nr w : ℕ) (st : E × (ℕ → E)) : Follows (Trees.bot nr w st) (botS X φ nr w) := by
  unfold Trees.bot botS
  refine (fo_plainRounds X φ lb hL hφ _ _).bind fun o => ?_
  refine fo_msg X φ 2 false pair fun dm => fo_check fun _ => ?_
  refine (fo_over _ _ (fo_eqRoundDiff X φ lb hL hφ) _ _ List.length_range).bind fun a => ?_
  refine (fo_layerEnd2 X φ lb hL hφ _).bind fun e => ?_
  refine (fo_over _ _ (fo_eqRoundDiff X φ lb hL hφ) _ _ List.length_range).bind fun c => ?_
  exact fo_msg X φ 4 false (vec 4) fun x => fo_check fun _ =>
    fo_draw X φ 2 (vec 2) (law_vec X φ lb hL hφ 2) fun _ => .ret _

theorem fo_tree4 (nr np w : ℕ) (st : E × (ℕ → E)) (hnr : 3 ≤ nr) :
    Follows (Trees.tree4 nr np w st) (tree4S X φ nr np w) :=
  (fo_dense X φ lb hL hφ _ _ _ _ hnr).bind fun _ => fo_bot X φ lb hL hφ _ _ _

theorem fo_denseWith (C : Type) [Fintype C] [Nonempty C] (later : List ℕ) (dec : List K → C)
    (nr np h : ℕ) (st : E × (ℕ → E)) (hnr : 3 ≤ nr) (hd : Law later.sum dec (PMF.uniformOfFintype C)) :
    Follows (Trees.denseWith C nr np h st) (denseWithS X φ later dec nr np h) := by
  unfold Trees.denseWith denseWithS
  rw [List.append_assoc]
  refine (fo_dense X φ lb hL hφ _ _ _ _ hnr).bind fun s => ?_
  refine (fo_over _ _ (fo_eqRound X φ lb hL hφ 4) _ s
    (by simp [Trees.layerCoords]; omega)).bind fun o => ?_
  exact fo_msg X φ 4 false (vec 4) fun _ =>
    fo_drawL X φ 2 (vec 2) later dec (law_vec X φ lb hL hφ 2) hd fun _ =>
      fo_check fun _ => .ret _

end Aggregate.Iop.Fidelity.Follow

namespace Aggregate.Iop.Fidelity.Follow

open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Link Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Fintype K] [Nonempty K] [Field R] [Algebra K R] [Field E]
  [Fintype E] [Algebra K E] (X : Model K R) (φ : R →ₐ[K] E) (lb : R → ℕ → R) (hL : Laws X lb)
  (hφ : Function.Bijective φ)
include hL hφ

theorem fo_bases (n : ℕ) (rb tp rt : ℕ → E) (dv : E) :
    Follows (XLink.bases n rb tp rt dv) (basesS X φ n) :=
  fo_check fun _ => (fo_eqRoundsD X φ lb hL hφ 4 _ _).bind fun _ =>
    fo_msg X φ 4 false (vec 4) fun _ => fo_check fun _ =>
    fo_draw X φ 2 (vec 2) (law_vec X φ lb hL hφ 2) fun _ =>
    fo_msg X φ 2 false pair fun _ => fo_check fun _ => .ret _

theorem fo_roots (n : ℕ) (g : Inner.Group) (u pp : ℕ → E) (y P : E) :
    Follows (XLink.roots n g u pp y P) (rootsS X φ n) :=
  (fo_dense X φ lb hL hφ _ _ _ _ (by norm_num)).bind fun _ => (fo_bot X φ lb hL hφ _ _ _).bind fun _ =>
    fo_msg X φ 2 true pair fun _ => fo_check fun _ => (fo_bases X φ lb hL hφ _ _ _ _ _).map _

theorem fo_xlink (n : ℕ) (g : Inner.Group) (xi : ℕ → E) (ll nl : E) :
    Follows (XLink.xlink n g xi ll nl) (xlinkS X φ n) :=
  fo_draw X φ 1 first (law_first X φ lb hL hφ) fun _ =>
    (fo_dense X φ lb hL hφ _ _ _ _ (by norm_num)).bind fun _ =>
    fo_msg X φ 25 false (vec 25) fun _ => fo_check fun _ =>
    fo_draw X φ 2 pair (law_pair X φ lb hL hφ) fun _ =>
    (fo_plainRounds X φ lb hL hφ 27 _).bind fun _ =>
    fo_msg X φ 2 true pair fun _ => fo_check fun _ => (fo_roots X φ lb hL hφ _ _ _ _ _ _).map _

end Aggregate.Iop.Fidelity.Follow
