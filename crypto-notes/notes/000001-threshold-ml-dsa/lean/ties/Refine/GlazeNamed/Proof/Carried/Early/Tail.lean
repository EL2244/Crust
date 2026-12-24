import Refine.GlazeNamed.Proof.Carried.Early.Reveal
import Refine.GlazeNamed.Proof.Game.EarlyCommit
import Refine.GlazeNamed.Proof.Game.Cells
import Refine.Glaze.Proof.Normal.Radius
/-! # The draws of Commit -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} {K : Calls Y} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}
  {s : Hosted Y} {t : Notes Y} {c : Config Y.S} {i : Party Y.ρ} {S : Finset (Party Y.ρ)}
set_option maxRecDepth 100000

theorem overTail_const {α : Type} {T : Flow → Option α} {v} (h : ∀ f, T f = v) : overTail T = .pure v := by
  have e : (fun w => flows {f | T f = w}) = PMF.pure v := funext fun w => by
    rw [PMF.pure_apply]
    split
    · rename_i c
      rw [show {f | T f = w} = Set.univ from Set.eq_univ_of_forall fun f => (h f).trans c.symm, measure_univ]
    · rename_i c
      rw [show {f | T f = w} = ∅ from Set.eq_empty_of_forall_notMem fun f a => c (a.symm.trans (h f)), measure_empty]
  have hs : HasSum (fun w => flows {f | T f = w}) 1 := e ▸ (PMF.pure v).2
  exact (dif_pos hs).trans (PMF.ext fun w => congrFun e w)

theorem overTail_map {α β : Type} [Inhabited α] [Countable α] {L : ℕ} {R : Sampler α} {p} (h : Law R p) (tape : Fin L → Fin 256)
    {T : Flow → Option β} {F : α → Option β} (e : ∀ f v j, R (glue tape f) 0 = some (v, j) → T f = F v) :
    overTail T = (beyond R tape).map F := by
  let E (v : α) := glue tape ⁻¹' gives R 0 v
  have ms (v) : MeasurableSet (E v) := by
    simp only [E]
    rw [gives_eq, Set.preimage_iUnion]
    exact .iUnion fun j => (glued (atom_dep h.near 0 _) tape).measurable
  have dj : Pairwise (Function.onFun Disjoint E) := fun v v' n =>
    Set.disjoint_left.2 fun f ⟨_, a⟩ ⟨_, b⟩ => n (Prod.mk.inj (Option.some.inj (a.symm.trans b))).1
  have full : ∀ᵐ f ∂flows, f ∈ ⋃ v, E v := by
    rw [ae_iff, ← Set.compl_def, prob_compl_eq_zero_iff (.iUnion ms), measure_iUnion dj ms]
    exact (glued_total h tape).tsum_eq
  have m : (fun w => flows {f | T f = w}) = (beyond R tape).map F := funext fun w => by
    have : {f | T f = w} =ᵐ[flows] ⋃ v, if w = F v then E v else ∅ := by
      filter_upwards [full] with f hf
      obtain ⟨v, j, a⟩ := Set.mem_iUnion.1 hf
      refine propext ⟨fun c => Set.mem_iUnion.2 ⟨v, ?_⟩, fun c => ?_⟩
      · rw [if_pos (c.symm.trans (e f v j a))]; exact ⟨j, a⟩
      · obtain ⟨v', c⟩ := Set.mem_iUnion.1 c
        split at c
        · obtain ⟨j', c'⟩ := c
          exact (e f v' j' c').trans ‹w = F v'›.symm
        · exact c.elim
    rw [measure_congr this, measure_iUnion, PMF.map_apply]
    · exact tsum_congr fun v => by split <;> simp [beyond_apply h, E]
    · intro v v' n
      simp only [Function.onFun]
      split_ifs <;> first | exact dj n | simp
    · intro v; split <;> first | exact ms v | exact .empty
  have hs : HasSum (fun w => flows {f | T f = w}) 1 := m ▸ ((beyond R tape).map F).2
  exact (dif_pos hs).trans (PMF.ext fun w => congrFun m w)
theorem beyond_mem {α : Type} [Inhabited α] [Countable α] {L : ℕ} {R : Sampler α} {p} (h : Law R p) {tape : Fin L → Fin 256} {v}
    (e : v ∈ (beyond R tape).support) : ∃ f j, R (glue tape f) 0 = some (v, j) := by
  rw [PMF.mem_support_iff, beyond_apply h] at e
  obtain ⟨f, j, a⟩ := nonempty_of_measure_ne_zero e
  exact ⟨f, j, a⟩

theorem fold_map {α β : Type} [Inhabited α] {T : ℕ → ℕ → Option (α × ℕ)} {T' : ℕ → ℕ → Option (β × ℕ)} (G : ℕ → α → β) (P : ℕ → α → Prop) {a} :
    ∀ {n x j}, (∀ k < n, ∀ a z, T k a = some z → T' k a = some (G k z.1, z.2) ∧ P k z.1) →
    (List.range n).foldlM (fun (d : List α × ℕ) k => (T k d.2).map fun z => (d.1 ++ [z.1], z.2)) ([], a) = some (x, j) →
    (List.range n).foldlM (fun (d : List β × ℕ) k => (T' k d.2).map fun z => (d.1 ++ [z.1], z.2)) ([], a) =
      some ((List.range n).map fun k => G k x[k]!, j) ∧ x.length = n ∧ ∀ k < n, P k x[k]!
  | 0, x, j, _, e => by cases e; exact ⟨rfl, rfl, nofun⟩
  | n + 1, x, j, h, e => by
    rw [List.range_succ, List.foldlM_append] at e ⊢
    obtain ⟨⟨y, l⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨i1, i2, i3⟩ := fold_map G P (fun k hk => h k (by omega)) e1
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, Option.map_eq_some_iff, Prod.mk.injEq] at e2
    obtain ⟨z, e2, rfl, rfl⟩ := e2
    obtain ⟨c1, c2⟩ := h n (by omega) _ _ e2
    have old (k) (hk : k < n) : (y ++ [z.1])[k]! = y[k]! := ((History.snoc_get i2 (by omega)).resolve_right fun a => by omega).2
    have new : (y ++ [z.1])[n]! = z.1 := ((History.snoc_get i2 (by omega)).resolve_left fun a => by omega).2
    refine ⟨?_, by simp [i2], fun k hk => ?_⟩
    · rw [i1]
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, c1, Option.map_some, List.map_append, List.map_cons,
        List.map_nil, new, List.map_congr_left fun k hk => congrArg (G k) (old k (List.mem_range.1 hk))]
      rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
      · rw [old k c]; exact i3 k c
      · rwa [new]
theorem fold_length {α γ : Type} {T : γ → ℕ → Option (α × ℕ)} : ∀ {l : List γ} {d x : List α × ℕ},
    l.foldlM (fun (d : List α × ℕ) c => (T c d.2).map fun z => (d.1 ++ [z.1], z.2)) d = some x → x.1.length = d.1.length + l.length
  | [], _, _, e => by cases e; rfl
  | c :: l, d, x, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨y, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 e1
    rw [fold_length e2]; simp; omega

/-- The text's latent and nonce, from the values that the game keeps. -/
def back (ten : Bool) (k : Public) (shell : ℕ) (z : (ℤ × ℤ × (Fin 257 → ℤ)) × Pair) : Latent × Nonce :=
  (⟨shell, z.1.2.1, .ofFn z.1.2.2⟩, ⟨polys z.2, padList ten (JointTest.cellsAt ten (Common.image k.1.2 z.2))⟩)
theorem pairOf_polys (w : Pair) : pairOf (polys w) = w := by
  obtain ⟨ρ, -⟩ := List.exists_mem_of_ne_nil rows (by decide)
  have := (Play.holding ρ w default).1
  exact Prod.ext (funext fun j => (this.1 j).symm) (funext fun j => (this.2 j).symm)
theorem committing_back {ten t A r ω} {x : Fixed} {k : Public} {a : Fin 257 → ℤ} {sh : ℕ × ℕ} (hA : SameMatrix A k) (hr : Turns r ω)
    (ha : x.direction = List.ofFn a) {f j y} (e : committing t A (cellOf ten) x sh r f j = some y) :
    y.1 = back ten k (Sample.shell x.j x.j' sh) (((y.1.1.rho + 2 ^ 53) / 2 ^ 54, y.1.1.rho, fn y.1.1.g), pairOf y.1.2.y) ∧
    0 ≤ y.1.1.rho ∧ y.1.1.rho < 2 ^ 69 := by
  replace e := Option.map_eq_some_iff.1 e
  obtain ⟨n, e, rfl⟩ := e
  have cl := sameCells ten t A k _ f _ hA n e _ (flat_pairOf _)
  obtain ⟨-, _, e⟩ := retry_mem e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨z, e1, e⟩ := Option.bind_eq_some_iff.1 e
  have len : n.1.y.length = 11 := by
    have := fold_length e1
    rw [← Option.some.inj e]
    simpa [Nonce.centres] using this
  have l : (Sample.latent x sh r f j).1.g.length = 257 := by
    simp only [Sample.latent, ha, same_turn hr, List.length_map, List.length_ofFn]
  refine ⟨Prod.ext ?_ ?_, Glaze.radius_le _ _ _ (by unfold Sample.shell; split <;> omega)⟩
  · simp only [back, ofFn_fn₅ l]; rfl
  · have : polys (pairOf n.1.y) = n.1.y := List.ext_getElem (by simp [polys, len]) fun p h1 h2 => by
      have hp : p < 11 := len ▸ h2
      simp only [polys, List.getElem_ofFn, flat_poly (flat_pairOf n.1.y) ⟨p, hp⟩, getElem!_pos n.1.y p h2]
      exact Vector.ext fun u _ => by simp
    simp only [back, this, ← cl]
/-- Commit refuses, unless the request names a fresh block of a ready pool. -/
theorem commit_stays {Γ : Setting} {κ : Key} {p : Pool} {m seed} (h : ¬ ∃ b,
    Parse.all (do pure (← Parse.take 32, ← Parse.num 2)) m = .ok (p.id, b) ∧ b < p.blocks ∧ p.state[b]! = .fresh ∧ p.toss.isSome) :
    ∃ e, ∀ O : Outside, (p.commit O Γ κ m seed).run = some (.error e) := by
  unfold Pool.commit
  rcases e1 : Parse.all (do pure (← Parse.take 32, ← Parse.num 2)) m with e | ⟨id, b⟩
  · exact ⟨e, fun _ => rfl⟩
  by_cases n : id = p.id ∧ b < p.blocks
  swap
  · exact ⟨.coordinator, fun _ => by simp only [Honest.lift_bind, Pool.names, need, if_neg n]; rfl⟩
  obtain ⟨rfl, hb⟩ := n
  simp only [Honest.lift_bind, Pool.names, Honest.need_true (⟨trivial, hb⟩ : _ ∧ _)]
  cases hs : p.state[b]! <;> try exact ⟨_, fun _ => rfl⟩
  cases ht : p.toss
  · exact ⟨_, fun _ => rfl⟩
  · exact (h ⟨b, e1, hb, hs, by rw [ht]; rfl⟩).elim

end Refine.Glaze.Play
