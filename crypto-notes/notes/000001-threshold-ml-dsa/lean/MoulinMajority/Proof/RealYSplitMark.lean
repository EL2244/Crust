import Common.Hops.Proof.On
import MoulinMajority.Proof.RealYSplitPass
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (raise val)
open scoped ENNReal
variable {G : Setup} {α : Type}

abbrev marked (k : Kit G) (α : Type) : Game (Party G → Bytes) (Reply (G := G)) α :=
  (aboveMark k α).comp ((safeEnd k).comp (kemGame k))
def LastLe : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (g : (z : (pass k α).Z) → (pass k α).V z) (a : α) (s : (pass k α).σ),
  fixed g (raise ((pass k α).last a s)) true ≤ fixed g (raise ((marked k α).last a s)) true
theorem chance_le_fixed {I Q β : Type} {R : Q → Type} (Γ : Game I R β) [∀ z, Countable (Γ.V z)]
    (h : (x : Q) → Γ.σ → Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) (R x × Γ.σ))
    (l' : β → Γ.σ → Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) Bool) (hh : Γ.host = h)
    (hl : ∀ g a s, fixed g (raise (Γ.last a s)) true ≤ fixed g (raise (l' a s)) true) (A : I → Prog Q R β) :
    Γ.chance A ≤ Game.chance ({ Γ with host := h, last := l' } : Game I R β) A := by
  subst hh
  rw [(tools.plays).2 _ _ _ _ Γ A, (tools.plays).2 _ _ _ _ ({ Γ with last := l' } : Game I R β) A]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) ?_
  have u := lazy_le Γ.ν (Game.play Γ A) (Game.play ({ Γ with last := l' } : Game I R β) A) (pure false) 1 0 fun g => ?_
  · simpa [lazy_pure] using u
  have F := (tools.fixes _ _ _ _ _ _ _ Γ.ν (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) (fun a s => raise (Γ.last a s)) A).1 g
  have F' := (tools.fixes _ _ _ _ _ _ _ Γ.ν (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) (fun a s => raise (l' a s)) A).1 g
  simp only [Game.play] at F F' ⊢
  rw [F, F', one_mul]
  refine le_trans ?_ (le_add_right (le_add_right le_rfl))
  refine avg_le_avg fun y _ => ?_
  exact val_le_rel Eq (fun a s t e => e ▸ hl g a s) (fun x s t F F' e h => by subst e; exact avg_le_avg fun r _ => h r.1 r.2 r.2 rfl) _ _ _ rfl
theorem host_mark (k : Kit G) (α : Type) : (pass k α).host = (marked k α).host := by
  show (probeGame k α).host = _
  unfold probeGame marked
  rw [comp_host, comp_host]
  have a : (aboveKeyed k α).host = (aboveMark k α).host := by
    unfold aboveKeyed aboveMark
    rw [comp_host, comp_host]
    congr 1
  rw [a]
  congr 1
  all_goals (funext y s; rcases y with x | z <;> rfl)
theorem markEq_of (h : LastLe) : MarkEq := fun G k α A => by
  have : ∀ z, Countable ((pass k α).V z) := fun z => by
    rcases z with (e | e | o) | f | e
    · exact e.elim
    · exact e.elim
    · show Countable (Box.Ora.Ans o)
      cases o <;> infer_instance
    · show Countable (Fun.Ans f)
      cases f <;> infer_instance
    · exact e.elim
  rw [← chance_comp]
  exact chance_le_fixed (pass k α) (marked k α).host (marked k α).last (host_mark k α) (h G k α) A
section Fixed
variable (k : Kit G) (α : Type) (g : (z : (pass k α).Z) → (pass k α).V z)
def valAt (K u : Bytes) : Stream := g (.inr (.inl (ptOf K u)))
def AllPass (w : Wires G) (s : Safe G) (u : Bytes) : Prop := ∀ p ∈ (w.stored ×ˢ w.stored).filter (fun p => SameKey p.1 p.2),
  (valAt k α g (s.pairs.getD (p.1.2.2.2 p.2.1) []) u).read 0 32 = (valAt k α g (s.pairs.getD (p.2.2.2.2 p.1.1) []) u).read 0 32
def hedged (w : Wires G) (s : Safe G) : Safe G := { s with hedge := ([], Encodable.encode (marks w)) }
def firstAgree (s : Safe G) (u : Bytes) : Bool := match keysOf s with
  | none => false
  | some (K, K') => Agree K K' (valAt k α g K u) (valAt k α g K' u)
theorem pass_fixed (a : α) (s : (pass k α).σ) : fixed g (raise ((pass k α).last a s)) =
    (unif (Fin 64 → Fin 256)).map fun u => decide (Unequal s.1.1 s.2.1 ∧ AllPass k α g s.1.1 s.2.1 (List.ofFn u)) := by
  let gt : (y : YPass.ZZ k) → YPass.VV k y := fun | .inl e => e.elim | .inr z => g z
  have hr : ∀ {β : Type} (p : Prog (Empty ⊕ (pass k α).Z) (Two Nothing (pass k α).V) β), fixed g (raise p) = fixed gt p :=
    fun p => Linking.Mch.fixed_via _ _ _ (fun y => by rcases y with e | z; exact e.elim; rfl) p
  rw [hr]
  show fixed gt ((fun r : Bool × Bool => r.1 && !r.2) <$> (fun b => (decide (Unequal s.1.1 s.2.1), b)) <$>
    ((Prog.serve ((YPass.XL G).inner Nothing) (probe s.1.1) s.1.2 >>= fun r => right ((YPass.XL G).last r.1 r.2)).serve
      ((YPass.YL k).inner (Two Nothing (YPass.XL G).V)) s.2 >>= fun r => right ((YPass.YL k).last r.1 r.2))) = _
  rw [fixed_map, fixed_map]
  erw [YPass.last_fixed k gt s.1.1 s.1.2 s.2, YPass.probe_fixed k gt s.1.1 s.1.2 s.2]
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
  congr 1
  funext u
  have key : YPass.fails k gt s.1.1 s.2.1 (List.ofFn u) = !decide (AllPass k α g s.1.1 s.2.1 (List.ofFn u)) := by
    have hv : ∀ K v, YPass.valT k gt K v = valAt k α g K v := fun _ _ => rfl
    unfold YPass.fails
    simp only [hv]
    by_cases hA : AllPass k α g s.1.1 s.2.1 (List.ofFn u)
    · rw [decide_eq_true hA]
      refine List.any_eq_false.2 fun b hb => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
      simpa using hA p hp
    · rw [decide_eq_false hA]
      unfold AllPass at hA
      push Not at hA
      obtain ⟨p, hp, hne⟩ := hA
      exact List.any_eq_true.2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, by simpa using hne⟩
  simp only [Function.comp, key]
  by_cases hU : Unequal s.1.1 s.2.1 <;> simp [hU]
theorem marked_fixed (a : α) (s : (pass k α).σ) : fixed g (raise ((marked k α).last a s)) =
    if marks s.1.1 = [] then PMF.pure false
    else (unif (Fin 64 → Fin 256)).map fun u => firstAgree k α g (hedged s.1.1 s.2.1) (List.ofFn u) := by
  split_ifs with hm
  · show fixed g (raise ((marked k α).last a s)) = fixed g (raise (pure false))
    congr 2
    simp only [marked, Layer.comp, aboveMark, wireMark, probeMark, hm, if_true]
    rfl
  · simp only [marked, Layer.comp, aboveMark, wireMark, probeMark, hm, if_false]
    show fixed g (raise (right (((safeEnd k).comp (kemGame k)).last true (hedged s.1.1 s.2.1, s.2.2)))) = _
    cases hk : keysOf (hedged s.1.1 s.2.1) with
    | none =>
      have e : ∀ u, firstAgree k α g (hedged s.1.1 s.2.1) u = false := fun u => by unfold firstAgree; rw [hk]
      simp only [e]
      rw [show (fun _ : Fin 64 → Fin 256 => false) = Function.const _ false from rfl, PMF.map_const]
      simp only [Layer.comp, safeEnd, endReal, hk]
      rfl
    | some q =>
      obtain ⟨K, K'⟩ := q
      have e : ∀ u, firstAgree k α g (hedged s.1.1 s.2.1) u = Agree K K' (valAt k α g K u) (valAt k α g K' u) := fun u => by
        unfold firstAgree; rw [hk]
      simp only [e]
      simp only [Layer.comp, safeEnd, endReal, hk]
      rfl
theorem pass_imp (w : Wires G) (s : Safe G) (u : Bytes) (hU : Unequal w s) (hA : AllPass k α g w s u) :
    marks w ≠ [] ∧ firstAgree k α g (hedged w s) u = true := by
  obtain ⟨x, hx, y, hy, m, ne⟩ := hU
  have mem : (x, y) ∈ (w.stored ×ˢ w.stored).filter (fun p => SameKey p.1 p.2) := by
    simp [List.mem_filter, List.mem_product, hx, hy, m]
  have memM : (x.2.2.2 y.1, y.2.2.2 x.1) ∈ marks w := by
    unfold marks
    exact List.mem_map.2 ⟨(x, y), mem, rfl⟩
  refine ⟨fun h => by rw [h] at memM; simp at memM, ?_⟩
  unfold firstAgree keysOf hedged
  simp only [Encodable.encodek, Option.getD_some]
  cases hf : List.find? (fun q : Bytes × Bytes => decide (q.1 ≠ q.2))
      ((marks w).map fun p => (s.pairs.getD p.1 [], s.pairs.getD p.2 [])) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf _ (List.mem_map.2 ⟨_, memM, rfl⟩)
    simp at this
    exact ne this
  | some q =>
    obtain ⟨K, K'⟩ := q
    have hp := List.find?_some hf
    obtain ⟨pp, hpp, epp⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
    unfold marks at hpp
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hpp
    have hA' := hA p hp'
    simp only [Prod.mk.injEq] at epp
    obtain ⟨rfl, rfl⟩ := epp
    simp only [decide_eq_true_eq] at hp
    exact decide_eq_true ⟨hp, hA'⟩
end Fixed
theorem lastLe : LastLe := fun G k α g a s => by
  rw [pass_fixed, marked_fixed]
  split_ifs with hm
  · rw [PMF.pure_apply, if_neg (by simp)]
    refine le_of_eq ?_
    rw [PMF.map_apply]
    refine ENNReal.tsum_eq_zero.2 fun u => if_neg fun e => ?_
    have hh := decide_eq_true_iff.1 e.symm
    exact (pass_imp k α g _ _ _ hh.1 hh.2).1 hm
  · rw [PMF.map_apply, PMF.map_apply]
    refine ENNReal.tsum_le_tsum fun u => ?_
    by_cases h1 : decide (Unequal s.1.1 s.2.1 ∧ AllPass k α g s.1.1 s.2.1 (List.ofFn u)) = true
    · have hh := decide_eq_true_iff.1 h1
      have h2 := (pass_imp k α g _ _ _ hh.1 hh.2).2
      rw [if_pos h1.symm, if_pos h2.symm]
    · rw [if_neg (fun e => h1 e.symm)]
      exact bot_le
theorem markEq : MarkEq := markEq_of lastLe
end MoulinMajority.ByteMove
