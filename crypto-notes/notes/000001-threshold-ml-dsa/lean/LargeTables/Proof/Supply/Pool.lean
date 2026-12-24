import LargeTables.Statement.Engine.Supply

/-! # One pool, information sets, and a program on pools -/
noncomputable section
namespace LargeTables.Proof
open Finset Function Classical

section
variable {H : Type} (p : Pool H)
theorem draft_congr (j : H) (s : p.Col → H → p.W) {v v' : p.Col → p.Val} (h : ∀ c, p.dealer c = j → v c = v' c) : p.draft j s v = p.draft j s v' := by
  funext r
  refine sum_congr rfl fun c _ => ?_
  split_ifs with e
  · rw [h c e]
  · rfl
theorem list_congr (j : H) (s : p.Col → H → p.W) {v v' : p.Col → p.Val} (h : ∀ c, p.dealer c = j → v c = v' c) : p.list j s v = p.list j s v' := by
  funext c l
  simp only [Pool.list]
  split_ifs with e
  · rw [h c e.1]
  · rfl
theorem list_sub (j : H) (s s' : p.Col → H → p.W) (v v' : p.Col → p.Val) : p.list j (s - s') (v - v') = p.list j s v - p.list j s' v' := by
  funext c l
  simp only [Pool.list, Pi.sub_apply]
  split_ifs
  · have : p.meet c (s c - s' c, v c - v' c) = p.meet c (s c, v c) - p.meet c (s' c, v' c) := by rw [← map_sub]; rfl
    rw [this, Pi.sub_apply]; abel
  · simp
theorem word_eq (s : p.Col → H → p.W) (v : p.Col → p.Val) (r : p.Row) :
    (fun j => p.draft j s v r - p.correction (fun c => p.list (p.dealer c) s v c) r j) = ∑ c, p.mix r c • p.meet c (s c, v c) := by
  funext j
  simp only [Pool.draft, Pool.correction, Pool.list, Finset.sum_apply, Pi.smul_apply, ← sum_sub_distrib, ← smul_sub]
  refine sum_congr rfl fun c _ => ?_
  by_cases e : p.dealer c = j
  · simp [e]
  · simp [e, Ne.symm e]
end

theorem poolShifts : PoolShifts := by
  intro H p C' meets
  refine ⟨fun onto y v hv hy hc => ?_, fun s v r => ?_⟩
  · obtain ⟨x, hx, mix⟩ := onto y v hv hy hc
    have fix (c) : p.meet c (x c, v c) = x c := by rw [← (hx c).2.1]; exact (meets c).2 _ (hx c).1.1
    refine ⟨x, fun c j h => ?_, fun j => ⟨?_, fun r => ?_⟩⟩
    · rcases h with h | h
      · rw [(hx c).2.2 h]; rfl
      · exact (hx c).1.2 j h
    · funext c l
      simp [Pool.list, fix]
    · simp [Pool.draft, fix, mix r, Finset.sum_apply]
  · intro y
    have e : y = _ := word_eq p s v r
    rw [e]
    refine ⟨sum_mem fun c _ => zsmul_mem ((meets c).1 _ _).1 _, ?_⟩
    simp only [map_sum, map_zsmul, ((meets _).1 _ _).2]

theorem informs : Informs := by
  intro H J Val A _ _ code chosen I bij
  let φ : code →+ ((c : I) → A c.1.2) × Val :=
    { toFun := fun y => ((fun c : I => y.1 c.1.1 c.1.2), chosen y), map_zero' := by ext <;> simp, map_add' := fun a b => by ext <;> simp }
  let e := AddEquiv.ofBijective φ bij
  let cut : (H → (t : J) → A t) × Val →+ ((c : I) → A c.1.2) × Val :=
    { toFun := fun z => ((fun c : I => z.1 c.1.1 c.1.2), z.2), map_zero' := by ext <;> simp, map_add' := fun a b => by ext <;> simp }
  refine ⟨code.subtype.comp (e.symm.toAddMonoidHom.comp cut), fun s v => ?_, fun y hy => ?_⟩
  · have k : φ (e.symm (cut (s, v))) = cut (s, v) := e.apply_symm_apply _
    exact ⟨(e.symm (cut (s, v))).2, congrArg Prod.snd k, fun c hc => congrFun (congrArg Prod.fst k) ⟨c, hc⟩⟩
  · exact congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)

theorem dealt : Dealt := by
  intro G D₀ P all₀
  refine ⟨fun C' onto g d δ zero words => ?_, fun g j u hu => ?_, fun inj => Classical.axiom_of_choice (r := fun g (fix : (G.H → G.Listed) → G.H → G.Drafts) =>
    ∀ u (x : G.H → G.Priv), P.Words (fun j => P.draft g j (u, x j) - fix (fun l => P.list g l (u, x l)) j) x) fun g => ?_⟩ <;>
    obtain ⟨serves, apart, codes, meets⟩ := all₀ g
  on_goal 1 => replace onto := onto g
  on_goal 3 => replace inj := inj g
  all_goals clear all₀; generalize D₀ g = D at *
  · obtain ⟨y, hy, agree⟩ := codes.1 C' d δ (fun j hj => (zero j hj).1) words
    have each (i) := (poolShifts _ (D.pool i) C' (meets i)).1 (onto i) (y i) (fun c => D.value i c (δ ((D.pool i).dealer c)))
      (fun c hc => by rw [(zero _ hc).2, map_zero]) (fun r => (hy i r).1) fun r => (hy i r).2
    choose s hs hs' using each
    choose a ha using fun k => apart.2 k s
    let u : G.Streams := fun k => if Disjoint (G.members k) C' then a k else 0
    have reads (i) : D.streams u i = s i := by
      funext c j
      simp only [Setting.Dealing.streams, u]
      split_ifs with h
      · exact ha _ i c j rfl
      · rw [map_zero, apart.1, not_disjoint_iff] at *
        obtain ⟨l, hl, hl'⟩ := h
        refine (hs i c j ?_).symm
        rcases mem_insert.1 hl with rfl | hl
        · exact .inl hl'
        · exact .inr (mem_singleton.1 hl ▸ hl')
    refine ⟨u, fun k hk => if_neg hk, fun j => ?_⟩
    have same (i) (c : (D.pool i).Col) (e : (D.pool i).dealer c = j) : D.value i c (δ j) = D.value i c (δ ((D.pool i).dealer c)) := by rw [e]
    rw [(serves j u (δ j)).1, (serves j u (δ j)).2]
    constructor
    · rw [← map_zero D.pack]
      refine congrArg _ (funext fun i => ?_)
      rw [reads, list_congr _ j _ (same i), (hs' i j).1]; rfl
    · convert agree j using 3 with i
      funext r
      rw [reads, draft_congr _ j _ (same i), (hs' i j).2]
  · have own (i) (c : (D.pool i).Col) (e : (D.pool i).dealer c = j) : D.streams u i c = 0 := by
      funext l
      simp only [Setting.Dealing.streams]
      rw [hu _ (by rw [apart.1, e]; exact mem_insert_self _ _), map_zero]; rfl
    have toward (i) (c : (D.pool i).Col) : D.streams u i c j = 0 := by
      simp only [Setting.Dealing.streams]
      rw [hu _ (by rw [apart.1]; exact mem_insert_of_mem (mem_singleton_self _)), map_zero]
    have nil (i) (c : (D.pool i).Col) : (D.pool i).meet c (0, 0) = 0 := map_zero _
    rw [(serves j u 0).1, (serves j u 0).2]
    constructor
    · rw [← map_zero D.place]
      refine congrArg _ (funext fun i => funext fun r => sum_eq_zero fun c _ => ?_)
      split_ifs with e
      · simp [own i c e, nil]
      · simp [toward]
    · rw [← map_zero D.pack]
      refine congrArg _ (funext fun i => funext fun c => funext fun l => ?_)
      simp only [Pool.list]
      split_ifs with e
      · simp [own i c e.1, nil]
      · rfl
  · have back (l) (z z' : G.Streams × G.Priv) (h : P.list g l z = P.list g l z') (i) :
        (D.pool i).list l (D.streams z.1 i) (D.value i · z.2) = (D.pool i).list l (D.streams z'.1 i) (D.value i · z'.2) := by
      have e := inj l (z - z').1 (z - z').2 (by rw [Prod.mk.eta, map_sub, h, sub_self]) i
      rw [← sub_eq_zero, ← list_sub, ← e]
      congr 1
      · funext c j; simp [Setting.Dealing.streams]
      · funext c; simp
    refine ⟨fun lists j => D.place fun i r => (D.pool i).correction (fun c => let l := (D.pool i).dealer c; let z := invFun (P.list g l) (lists l)
      (D.pool i).list l (D.streams z.1 i) (D.value i · z.2) c) r j, fun u x => ?_⟩
    let v (i) (c : (D.pool i).Col) := D.value i c (x ((D.pool i).dealer c))
    have all (i r) := (poolShifts _ (D.pool i) ∅ (meets i)).2 (D.streams u i) (v i) r
    convert codes.2 _ x all using 2 with j
    rw [(serves j u (x j)).1, ← map_sub]
    refine congrArg _ (funext fun i => funext fun r => ?_)
    have same (l) (c : (D.pool i).Col) (e : (D.pool i).dealer c = l) : D.value i c (x l) = v i c := by rw [← e]
    simp only [Pi.sub_apply]
    rw [draft_congr _ j _ (same j)]
    congr 2
    funext c
    rw [back _ _ (u, x _) (invFun_eq ⟨_, rfl⟩), list_congr _ _ _ (same _)]

end LargeTables.Proof
