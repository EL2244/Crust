import Moulin.Proof.Chain.BridgeFill
import MoulinMajority.Proof.AllKeys.Plan
open Moulin.Proof
noncomputable section
namespace MoulinMajority.AllKeys.Tilt
open Classical Function Shared.Games Common Moulin.Proof Moulin.Proof.Trees MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Picked)
variable {n : ℕ} (cls : Moulin.Proof.Class) (ξ : Fin n → Block)

def fillKey (k : Kept) : Kept := { k with tries := if k.cls = cls then Trees.fill ξ k.tries else k.tries }
def fillAll (σ : Store) : Store := (σ.1.map (fillKey cls ξ), σ.2)
theorem fillKey_blocks (k : Kept) : (fillKey cls ξ k).tries.blocks.length = k.tries.blocks.length := by
  unfold fillKey; split_ifs
  exacts [length_fill .., rfl]
theorem fillKey_mus (k : Kept) : (fillKey cls ξ k).tries.mus = k.tries.mus := by
  unfold fillKey; split_ifs <;> rfl
theorem share_fill (C : Caps) (l : List Kept) (i : ℕ) : share C (l.map (fillKey cls ξ)) i = share C l i := by
  simp only [share, List.eraseIdx_map, List.map_map, comp_def, fillKey_blocks, fillKey_mus]
theorem ending_fill (o : Box.Output) (σ : Store) : ending o (fillAll cls ξ σ) = ending o σ := by
  have m : musOf ((σ.1.map (fillKey cls ξ)).map Kept.tries) = musOf (σ.1.map Kept.tries) := by
    simp only [musOf, List.flatMap_map, fillKey_mus]
  have e (g : ℕ × Pair) : (∃ k ∈ (σ.1.map (fillKey cls ξ))[g.1]?, Finds k.A k.T g.2) ↔
      ∃ k ∈ σ.1[g.1]?, Finds k.A k.T g.2 := by
    rw [List.getElem?_map]
    cases σ.1[g.1]? with
    | none => simp
    | some k => simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']; rfl
  simp only [ending, fillAll, m, e]
  rcases o.forgery with _ | ⟨i, msg, s⟩
  · rfl
  · simp only [List.getElem?_map]
    cases σ.1[i]? <;> rfl

theorem sum_split {α : Type} (φ : α → ℕ) {l : List α} {i : ℕ} {k : α} (h : l[i]? = some k) (k' : α) :
    (l.map φ).sum = φ k + ((l.eraseIdx i).map φ).sum ∧ ((l.set i k').map φ).sum = φ k' + ((l.eraseIdx i).map φ).sum := by
  induction l generalizing i with
  | nil => cases h
  | cons a l ih =>
    cases i with
    | zero => cases h; exact ⟨rfl, rfl⟩
    | succ i =>
      have := ih h
      simp only [List.set_cons_succ, List.eraseIdx_cons_succ, List.map_cons, List.sum_cons]
      omega
def tally (f : Attempts → ℕ) (l : List Kept) : ℕ := (l.map fun k => if k.cls = cls then f k.tries else 0).sum
variable {cls} {l : List Kept} {i : ℕ} {k : Kept}
theorem tally_set (f : Attempts → ℕ) (h : l[i]? = some k) (t : Attempts) :
    (k.cls = cls → tally cls f (l.set i { k with tries := t }) + f k.tries = tally cls f l + f t) ∧
    (k.cls ≠ cls → tally cls f (l.set i { k with tries := t }) = tally cls f l) := by
  obtain ⟨a, b⟩ := sum_split (fun k => if k.cls = cls then f k.tries else 0) h { k with tries := t }
  unfold tally
  rw [a, b]
  exact ⟨fun c => by simp only [if_pos c]; omega, fun c => by simp only [if_neg c]⟩
theorem tally_le (f : Attempts → ℕ) (h : l[i]? = some k) :
    tally cls f l ≤ f k.tries + ((l.eraseIdx i).map (f ·.tries)).sum := by
  rw [← (sum_split (f ·.tries) h k).1]
  exact List.sum_le_sum fun k _ => by split_ifs; exacts [le_rfl, Nat.zero_le _]

variable (cls) in
def Keys (who own : Fin n → ℕ) (K : Finset (Fin n)) (U O : Finset (Fin n × Fin 4)) (l : List Kept) : Prop :=
  ∀ i k, l[i]? = some k → k.cls = cls →
    Passes cls.row k.s ∧ ∀ e ∈ k.tries.blocks, ∀ j, Fine own (K.filter (who · = i)) U O e.1 j (e.2 j)
variable (cls) in
def Pool (M : ℕ) (l : List Kept) (K : Finset (Fin n)) (U : Finset (Fin n × Fin 4)) : Prop := ∃ who own O,
  U ⊆ O ∧ O.card ≤ tally cls (·.mus.length) l ∧ O.card ≤ M ∧ K.card ≤ tally cls (·.blocks.length) l ∧
  (∀ x ∈ U, x.1 ∈ K) ∧ Keys cls who own K U O l
variable {M : ℕ} {K : Finset (Fin n)} {U U' O O' : Finset (Fin n × Fin 4)} {who own : Fin n → ℕ} {no : ℕ} {j : Fin 4}
  {τ : Attempt}
theorem pool_start : Pool (n := n) cls M [] ∅ ∅ :=
  ⟨fun _ => 0, fun _ => 0, ∅, subset_rfl, le_rfl, Nat.zero_le _, le_rfl, by simp, fun _ _ h => nomatch h⟩
theorem Pool.cap (h : Pool cls M l K U) : U.card ≤ M := by
  obtain ⟨_, _, _, a, -, c, -⟩ := h
  exact (Finset.card_le_card a).trans c
theorem Pool.passes (h : Pool cls M l K U) (hk : l[i]? = some k) (hc : k.cls = cls) : Passes cls.row k.s := by
  obtain ⟨_, _, _, -, -, -, -, -, f⟩ := h
  exact (f i k hk hc).1
theorem of_set {k' k'' : Kept} {i' : ℕ} (h : (l.set i k')[i']? = some k'') :
    i = i' ∧ k' = k'' ∨ i ≠ i' ∧ l[i']? = some k'' := by
  rw [List.getElem?_set] at h
  split_ifs at h with a b
  exacts [.inl ⟨a, Option.some.inj h⟩, .inr ⟨a, h⟩]
theorem Pool.joined (h : Pool cls M l K U) {c : Moulin.Proof.Class} {s : Pair} (pass : Passes c.row s) (rho A) :
    Pool cls M (l ++ [⟨c, rho, A, s, ⟨[], []⟩⟩]) K U := by
  obtain ⟨who, own, O, a, b, r, d, e, f⟩ := h
  refine ⟨who, own, O, a, b.trans ?_, r, d.trans ?_, e, fun i k hk hc => ?_⟩
  · simp [tally]
  · simp [tally]
  · rw [List.getElem?_append] at hk
    split_ifs at hk
    · exact f i k hk hc
    · obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hk)
      exact ⟨hc ▸ pass, fun _ he => nomatch he⟩
theorem Pool.other (h : Pool cls M l K U) (hk : l[i]? = some k) (hc : k.cls ≠ cls) (t : Attempts) :
    Pool cls M (l.set i { k with tries := t }) K U := by
  obtain ⟨who, own, O, a, b, r, d, e, f⟩ := h
  refine ⟨who, own, O, a, ((tally_set _ hk t).2 hc).symm ▸ b, r, ((tally_set _ hk t).2 hc).symm ▸ d, e,
    fun i' k' hk' hc' => ?_⟩
  rcases of_set hk' with ⟨-, rfl⟩ | ⟨-, old⟩
  exacts [(hc hc').elim, f i' k' old hc']
theorem Keys.put (h : Keys cls who own K U O l) (hk : l[i]? = some k) (hc : k.cls = cls) {B} (hw : who B = i)
    (hB : own B = no) (hU : ∀ x ∈ U', x = (B, j) ∨ x ∈ U) (hO : O ⊆ O')
    (new : Fine own (K.filter (who · = i)) U' O' no j τ) (mus : List Bytes) :
    Keys cls who own K U' O' (l.set i { k with tries := ⟨(k.tries.put no j τ).blocks, mus⟩ }) := by
  intro i' k' hk' hc'
  rcases of_set hk' with ⟨rfl, rfl⟩ | ⟨ne, old⟩
  · exact ⟨(h i k hk hc).1, fine_put (h i k hk hc).2 hB hU hO new⟩
  · refine ⟨(h i' k' old hc').1, fun e he j' => ?_⟩
    obtain ⟨D, kD, g, o, u, m, s⟩ := (h i' k' old hc').2 e he j'
    refine ⟨D, kD, g, o, fun x => u ((hU _ x).resolve_left fun e => ?_), fun x => hO (m x), s⟩
    obtain ⟨rfl, rfl⟩ := e
    exact ne (hw.symm.trans (Finset.mem_filter.1 kD).2)
theorem Pool.opened (h : Pool cls M l K U) (hk : l[i]? = some k) (hc : k.cls = cls) (g : k.tries.get no j = some τ)
    (made : τ.stage = .made) (room : k.tries.mus.length < M - ((l.eraseIdx i).map (·.tries.mus.length)).sum)
    {mu w p} (hp : ∀ x ∈ p, Picked x.c) : Pool cls M (l.set i { k with tries :=
      ⟨(k.tries.put no j { τ with stage := .opened mu w p }).blocks, mu :: k.tries.mus⟩ }) K U := by
  obtain ⟨who, own, O, a, b, -, d, e, f⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, kB, gn, o, u, -, -⟩ := (f i k hk hc).2 x hx j
  have c := Finset.card_insert_le (B, j) O
  have le := tally_le (cls := cls) (·.mus.length) hk
  refine ⟨who, own, insert (B, j) O, a.trans (Finset.subset_insert ..), ?_, by omega, ?_, e,
    f.put (τ := { x.2 j with stage := .opened mu w p }) hk hc (Finset.mem_filter.1 kB).2 o (fun _ => .inr)
      (Finset.subset_insert ..) ⟨B, kB, gn, o, fun m => ?_, fun _ => Finset.mem_insert_self .., hp⟩ _⟩
  · have := (tally_set (·.mus.length) hk ⟨(k.tries.put x.1 j { x.2 j with stage := .opened mu w p }).blocks,
      mu :: k.tries.mus⟩).1 hc
    simp only [List.length_cons] at this
    omega
  · have := (tally_set (·.blocks.length) hk ⟨(k.tries.put x.1 j { x.2 j with stage := .opened mu w p }).blocks,
      mu :: k.tries.mus⟩).1 hc
    simp only [length_put] at this
    omega
  · cases made.symm.trans (u m)
theorem tally_put (hk : l[i]? = some k) (hc : k.cls = cls) :
    tally cls (·.mus.length) (l.set i { k with tries := k.tries.put no j τ }) = tally cls (·.mus.length) l ∧
    tally cls (·.blocks.length) (l.set i { k with tries := k.tries.put no j τ }) = tally cls (·.blocks.length) l :=
  ⟨Nat.add_right_cancel ((tally_set (·.mus.length) hk _).1 hc),
    Nat.add_right_cancel (((tally_set (·.blocks.length) hk _).1 hc).trans (congrArg _ length_put))⟩
theorem Pool.gated (h : Pool cls M l K U) (hk : l[i]? = some k) (hc : k.cls = cls) (g : k.tries.get no j = some τ)
    {mu w p} (st : τ.stage = .opened mu w p) (c gv) :
    Pool cls M (l.set i { k with tries := k.tries.put no j { τ with stage := .gated mu w p c gv } }) K U := by
  obtain ⟨who, own, O, a, b, r, d, e, f⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, kB, gn, o, u, m, s⟩ := (f i k hk hc).2 x hx j
  rw [st] at u m s
  exact ⟨who, own, O, a, b.trans_eq (tally_put hk hc).1.symm, r, d.trans_eq (tally_put hk hc).2.symm, e,
    f.put (τ := { x.2 j with stage := .gated mu w p c gv }) hk hc (Finset.mem_filter.1 kB).2 o (fun _ => .inr) subset_rfl
      ⟨B, kB, gn, o, fun z => (by cases u z), fun _ => m (by simp), s⟩ _⟩
theorem Pool.done (h : Pool cls M l K U) (hk : l[i]? = some k) (hc : k.cls = cls) (g : k.tries.get no j = some τ)
    {mu w p c gv} (st : τ.stage = .gated mu w (some p) c gv) : ∃ B ∈ K, τ.gn = B ∧ (B, j) ∉ U ∧ Picked p.c ∧
      Pool cls M (l.set i { k with tries := k.tries.put no j { τ with stage := .done } }) K (insert (B, j) U) := by
  obtain ⟨who, own, O, a, b, r, d, e, f⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, kB, gn, o, u, m, s⟩ := (f i k hk hc).2 x hx j
  rw [st] at u m s
  have mem := m (by simp)
  have old := (Finset.mem_filter.1 kB).1
  refine ⟨B, old, gn, fun z => (by cases u z), s p rfl, who, own, O, Finset.insert_subset mem a,
    b.trans_eq (tally_put hk hc).1.symm, r, d.trans_eq (tally_put hk hc).2.symm, fun y hy => ?_,
    f.put (τ := { x.2 j with stage := .done }) hk hc (Finset.mem_filter.1 kB).2 o (fun _ => Finset.mem_insert.1) subset_rfl
      ⟨B, kB, gn, o, fun _ => rfl, fun _ => mem, trivial⟩ _⟩
  rcases Finset.mem_insert.1 hy with rfl | hy
  exacts [old, e y hy]
theorem Pool.made (h : Pool cls M l K U) (hk : l[i]? = some k) (hc : k.cls = cls)
    (room : k.tries.blocks.length < n - ((l.eraseIdx i).map (·.tries.blocks.length)).sum) : ∃ B ∉ K,
    (∀ f : Fin 4 → Attempt, (∀ j, (f j).gn = B.val ∧ (f j).stage = .made) →
      Pool cls M (l.set i { k with tries := ⟨k.tries.blocks ++ [(no, f)], k.tries.mus⟩ }) (insert B K) U) ∧
    ∀ ξ b, ∀ k' ∈ l, fillKey cls (update ξ B b) k' = fillKey cls ξ k' := by
  obtain ⟨who, own, O, a, b, r, d, e, f⟩ := h
  have le := tally_le (cls := cls) (·.blocks.length) hk
  obtain ⟨B, -, new⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := K) (t := Finset.univ)
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have keep {i' no' j τ} (z : Fine own (K.filter (who · = i')) U O no' j τ) :
      Fine (update own B no) ((insert B K).filter (update who B i · = i')) U O no' j τ := by
    obtain ⟨D, kD, gn, o, z⟩ := z
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 kD
    have ne : D ≠ B := fun e => new (e ▸ k1)
    exact ⟨D, Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem k1, (update_of_ne ne ..).trans k2⟩, gn,
      (update_of_ne ne ..).trans o, z⟩
  refine ⟨B, new, fun g hg => ⟨update who B i, update own B no, O, a, ?_, r, ?_,
    fun y hy => Finset.mem_insert_of_mem (e y hy), fun i' k' hk' hc' => ?_⟩, fun ξ c k' hk' => ?_⟩
  · exact b.trans_eq (Nat.add_right_cancel
      ((tally_set (·.mus.length) hk ⟨k.tries.blocks ++ [(no, g)], k.tries.mus⟩).1 hc)).symm
  · have := (tally_set (·.blocks.length) hk ⟨k.tries.blocks ++ [(no, g)], k.tries.mus⟩).1 hc
    have c := Finset.card_insert_le B K
    simp only [List.length_append, List.length_singleton] at this
    omega
  · rcases of_set hk' with ⟨rfl, rfl⟩ | ⟨ne, old⟩
    · refine ⟨(f i k hk hc).1, fun x hx j => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact keep ((f i k hk hc).2 x hx j)
      · obtain rfl := List.mem_singleton.1 hx
        exact ⟨B, Finset.mem_filter.2 ⟨Finset.mem_insert_self .., update_self ..⟩, (hg j).1, update_self ..,
          fun u => (new (e _ u)).elim, fun m => (m (hg j).2).elim, (hg j).2 ▸ trivial⟩
    · exact ⟨(f i' k' old hc').1, fun x hx j => keep ((f i' k' old hc').2 x hx j)⟩
  · unfold fillKey
    split_ifs with hc'
    · obtain ⟨i', old⟩ := List.getElem?_of_mem hk'
      refine congrArg (fun l => ({ k' with tries := ⟨l, k'.tries.mus⟩ } : Kept))
        (List.map_congr_left fun x hx => congrArg _ (funext fun j => ?_))
      obtain ⟨D, kD, gn, -⟩ := (f i' k' old hc').2 x hx j
      simp only [fillTry, gn, atPlace_val, update_of_ne fun e : D = B => new (e ▸ (Finset.mem_filter.1 kD).1)]
    · rfl
end MoulinMajority.AllKeys.Tilt
