import Model.Lighter.StDef
/-! The pool of unspent nonces. -/
namespace Lighter.Layer
open Skel Sig E2E Classical
open Skel.Dist Skel.Prog
variable {K : Layer} {sb : Ball} {A : Mat} {k : Key}
namespace Pool
variable {N : Type}
theorem look_cons (e : (Nat × Nat) × N) (p : Pool N) (j : Nat × Nat) : List.lookup j (e :: p) = if j = e.1 then some e.2 else p.lookup j := by
  obtain ⟨a, b⟩ := e
  rw [List.lookup_cons]
  by_cases h : j = a
  · simp [h]
  · have : (j == a) = false := by simpa using h
    simp [this, h]
theorem look_filter (j i : Nat × Nat) : ∀ p : Pool N, (p.filter (·.1 ≠ j)).lookup i = if i = j then none else p.lookup i
  | [] => by simp
  | e :: p => by
    have ih := look_filter j i p
    rw [List.filter_cons, look_cons]
    by_cases h : e.1 = j
    · rw [if_neg (by simp [h]), ih]
      by_cases g : i = j
      · simp [g]
      · simp [g, h]
    · rw [if_pos (by simp [h]), look_cons, ih]
      by_cases g : i = e.1
      · simp [g, h]
      · simp [g]
theorem mapM_iff {α β : Type} (f : α → Option β) : ∀ (l : List α) (m : List β), l.mapM f = some m ↔ l.map f = m.map some
  | [], m => by cases m <;> simp
  | a :: l, m => by
    rw [List.mapM_cons]
    cases h : f a with
    | none => cases m <;> simp [h]
    | some b =>
      cases g : l.mapM f with
      | none =>
        cases m with
        | nil => simp
        | cons c m =>
          have := mapM_iff f l m
          rw [g] at this
          simp only [reduceCtorEq, false_iff] at this
          simp [this]
      | some u =>
        cases m with
        | nil => simp
        | cons c m =>
          have := mapM_iff f l m
          rw [g] at this
          simp [h, ← this]
theorem take_out : ∀ (js : List (Nat × Nat)) (p : Pool N) {ns p'}, takeAll js p = some (ns, p') →
    js.Nodup ∧ js.map (fun j => p.lookup j) = ns.map some ∧ ∀ j, p'.lookup j = if j ∈ js then none else p.lookup j
  | [], p, ns, p', h => by
    simp only [takeAll, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1, ← h.2]
  | j :: l, p, ns, p', h => by
    simp only [takeAll, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨n, h1, ⟨ms, q⟩, h2, rfl, rfl⟩ := h
    obtain ⟨a, b, c⟩ := take_out l _ h2
    have nj : j ∉ l := fun m => by
      have : List.lookup j (p.filter (·.1 ≠ j)) ∈ ms.map some := b ▸ List.mem_map_of_mem m
      rw [look_filter, if_pos rfl] at this
      simp at this
    refine ⟨List.nodup_cons.2 ⟨nj, a⟩, ?_, fun i => ?_⟩
    · simp only [List.map_cons, h1, ← b]
      congr 1
      exact List.map_congr_left fun i m => by rw [look_filter, if_neg fun e : i = j => nj (e ▸ m)]
    · rw [c, look_filter]
      by_cases e : i = j <;> simp [e]
theorem take_in : ∀ (js : List (Nat × Nat)) (p : Pool N) (ns : List N), js.Nodup → js.map (fun j => p.lookup j) = ns.map some → ∃ p', takeAll js p = some (ns, p')
  | [], p, ns, _, h => by cases ns <;> simp_all [takeAll]
  | _ :: _, _, [], _, h => by simp at h
  | j :: l, p, n :: ns, hn, h => by
    have hn := List.nodup_cons.1 hn
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨p', e⟩ := take_in l (p.filter (·.1 ≠ j)) ns hn.2 (by
      rw [← h.2]; exact List.map_congr_left fun i m => by rw [look_filter, if_neg fun e : i = j => hn.1 (e ▸ m)])
    exact ⟨p', by simp only [takeAll, h.1, Option.bind_some, e, Option.map_some]⟩
theorem look_keys (g : Nat × Nat → Option N) (q : Pool N) (j : Nat × Nat) : ∀ p : Pool N, (∀ e ∈ p, g e.1 = some e.2) →
    List.lookup j (p ++ q) = if j ∈ p.map (·.1) then g j else q.lookup j
  | [], _ => by simp
  | e :: p, h => by
    rw [List.cons_append, look_cons, look_keys g q j p fun e m => h e (List.mem_cons_of_mem _ m)]
    by_cases c : j = e.1
    · simp [c, h e List.mem_cons_self]
    · simp [c]
theorem free_iff {α : Type} (ν : α → Option Nonce) : ∀ (js : List α) (ns : List Nonce),
    js.map (fun j => (ν j).filter (·.free)) = ns.map some ↔ js.map ν = ns.map some ∧ ns.all (·.free) = true
  | [], ns => by cases ns <;> simp
  | _ :: _, [] => by simp
  | j :: l, n :: ns => by
    simp only [List.map_cons, List.cons.injEq, free_iff ν l ns, List.all_cons, Bool.and_eq_true, Option.filter_eq_some_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩
theorem zip_mem {α β γ : Type} {ν : α → Option β} : ∀ {js : List α} {ns : List β} {cs : List γ}, js.map ν = ns.map some →
    ∀ e ∈ js.zip (ns.zip cs), e.1 ∈ js ∧ e.2.1 ∈ ns ∧ ν e.1 = some e.2.1
  | [], _, _, _, _, m => by simp at m
  | _ :: _, [], _, _, _, m => by simp at m
  | _ :: _, _ :: _, [], _, _, m => by simp at m
  | j :: js, n :: ns, c :: cs, h, e, m => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.mem_cons] at m
    rcases m with rfl | m
    · exact ⟨List.mem_cons_self, List.mem_cons_self, h.1⟩
    · have := zip_mem h.2 e m
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2.1, this.2.2⟩
def ents : Phase → List Ent
  | .fixed l => l
  | .tested l _ => l
  | .done => []
def Copy (ν : Nat × Nat → Option Nonce) (e : Ent) : Prop := e.2.1.free = true ∧ ∃ b, ν e.1 = some { e.2.1 with free := b }
theorem Copy.mark {ν e} (h : Copy ν e) (l b) : Copy (mark ν l b) e := by
  obtain ⟨h1, c, h2⟩ := h
  refine ⟨h1, ?_⟩
  unfold Lighter.mark
  split
  · exact ⟨b, by rw [h2]; rfl⟩
  · exact ⟨c, h2⟩
structure Rel (σ : StS) (t : PS Nonce Phase) : Prop where
  low : t.low = σ.low
  blocks : t.blocks = σ.blocks
  phases : t.phases = σ.phases
  look : ∀ j, t.pool.lookup j = (σ.nonce j).filter (·.free)
  dom : ∀ j, σ.nonce j ≠ none → j.1 < σ.blocks
  copy : ∀ φ ∈ σ.phases, ∀ e ∈ ents φ, Copy σ.nonce e
theorem mark_dom {ν : Nat × Nat → Option Nonce} {l b j} (h : mark ν l b j ≠ none) : ν j ≠ none := fun e => h (by
  unfold mark; split <;> simp [e])
theorem mem_set {l : List Phase} {p : Nat} {φ ψ : Phase} (h : ψ ∈ l.set p φ) : ψ ∈ l ∨ ψ = φ := List.mem_or_eq_of_mem_set h
variable {σ : StS} {t : PS Nonce Phase}
theorem rel_smp (h : Rel σ t) (n : Nat → Nonce) (hn : ∀ a, (n a).free = true) :
    Rel { σ with blocks := σ.blocks + 1, nonce := fun j => if j.1 = σ.blocks ∧ j.2 < 32 then some (n j.2) else σ.nonce j }
      { t with blocks := σ.blocks + 1, pool := ((List.range 32).map fun a => ((σ.blocks, a), n a)) ++ t.pool } := by
  refine ⟨h.low, rfl, h.phases, fun j => ?_, fun j g => ?_, fun φ m e me => ?_⟩
  · show List.lookup j (_ ++ _) = Option.filter _ (ite _ _ _)
    rw [look_keys (fun j => some (n j.2)) _ _ _ (fun e m => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 m; rfl), h.look]
    have : j ∈ ((List.range 32).map fun a => ((σ.blocks, a), n a)).map (·.1) ↔ j.1 = σ.blocks ∧ j.2 < 32 := by
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp]
      exact ⟨fun ⟨a, x, e⟩ => e ▸ ⟨rfl, x⟩, fun x => ⟨j.2, x.2, by rw [← x.1]⟩⟩
    by_cases c : j.1 = σ.blocks ∧ j.2 < 32
    · rw [if_pos (this.2 c), if_pos c]; simp [Option.filter, hn]
    · rw [if_neg fun x => c (this.1 x), if_neg c]
  · show j.1 < σ.blocks + 1
    by_cases c : j.1 = σ.blocks ∧ j.2 < 32
    · omega
    · have := h.dom j (by simpa only [c, if_false] using g)
      omega
  · obtain ⟨h1, b, h2⟩ := h.copy φ m e me
    have := h.dom e.1 (by rw [h2]; simp)
    exact ⟨h1, b, by show ite _ _ _ = _; rw [if_neg (by omega)]; exact h2⟩
theorem rel_phase (h : Rel σ t) {js ns pool} (e : takeAll js t.pool = some (ns, pool)) (lo : St) (o : Option (List Two)) :
    Rel ⟨lo, σ.blocks, mark σ.nonce js false, σ.phases ++ [match o with | some cs => .fixed (js.zip (ns.zip cs)) | none => .done]⟩
      ⟨lo, σ.blocks, pool, σ.phases ++ [match o with | some cs => .fixed (js.zip (ns.zip cs)) | none => .done]⟩ := by
  obtain ⟨_, b, c⟩ := take_out js _ e
  have b' := (free_iff σ.nonce js ns).1 (b ▸ List.map_congr_left fun j _ => (h.look j).symm)
  refine ⟨rfl, rfl, rfl, fun j => ?_, fun j g => h.dom j (mark_dom g), fun φ m x mx => Copy.mark ?_ _ _⟩
  · show List.lookup j pool = Option.filter _ (mark _ _ _ j)
    rw [c, h.look]
    unfold mark
    split
    · cases σ.nonce j <;> simp [Option.filter]
    · rfl
  · rcases List.mem_append.1 m with m | m
    · exact h.copy φ m x mx
    · rw [List.mem_singleton.1 m] at mx
      cases o with
      | none => cases mx
      | some cs =>
        obtain ⟨_, u, v⟩ := zip_mem b'.1 x mx
        exact ⟨List.all_eq_true.1 b'.2 _ u, _, v⟩
theorem rel_set (h : Rel σ t) {p : Nat} {φ ψ : Phase} (e : σ.phases[p]? = some φ) (s : ∀ x ∈ ents ψ, x ∈ ents φ) :
    Rel { σ with phases := σ.phases.set p ψ } { t with phases := σ.phases.set p ψ } :=
  ⟨h.low, h.blocks, rfl, h.look, h.dom, fun χ m x mx => (mem_set m).elim (fun m => h.copy χ m x mx)
    fun g => h.copy φ (List.mem_of_getElem? e) x (s x (g ▸ mx))⟩
theorem rel_back (h : Rel σ t) (l : List Ent) (hl : ∀ e ∈ l, Copy σ.nonce e) :
    Rel { σ with nonce := mark σ.nonce (l.map (·.1)) true } { t with pool := (l.map fun e => (e.1, e.2.1)) ++ t.pool } := by
  refine ⟨h.low, h.blocks, h.phases, fun j => ?_, fun j g => h.dom j (mark_dom g), fun φ m x mx => (h.copy φ m x mx).mark _ _⟩
  show List.lookup j (_ ++ _) = Option.filter _ (mark _ _ _ j)
  rw [look_keys (fun j => (σ.nonce j).map ({ · with free := true })) _ _ _ (fun e m => by
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
    obtain ⟨h1, b, h2⟩ := hl x mx
    show Option.map _ (σ.nonce x.1) = some x.2.1
    rw [h2, Option.map_some, ← h1]), h.look, List.map_map]
  unfold mark
  by_cases c : j ∈ l.map (·.1)
  · rw [if_pos c, if_pos (by exact c)]
    cases σ.nonce j <;> simp [Option.filter]
  · rw [if_neg c, if_neg (by exact c)]
theorem res_eq (l : List Ent) (o : List (Option Bool)) : K.resOf k l o = (l[o.findIdx (·.isSome)]?).bind fun e =>
    (o.getD (o.findIdx (·.isSome)) none).map fun s => (o.findIdx (·.isSome), s, fun i => if i < K.l then
      polysQ e.2.1.y i + Sig.Assemble.toq (if s then e.2.2.2 else e.2.2.1) * polysQ k.s i else 0) := by
  simp only [resOf, outOf, Option.map_map]
  rfl
theorem step_le (h : Rel σ t) (q : CallS) (f : AnsS × StS → Rat) (f' : AnsS × PS Nonce Phase → Rat)
    (hf : ∀ a u u', Rel u u' → f (a, u) ≤ f' (a, u')) : (K.stepS sb A k σ q).E f ≤ (K.stepP sb A k false t q).E f' := by
  have no : (Dist.pure (AnsS.base .no, σ)).E f ≤ (Dist.pure (AnsS.base .no, t)).E f' := by rw [E_pure, E_pure]; exact hf _ _ _ h
  have low : ∀ c, ((K.step sb A k σ.low c).map fun r => (AnsS.base r.1, { σ with low := r.2 })).E f ≤
      ((K.step sb A k t.low c).map fun r => (AnsS.base r.1, { t with low := r.2 })).E f' := fun c => by
    rw [E_map, E_map, h.low]
    exact E_mono _ fun r => hf _ _ _ ⟨rfl, h.blocks, h.phases, h.look, h.dom, h.copy⟩
  cases q with
  | base c =>
    cases c with
    | sample row f0 xa v =>
      simp only [stepS, stepP]
      cases K.rows[row]? with
      | none => exact no
      | some R =>
        by_cases c : 1 ≤ f0 ∧ f0 ≤ 63
        · simp only [c, and_self, if_true, Bool.false_eq_true, false_and, if_false, E_bind, E_map, h.blocks]
          exact E_mono _ fun x => E_mono _ fun y => hf _ _ _ (rel_smp h (fun a => ⟨R, R.nonce x a, y a, true⟩) fun _ => rfl)
        · simp only [c, if_false]; exact no
    | _ => exact low _
  | phase μ l =>
    simp only [stepS, stepP]
    generalize (l.map fun p => (p.1, p.2.1)) = js
    have lk : js.map (fun j => t.pool.lookup j) = js.map fun j => (σ.nonce j).filter (·.free) := List.map_congr_left fun j _ => h.look j
    cases e : takeAll js t.pool with
    | some r =>
      obtain ⟨ns, pool⟩ := r
      obtain ⟨a, b, _⟩ := take_out js _ e
      have b' := (free_iff σ.nonce js ns).1 (lk ▸ b)
      rw [(mapM_iff _ _ _).2 b'.1]
      by_cases c : 1 ≤ l.length ∧ l.length ≤ 20
      · simp only [c, a, b'.2, and_self, if_true, Bool.false_eq_true, if_false, E_map, h.low, h.blocks, h.phases]
        exact E_mono _ fun r => hf _ _ _ (rel_phase h e _ _)
      · show Dist.E (ite _ _ _) _ ≤ Dist.E (ite _ _ _) _
        rw [if_neg c, if_neg fun g => c ⟨g.1, g.2.1⟩]; exact no
    | none =>
      cases g : js.mapM σ.nonce with
      | none => exact no
      | some ns =>
        show Dist.E (ite _ _ _) _ ≤ _
        rw [if_neg fun c => ?_]
        · exact no
        · obtain ⟨p', e'⟩ := take_in js t.pool ns c.2.2.1 (lk ▸ (free_iff σ.nonce js ns).2 ⟨(mapM_iff _ _ _).1 g, c.2.2.2⟩)
          rw [e] at e'; cases e'
  | test p =>
    simp only [stepS, stepP, h.phases]
    cases e : σ.phases[p]? with
    | none => exact no
    | some φ =>
      cases φ with
      | fixed l =>
        simp only [E_map]
        exact E_mono _ fun r => hf _ _ _ (rel_set h e fun _ m => m)
      | _ => exact no
  | release p =>
    simp only [stepS, stepP, h.phases]
    cases e : σ.phases[p]? with
    | none => exact no
    | some φ =>
      cases φ with
      | tested l o =>
        simp only [E_pure, res_eq]
        exact hf _ _ _ (rel_back (rel_set (ψ := .done) h e fun _ m => by cases m) (l.drop (o.findIdx (·.isSome) + 1))
          fun x m => h.copy _ (List.mem_of_getElem? e) x (List.mem_of_mem_drop m))
      | _ => exact no
end Pool
theorem hop_pool (ζ : Int) (T : Prog CallS AnsS Sol) : K.winS0 sb A k ζ T ≤ K.winP sb A k false ζ T :=
  run_sim Pool.Rel (fun _ _ q h f f' hf _ => Pool.step_le h q f f' hf) T _ _
    ⟨rfl, rfl, rfl, fun _ => rfl, fun _ g => absurd rfl g, fun _ m => by cases m⟩ _ _
    (fun x u u' h => by show K.finS sb A k ζ x u.low ≤ K.finS sb A k ζ x u'.low; rw [h.low]; exact Rat.le_refl)
    fun r => by unfold finS fin; split; exact Rat.le_refl; exact E_nonneg _ fun _ => ind_nonneg _
end Lighter.Layer
