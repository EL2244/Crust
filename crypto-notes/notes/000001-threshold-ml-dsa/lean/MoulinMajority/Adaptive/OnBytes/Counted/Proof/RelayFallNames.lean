import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayFallBase
/-! # Names get their bytes, and the leak is written -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b j p n m m' m'' m₃ β π D f : ℕ} {s : HiddenStore G}
variable {Q : Type} {R : Q → Type} {J : Port Q R} {h : Party G} {l : List Fact} {n' : ℕ}

/-- A call of the source with its items in the order of the model. -/
theorem items_made : Made 50 fun g => ∀ (G : Setup) E β (x : Source G × ℕ) w, calling β x w → x.1.items.length ≤ 2 ^ 20 →
    Ev E w x.1.items (listOf secret) g (x.1.items.length * 358 + 30) :=
  ⟨_, fun G E β x w h l => (ev_back (c := placeCode 2) (m := 5) ⟨_, _, rfl, h.2.2.1, le_rfl⟩ (by omega)).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
/-- The state within the fold over names, from the state s₀ at its start. -/
def within (β j p : ℕ) (l : List Fact) (n n' : ℕ) (s₀ : HiddenStore G) : Rep (HiddenStore G) := fun s w =>
  staged β j p l n n' s w ∧ Kin s₀ s ∧ s.sources = s₀.sources
def nameIf (s : HiddenStore G) (e : ℕ ⊕ Bytes) : Prog Q R (HiddenStore G) := e.elim s.name fun _ => pure s
theorem named_eq (runs) (calls : List (Source G × ℕ)) (own) : ((named runs calls own).foldlM HiddenStore.name s : Prog Q R _) =
    runs.foldlM (fun s x => s.name x.2) s >>= fun s => calls.foldlM (fun s x => x.1.items.foldlM nameIf s) s >>= own.foldlM nameIf := by
  have a (l : List (ℕ ⊕ Bytes)) : (l.filterMap (·.getLeft?)).foldlM (m := Prog Q R) HiddenStore.name = l.foldlM (nameIf (G := G)) := by
    funext s; rw [List.foldlM_filterMap]; congr 1; funext s e; cases e <;> rfl
  rw [named, List.foldlM_append, List.foldlM_map, a]
  congr 1; funext s; rw [List.foldlM_append]; congr 1
  induction calls generalizing s with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.foldlM_append, List.foldlM_cons]; exact congrArg _ (funext ih)
theorem one_made : Made 600 fun g => ∀ (G : Setup) (E : Library) [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) β j p l n n' (s₀ s : HiddenStore G)
    (c : ℕ) w u, within β j p l n n' s₀ s w → hid c u → Cost.Ex E δ J (pair w u) (s.name c) (within β j p l n n' s₀) g (2 ^ 14) := by
  apply Exists.intro; refine ⟨fun G E _ δ Q R J β j p l n n' s₀ s c w u h h' => ?_, ?_⟩
  · have : Has _ c u := ⟨h'⟩
    have S : Ev E (pair w u) s _ .fst 1 := ⟨_, _, rfl, h.1, le_rfl⟩
    have T := ev_store S
    apply exLe
    · apply exIte inferInstance
      · exact fun _ => exPure (c := .fst) (n := 1) ⟨_, _, rfl, h, le_rfl⟩
      · intro _
        apply exMap (block_made.spec E δ Q R J _)
        exact fun z => (ev_same S.inRound (ev_show T.inRound inferInstance (ev_snd z.ok)) rfl).as fun _ g => ⟨g, h.2⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem ex_name {s₀ : HiddenStore G} [Flips E] (h : Ev E v s (within β j p l n n' s₀) c m) (h' : Ev E v b hid c' m') :
    Cost.Ex E δ J v (s.name b) (within β j p l n n' s₀) (.comp one_made.code (.pair c c')) (m + m' + 1 + 2 ^ 14 + 1) :=
  Ex.from (h.two h') fun _ ⟨_, _, e, g, g'⟩ => e ▸ one_made.spec G E δ Q R J β j p l n n' s₀ s b _ _ g g'
theorem all_made : Made 700 fun g => ∀ (G : Setup) (E : Library) [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) β j p l n n' (s₀ s : HiddenStore G)
    x w u, within β j p l n n' s₀ s w → listOf secret x u → x.length < 2 ^ 330 →
    Cost.Ex E δ J (pair w u) (x.foldlM nameIf s) (within β j p l n n' s₀) g (x.length * 2 ^ 15 + 20) := by
  apply Exists.intro; refine ⟨fun G E _ δ Q R J β j p l n n' s₀ s x w u h h' few => ?_, ?_⟩
  · apply exLe
    · apply ex_rounds (fun _ => 0) (fun _ => within β j p l n n' s₀) (ev_snd h') (c' := .fst) (m' := 1) ⟨_, _, rfl, h, le_rfl⟩ few
      intro z _ _ y
      exact exSum (ev_snd z.ok) (fun a => ex_name (Ev.soFar y.ok).inRound (ev_snd a.ok)) fun _ => exPure (Ev.soFar y.ok).inRound
    · simp only [List.map_const', List.sum_replicate, smul_zero]; norm_num; omega
  · exact Sized.out.trans (by decide +kernel)
theorem ex_all {s₀ : HiddenStore G} {x} [Flips E] (h : Ev E v s (within β j p l n n' s₀) c m) (h' : Ev E v x (listOf secret) c' m') (few : x.length < 2 ^ 330) :
    Cost.Ex E δ J v (x.foldlM nameIf s) (within β j p l n n' s₀) (.comp all_made.code (.pair c c')) (m + m' + 1 + (x.length * 2 ^ 15 + 20) + 1) :=
  Ex.from (h.two h') fun _ ⟨_, _, e, g, g'⟩ => e ▸ all_made.spec G E δ Q R J β j p l n n' s₀ s x _ _ g g' few
theorem names_made : Made 2500 fun g => ∀ (G : Setup) (E : Library) [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) β j p l n n' (s : HiddenStore G)
    runs (calls : List (Source G × ℕ)) own w u₁ u₂ u₃, staged β j p l n n' s w → listOf (Cost.both (entry β) hid) runs u₁ → listOf (calling β) calls u₂ →
    listOf secret own u₃ → (∀ x ∈ calls, x.1.items.length ≤ 2 ^ 20) → runs.length + calls.length + own.length < 2 ^ 300 →
    Cost.Ex E δ J (pair (pair (pair w u₁) u₂) u₃) ((named runs calls own).foldlM HiddenStore.name s)
      (fun s' w => staged β j p l n n' s' w ∧ Kin s s' ∧ s'.sources = s.sources) g
      ((runs.length + calls.length + reads calls + own.length) * 2 ^ 16 + 2 ^ 10) := by
  apply Exists.intro; refine ⟨fun G E _ δ Q R J β j p l n n' s runs calls own w u₁ u₂ u₃ h h₁ h₂ h₃ short few => ?_, ?_⟩
  · have : Has _ runs u₁ := ⟨h₁⟩; have : Has _ calls u₂ := ⟨h₂⟩; have : Has _ own u₃ := ⟨h₃⟩
    have : Has (within β j p l n n' s) s w := ⟨h, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    rw [named_eq]
    apply exLe
    · apply exBind (r := within β j p l n n' s)
      · apply ex_rounds (l := runs) (r := Cost.both (entry β) hid) (fun _ => 0) (fun _ => within β j p l n n' s) Ev.want Ev.want (by omega)
        exact fun z _ _ y => ex_name (Ev.soFar y.ok) inferInstance
      intro a
      apply exBind (r := within β j p l n n' s)
      · apply ex_rounds (l := calls) (r := calling β) (m'' := 100) (fun x => x.1.items.length * 2 ^ 16) (fun _ => within β j p l n n' s) Ev.want (ev_snd a.ok) (by omega)
        intro z o e y
        have := short _ (e.subset List.mem_cons_self)
        exact exLe (ex_all (Ev.soFar y.ok) ((ev_snd z.ok).comp fun t g => items_made.spec G E β z.a t g this) (by omega)) (by omega)
      exact fun a => ex_all (ev_snd a.ok) Ev.want (by omega)
    · simp only [List.map_const', List.sum_replicate, smul_zero, List.sum_map_mul_right, reads]; norm_num; omega
  · exact Sized.out.trans (by decide +kernel)
theorem ev_strings {r : Rep α} {x : List α} {g : α → Bytes} (h : Ev E v x.reverse (listOf r) c m) (h' : ∀ z : Held r, Ev E (pair v z.w) (g z.a) (sized 520) c' m')
    (few : x.length ≤ j) (l : j ≤ 2 ^ 290) : Ev E v (x.map g) (sized (j * 521 + 1)) (walk c (.num 0) (.pair (atCell c') (.comp .snd .fst)))
      (m + x.length * (m' + 330) + 17) := by
  have h : Ev E v x.reverse (many r x.length) c m := h.as fun _ g => g.le (by simp)
  have := Nat.mul_le_mul_left x.length (Nat.size_le.2 (show x.length < 2 ^ 291 by omega))
  have := Nat.mul_le_mul_right 521 few
  exact ((h.revMap h').coded.as fun _ g => by simpa using sized_le (by omega) g).le (by simp only [Nat.mul_add]; omega)
theorem ownedBy_le {l : List α} {o : List (Option (Party G))} : (ownedBy l o h).length ≤ l.length :=
  (List.length_filterMap_le ..).trans (by simp)
theorem leak_made : Made 1500 fun g => ∀ (G : Setup) E β j p b (s : HiddenStore G) (h : Party G) w u y, store β j p s w → seat h u →
    listOf (sized (2 * β + 600)) (coinsOf s.sources h) y → leakBits β j ≤ b → Ev E (pair (pair w u) y)
      (s.leak h ((ownedBy s.names s.namesOf h).map s.nameBytes)) (fun x => coded b (code (x.seed, x.coins, x.pairs, x.names))) g
      (((ownedBy s.pairs s.pairsOf h).length + (ownedBy s.names s.namesOf h).length) * 2 ^ 13 + 2 ^ 13) := by
  apply Exists.intro; refine ⟨fun G E β j p b s h w u y g g' g'' l => ?_, ?_⟩
  · have : Has _ s w := ⟨g⟩; have : Has _ h u := ⟨g'⟩
    have A : Ev E (pair (pair w u) y) (s.seeds h) (sized 514) _ _ := Ev.want
    have B := ((ev_snd (E := E) (v := pair w u) g'').as (r' := many _ j) (e' := coinsOf s.sources h) fun _ e => e.le (by
      simpa [coinsOf] using (List.length_filter_le ..).trans (g.2.2 28).2)).coded
    have C := ev_strings (g := fun e => e.elim (fun c => (s.shownPairs.lookup c).getD []) id)
      (ev_read (E := E) (v := pair (pair w u) y) (s := s) 32 (g := fun h => (ownedBy s.pairs s.pairsOf h).reverse) (x := h) inferInstance fun _ => id)
      (fun z => Ev.caseSum (r' := sized 520) (fun e : ℕ ⊕ Bytes => e.elim (fun c => (s.shownPairs.lookup c).getD []) id) (ev_snd z.ok)
        (fun c => Ev.caseOption (fun o : Option Bytes => o.getD []) (inferInstance : Ev E _ (s.shownPairs.lookup c.a) _ _ _)
          ((inferInstance : Ev E _ ([] : Bytes) _ _ _).as fun _ => sized_le (by decide)) fun x => (ev_snd x.ok).as fun _ e => sized_le (by decide) e.1)
        fun c => ev_snd c.ok) (ownedBy_le.trans (g.2.2 11).2) g.1.cap
    have D := ev_strings (g := s.nameBytes)
      (ev_read (E := E) (v := pair (pair w u) y) (s := s) 33 (g := fun h => (ownedBy s.names s.namesOf h).reverse) (x := h) inferInstance fun _ => id)
      (fun z => ev_bytes inferInstance (ev_snd z.ok)) (ownedBy_le.trans (g.2.2 14).2) g.1.cap
    refine ((A.two (B.two (C.two D))).as ?_).le (by norm_num; omega)
    rintro _ ⟨_, _, rfl, ⟨rfl, a₁⟩, _, _, rfl, ⟨rfl, a₂⟩, _, _, rfl, ⟨rfl, a₃⟩, rfl, a₄⟩
    refine ⟨rfl, le_trans ?_ l⟩
    simp only [Val.size, leakBits] at *
    nlinarith
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
