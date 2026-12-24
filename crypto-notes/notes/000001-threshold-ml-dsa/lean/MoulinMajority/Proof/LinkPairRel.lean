import MoulinMajority.Proof.LinkNameRight
import MoulinMajority.Proof.LinkPairLaw
open Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Pair
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority.Linking.Name
open Shared.Gauss hiding Dig
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {t : HiddenStore G} {g : Log} {β : Type} {U U' : ℕ × Bytes → Prop}

abbrev TR := Tab (Two Cell.Ans Names.Ans)
def cellAt (p : ℕ × Bytes) : Cell ⊕ Names := .inl (.own (0, p.1, label "pair", p.2))
theorem cellAt_inj {p p' : ℕ × Bytes} (e : cellAt p = cellAt p') : p = p' := by
  simp only [cellAt, Sum.inl.injEq, Cell.own.injEq, Prod.mk.injEq, true_and] at e; exact Prod.ext e.1 e.2
def Used (t : HiddenStore G) (g : Log) (p : ℕ × Bytes) : Prop :=
  p ∈ g.opened ∨ p ∈ t.edges.map (·.1) ∨ (Sum.inl p.1, p.2) ∈ t.edges.map (·.2)
structure Sym (t : HiddenStore G) : Prop where
  apart : t.cts.Nodup
  shown : t.disclosed = []
  pairs : ∀ c, .inl c ∈ t.pairs → c ∈ t.edges.map (·.1.1)
  made : ∀ x ∈ t.made, x.1.1 ∈ t.edges.map (·.1.1)
structure Tabs (t : HiddenStore G) (U : ℕ × Bytes → Prop) (T T' : TR) : Prop where
  same : ∀ z, (∀ p ∈ t.edges.map (·.1), z ≠ cellAt p) → (∀ c, z ≠ .inr (.pair c)) → T' z = T z
  key : ∀ c ∈ t.edges.map (·.1.1), ∃ b, Known νR (pairKey 2 t c) b T ∧ Known νR (pairKey 3 t c) b T'
  none : ∀ c ∉ t.edges.map (·.1.1), T' (.inr (.pair c)) = none
  fresh : ∀ p, T (cellAt p) ≠ Option.none → U p
abbrev Tw (t : HiddenStore G) (U : ℕ × Bytes → Prop) (p p' : Lv β) : Prop := Twins νR νR (Tabs t U) p p'
theorem Tabs.mono {T T'} (u : Tabs t U T T') (h : ∀ p, U p → U' p) : Tabs t U' T T' := ⟨u.1, u.2, u.3, fun p n => h p (u.4 p n)⟩
theorem fresh_put {T : TR} {z v} (u : ∀ p, T (cellAt p) ≠ none → U p) (h : ∀ p, z = cellAt p → U p) (p) (n : put T z v (cellAt p) ≠ none) : U p := by
  by_cases e : cellAt p = z
  exacts [h p e.symm, u p (by rwa [put_ne _ _ e] at n)]
theorem sameT (z : Cell ⊕ Names) (m : Two Cell.Ans Names.Ans z → β) (h₁ : ∀ p ∈ t.edges.map (·.1), z ≠ cellAt p) (h₂ : ∀ c, z ≠ .inr (.pair c))
    (h₃ : ∀ p, z = cellAt p → U p) : Tw t U (.ask z fun v => .ret (m v)) (.ask z fun v => .ret (m v)) := by
  refine Twins.read m m (fun v => v) (PMF.map_id _) (fun _ => rfl) (fun T T' u => ?_) fun T T' v u e => ?_
  · rw [u.same z h₁ h₂]; cases T z <;> rfl
  · have x := put_ext e v; have x' := put_ext ((u.same z h₁ h₂).trans e) v
    refine ⟨fun z' a b => ?_, fun c m => (u.key c m).imp fun _ r => ⟨r.1.mono x, r.2.mono x'⟩,
      fun c m => by rw [put_ne _ _ (h₂ c).symm, u.none c m], fresh_put u.fresh h₃⟩
    by_cases c : z' = z
    · subst c; rw [put_self, put_self]
    · rw [put_ne _ _ c, put_ne _ _ c, u.same z' a b]
theorem pubT (f : Fun) : Tw t U (pub f) (pub f) :=
  sameT (.inl (.pub f)) (fun v => v) (fun _ _ => by simp [cellAt]) (fun _ => by simp) fun _ e => by simp [cellAt] at e
theorem kemT (b : ℕ ⊕ Bytes) (y : Bytes) (h : ∀ c, b = .inl c → (c, y) ∉ t.edges.map (·.1) ∧ U (c, y)) : Tw t U (kemAt 2 b y) (kemAt 3 b y) := by
  cases b with
  | inl c =>
    exact sameT (cellAt (c, y)) (fun v => v) (fun p m e => (h c rfl).1 (cellAt_inj e ▸ m)) (fun _ => by simp [cellAt])
      fun p e => cellAt_inj e ▸ (h c rfl).2
  | inr b => exact pubT (.prf _ _ _)
theorem pairT {e : ℕ ⊕ Bytes} (h : ∀ c, e = .inl c → c ∈ t.edges.map (·.1.1)) (w : String) (y : Bytes) :
    Tw t U (pairAt 2 t e w y) (pairAt 3 t e w y) := by
  cases e with
  | inl c => exact (of_known fun T T' u => u.key c (h c rfl)).bind fun _ => pubT (.prf _ _ _)
  | inr b => exact pubT (.prf _ _ _)
theorem Sym.getD (h : Sym t) (n c : ℕ) (e : t.pairs.getD n (.inr []) = .inl c) : c ∈ t.edges.map (·.1.1) := by
  refine h.pairs c ?_
  rw [List.getD_eq_getElem?_getD] at e
  cases x : t.pairs[n]? with
  | none => simp [x] at e
  | some v => rw [x] at e; exact List.mem_of_getElem? (x.trans (congrArg some e))
theorem nameT (h : Sym t) (e : ℕ ⊕ Bytes) : Tw t U (e.elim (nameOf 2 t) pure) (e.elim (nameOf 3 t) pure) := by
  cases e with
  | inr b => exact Twins.pure b
  | inl c =>
    show Tw t U (nameOf 2 t c) (nameOf 3 t c)
    unfold nameOf
    cases x : t.made.find? (·.2 = c) with
    | none => exact sameT (.inr (.name c)) List.ofFn (fun _ _ => by simp [cellAt]) (fun _ => by simp) fun _ e => by simp [cellAt] at e
    | some z => exact (pairT (fun c e => Sum.inl.inj e ▸ h.made z (List.mem_of_find?_eq_some x)) _ _).map _
theorem gT (h : Sym t) (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) : Tw t U (gAt 2 t e w y) (gAt 3 t e w y) :=
  (nameT h e).bind fun _ => pubT (.g _ _)
theorem read_some {c y} {T : TR} {v : Stream} (e : T (cellAt (c, y)) = some v) (F : Stream × TR → ℝ≥0∞) :
    avg (lazyT νR (kemAt 2 (.inl c) y) T) F = F (v, T) :=
  (congrArg (avg · F) (lazyT_ask_some (ν := νR) (z := cellAt (c, y)) Prog.ret e)).trans (avg_pure ..)
theorem read_none {c y} {T : TR} (e : T (cellAt (c, y)) = none) (F : Stream × TR → ℝ≥0∞) :
    avg (lazyT νR (kemAt 2 (.inl c) y) T) F = avg (unif Stream) fun v => F (v, put T (cellAt (c, y)) v) :=
  (avg_lazy_none (ν := νR) (z := cellAt (c, y)) Prog.ret e F).trans (congrArg _ (funext fun _ => avg_pure ..))
theorem secondT (b : ℕ ⊕ Bytes) (y : Bytes) (h : ∀ c, b = .inl c → U (c, y)) : ∃ q : Lv Stream,
    Couples νR νR (Tabs t U) (fun v T _ T' => Tabs t U T T' ∧ Known νR (kemAt 2 b y) v T) (kemAt 2 b y) q := by
  by_cases c : ∃ c, b = .inl c ∧ (c, y) ∈ t.edges.map (·.1)
  · obtain ⟨c, rfl, m⟩ := c
    refine ⟨pure 0, known_left (Ψ := fun _ T _ T' => Tabs t U T T') (fun T T' F F' u w => ?_) (noDraw_kemAt ..)⟩
    rw [avg_lazy_pure]
    cases e : T (cellAt (c, y)) with
    | some v => rw [read_some e]; exact w _ _ _ _ u
    | none =>
      rw [read_none e, ← avg_const (unif Stream) (F' _)]
      refine avg_le_avg fun v _ => ?_
      exact w _ _ _ _ ⟨fun z a b => (u.same z a b).trans (put_ne (z := cellAt (c, y)) T v (a _ m)).symm, fun c m => (u.key c m).imp fun _ r => ⟨r.1.mono (put_ext e v), r.2⟩,
        u.none, fresh_put u.fresh fun p e => cellAt_inj e ▸ h c rfl⟩
  · refine ⟨kemAt 3 b y, fun T T' F F' u w => known_left (kemT b y fun a e => ⟨fun m => c ⟨a, e, m⟩, h a e⟩) (noDraw_kemAt ..) T T' F F' u
      fun _ _ _ _ r => w _ _ _ _ ⟨r.1.2, r.2⟩⟩
theorem avg_any {γ δ : Type} (p : PMF γ) (p' : PMF δ) {F : γ → ℝ≥0∞} {F' : δ → ℝ≥0∞} (h : ∀ a b, F a ≤ F' b) : avg p F ≤ avg p' F' := by
  rw [← avg_const p (avg p' F')]
  exact avg_le_avg fun a _ => (avg_const p' (F a)).symm.trans_le (avg_le_avg fun b _ => h a b)
theorem level_cts (x : SecretCall G) : Leaves (fun r => t.cts <+: r.2.cts) (level k 2 t x) := by
  have r : t.cts <+: t.cts := List.prefix_rfl
  cases x with
  | ask f => rw [show level k 2 t (.ask f) = (·, t) <$> cells (t.ask f) from Hop.via_map ..]; exact leaves_map _ fun _ => r
  | enc h =>
    cases h with
    | inr key => exact fun _ => r
    | inl h => rw [right_enc_host]; split_ifs; exacts [fun _ => List.prefix_append .., r]
  | pair h ct n x y =>
    cases e : t.kems.getD n (.inr []) with
    | inr a => rw [right_pair_raw k 2 e]; exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => r
    | inl a => rw [right_pair k 2 e]; unfold joined; split_ifs <;> exact r
  | run n y =>
    cases e : t.pairs.getD n (.inr []) with
    | inr a => rw [right_run_raw k 2 e]; exact leaves_map _ fun _ => r
    | inl a => rw [right_run k 2 e]; exact r
  | draws n x => unfold level; dsimp only; cases x.input; exacts [r, leaves_map _ fun _ => r]
  | wideMask => rw [right_wide k t (by decide)]; exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => r
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · unfold level; dsimp only; cases x.input; exacts [r, leaves_map _ fun _ => r]
    · exact leaves_map _ fun _ => r
  | hash y => exact fun _ => r
  | hedge y n => exact r
  | source => exact r
  | nonce => exact fun _ => r
  | seed => exact r
  | _ => exact leaves_map _ fun _ => r
theorem note_calm (n : ¬ t.cts.Nodup) (u : g.bad = false) (x : SecretCall G) (r : x.Reply) : (g.note k t x r).bad = false := by
  have o (b y) : (g.open t b y).bad = false := by cases b <;> simp [Log.open, u, n]
  cases x <;> try exact u
  · unfold Log.note; dsimp only; split
    · exact o ..
    · split_ifs <;> simp [u, n]
  · exact o ..
theorem lost (x : SecretCall G) (σ : HiddenStore G × Log) (u : ¬ σ.1.cts.Nodup ∧ σ.2.bad = false) :
    Leaves (fun r => ¬ r.2.1.cts.Nodup ∧ r.2.2.bad = false) (noted k (level k 2) x σ) :=
  leaves_bind (level_cts x) fun r p => ⟨fun n => u.1 (n.sublist p.sublist), note_calm u.1 u.2 x r.1⟩
end MoulinMajority.Linking.Pair
