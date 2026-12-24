import MoulinHelped.Adaptive.OnBytes.Proof.LinkPairBase
/-! # The relation between levels 2 and 3, and the calls that both levels answer alike -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Pair
open Classical Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Name
open MoulinHelped.Linking.Pair (xor_back of_known avg_any)
open Shared.Gauss hiding Dig
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {t : HiddenStore G} {g : Log} {β : Type} {U U' : ℕ × Bytes → Prop}

abbrev νR := laws Cell.law Names.law
abbrev TR := Tab (Two Cell.Ans Names.Ans)
abbrev Fix := List (Place × Stated × ℕ)
abbrev Edges := List ((ℕ × Bytes) × (ℕ ⊕ Bytes) × Bytes)
def place (p : ℕ × Bytes) : Place := (0, p.1, label "pair", p.2)
def cellAt (p : ℕ × Bytes) : Cell ⊕ Names := .inl (.own (place p))
theorem place_inj {p p' : ℕ × Bytes} (e : place p = place p') : p = p' := by
  simp only [place, Prod.mk.injEq, true_and] at e; exact Prod.ext e.1 e.2
theorem cellAt_inj {p p' : ℕ × Bytes} (e : cellAt p = cellAt p') : p = p' := place_inj (by simpa [cellAt] using e)
abbrev fx (t : HiddenStore G) (φ : Fix) : HiddenStore G := { t with fixed := φ }
def half (H : List (ℕ × Bytes)) (c : ℕ) : Bytes := (H.lookup c).getD []
def Used (t : HiddenStore G) (g : Log) (p : ℕ × Bytes) : Prop := p ∈ g.opened ∨ p ∈ t.edges.map (·.1) ∨ p.1 ∈ t.shownKems
structure Sym (t : HiddenStore G) (φ : Fix) (pend : List ℕ) : Prop where
  edges : (t.edges.map (·.1.1)).Nodup
  halves : t.halves.map (·.1) = t.edges.map (·.1.1)
  wide : ∀ x ∈ t.halves, x.2.length = 64
  pairs : ∀ c, .inl c ∈ t.pairs → c ∈ t.edges.map (·.1.1)
  made : ∀ x ∈ t.made, x.1.1 ∈ t.edges.map (·.1.1)
  shown : ∀ c ∈ t.edges.map (·.1.1), c ∈ t.shownKems → c ∈ t.shownPairs.map (·.1) ∨ c ∈ pend
  known : ∀ c ∈ t.shownPairs.map (·.1), c ∈ t.edges.map (·.1.1)
  other : ∀ x : Place, x.1 ≠ 0 → φ.lookup x = t.fixed.lookup x
  left : ∀ p, t.fixed.lookup (place p) = none
  right : ∀ p, φ.lookup (place p) = if p ∈ t.edges.map (·.1) then
    (t.shownPairs.lookup p.1).map fun b => (.head (xorBytes b (half t.halves p.1)), 0) else none
structure Tabs (E : Edges) (H S : List (ℕ × Bytes)) (U : ℕ × Bytes → Prop) (T T' : TR) : Prop where
  same : ∀ z, (∀ p ∈ E.map (·.1), z ≠ cellAt p) → (∀ c, z ≠ .inr (.pair c)) → T' z = T z
  key : ∀ p ∈ E.map (·.1), ∃ (u : Stream) (d : Dig), T' (cellAt p) = some u ∧ T' (.inr (.pair p.1)) = some d ∧
    T (cellAt p) = some (headed u (xorBytes (List.ofFn d) (half H p.1))) ∧ ∀ b, S.lookup p.1 = some b → b = List.ofFn d
  none : ∀ c ∉ E.map (·.1.1), T' (.inr (.pair c)) = none
  fresh : ∀ p, T (cellAt p) ≠ Option.none → U p
abbrev At (t : HiddenStore G) := Tabs t.edges t.halves t.shownPairs
abbrev Tw (t : HiddenStore G) (U : ℕ × Bytes → Prop) (p p' : Lv β) : Prop := Twins νR νR (At t U) p p'
theorem Tabs.mono {E H S T T'} (u : Tabs E H S U T T') (h : ∀ p, U p → U' p) : Tabs E H S U' T T' := ⟨u.1, u.2, u.3, fun p n => h p (u.4 p n)⟩
theorem fresh_put {T : TR} {z v} (u : ∀ p, T (cellAt p) ≠ none → U p) (h : ∀ p, z = cellAt p → U p) (p) (n : put T z v (cellAt p) ≠ none) : U p := by
  by_cases e : cellAt p = z
  exacts [h p e.symm, u p (by rwa [put_ne _ _ e] at n)]
theorem sameT (z : Cell ⊕ Names) (m : Two Cell.Ans Names.Ans z → β) (h₁ : ∀ p ∈ t.edges.map (·.1), z ≠ cellAt p) (h₂ : ∀ c, z ≠ .inr (.pair c))
    (h₃ : ∀ p, z = cellAt p → U p) : Tw t U (.ask z fun v => .ret (m v)) (.ask z fun v => .ret (m v)) := by
  refine Twins.read m m (fun v => v) (PMF.map_id _) (fun _ => rfl) (fun T T' u => ?_) fun T T' v u e => ?_
  · rw [u.same z h₁ h₂]; cases T z <;> rfl
  · have x := put_ext e v; have x' := put_ext ((u.same z h₁ h₂).trans e) v
    refine ⟨fun z' a b => ?_, fun p m => ?_, fun c m => by rw [put_ne _ _ (h₂ c).symm, u.none c m], fresh_put u.fresh h₃⟩
    · by_cases c : z' = z
      · subst c; rw [put_self, put_self]
      · rw [put_ne _ _ c, put_ne _ _ c, u.same z' a b]
    · obtain ⟨w, d, a, b, c, e⟩ := u.key p m
      exact ⟨w, d, x' _ _ a, x' _ _ b, x _ _ c, e⟩
theorem cellT (c : Cell) (m : c.Ans → β) (h : ∀ p, c ≠ .own (place p)) : Tw t U (.ask (.inl c) fun v => .ret (m v)) (.ask (.inl c) fun v => .ret (m v)) :=
  sameT (.inl c) m (fun p _ e => h p (Sum.inl.inj e)) (fun _ => by simp) fun p e => (h p (Sum.inl.inj e)).elim
theorem pubT (f : Fun) : Tw t U (pub f) (pub f) := cellT (.pub f) (fun v => v) fun _ => by simp
theorem rawT (p : ℕ × Bytes) (n : p ∉ t.edges.map (·.1)) (u : U p) : Tw t U (own (place p)) (own (place p)) :=
  sameT (cellAt p) (fun v => v) (fun q m e => n (cellAt_inj e ▸ m)) (fun _ => by simp [cellAt]) fun q e => cellAt_inj e ▸ u
variable {φ : Fix}
section
variable {pend : List ℕ} (h : Sym t φ pend)
include h
theorem ownT {x : Place} (n : x.1 ≠ 0) : Tw t U (cells (t.own x)) (cells ((fx t φ).own x)) := by
  have e : (fx t φ).own x = t.own x := by unfold HiddenStore.own; rw [show (fx t φ).fixed.lookup x = _ from h.other x n]
  have o (p) : Cell.own x ≠ .own (place p) := fun e => n (by rw [Cell.own.inj e]; rfl)
  rw [e]; unfold HiddenStore.own
  split
  · exact cellT (.own x) _ o
  · exact cellT (.dither ..) _ fun _ => by simp
  · exact cellT (.wide ..) _ fun _ => by simp
  · exact cellT (.own x) _ o
  · exact cellT (.own x) (fun v => v) o
theorem half_length {c : ℕ} (m : c ∈ t.edges.map (·.1.1)) : (half t.halves c).length = 64 := by
  rw [← h.halves] at m
  unfold half
  cases e : t.halves.lookup c with
  | none => obtain ⟨x, o, rfl⟩ := List.mem_map.1 m; simpa using List.lookup_eq_none_iff.1 e x o
  | some b => obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 e; exact h.wide (c, b) (by simp [e'])
omit h in
theorem fst_mem {p : ℕ × Bytes} (m : p ∈ t.edges.map (·.1)) : p.1 ∈ t.edges.map (·.1.1) := by
  obtain ⟨x, o, rfl⟩ := List.mem_map.1 m; exact List.mem_map.2 ⟨x, o, rfl⟩
omit h in
theorem lookup_some {S : List (ℕ × Bytes)} {c : ℕ} (m : c ∈ S.map (·.1)) : ∃ b, S.lookup c = some b := by
  cases e : S.lookup c with
  | none => obtain ⟨x, o, rfl⟩ := List.mem_map.1 m; simpa using List.lookup_eq_none_iff.1 e x o
  | some b => exact ⟨b, rfl⟩
omit h in
theorem lookup_none {S : List (ℕ × Bytes)} {c : ℕ} (m : c ∉ S.map (·.1)) : S.lookup c = none :=
  List.lookup_eq_none_iff.2 fun x o => by simpa using fun e : c = x.1 => m (List.mem_map.2 ⟨x, o, e.symm⟩)
theorem keyT {c : ℕ} (m : c ∈ t.edges.map (·.1.1)) (T T') (u : At t U T T') : ∃ d : Dig, T' (.inr (.pair c)) = some d ∧
    Known νR (pairKey 2 t c) (List.ofFn d) T ∧ Known νR (pairKey 3 (fx t φ) c) (List.ofFn d) T' := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (show (t.edges.find? (·.1.1 = c)).isSome from by
    obtain ⟨x, o, rfl⟩ := List.mem_map.1 m; exact List.find?_isSome.2 ⟨x, o, by simp⟩)
  obtain rfl : e.1.1 = c := by simpa using List.find?_some he
  obtain ⟨w, d, a, b, c, s⟩ := u.key e.1 (List.mem_map.2 ⟨e, List.mem_of_find?_eq_some he, rfl⟩)
  refine ⟨d, b, ?_⟩
  unfold pairKey
  cases x : t.shownPairs.lookup e.1.1 with
  | some y => rw [← s y x]; exact ⟨Known.pure _ _, Known.pure _ _⟩
  | none =>
    refine ⟨?_, Known.ask b List.ofFn⟩
    simp only [Option.elim, he, show (2 : ℕ) < 3 from by decide, if_true]
    have := (Known.ask (ν := νR) c fun v => v).map fun u : Stream => xorBytes (u.read 0 64) (half t.halves e.1.1)
    rw [read_headed _ (xor_length (half_length h m)), xor_xor (by rw [half_length h m]; simp)] at this
    exact this
theorem pairKeyT {c : ℕ} (m : c ∈ t.edges.map (·.1.1)) : Tw t U (pairKey 2 t c) (pairKey 3 (fx t φ) c) :=
  of_known fun T T' u => let ⟨_, _, a⟩ := keyT h m T T' u; ⟨_, a⟩
theorem gAsk (w y : Bytes) : Tw t U (cells (t.ask (.g w y))) (cells ((fx t φ).ask (.g w y))) := by
  unfold HiddenStore.ask; dsimp only
  split
  · exact ownT h (by simp)
  · split
    exacts [ownT h (by simp), pubT (.g w y)]
omit h in
theorem otherAsk (key : Bytes) {w : Bytes} (y : Bytes) (n : w ≠ label "pair") : Tw t U (askAt 2 t (.prf key w y)) (askAt 3 (fx t φ) (.prf key w y)) := by
  unfold askAt; dsimp only; rw [if_pos ⟨by decide, n⟩, if_pos ⟨by decide, n⟩]; exact pubT _
theorem pairT {e : ℕ ⊕ Bytes} (m : ∀ c, e = .inl c → c ∈ t.edges.map (·.1.1)) {w : String} (n : label w ≠ label "pair") (y : Bytes) :
    Tw t U (pairAt 2 t e w y) (pairAt 3 (fx t φ) e w y) := by
  cases e with
  | inl c => exact (pairKeyT h (m c rfl)).bind fun _ => pubT (.prf _ _ _)
  | inr b => exact otherAsk b y n
theorem Sym.getD (n c : ℕ) (e : t.pairs.getD n (.inr []) = .inl c) : c ∈ t.edges.map (·.1.1) := by
  refine h.pairs c ?_
  rw [List.getD_eq_getElem?_getD] at e
  cases x : t.pairs[n]? with
  | none => simp [x] at e
  | some v => rw [x] at e; exact List.mem_of_getElem? (x.trans (congrArg some e))
omit h in
theorem run_ne : label "run" ≠ label "pair" := by decide +kernel
omit h in
theorem echo_ne : label "echo" ≠ label "pair" := by decide +kernel
omit h in
theorem pad_ne : label "pad" ≠ label "pair" := by decide +kernel
theorem nameT (e : ℕ ⊕ Bytes) : Tw t U (e.elim (nameOf 2 t) pure) (e.elim (nameOf 3 (fx t φ)) pure) := by
  cases e with
  | inr b => exact Twins.pure b
  | inl c =>
    show Tw t U (nameOf 2 t c) (nameOf 3 (fx t φ) c)
    unfold nameOf
    show Tw t U ((t.made.find? (·.2 = c)).elim _ _) ((t.made.find? (·.2 = c)).elim _ _)
    cases x : t.made.find? (·.2 = c) with
    | none => exact sameT (.inr (.name c)) List.ofFn (fun _ _ => by simp [cellAt]) (fun _ => by simp) fun _ e => by simp [cellAt] at e
    | some z => exact (pairT h (fun c e => Sum.inl.inj e ▸ h.made z (List.mem_of_find?_eq_some x)) run_ne _).map _
theorem gT (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) : Tw t U (gAt 2 t e w y) (gAt 3 (fx t φ) e w y) :=
  (nameT h e).bind fun _ => gAsk h _ _
end
variable (h : Sym t φ []) (hU : ∀ p : ℕ × Bytes, p.1 ∈ t.shownKems → U p)
include h hU
theorem shownT (p : ℕ × Bytes) (m : p.1 ∈ t.shownKems) : Tw t U (cells (t.own (place p))) (cells ((fx t φ).own (place p))) := by
  have l : t.own (place p) = call (Cell.own (place p)) := by unfold HiddenStore.own; rw [h.left p]
  by_cases e : p ∈ t.edges.map (·.1)
  · obtain ⟨b, s⟩ := lookup_some ((h.shown _ (fst_mem e) m).resolve_right List.not_mem_nil)
    have r : (fx t φ).own (place p) = (headed · (xorBytes b (half t.halves p.1))) <$> call (Cell.own (place p)) := by
      unfold HiddenStore.own; rw [show (fx t φ).fixed.lookup (place p) = _ from h.right p, if_pos e, s]; rfl
    rw [l, r]
    refine of_known fun T T' u => ?_
    obtain ⟨w, d, a, -, c, x⟩ := u.key p e
    rw [← x b s] at c
    exact ⟨_, Known.ask c fun v => v, Known.ask a fun v : Stream => headed v (xorBytes b (half t.halves p.1))⟩
  · have r : (fx t φ).own (place p) = call (Cell.own (place p)) := by
      unfold HiddenStore.own; rw [show (fx t φ).fixed.lookup (place p) = _ from h.right p, if_neg e]
    rw [l, r]; exact rawT p e (hU p m)
theorem kemAsk (key y : Bytes) : Tw t U (cells (t.ask (.prf key (label "pair") y))) (cells ((fx t φ).ask (.prf key (label "pair") y))) := by
  unfold HiddenStore.ask; dsimp only
  rw [if_pos rfl, if_pos rfl, show (fx t φ).kemOf key y = t.kemOf key y from rfl]
  cases e : t.kemOf key y with
  | none => exact pubT (.prf ..)
  | some c => exact shownT h hU (c, y) (List.mem_of_find?_eq_some e)
theorem askT (f : Fun) : Tw t U (askAt 2 t f) (askAt 3 (fx t φ) f) := by
  cases f with
  | hash y => exact pubT (.hash y)
  | g w y => exact gAsk h w y
  | prf key w y =>
    by_cases e : w = label "pair"
    · subst e; unfold askAt; dsimp only; rw [if_neg (by simp), if_neg (by simp)]; exact kemAsk h hU key y
    · exact otherAsk key y e
theorem kemT (b : ℕ ⊕ Bytes) (y : List Bytes) (o : ∀ c, b = .inl c → c ∉ t.shownKems → (c, encode y) ∉ t.edges.map (·.1) ∧ U (c, encode y)) :
    Tw t U (cells (t.kemAt b y)) (cells ((fx t φ).kemAt b y)) := by
  cases b with
  | inr b => exact kemAsk h hU b _
  | inl c =>
    unfold HiddenStore.kemAt; simp only [Sum.elim_inl]
    split_ifs with m
    exacts [kemAsk h hU _ _, rawT (c, encode y) (o c rfl m).1 (o c rfl m).2]
end MoulinHelped.Adaptive.OnBytes.Linking.Pair
