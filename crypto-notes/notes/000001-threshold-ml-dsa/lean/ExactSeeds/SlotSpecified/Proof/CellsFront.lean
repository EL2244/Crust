import ExactSeeds.SlotSpecified.Proof.CellsTenant
/-! # Requests under a key through set-up and layer, beside fixed answers -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof.Cells
open Classical Finset Function Common Suite
open Joined.Proof.Label
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash Has hiddenKeys)
open SeedEngine.Specified (Hashing Streaming Lots Notes Sizes gate layer given)
open SeedEngine.Keyed (fetch)
open SeedEngine.Setup.Setting (Serves Look Draw)
open Joined.Proof.Whole.Store (diag_map mem_map_sym all_map_sym)
open scoped ENNReal

theorem serve_congr {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} {A : Q → Prop}
    (e : ∀ x s, A x → h x s = h' x s) {p : Prog Q R α} (o : Only A p) (s : σ) : p.serve h s = p.serve h' s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left]; exact congrArg _ (funext fun b => ih b (o b) s)
  | hc x k ih => simp only [serve_seq, serve_call, e x s o.1]; exact congrArg _ (funext fun r => ih r.1 (o.2 r.1) r.2)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {C : Finset G.H} {z : Sizes} {A : Mat}

/-! ## Names of keys -/

theorem has_lift (g : Z.Fits S.K.expandA C z) {j : (S.J A).E.H} {a : (S.J A).E.KeyName} (h : Has j a) :
    Has (G := S.E) (S.holder ((S.J A).holder.symm j)) (Z.lift A a) := by
  rcases a with U | a | K
  · exact fun m => h ((mem_map' ((S.J A).holder.symm.trans S.holder).toEmbedding).1 m)
  · exact ⟨(mem_map_sym ((S.J A).holder.symm.trans S.holder) _ _).2 h.1,
      fun d => h.2 ((diag_map ((S.J A).holder.symm.trans S.holder) _).1 d)⟩
  · exact ⟨(mem_map' ((S.J A).holder.symm.trans S.holder).toEmbedding).2 h.1, (g.covers _ _).1 h.2⟩
theorem corrupt_lift (g : Z.Fits S.K.expandA C z) (j : (S.J A).E.H) :
    S.holder ((S.J A).holder.symm j) ∈ S.E.corrupt ↔ j ∈ (S.J A).E.corrupt := by
  rw [g.keys.1.sets.2.1, (g.batches _).1.sets.2.1]; simp [mem_map_equiv]
theorem hidden_lift (g : Z.Fits S.K.expandA C z) (a : (S.J A).E.KeyName) :
    Z.lift A a ∈ hiddenKeys {S.E.plus} ↔ a ∈ hiddenKeys {(S.J A).E.plus} := by
  rcases a with U | a | K <;> simp only [Paging.lift, hiddenKeys, mem_filter, mem_univ, true_and, mem_singleton]
  · rw [Subtype.ext_iff, Subtype.ext_iff, g.keys.1.sets.2.2, (g.batches _).1.sets.2.2]
    constructor
    · intro h; ext j
      have := Finset.ext_iff.1 h (S.holder ((S.J A).holder.symm j))
      simpa [mem_map_equiv] using this
    · intro h; ext j; dsimp only; rw [h, mem_map_equiv, mem_map_equiv, mem_map_equiv]; simp
  · refine and_congr ?_ (not_congr (diag_map ((S.J A).holder.symm.trans S.holder) _))
    exact (all_map_sym ((S.J A).holder.symm.trans S.holder) _ _).trans (forall₂_congr fun j _ => not_congr (corrupt_lift g j))
  · refine and_congr ?_ (g.covers _ _).symm
    simp only [disjoint_left, mem_map_equiv]
    constructor
    · intro h j m c
      exact h (a := S.holder ((S.J A).holder.symm j)) (by simpa using m) ((corrupt_lift g j).2 c)
    · intro h j m c
      exact h m ((corrupt_lift g _).1 (by simpa using c))

theorem covers_of (g : Z.Fits S.K.expandA C z) (kid : S.Kid) : Covers kid := fun K h => (g.covers _ _).2 (by
  have e : (K.map kid.J.holder.toEmbedding).map (kid.J.holder.symm.trans S.holder).toEmbedding = K.map S.holder.toEmbedding := by
    rw [map_map]
    exact congrArg K.map (Function.Embedding.ext fun j => congrArg S.holder (kid.J.holder.symm_apply_apply j))
  exact e ▸ (g.family K).1 h)

/-! ## One table for all keys -/

variable (Z) in
/-- Answers under each key. -/
abbrev Hid := (kid : S.Kid) → Told Z (mat kid)
/-- The name of the stored key behind a label. -/
abbrev nameOf (x : Z.top.Other) : S.E.KeyName := Z.lift _ ((Z.low _).short.keyOf x.2)
/-- The streams g, with the answers r at the labels that parties under keys ask for. -/
def patch (g : Z.top.long.Streams) (r : Hid Z) : Z.top.long.Streams
  | .inl u => g (.inl u)
  | .inr (a, x) => if a = nameOf x then ((g (.inr (a, x))).1, r x.1 x.2) else g (.inr (a, x))
theorem patch_pos (g : Z.top.long.Streams) (r : Hid Z) (x : Z.top.Other) :
    patch g r (.inr (nameOf x, x)) = ((g (.inr (nameOf x, x))).1, r x.1 x.2) := if_pos rfl
theorem patch_neg (g : Z.top.long.Streams) (r : Hid Z) {a} {x : Z.top.Other} (e : a ≠ nameOf x) :
    patch g r (.inr (a, x)) = g (.inr (a, x)) := if_neg e
theorem patch_at (g : Z.top.long.Streams) (r : Hid Z) (x : Z.top.Other) : (patch g r (.inr (nameOf x, x))).2 = r x.1 x.2 :=
  congrArg Prod.snd (patch_pos g r x)
theorem mean_patch (φ : Z.top.long.Streams → ℝ≥0∞) :
    mean (unif Z.top.long.Streams) φ = mean (unif Z.top.long.Streams) fun g => mean (unif (Hid Z)) fun r => φ (patch g r) := by
  let back (g : Z.top.long.Streams) : Hid Z := fun kid l => (g (.inr (nameOf ⟨kid, l⟩, ⟨kid, l⟩))).2
  have twice (y : Z.top.long.Streams × Hid Z) : (patch (patch y.1 y.2) (back y.1), back (patch y.1 y.2)) = y := by
    refine Prod.ext (funext ?_) (funext fun kid => funext fun l => patch_at y.1 y.2 ⟨kid, l⟩)
    rintro (u | ⟨a, x⟩)
    · rfl
    · by_cases e : a = nameOf x
      · subst e
        exact (patch_pos _ _ x).trans (Prod.ext (congrArg (·.1) (patch_pos y.1 y.2 x)) rfl)
      · exact (patch_neg _ _ e).trans (patch_neg _ _ e)
  let e : Equiv.Perm (Z.top.long.Streams × Hid Z) := ⟨fun y => (patch y.1 y.2, back y.1), fun y => (patch y.1 y.2, back y.1), twice, twice⟩
  have h := mean_unif_equiv e fun y => φ y.1
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm

/-! ## Set-up and layer -/

variable {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type} (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn)
  (opens : B → Option (P.Id × P.H × P.Terms)) (V : P.Simulator B RB) (ω : Lots Z.Y₀) (g : Z.top.long.Streams)
abbrev Draws (P : SeedEngine.Setup.Setting) := (z : P.Draw) → Option (Draw.Ans P z)
/-- The layer beside the uniform values of the set-up. -/
def bottom : (c : Z.top.Act ⊕ P.Draw) → Draws P × Notes Z.top →
    Prog S.E.Call (Call.Ans S.E) (Two Streaming.Act.Ans (Draw.Ans P) c × Draws P × Notes Z.top)
  | .inl a, (d, n) => (fun r => (r.1, d, r.2)) <$> layer S.X (filling Z.fill₀) {S.E.plus} (Classical.arbitrary _) ω.1 g a n
  | .inr z, (d, n) => (fun r => (r.1, r.2, n)) <$> fetch (Draw.law P) z d
theorem through_eq (c : Above Z P B) (f : Front Z V) : through T F opens V ω g c f =
    (fun y => (y.1.1.1, ⟨y.1.1.2, y.1.2, y.2.1, y.2.2⟩)) <$>
      ((gate T c f.gate).serve (lower T F opens V) f.step).serve (bottom ω g) (f.draws, f.notes) := rfl
/-- The call reads a stream under a key. -/
def Streams : Above Z P B → Prop
  | .inr (.stream ..) => True
  | _ => False
theorem through_patch (r : Hid Z) {c : Above Z P B} (h : ¬ Streams c) (f : Front Z V) :
    through T F opens V ω (patch g r) c f = through T F opens V ω g c f := by
  rw [through_eq, through_eq, serve_congr (h' := bottom ω g) ?_ (only_lower T F opens V (A := fun | .read .. => False | _ => True)
    (fun _ => trivial) c _ _ (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ e => h (e ▸ trivial)) (fun _ => trivial)
    fun _ _ _ => trivial)]
  rintro ((c | _ | _ | _ | _ | _) | _) ⟨d, n⟩ hx
  · cases c <;> rfl
  · rfl
  · rfl
  · exact hx.elim
  all_goals rfl
variable {V} in
theorem through_stream {j a x} {f : Front Z V} (ad : (f.gate.runs j).isSome) (has : Has j a) :
    through T F opens V ω g (.inr (.stream j a x)) f = pure (some (given {S.E.plus} (Classical.arbitrary _) f.notes.2.1.1 g
      ((f.notes.2.2.map Prod.fst).getD (Classical.arbitrary _)) (.inr (a, x))), f) := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ad
  simp only [through, gate, hm, if_pos has]
  rfl

theorem bottom_keeps {n} (c : Z.top.Act ⊕ P.Draw) (s : Draws P × Notes Z.top) (h : s.2.2.2 = some n) :
    Leaves (fun r => r.2.2.2.2 = some n) (bottom ω g c s) := by
  obtain ⟨d, s⟩ := s
  rcases c with (c | _ | k | _ | _ | _) | _
  · cases c
    case fix => exact h
    case draw => exact h
    all_goals exact leaves_map.2 (leaves_map.2 (leaves_all (fun _ => h) _))
  · exact leaves_map.2 (leaves_map.2 (leaves_all (fun _ => h) _))
  · exact fun _ => by dsimp only at h; simp only [Leaves, h]; rfl
  · exact h
  · exact leaves_map.2 (leaves_map.2 (leaves_all (fun _ => h) _))
  · exact leaves_map.2 (leaves_map.2 (leaves_all (fun _ => h) _))
  · exact leaves_map.2 (leaves_all (fun _ => h) _)
variable {V} in
/-- Keys are named once a holder has admitted its run. -/
def Firm (f : Front Z V) : Prop := ∀ j, (f.gate.runs j).isSome → f.notes.2.2.isSome
theorem through_named (c : Above Z P B) (f : Front Z V) {n} (h : f.notes.2.2 = some n) :
    Leaves (fun r => r.2.notes.2.2 = some n) (through T F opens V ω g c f) :=
  leaves_map.2 (leaves_serve (I := fun s => s.2.2.2 = some n) (fun x s _ i => bottom_keeps ω g x s i) (only_true _) h)
theorem through_runs (c : Above Z P B) (f : Front Z V) : Leaves (fun r => r.2.gate.runs = f.gate.runs ∨
    (r.2.notes.2.2.isSome ∧ ∀ j, (f.gate.runs j).isSome → (r.2.gate.runs j).isSome)) (through T F opens V ω g c f) := by
  have same {c : Above Z P B} (h : Leaves (fun r => r.2.runs = f.gate.runs) (gate (RB := RB) T c f.gate)) :
      Leaves (fun r => r.2.gate.runs = f.gate.runs ∨ (r.2.notes.2.2.isSome ∧ ∀ j, (f.gate.runs j).isSome → (r.2.gate.runs j).isSome))
        (through T F opens V ω g c f) :=
    leaves_map.2 (leaves_mono (leaves_serve_result (leaves_serve_result h _ _) _ _) fun _ => .inl)
  rcases c with (c | m | ⟨m, l, y⟩) | x | ⟨i, z⟩ | ⟨i, m⟩ | ⟨i, a, x⟩ | z | ⟨i, n, u⟩
  · exact same fun _ => rfl
  · refine same fun a => ?_
    cases a
    · rfl
    · show _ = _
      dsimp only
      split_ifs <;> rfl
  · refine same ?_
    simp only [gate, SeedEngine.Setup.Setting.gate]
    split
    · intro a
      cases a
      · rfl
      · show Leaves _ (if _ then _ else _)
        split
        exacts [rfl, fun _ => rfl]
    · exact fun _ => rfl
  · exact same fun _ => rfl
  · refine same ?_
    simp only [gate]
    split
    exacts [fun _ => rfl, rfl]
  · rw [through_eq]
    refine leaves_map.2 ?_
    simp only [gate, SeedEngine.Setup.Setting.gate, Prog.ask_eq, serve_seq, bind_pure, serve_call]
    refine leaves_seq.2 (leaves_all (fun r => ?_) _)
    rcases r.1.1 with _ | a
    · exact .inl rfl
    · dsimp only
      split
      · refine leaves_seq.2 (leaves_all (fun y => ?_) (bottom ω g (.inr (.inl a.name)) r.2))
        refine fun _ => .inr ⟨rfl, fun j h => ?_⟩
        by_cases e : j = i
        · subst e; simp
        · simpa only [update_of_ne e] using h
      · exact .inl rfl
  · refine same ?_
    simp only [gate]
    split
    · split
      exacts [fun _ => rfl, rfl]
    · rfl
  · exact same fun _ => rfl
  · exact same fun _ => rfl
theorem through_firm (c : Above Z P B) (f : Front Z V) (h : Firm f) : Leaves (fun r => Firm r.2 ∧
    (∀ j, (f.gate.runs j).isSome → (r.2.gate.runs j).isSome) ∧ (f.notes.2.2.isSome → r.2.notes.2.2 = f.notes.2.2))
    (through T F opens V ω g c f) := by
  have named : Leaves (fun r => f.notes.2.2.isSome → r.2.notes.2.2 = f.notes.2.2) (through T F opens V ω g c f) := by
    cases e : f.notes.2.2 with
    | none => exact leaves_all (fun _ => nofun) _
    | some n => exact leaves_mono (through_named T F opens V ω g c f e) fun _ k _ => k
  refine leaves_mono (leaves_and named (through_runs T F opens V ω g c f)) fun r k => ?_
  rcases k.2 with e | e
  · exact ⟨fun j a => by rw [k.1 (h j (e ▸ a))]; exact h j (e ▸ a), fun j a => e ▸ a, k.1⟩
  · exact ⟨fun _ _ => e.1, e.2, k.1⟩
theorem through_draws (c : Above Z P B) (f : Front Z V) :
    Only (fun x => ∀ j, x = .draw j → (f.gate.runs j).isSome) (through T F opens V ω g c f) := by
  by_cases h : Above.loud c = false
  · exact only_mono (through_quiet T F opens V ω g c f h) fun x hx j e => absurd (e ▸ trivial) hx
  rcases c with c | x | ⟨i, z⟩ | _ | _ | _ | _ <;> try exact absurd rfl h
  · cases x <;> try exact absurd rfl h
    case draw => trivial
    case start => exact ⟨nofun, fun _ => trivial⟩
    case result => exact ⟨nofun, fun _ => trivial⟩
  · obtain e | ⟨a, k, e, -⟩ := through_draw T F opens V ω g i z f <;> rw [e]
    · trivial
    · exact ⟨fun j e => by cases e; exact a, fun _ => trivial⟩

/-! ## One call under a key -/

variable {V} {H : Bytes → Out} {kid : S.Kid}
/-- The answers under a key: from r under hidden keys, and else the named ones. -/
def answers (r : Told Z (mat kid)) (known : Option (Z.low (mat kid)).short.Named) (l : Z.Label (mat kid)) : Z.Short _ l :=
  if (Z.low _).short.keyOf l ∈ hiddenKeys {kid.J.E.plus} then r l else (known.getD (Classical.arbitrary _)).at (Classical.arbitrary _) l
theorem onStore_free {Q : Type} {R : Q → Type} (under : kid.J.E.H → (l : Z.Label (mat kid)) → Prog Q R (Z.Short _ l)) (key x w) :
    onStore Z H C kid under key x w = (fun y => (y.1.1, y.1.2, y.2)) <$> ((tenant Z H C kid askHash askUnder key x w.1).via fun
      | .inl z => call (R := Two R (Z.Y (mat kid)).Ans) (.inr z)
      | .inr y => (under y.1 y.2).via fun c => call (R := Two R (Z.Y (mat kid)).Ans) (.inl c)).serve (keeps (Z.Y _).law) w.2 := by
  rw [tenant_via]; rfl
theorem store_step (fits : Z.Fits S.K.expandA C z) (r : Hid Z) {f : Front Z V} {known} {key x} {w : Store Z kid} (s : Sound w.1)
    (named : w.1.1.known ≠ none → known = some fun _ => .inr (f.told kid))
    (a : ∀ i ∈ whose x, (f.gate.runs (S.holder i)).isSome) :
    (onStore Z H C kid (streamed kid) key x w).serve (through T F opens V ω (patch g r)) f =
      (·, f) <$> onStore Z H C kid (fun _ l => pure (answers (r kid) known l)) key x w := by
  have o := (tenant_fine (H := H) (C := C) (key := key) (ad := fun j => (f.gate.runs (S.holder (kid.J.holder.symm j))).isSome) s
    fun i hi => by simpa using a i hi).1
  rw [onStore_free, onStore_free, serve_map, Functor.map_map]
  generalize tenant Z H C kid askHash askUnder key x w.1 = p at o
  generalize w.2 = t
  suffices h : ((p.via fun
      | .inl z => call (R := Two (Above.Ans RB) (Z.Y (mat kid)).Ans) (.inr z)
      | .inr y => (streamed kid y.1 y.2).via fun c => call (R := Two (Above.Ans RB) (Z.Y (mat kid)).Ans) (.inl c)).serve
        (keeps (Z.Y _).law) t).serve (through T F opens V ω (patch g r)) f = (·, f) <$> (p.via fun
      | .inl z => call (R := Two (Call.Ans S.E) (Z.Y (mat kid)).Ans) (.inr z)
      | .inr y => (pure (answers (r kid) known y.2) : Prog S.E.Call (Call.Ans S.E) _).via fun c =>
        call (R := Two (Call.Ans S.E) (Z.Y (mat kid)).Ans) (.inl c)).serve (keeps (Z.Y _).law) t by
    rw [h, Functor.map_map]
  induction p using Prog.induction_do generalizing t with
  | hp a => rfl
  | hs β l k ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, map_bind]
    exact congrArg _ (funext fun b => ih b (o b) t)
  | hc c k ih =>
    rcases c with y | ⟨j, l⟩
    · simp only [via_bind, via_call, serve_seq, serve_call, keeps]
      split
      · simp only [serve_pure, pure_bind]
        exact ih _ (o.2 _) t
      · simp only [serve_map, serve_sample, bind_map_left, map_bind]
        exact congrArg _ (funext fun b => ih b (o.2 b) _)
    · obtain ⟨ok, ad, has⟩ := o.1
      have value : (given {S.E.plus} (Classical.arbitrary _) f.notes.2.1.1 (patch g r)
          ((f.notes.2.2.map Prod.fst).getD (Classical.arbitrary _)) (.inr (nameOf ⟨kid, l⟩, ⟨kid, l⟩))).2 = answers (r kid) known l := by
        unfold SeedEngine.Specified.given answers
        by_cases e : (Z.low _).short.keyOf l ∈ hiddenKeys {kid.J.E.plus}
        · rw [if_pos e, if_pos (by exact (hidden_lift fits _).2 e)]
          exact patch_at g r ⟨kid, l⟩
        · rw [if_neg e, if_neg (by exact fun h => e ((hidden_lift fits _).1 h)), named ok]
          rfl
      have one : (((streamed kid j l).via fun c => call (R := Two (Above.Ans RB) (Z.Y (mat kid)).Ans) (.inl c)).serve
          (keeps (Z.Y _).law) t).serve (through T F opens V ω (patch g r)) f = pure ((answers (r kid) known l, t), f) := by
        simp only [via_map, via_call, streamed, serve_map, serve_call, keeps, Functor.map_map]
        refine (congrArg _ (through_stream T F opens ω (patch g r) (x := ⟨kid, l⟩) ad (has_lift fits (has (covers_of fits kid))))).trans ?_
        rw [← value]
        rfl
      simp only [via_bind, via_call, via_pure, serve_seq, one, pure_bind, serve_pure]
      exact ih _ (o.2 _) t
end ExactSeeds.SlotBatch.Joined.Specified.Proof.Cells
