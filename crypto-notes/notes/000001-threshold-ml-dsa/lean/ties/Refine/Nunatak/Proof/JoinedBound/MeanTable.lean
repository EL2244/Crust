import Refine.Nunatak.Proof.JoinedBound.MeanFlat
/-! # On fixed tables, the clean run on a pair against the model's run -/
noncomputable section
namespace Refine.Nunatak.Joined.Bound
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (B32 PairKey hiddenKey)
open _root_.Nunatak.Whole (Read Agree corrupt piecesOf keyOf beside bothOn hostOn ends pairRead Below rawOf)
open _root_.Nunatak.Whole.Bytes (joint)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength)
open Refine.Nunatak.Keygen.Linked (Identity)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
open Refine.Nunatak.Wire (world)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

theorem near_any {α β : Type} {R : α → β → Prop} {Bad a} (r : ∀ b, R a b) (q : world.Prog β) : Near R Bad (.ret a) q := by
  induction q with
  | ret b => exact .ret (r b)
  | draw l k ih => exact .right l ih
  | ask x => exact x.elim
theorem near_onto {α β β' : Type} {R : α → β → Prop} {R' : α → β' → Prop} {Bad Bad' p q} {f : β → β'} (n : Near R Bad p q)
    (i : ∀ a b, R a b → R' a (f b)) (j : ∀ b, Bad b → Bad' (f b)) : Near R' Bad' p (f <$> q) := by
  rw [← bind_pure p, ← bind_pure_comp]
  exact n.bind (fun a b r => .ret (i a b r)) j
variable {B : Keygen.Hashes} (D : Whole.Outside) (T : Keygen.Game.Tables B × Whole.Tables) (K : PairKey → Bytes × ℕ → Fin 256)
  (kg : PairKey → Nunatak.Engine.Keygen.Str64 → Nunatak.Engine.Keygen.Wire.Link padLength × Nunatak.Engine.Keygen.KRec field)
  (c : Party) (keys : Identity) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded)
theorem stand_model (F : Prf B) (x) {rs : Both B} (d : Done (bare rs)) :
    Leaves (fun r => Stand (bare rs) (bare r.2)) (modelRuns T F c keys g x rs) :=
  _root_.Nunatak.Whole.leaves_via (stand_real F c keys g x d) _
abbrev Up (B : Keygen.Hashes) (c : Party) := (((Pairs B c).O ⊕ Read) ⊕ Nunatak.Engine.Call gfField etaMac) ⊕ Whole.Hash
/-- The reads as the model makes them, on the tables. -/
def reading (F : Prf B) (k : ℕ) (x : Up B c) (s : Prop × Both B) :
    world.Prog (Below (Pairs B c).RO gfField etaMac padLen x × Prop × Both B) :=
  ((fun r => (r.1.1, r.1.2, r.2)) <$> (beside (beside (pairRead (X := Pairs B c) c e e' k)) x s.1).serve
    (beside (beside (real F c keys g))) s.2).via (onT T)
/-- The reads under the key κ. -/
def plain (F : Prf B) (κ : PairKey) : (x : Up B c) → Both B → world.Prog (Below (Pairs B c).RO gfField etaMac padLen x × Both B)
  | .inl (.inl (.inl y)), rs => modelRuns T F c keys g y rs
  | .inl (.inl (.inr (.inl s))), rs => pure ((D.Fw κ s).1, rs)
  | .inl (.inl (.inr (.inr (s, i, j)))), rs => pure ((D.Fw κ s).2 i j, rs)
  | .inl (.inr z), rs => pure (T.2.1 z, rs)
  | .inr y, rs => pure (T.2.2 y, rs)
theorem reading_run (F : Prf B) (k y f rs) : reading T c keys e e' g F k (.inl (.inl (.inl y))) (f, rs) =
    (fun r => (r.1, f, r.2)) <$> modelRuns T F c keys g y rs := by
  unfold reading
  show Prog.via _ (_ <$> Prog.serve _ (Prog.via _ (Prog.via _ _)) _) = _
  erw [beside_inl, via_map]
  refine (congrArg (_ <$> ·) (up_via T _)).trans ?_
  simp only [pairRead, serve_map, serve_call, via_map, Functor.map_map]
  rfl
theorem reading_read (F : Prf B) (k y f rs) : reading T c keys e e' g F k (.inl (.inl (.inr y))) (f, rs) = (fun r => (r.1.1, r.1.2, r.2)) <$>
    ((pairRead (X := Pairs B c) c e e' k (.inr y) f).serve (real F c keys g) rs).via fun z => pure (T.1 z) := by
  unfold reading
  show Prog.via _ (_ <$> Prog.serve _ (Prog.via _ (Prog.via _ _)) _) = _
  erw [beside_inl, via_map]
  exact congrArg (_ <$> ·) (up_via T _)
theorem reading_seed (F : Prf B) (k s f rs) : reading T c keys e e' g F k (.inl (.inl (.inr (.inl s)))) (f, rs) =
    let v := recAt F c (fused c rs k) 0 (c + 1) c s
    let y := Nunatak.Engine.Labels.streamsOf ((v.map Prod.fst).getD 0)
    pure (Nunatak.Engine.Labels.seedOf e e' y, f ∨ v.map Prod.fst ≠ (recAt F c (fused c rs k) 0 (c + 2) c s).map Prod.fst ∨
      ¬ Nunatak.Engine.Labels.Within e y, rs) := by
  rw [reading_read]
  refine (congrArg (fun p => _ <$> Prog.via _ p) (then_pure (serve_bytes F c keys g ..) _)).trans ?_
  exact (congrArg (fun p => _ <$> Prog.via _ p) (then_pure (serve_bytes F c keys g ..) _)).trans rfl
theorem reading_pad (F : Prf B) (k s i j f rs) : reading T c keys e e' g F k (.inl (.inl (.inr (.inr (s, i, j))))) (f, rs) =
    let v := recAt F c (fused c rs k) 0 (c + 1) c s
    pure ((v.map (·.2 i j)).getD 0, f ∨ v.map (·.2 i j) ≠ (recAt F c (fused c rs k) 0 (c + 2) c s).map (·.2 i j), rs) := by
  rw [reading_read]
  refine (congrArg (fun p => _ <$> Prog.via _ p) (then_pure (serve_bytes F c keys g ..) _)).trans ?_
  exact (congrArg (fun p => _ <$> Prog.via _ p) (then_pure (serve_bytes F c keys g ..) _)).trans rfl
theorem fault_stays (F : Prf B) (k x) (t : Prop × Both B) (b : t.1) : Leaves (fun r => r.2.1) (reading T c keys e e' g F k x t) := by
  obtain ⟨f, rs⟩ := t
  rcases x with ((y | s | ⟨s, i, j⟩) | z) | y
  · rw [reading_run]; exact Code.leaves_map (Nunatak.Whole.leaves_all (fun _ => b) _)
  · rw [reading_seed]; exact .inl b
  · rw [reading_pad]; exact .inl b
  · exact b
  · exact b
variable {D K e e'} (W : D.Fw = Nunatak.Engine.Labels.wireDesign e e' padLen K)
include W in
theorem read_near {rs : Both B} {k u} (ku : keptAt (fused c rs k) 0 (c + 1) = some u)
    (x) (s : Both B) (t : Prop × Both B) (i : s = t.2 ∧ Stand (bare rs) (bare s)) :
    Near (fun a b => a.1 = b.1 ∧ a.2 = b.2.2 ∧ Stand (bare rs) (bare a.2)) (fun b => b.2.1)
      (plain D T c keys g (joint padLen K kg) (copyAt (fused c rs k) 0 (c + 1) c) x s)
      (reading T c keys e e' g (joint padLen K kg) k x t) := by
  obtain ⟨f, s'⟩ := t
  obtain ⟨rfl, i⟩ := i
  have X := (Nunatak.Whole.exact gfField etaMac e e' padLen).2 K (copyAt (fused c rs k) 0 (c + 1) c)
  rcases x with ((y | n | ⟨n, a, j⟩) | z) | y
  · rw [reading_run, ← bind_pure_comp, ← bind_pure (plain ..)]
    exact (Near.of_sim (Code.Sim.refl (Bad := fun _ => False) (stand_model T c keys g _ y i.1))).bind
      (fun a b r => .ret ⟨congrArg Prod.fst r.1, congrArg Prod.snd r.1, i.trans r.2⟩) fun _ x => x.elim
  · rw [reading_seed, rec_kept K kg c (stand_fused c i k) ku (one_ne c)]
    by_cases w : Nunatak.Engine.Labels.Within e
      (Nunatak.Engine.Labels.streamsOf (rawOf padLen K (copyAt (fused c rs k) 0 (c + 1) c) n).1)
    · exact .ret ⟨by rw [W]; exact ((X n).1 w).symm, rfl, i⟩
    · exact .bad (.inr (.inr w))
  · rw [reading_pad, rec_kept K kg c (stand_fused c i k) ku (one_ne c)]
    exact .ret ⟨by rw [W]; exact (congrFun (congrFun (X n).2 a) j).symm, rfl, i⟩
  · exact .ret ⟨rfl, rfl, i⟩
  · exact .ret ⟨rfl, rfl, i⟩
theorem host_plain (D : Whole.Outside) (F : Prf B) {vs : Held B} (d : Done vs) {u v} (ku : keptAt vs 0 (c + 1) = some u)
    (kv : keptAt vs 0 (c + 2) = some v) (y z) (t : Both B) : (@hostOn _ _ _ _ (Pairs B c).RO EarlyRule.specified c D.Fw H expandA
      (crateCode h) u.key.1 (keyOf (piecesOf c u v)) (piecesOf c u v) (keysAt c vs 0) y z).serve
      (plain D T c keys g F (copyAt vs 0 (c + 1) c)) t = (·, t) <$> (scene D T c h vs 0 u v).host y z := by
  letI := EarlyRule.specified
  obtain ⟨⟨z, st⟩, f⟩ := z
  have own : pairAt c vs 0 c = copyAt vs 0 (c + 1) c := by unfold pairAt; rw [if_neg (one_ne c).symm]
  have hid (p : Party) : hiddenKey (corrupt c) p ↔ p = c := ⟨fun x => x rfl, fun x _ => x⟩
  refine Nunatak.Engine.Wire.host_serve (crateCode h) (abs := fun st => (st, t)) (fun _ _ => rfl) (fun p nm i j t => ?_)
    ?_ _ (corrupt c) _ y z st f
  · simp only [scene, ite_self]
    split
    · subst_vars; erw [ite_self, own]; rfl
    · erw [ite_self, keys_kept c d ku kv ‹_›]; rfl
  refine ⟨fun y st => ?_, fun _ => rfl, fun p rq sd st => ?_, fun x st => ?_, fun _ _ _ _ _ => rfl⟩
  · rcases y with y | y
    exacts [y.elim, rfl]
  · simp only [Nunatak.Engine.Wire.hook, scene]
    split
    · obtain rfl := (hid p).1 ‹_›
      erw [own, if_pos ‹_›]; rfl
    · erw [keys_kept c d ku kv fun x => ‹¬ _› ((hid p).2 x), if_neg ‹_›]; rfl
  · simp only [Nunatak.Engine.Wire.hook, serve_map, Nunatak.Engine.up, Functor.map_map]
    erw [Nunatak.Engine.Wire.via_still (fun y t => y.elim)]
    simp only [Functor.map_map]
    rfl
theorem inner_plain (D : Whole.Outside) (F : Prf B) {vs : Held B} (d : Done vs) {u v} (ku : keptAt vs 0 (c + 1) = some u)
    (kv : keptAt vs 0 (c + 2) = some v) {α : Type} (p : Batches B c α) (rs : Both B) :
    (inner D c h vs u v p).serve (plain D T c keys g F (copyAt vs 0 (c + 1) c)) rs = (fun r => (ends (r.1, r.2.2), r.2.1)) <$> p.serve (fun
      | .inl y, s => (fun r => (r.1, r.2, s.2)) <$> modelRuns T F c keys g y s.1
      | .inr y, s => (fun r => (r.1, s.1, r.2)) <$> (scene D T c h vs 0 u v).host y s.2) (rs, Whole.firstU) := by
  letI := EarlyRule.specified
  unfold inner
  rw [serve_map, serve_serve_pair]
  refine Eq.trans ?_ (congrArg (_ <$> ·) (serve_abs Prod.swap (h := fun x (w : Whole.U × Both B) => (fun r => (r.1.1, r.1.2, r.2)) <$>
    (bothOn c D.Fw H expandA (crateCode h) u.key.1 (keyOf (piecesOf c u v)) (piecesOf c u v) (keysAt c vs 0) x w.1).serve
      (plain D T c keys g F (copyAt vs 0 (c + 1) c)) w.2) ?_ p (Whole.firstU, rs)))
  · simp only [Functor.map_map]; rfl
  · rintro (y | y) ⟨z, t⟩
    · simp only [bothOn, serve_map, serve_call, plain, Functor.map_map]; rfl
    · simp only [bothOn]
      erw [host_plain T c keys h g D F d ku kv, Functor.map_map, Functor.map_map]; rfl
theorem below_via (D : Whole.Outside) (F : Prf B) (rs k u v) {α : Type} (p : Batches B c α) :
    (below D F c keys e e' h g rs k u v p).via (onT T) = (fun r => ((r.1, r.2.1), r.2.2)) <$>
      (inner D c h (fused c rs k) u v p).serve (reading T c keys e e' g F k) (probe F c (fused c rs k) 0, rs) := by
  unfold below
  rw [serve_serve_pair, via_map, via_serve]
  rfl
theorem alone_via (F : Prf B) (rs) {α : Type} (p : Batches B c α) : ((p.serve (beside (real F c keys g)) rs).via refusing).via (onT T) =
    p.serve (fun | .inl y, s => modelRuns T F c keys g y s | .inr y, s => pure (refused T y, s)) rs := by
  rw [via_via, via_serve]
  congr 1
  funext x s
  rcases x with y | (e | y) | y | ⟨x, hx⟩ | _ | _
  · simp only [Nunatak.Whole.beside, via_via, via_call]; rfl
  · exact Empty.elim e
  all_goals rfl
include W in
/-- **On each table, a win or a forgery of the clean run is one of the model's run**, on a pair that counts when it is named. -/
theorem clean_near (one : Injective fun k => (rawOf padLen K k 0).1) (J strong) (A : Adversary B) :
    Near (fun a b => a.1 ∨ a.2 → b.1.2 ∧ (b.2.1.1 ∨ b.2.1.2)) (fun b => b.1.2 ∧ b.2.1.1) 
      (clean D T (joint padLen K kg) c keys h g J strong A)
      ((flat D (joint padLen K kg) c keys e e' h g J strong A).via (onT T)) := by
  unfold clean flat
  rw [via_bind, up_via, via_serve]
  refine (Near.of_sim (Code.Sim.refl (P := fun r => Done (bare r.2)) (Bad := fun _ => False) (Code.leaves_serve_inv (I := fun s => Done (bare s))
    (fun x s d => Code.leaves_mono (stand_model T c keys g _ x d) fun _ y => y.1) _ (fun _ _ e => by simp at e)))).bind (fun a b r => ?_)
    fun _ x => x.elim
  obtain ⟨rfl, d⟩ := r
  obtain ⟨⟨⟨k, x⟩, opened⟩, rs⟩ := a
  dsimp only at d ⊢
  split
  · exact near_any (fun _ y => (y.elim id id).elim) _
  rename_i counts
  replace counts := not_not.1 counts
  rw [via_map]
  refine near_onto (R := fun a b => a.1 ∨ a.2 → b.1.1 ∨ b.1.2) (Bad := (·.1.1)) ?_ (fun _ _ r y => ⟨counts, r y⟩) fun _ y => ⟨counts, y⟩
  unfold tail
  have d' := done_fused c d k
  rcases ku : keptAt (fused c rs k) 0 (c + 1) with _ | u <;> rcases kv : keptAt (fused c rs k) 0 (c + 2) with _ | v <;> dsimp only
  · exact .ret id
  rotate_left 2
  · by_cases a : Agree c expandA u v
    swap
    · rw [if_neg fun y => a y.1, if_neg a]; exact .ret id
    rw [if_pos a, via_map, below_via, Functor.map_map]
    split
    · rw [← bind_pure_comp]
      have n := near_serve (read_near T kg c keys g W ku) (fault_stays T c keys e e' g _ k)
        (inner D c h (fused c rs k) u v (stage D c A k x u.key true)) (s := rs)
        (t := (probe (joint padLen K kg) c (fused c rs k) 0, rs)) ⟨rfl, d, fun _ _ _ => rfl⟩
      rw [inner_plain T c keys h g D _ d' ku kv] at n
      refine Near.bind (near_of_map n) (fun a b r => .ret fun y => ?_) fun b y => .inr (.inr y)
      obtain ⟨r, -⟩ := r
      obtain ⟨b, f, _⟩ := b
      obtain rfl : _ = b := r
      by_cases z : f
      · exact .inl (.inr (.inr z))
      · exact y.imp (Or.imp (And.imp_left (verdict_eq ..).mpr) .inl) fun y => ⟨y.1, y.2, z⟩
    · refine .bad (Code.leaves_map (Code.leaves_mono (Code.leaves_serve_inv (I := (·.1)) (fault_stays T c keys e e' g _ k) _ ?_)
        fun _ y => .inr (.inr y)))
      have same : Stand (fused c rs k) (fused c rs k) := ⟨d', fun _ _ _ => rfl⟩
      unfold probe
      rw [rec_kept K kg c same ku (one_ne c), rec_kept K kg c same kv (two_ne c)]
      rename_i n
      exact fun y => n ⟨a, one (Option.some.inj y)⟩
  all_goals
    rw [via_map, alone_via, ← bind_pure_comp]
    refine (Near.of_sim (Code.Sim.refl (Bad := fun _ => False) (Code.leaves_true _))).bind (fun a b r => ?_) fun _ x => x.elim
    obtain ⟨rfl, -⟩ := r
    exact .ret fun y => y.imp_left (verdict_eq ..).mpr

end Refine.Nunatak.Joined.Bound
