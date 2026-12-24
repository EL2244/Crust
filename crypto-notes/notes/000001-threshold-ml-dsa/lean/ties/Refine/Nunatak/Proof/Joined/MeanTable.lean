import Refine.Nunatak.Proof.Joined.MeanFlat
import Nunatak.Whole.Proof.Bytes
/-! # On fixed tables, the clean run against the model's run -/
noncomputable section
namespace Refine.Nunatak.Joined
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (B32 PairKey Sid ν RState RandState Follows hiddenKey)
open _root_.Nunatak.Whole (Raw Read Agree BatchCall BatchReply corrupt piecesOf keyOf beside bothOn hostOn ends won verdict pairRead
  Below accepts_pure rawOf readAt liftOn)
open _root_.Nunatak.Whole.Bytes (joint)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Whole (onEither)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

theorem near_serve {Q σ τ α : Type} {R : Q → Type} {G : (x : Q) → σ → world.Prog (R x × σ)} {G' : (x : Q) → τ → world.Prog (R x × τ)}
    {I : σ → τ → Prop} {Bad : τ → Prop} (step : ∀ x s t, I s t → Near (fun a b => a.1 = b.1 ∧ I a.2 b.2) (fun b => Bad b.2) (G x s) (G' x t))
    (stay : ∀ x t, Bad t → Leaves (fun b => Bad b.2) (G' x t)) (p : Prog Q R α) {s t} (i : I s t) :
    Near (fun a b => a.1 = b.1 ∧ I a.2 b.2) (fun b => Bad b.2) (p.serve G s) (p.serve G' t) := by
  induction p generalizing s t with
  | ret a => exact .ret ⟨rfl, i⟩
  | draw l k ih => exact .draw l fun x => ih x i
  | ask x k ih => exact (step x s t i).bind (fun a b r => r.1 ▸ ih a.1 r.2) fun b y => Code.leaves_serve_inv stay _ y
theorem near_of_map {α α' β : Type} {f : α → α'} {R : α' → β → Prop} {Bad p q} (n : Near R Bad (f <$> p) q) :
    Near (fun a b => R (f a) b) Bad p q := by
  generalize e : f <$> p = p' at n
  induction n generalizing p with
  | ret r => cases p <;> cases e; exact .ret r
  | draw l _ ih =>
    cases p with
    | ret => cases e
    | ask x => exact x.elim
    | draw l' k => injection e with e₁ e₂ e₃; subst e₁; cases e₂; cases e₃; exact .draw _ fun x => ih x rfl
  | right l _ ih => exact .right l fun x => ih x e
  | bad b => exact .bad b
theorem verdict_eq (a t m σ) : verdict H (.of a t) m σ = Accepts a t m σ :=
  Prog.ret.inj ((accepts_pure (Q := world.Q) (R := world.R) H _ m σ).symm.trans (accepts_eq a t m σ))
variable {B : Keygen.Hashes}
theorem Stand.trans {a b d : Held B} (x : Stand a b) (y : Stand b d) : Stand a d := ⟨y.1, fun k i s => by
  have e := x.2 k i s
  refine (y.2 k i ?_).trans e
  have (r : Held B) : keptAt r k i = (partyAt r k i).bind (·.kept) := by unfold keptAt partyAt; cases r[k]? <;> rfl
  rwa [this, e, ← this]⟩
variable (D : Whole.Outside) (T : Keygen.Game.Tables B × Whole.Tables) (K : PairKey → Bytes × ℕ → Fin 256)
  (kg : PairKey → Nunatak.Engine.Keygen.Str64 → Nunatak.Engine.Keygen.Wire.Link padLength × Nunatak.Engine.Keygen.KRec field)
  (c : Party) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded)
def onT (x : (KCall B ⊕ Nunatak.Engine.Call gfField etaMac) ⊕ Whole.Hash) :
    world.Prog (Two (Mid B) Nunatak.Engine.Wire.Hash.Reply x) := pure (onEither (onEither T.1 T.2.1) T.2.2 x)
theorem up_via {α : Type} (p : Prog (KCall B) _ α) : (up p).via (onT T) = p.via fun z => pure (T.1 z) := by
  simp only [up, via_via, via_call]; rfl
theorem stand_model (F : Prf B) (x) {rs : Held B} (d : Done rs) : Leaves (fun r => Stand rs r.2) (modelRuns T F c g x rs) :=
  _root_.Nunatak.Whole.leaves_via (stand_real F c g x d) _
theorem rec_kept {rs rs' : Held B} (s : Stand rs rs') {k i u} (ki : keptAt rs k i = some u) (z : i ≠ c) (n) :
    recAt (joint padLen K kg) c rs' k i c n = some (rawOf padLen K (copyAt rs k i c) n) := by
  have p := s.2 k i (by rw [ki]; rfl)
  unfold keptAt at ki; unfold partyAt at p; unfold recAt copyAt
  rcases a : rs[k]? with _ | r
  · rw [a] at ki; cases ki
  rcases b : rs'[k]? with _ | r'
  · rw [a, b] at p; cases p
  rw [a, b] at p; rw [a] at ki
  have p : r'.party i = r.party i := Option.some.inj p
  rw [Option.bind_some, p, if_neg (by simp [z, z.symm, show (r.party i).kept = some u from ki])]
  rfl
abbrev Up (B : Keygen.Hashes) := (((Runs B).O ⊕ Read) ⊕ Nunatak.Engine.Call gfField etaMac) ⊕ Whole.Hash
/-- The reads as the model makes them, on the tables. -/
def reading (F : Prf B) (k : ℕ) (x : Up B) (s : Prop × Held B) : world.Prog (Below (Runs B).RO gfField etaMac padLen x × Prop × Held B) :=
  ((fun r => (r.1.1, r.1.2, r.2)) <$> (beside (beside (pairRead (X := Runs B) c e e' k)) x s.1).serve (beside (beside (real F c g))) s.2).via
    (onT T)
/-- The reads under the key κ. -/
def plain (F : Prf B) (κ : PairKey) : (x : Up B) → Held B → world.Prog (Below (Runs B).RO gfField etaMac padLen x × Held B)
  | .inl (.inl (.inl y)), rs => modelRuns T F c g y rs
  | .inl (.inl (.inr (.inl s))), rs => pure ((D.Fw κ s).1, rs)
  | .inl (.inl (.inr (.inr (s, i, j)))), rs => pure ((D.Fw κ s).2 i j, rs)
  | .inl (.inr z), rs => pure (T.2.1 z, rs)
  | .inr y, rs => pure (T.2.2 y, rs)
theorem beside_inl {O O' Z Z' σ α : Type} {RO : O → Type} {RO' : O' → Type} {RZ : Z → Type} {RZ' : Z' → Type}
    (G : (x : O) → σ → Prog O' RO' (RO x × σ)) (p : Prog O RO α) (s : σ) :
    ((p.via fun z => call (R := Two RO RZ) (.inl z)).via fun z => call (R := Two (Two RO RZ) RZ') (.inl z)).serve (beside (beside G)) s =
      ((p.serve G s).via fun z => call (R := Two RO' RZ) (.inl z)).via fun z => call (R := Two (Two RO' RZ) RZ') (.inl z) := by
  simp only [serve_via, serve_call, via_serve]
  rfl
theorem reading_run (F : Prf B) (k y f rs) : reading T c e e' g F k (.inl (.inl (.inl y))) (f, rs) =
    (fun r => (r.1, f, r.2)) <$> modelRuns T F c g y rs := by
  unfold reading
  show Prog.via _ (_ <$> Prog.serve _ (Prog.via _ (Prog.via _ _)) _) = _
  erw [beside_inl, via_map]
  refine (congrArg (_ <$> ·) (up_via T _)).trans ?_
  simp only [pairRead, serve_map, serve_call, via_map, Functor.map_map]
  rfl
theorem reading_read (F : Prf B) (k y f rs) : reading T c e e' g F k (.inl (.inl (.inr y))) (f, rs) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> ((pairRead (X := Runs B) c e e' k (.inr y) f).serve (real F c g) rs).via fun z => pure (T.1 z) := by
  unfold reading
  show Prog.via _ (_ <$> Prog.serve _ (Prog.via _ (Prog.via _ _)) _) = _
  erw [beside_inl, via_map]
  exact congrArg (_ <$> ·) (up_via T _)
theorem reading_seed (F : Prf B) (k s f rs) : reading T c e e' g F k (.inl (.inl (.inr (.inl s)))) (f, rs) =
    let v := recAt F c rs k (c + 1) c s
    let y := Nunatak.Engine.Labels.streamsOf ((v.map Prod.fst).getD 0)
    pure (Nunatak.Engine.Labels.seedOf e e' y, f ∨ v.map Prod.fst ≠ (recAt F c rs k (c + 2) c s).map Prod.fst ∨
      ¬ Nunatak.Engine.Labels.Within e y, rs) := by
  rw [reading_read]
  refine (congrArg (fun p => _ <$> Prog.via _ p) (then_pure (serve_bytes F c g ..) _)).trans ?_
  exact (congrArg (fun p => _ <$> Prog.via _ p) (then_pure (serve_bytes F c g ..) _)).trans rfl
theorem reading_pad (F : Prf B) (k s i j f rs) : reading T c e e' g F k (.inl (.inl (.inr (.inr (s, i, j))))) (f, rs) =
    let v := recAt F c rs k (c + 1) c s
    pure ((v.map (·.2 i j)).getD 0, f ∨ v.map (·.2 i j) ≠ (recAt F c rs k (c + 2) c s).map (·.2 i j), rs) := by
  rw [reading_read]
  refine (congrArg (fun p => _ <$> Prog.via _ p) (then_pure (serve_bytes F c g ..) _)).trans ?_
  exact (congrArg (fun p => _ <$> Prog.via _ p) (then_pure (serve_bytes F c g ..) _)).trans rfl
theorem fault_stays (F : Prf B) (k x) (t : Prop × Held B) (b : t.1) : Leaves (fun r => r.2.1) (reading T c e e' g F k x t) := by
  obtain ⟨f, rs⟩ := t
  rcases x with ((y | s | ⟨s, i, j⟩) | z) | y
  · rw [reading_run]; exact Code.leaves_map (Nunatak.Whole.leaves_all (fun _ => b) _)
  · rw [reading_seed]; exact .inl b
  · rw [reading_pad]; exact .inl b
  · exact b
  · exact b
variable {D K e e'} (W : D.Fw = Nunatak.Engine.Labels.wireDesign e e' padLen K)
include W in
theorem read_near {rs : Held B} {k u v} (ku : keptAt rs k (c + 1) = some u) (kv : keptAt rs k (c + 2) = some v)
    (x) (s : Held B) (t : Prop × Held B) (i : s = t.2 ∧ Stand rs s) :
    Near (fun a b => a.1 = b.1 ∧ a.2 = b.2.2 ∧ Stand rs a.2) (fun b => b.2.1)
      (plain D T c g (joint padLen K kg) (copyAt rs k (c + 1) c) x s) (reading T c e e' g (joint padLen K kg) k x t) := by
  obtain ⟨f, s'⟩ := t
  obtain ⟨rfl, i⟩ := i
  have X := (Nunatak.Whole.exact gfField etaMac e e' padLen).2 K (copyAt rs k (c + 1) c)
  rcases x with ((y | n | ⟨n, a, j⟩) | z) | y
  · rw [reading_run, ← bind_pure_comp, ← bind_pure (plain ..)]
    exact (Near.of_sim (Code.Sim.refl (Bad := fun _ => False) (stand_model T c g _ y i.1))).bind
      (fun a b r => .ret ⟨congrArg Prod.fst r.1, congrArg Prod.snd r.1, i.trans r.2⟩) fun _ x => x.elim
  · rw [reading_seed, rec_kept K kg c i ku (one_ne c)]
    by_cases w : Nunatak.Engine.Labels.Within e (Nunatak.Engine.Labels.streamsOf (rawOf padLen K (copyAt rs k (c + 1) c) n).1)
    · exact .ret ⟨by rw [W]; exact ((X n).1 w).symm, rfl, i⟩
    · exact .bad (.inr (.inr w))
  · rw [reading_pad, rec_kept K kg c i ku (one_ne c)]
    exact .ret ⟨by rw [W]; exact (congrFun (congrFun (X n).2 a) j).symm, rfl, i⟩
  · exact .ret ⟨rfl, rfl, i⟩
  · exact .ret ⟨rfl, rfl, i⟩
theorem keys_kept {rs : Held B} (d : Done rs) {k u v} (ku : keptAt rs k (c + 1) = some u) (kv : keptAt rs k (c + 2) = some v)
    {p : Party} (z : p ≠ c) : keysAt c rs k p = pairAt c rs k p := by
  unfold keptAt at ku kv; unfold keysAt pairAt linkAt copyAt
  rcases a : rs[k]? with _ | r
  · rw [a] at ku; cases ku
  rw [a] at ku kv
  have s₁ := d k r a (c + 1) (by rw [show (r.party (c + 1)).kept = some u from ku]; rfl)
  have s₂ := d k r a (c + 2) (by rw [show (r.party (c + 2)).kept = some v from kv]; rfl)
  simp only [Option.bind_some, Nunatak.Engine.Keygen.linkOf, Option.elim_some]
  have t₁ : c + 1 ≠ c ∧ 3 ≤ (r.party (c + 1)).stage := ⟨one_ne c, by omega⟩
  have t₂ : c + 2 ≠ c ∧ 3 ≤ (r.party (c + 2)).stage := ⟨two_ne c, by omega⟩
  have n₁ : ∀ c : Party, Nunatak.Engine.Keygen.third (c + 2) c = c + 1 := by decide
  have n₂ : ∀ c p : Party, p ≠ c → p ≠ c + 1 → Nunatak.Engine.Keygen.third (c + 1) c = p := by decide
  rw [if_pos t₁, if_pos t₂]
  by_cases b : p = c + 1
  · rw [if_pos b, if_pos b, n₁, b]; rfl
  · rw [if_neg b, if_neg b, n₂ c p z b]; rfl
theorem host_plain (D : Whole.Outside) (F : Prf B) {rs : Held B} (d : Done rs) {k u v} (ku : keptAt rs k (c + 1) = some u) (kv : keptAt rs k (c + 2) = some v)
    (y z) (t : Held B) : (@hostOn _ _ _ _ (Runs B).RO EarlyRule.specified c D.Fw H expandA (crateCode h) u.key.1 (keyOf (piecesOf c u v))
      (piecesOf c u v) (keysAt c rs k) y z).serve (plain D T c g F (copyAt rs k (c + 1) c)) t =
      (·, t) <$> (scene D T c h rs k u v).host y z := by
  letI := EarlyRule.specified
  obtain ⟨⟨z, st⟩, f⟩ := z
  have own : pairAt c rs k c = copyAt rs k (c + 1) c := by unfold pairAt; rw [if_neg (one_ne c).symm]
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
theorem inner_plain (D : Whole.Outside) (F : Prf B) {rs : Held B} (d : Done rs) {k u v} (ku : keptAt rs k (c + 1) = some u)
    (kv : keptAt rs k (c + 2) = some v) {α : Type} (p : Batches B α) :
    (inner D c h rs k u v p).serve (plain D T c g F (copyAt rs k (c + 1) c)) rs = (fun r => (ends (r.1, r.2.2), r.2.1)) <$> p.serve (fun
      | .inl y, s => (fun r => (r.1, r.2, s.2)) <$> modelRuns T F c g y s.1
      | .inr y, s => (fun r => (r.1, s.1, r.2)) <$> (scene D T c h rs k u v).host y s.2) (rs, Whole.firstU) := by
  letI := EarlyRule.specified
  unfold inner
  rw [serve_map, serve_serve_pair]
  refine Eq.trans ?_ (congrArg (_ <$> ·) (serve_abs Prod.swap (h := fun x (w : Whole.U × Held B) => (fun r => (r.1.1, r.1.2, r.2)) <$>
    (bothOn c D.Fw H expandA (crateCode h) u.key.1 (keyOf (piecesOf c u v)) (piecesOf c u v) (keysAt c rs k) x w.1).serve
      (plain D T c g F (copyAt rs k (c + 1) c)) w.2) ?_ p (Whole.firstU, rs)))
  · simp only [Functor.map_map]; rfl
  · rintro (y | y) ⟨z, t⟩
    · simp only [bothOn, serve_map, serve_call, plain, Functor.map_map]; rfl
    · simp only [bothOn]
      erw [host_plain T c h g D F d ku kv, Functor.map_map, Functor.map_map]; rfl
theorem below_via (D : Whole.Outside) (F : Prf B) (rs k u v) {α : Type} (p : Batches B α) : (below D F c e e' h g rs k u v p).via (onT T) =
    (fun r => ((r.1, r.2.1), r.2.2)) <$> (inner D c h rs k u v p).serve (reading T c e e' g F k) (probe F c rs k, rs) := by
  unfold below
  rw [serve_serve_pair, via_map, via_serve]
  rfl
theorem alone_via (F : Prf B) (rs) {α : Type} (p : Batches B α) : ((p.serve (beside (real F c g)) rs).via refusing).via (onT T) =
    p.serve (fun | .inl y, s => modelRuns T F c g y s | .inr y, s => pure (refused T y, s)) rs := by
  rw [via_via, via_serve]
  congr 1
  funext x s
  rcases x with y | (e | y) | y | ⟨x, hx⟩ | _ | _
  · simp only [Nunatak.Whole.beside, via_via, via_call]; rfl
  · exact Empty.elim e
  all_goals rfl
include W in
/-- **On each table, a win or a forgery of the clean run is one of the model's run.** -/
theorem clean_near (one : Injective fun k => (rawOf padLen K k 0).1) (strong) (A : Adversary B) :
    Near (fun a b => a.1 ∨ a.2 → b.1 ∨ b.2) (·.1) (clean D T (joint padLen K kg) c h g strong A)
      ((flat D (joint padLen K kg) c e e' h g strong A).via (onT T)) := by
  unfold clean flat
  rw [via_bind, up_via, via_serve]
  refine (Near.of_sim (Code.Sim.refl (P := fun r => Done r.2) (Bad := fun _ => False) (Code.leaves_serve_inv (I := Done)
    (fun x s d => Code.leaves_mono (stand_model T c g _ x d) fun _ y => y.1) _ (fun _ _ e => by simp at e)))).bind (fun a b r => ?_)
    fun _ x => x.elim
  obtain ⟨rfl, d⟩ := r
  obtain ⟨⟨⟨k, x⟩, opened⟩, rs⟩ := a
  dsimp only at d ⊢
  split
  · exact .ret id
  unfold tail
  rcases ku : keptAt rs k (c + 1) with _ | u <;> rcases kv : keptAt rs k (c + 2) with _ | v <;> dsimp only
  · exact .ret id
  rotate_left 2
  · by_cases a : Agree c expandA u v
    swap
    · rw [if_neg fun y => a y.1, if_neg a]; exact .ret id
    have same : Stand rs rs := ⟨d, fun _ _ _ => rfl⟩
    rw [if_pos a, via_map, below_via, Functor.map_map]
    split
    · rw [← bind_pure_comp]
      have n := near_serve (read_near T kg c g W ku kv) (fault_stays T c e e' g _ k)
        (inner D c h rs k u v (staged D c A k x u.key true)) (s := rs) (t := (probe (joint padLen K kg) c rs k, rs)) ⟨rfl, same⟩
      rw [inner_plain T c h g D _ d ku kv] at n
      refine Near.bind (near_of_map n) (fun a b r => .ret fun y => ?_) fun b y => .inr (.inr y)
      obtain ⟨r, -⟩ := r
      obtain ⟨b, f, _⟩ := b
      obtain rfl : _ = b := r
      by_cases z : f
      · exact .inl (.inr (.inr z))
      · exact y.imp (Or.imp (And.imp_left (verdict_eq ..).mpr) .inl) fun y => ⟨y.1, y.2, z⟩
    · refine .bad (Code.leaves_map (Code.leaves_mono (Code.leaves_serve_inv (I := (·.1)) (fault_stays T c e e' g _ k) _ ?_)
        fun _ y => .inr (.inr y)))
      unfold probe
      rw [rec_kept K kg c same ku (one_ne c), rec_kept K kg c same kv (two_ne c)]
      rename_i n
      exact fun y => n ⟨a, one (Option.some.inj y)⟩
  all_goals
    rw [via_map, alone_via, ← bind_pure_comp]
    refine (Near.of_sim (Code.Sim.refl (Bad := fun _ => False) (Code.leaves_true _))).bind (fun a b r => ?_) fun _ x => x.elim
    obtain ⟨rfl, -⟩ := r
    exact .ret fun y => y.imp_left (verdict_eq ..).mpr

end Refine.Nunatak.Joined
