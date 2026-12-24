import RangeKeys.Proof.ListsPlan
import RangeKeys.Proof.OuterFixed
/-! # A vouch that no honest party made is a forgery under an identity key of the pool -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {Q α β : Type} {R : Q → Type}

instance countableFullPoint (z : Full.Point G X) : Countable z.Ans := by
  cases z <;> (dsimp only [Full.Point.Ans]; infer_instance)
abbrev Table (G : Setting) (X : Full.Dealing G) := Tab (Full.Point.Ans (G := G) (X := X))
/-- Calls of `H` go to `h`, and the other points are private. -/
def aloof (h : Bytes → Q) (m : ∀ x, R (h x) → Out) : (z : Full.Point G X) → Prog (Q ⊕ Full.Point G X) (Two R Full.Point.Ans) z.Ans
  | .h x => .ask (.inl (h x)) fun v => .ret (m x v)
  | z => call (Sum.inr z)
/-- Code of the game, with `H` below and a table for the other points. -/
def sink (o : Full.Code G X α) (T : Table G X) : P (α × Table G X) :=
  (o.via (aloof id fun _ => id)).serve (keeps Full.Point.law) T
theorem sink_bind (o : Full.Code G X α) (f : α → Full.Code G X β) (T) : sink (o >>= f) T = sink o T >>= fun r => sink (f r.1) r.2 := by
  simp only [sink, Common.via_bind, serve_seq]
theorem sink_map (o : Full.Code G X α) (f : α → β) (T) : sink (f <$> o) T = (fun r => (f r.1, r.2)) <$> sink o T := by
  simp only [sink, Common.via_map, serve_map]
theorem sink_sample (p : PMF α) (T) : sink (sample p : Full.Code G X α) T = (·, T) <$> sample p := rfl
theorem sink_hash (p : P α) (T) : sink (onH p : Full.Code G X α) T = (·, T) <$> p := by
  unfold onH
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [Common.via_bind, Common.via_sample, sink_bind, sink_sample, bind_map_left, ih, _root_.map_bind]
  | hc x k ih =>
    have : sink (Full.read (.h x) : Full.Code G X Out) T = (·, T) <$> call x := rfl
    simp only [Common.via_bind, Common.via_call, sink_bind, this, bind_map_left, ih, _root_.map_bind]
def place : Full.Point G X → Bytes ⊕ Full.Point G X | .h x => .inl x | z => .inr z
def placed : (z : Full.Point G X) → Two (fun _ => Out) Full.Point.Ans (place z) → z.Ans
  | .h _, v | .g .., v | .draw .., v | .seed _, v | .coef _, v | .mask .., v => v
theorem lazy_sink (o : Full.Code G X α) :
    lazy (fun _ => unif Out) (Prod.fst <$> sink o fun _ => none) (fun _ => none) = lazy Full.Point.law o fun _ => none := by
  rw [sink, moved, ← lazy_renamed (e := place) (m := placed)
    (ν' := fun | .inl _ => unif Out | .inr z => Full.Point.law z) (T' := fun _ => none) ?_ ?_ o (fun _ => none) fun _ => rfl]
  · have : o.via (aloof id fun _ => id) = renamed place placed o := by
      rw [renamed, show (fun z (_ : Unit) => (fun v => (placed z v, ())) <$> call (place z)) =
        fun z s => (·, s) <$> aloof (G := G) (X := X) id (fun _ => id) z from funext fun z => by cases z <;> rfl, serve_still]
      simp only [Functor.map_map, id_map']
    rw [this]; congr 1 <;> (funext c; rcases c with c | c <;> rfl)
  · intro x y h; cases x <;> cases y <;> simp_all [place]
  · intro z; cases z <;> exact PMF.map_id _

abbrev Log (G : Setting) := List (Bytes × Option G.Γ.Sig)
abbrev Ring (Y : Pool G) := Fin Y.n → G.Γ.PK × G.Γ.SK
/-- The challenger's calls, with a log of what identity `j` signs under the key `sk`. -/
def logged (j : Fin Y.n) (sk : G.Γ.SK) (k : Ring Y) :
    (x : Full.Point G X ⊕ Fin Y.n × Bytes) → Log G → Full.Code G X (Below Y X x × Log G)
  | .inl z, log => (·, log) <$> Full.read z
  | .inr (i, m), log => if i = j then (fun s => (s, (m, s) :: log)) <$> onH (G.Γ.sign sk m)
    else (·, log) <$> onH (G.Γ.sign (k i).2 m)
/-- The place of identity `j` in the card. -/
def Forgery.slot (f : Forgery Y) (j : Fin Y.n) : Fin G.D := if e : ∃ i, f.L.1 (f.who i) = some j then e.choose else 0
/-- The game of forgery under the key of identity `j`, on the oracles of the protocol. -/
def eufGame (𝒜 : Adversary Y X) (j : Fin Y.n) : Full.Code G X Prop := do
  let k₀ ← onH G.Γ.keygen; let a ← sample (unif (Rho × Mat)); let k ← each Y.n fun _ => onH G.Γ.keygen
  let r ← ((𝒜 (a, update (fun i => (k i).1) j k₀.1)).serve (host a) .empty).serve (logged j k₀.2 k) []
  let m := Y.str r.1.1.L r.1.1.pk
  (· ∧ m ∉ r.2.map Prod.fst) <$> onH (G.Γ.verify k₀.1 m (r.1.1.vouches (r.1.1.slot j)))

section
variable (sk : G.Γ.SK)
abbrev Forging (G : Setting) (X : Full.Dealing G) :=
  Prog ((Bytes ⊕ Bytes) ⊕ Full.Point G X) (Two (Two (fun _ => Out) fun _ : Bytes => Option G.Γ.Sig) Full.Point.Ans)
def forging : (z : Full.Point G X) → Forging G X z.Ans := aloof Sum.inl fun _ => id
/-- A forger's code, with its private table and the signing oracle. -/
def twice (p : Forging G X α) (T : Table G X) (log : Log G) : P ((α × Table G X) × Log G) :=
  (p.serve (keeps Full.Point.law) T).serve (G.Γ.oracle sk) log
theorem twice_bind (p) (f : α → Forging G X β) (T log) :
    twice sk (p >>= f) T log = twice sk p T log >>= fun r => twice sk (f r.1.1) r.1.2 r.2 := by
  simp only [twice, serve_seq]
theorem twice_map (p : Forging G X α) (f : α → β) (T log) :
    twice sk (f <$> p) T log = (fun r => ((f r.1.1, r.1.2), r.2)) <$> twice sk p T log := by
  simp only [twice, serve_map]
theorem twice_point (z : Full.Point G X) (T log) : twice sk (forging z) T log = (·, log) <$> sink (Full.read z) T := by
  cases z with
  | h x => rfl
  | _ => show Prog.serve _ (keeps _ _ T >>= _) _ = _ <$> (keeps _ _ T >>= _); simp only [keeps]; split <;> rfl
theorem twice_code (o : Full.Code G X α) (T log) : twice sk (o.via forging) T log = (·, log) <$> sink o T := by
  induction o using Prog.induction_do generalizing T with
  | hp a => rfl
  | hs β l k ih =>
    have : twice sk (sample l : Forging G X β) T log = (fun b => ((b, T), log)) <$> sample l := rfl
    simp only [Common.via_bind, Common.via_sample, twice_bind, this, sink_bind, sink_sample, bind_map_left, ih, _root_.map_bind]
  | hc x k ih =>
    simp only [Common.via_bind, Common.via_call, twice_bind, twice_point, sink_bind, bind_map_left, ih, _root_.map_bind]
    rfl
/-- The handler of `toEuf`. -/
def asking (j : Fin Y.n) (k : Ring Y) : (x : Full.Point G X ⊕ Fin Y.n × Bytes) → Forging G X (Below Y X x)
  | .inr (i, m) => if i = j then call (Sum.inl (Sum.inr m)) else (onH (G.Γ.sign (k i).2 m)).via forging
  | .inl z => forging z
theorem twice_run (j : Fin Y.n) (k : Ring Y) (p : Prog _ (Below Y X) α) (T log) :
    twice sk (p.via (asking j k)) T log = (fun r => ((r.1.1, r.2), r.1.2)) <$> sink (p.serve (logged j sk k) log) T := by
  induction p using Prog.induction_do generalizing T log with
  | hp a => rfl
  | hs β l f ih =>
    have : twice sk (sample l : Forging G X β) T log = (fun b => ((b, T), log)) <$> sample l := rfl
    simp only [Common.via_bind, Common.via_sample, twice_bind, this, serve_seq, serve_sample, sink_bind, sink_sample,
      bind_map_left, ih, _root_.map_bind]
  | hc x f ih =>
    have : twice sk (asking j k x) T log = (fun r => ((r.1.1, r.2), r.1.2)) <$> sink (logged j sk k x log) T := by
      rcases x with y | ⟨i, m⟩
      · simp only [asking, logged, twice_point, sink_map, Functor.map_map]
      · simp only [asking, logged]; split
        · rw [sink_map, sink_hash, Functor.map_map, Functor.map_map]
          show (SigScheme.oracle G.Γ sk (.inr m) log >>= _) = _
          simp only [SigScheme.oracle, bind_map_left]; rfl
        · simp only [twice_code, sink_map, Functor.map_map]
    simp only [Common.via_bind, Common.via_call, twice_bind, this, serve_seq, serve_call, sink_bind, bind_map_left, ih, _root_.map_bind]
end
theorem toEuf_eq (𝒜 : Adversary Y X) (j : Fin Y.n) (pk) : toEuf 𝒜 j pk = aside Full.Point.law
    (sample (unif (Rho × Mat)) >>= fun a => (each Y.n fun _ => onH G.Γ.keygen).via forging >>= fun k =>
      ((𝒜 (a, update (fun i => (k i).1) j pk)).serve (host a) .empty).via (asking j k) >>= fun r =>
        pure (Y.str r.1.L r.1.pk, r.1.vouches (r.1.slot j))) := by
  unfold toEuf
  refine congrArg (aside _) (congrArg (Prog.bind _) (funext fun a => ?_))
  refine congr (congrArg Prog.bind (congrArg (Prog.via · _) (funext fun z => by cases z <;> rfl))) (funext fun k => ?_)
  refine congrArg (Prog.bind · _) (congrArg (Prog.via · _) (funext fun x => ?_))
  rcases x with z | ⟨i, m⟩
  · cases z <;> rfl
  · exact congrArg (fun r => if i = j then _ else Prog.via r _) (funext fun z => by cases z <;> rfl)
theorem euf_eq (𝒜 : Adversary Y X) (j : Fin Y.n) :
    G.Γ.euf World.rom.env (toEuf 𝒜 j) = (lazy Full.Point.law (eufGame 𝒜 j) (fun _ => none) True).toReal := by
  rw [← lazy_sink]
  refine congrArg (fun p : PMF Prop => (p True).toReal) ((Env.law_random ..).trans (congrArg (lazy _ · _) ?_))
  have run (k₀ : G.Γ.PK × G.Γ.SK) : (toEuf 𝒜 j k₀.1).serve (G.Γ.oracle k₀.2) [] =
      (fun r => (r.1.1, r.2)) <$> twice k₀.2 (sample (unif (Rho × Mat)) >>= fun a =>
        (each Y.n fun _ => onH G.Γ.keygen).via forging >>= fun k =>
          ((𝒜 (a, update (fun i => (k i).1) j k₀.1)).serve (host a) .empty).via (asking j k) >>= fun r =>
            pure (Y.str r.1.L r.1.pk, r.1.vouches (r.1.slot j))) (fun _ => none) [] := by
    rw [toEuf_eq]; exact serve_map ..
  have one (k₀ : G.Γ.PK × G.Γ.SK) (T log) : twice k₀.2 (sample (unif (Rho × Mat)) : Forging G X _) T log =
      (fun b => ((b, T), log)) <$> sample (unif (Rho × Mat)) := rfl
  simp only [run, twice_bind, one, twice_code, twice_run, twice_map, eufGame, sink_bind, sink_hash, sink_sample, sink_map,
    bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc, Functor.map_map, bind_pure_comp]

/-! ## States that a run reaches -/
theorem full_step {G : Setting} {X : Full.Dealing G} (a : Rho × Mat) (sk) (x : Full.Move G X) {s : Full.State G} (h : Inv a s.1) :
    Leaves (fun r => Inv a r.2.1 ∧ s.1.Le r.2.1) (Full.host a sk x s) := by
  have same : Inv a s.1 ∧ s.1.Le s.1 := ⟨h, .refl _⟩
  cases x with
  | base x => exact RangeKeys.leaves_bind (leaves_via (leaves_via (host_inv x h) _) _) fun _ => id
  | draw e σ => exact RangeKeys.leaves_map _ fun _ => same
  | points κ i =>
    simp only [Full.host]; split
    exacts [leaves_any _ fun _ => leaves_any _ fun _ => same, same]
  | seeds κ l =>
    simp only [Full.host]; split
    · split; exacts [RangeKeys.leaves_map _ fun _ => same, same]
    · exact same
  | scores κ i φ =>
    simp only [Full.host]; split
    exacts [leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => same, same]
/-- The invariant of the steps, for each list. -/
def Sure (a : Rho × Mat) (s : State Y) : Prop := ∀ L : Listing Y, Inv (G := L.on) a (s.steps L).1
def Grown (s s' : State Y) : Prop := ∀ L : Listing Y, (s.steps L).1.Le (s'.steps L).1
theorem sure_empty (a : Rho × Mat) : Sure a (State.empty : State Y) := fun _ => inv_empty
theorem host_sure (a : Rho × Mat) (x : Move Y X) {s : State Y} (h : Sure a s) :
    Leaves (fun r => Sure a r.2 ∧ Grown s r.2) (host a x s) := by
  have same : Sure a s ∧ Grown s s := ⟨h, fun _ => .refl _⟩
  cases x with
  | hash x => exact RangeKeys.leaves_map _ fun _ => same
  | commit e op => exact RangeKeys.leaves_map _ fun _ => same
  | draw e σ => exact RangeKeys.leaves_map _ fun _ => same
  | «open» κ L => show Sure a (s.begin κ L) ∧ Grown s (s.begin κ L); unfold State.begin; split <;> exact same
  | turn L κ t =>
    simp only [host]; split
    · refine RangeKeys.leaves_bind (leaves_via (leaves_via (full_step a _ _ (h L)) _) _) fun r hr => ⟨fun L' => ?_, fun L' => ?_⟩
      · by_cases c : L' = L
        · subst c; simpa [State.after] using hr.1
        · simpa [State.after, update_of_ne c] using h L'
      · by_cases c : L' = L
        · subst c; simpa [State.after] using hr.2
        · simpa [State.after, update_of_ne c] using RangeKeys.State.Le.refl _
    · exact same
  | sign j m =>
    simp only [host]; split
    exacts [RangeKeys.leaves_map _ fun _ => same, same]
theorem State.MaySign.mono {s s' : State Y} {j m} (h : s.MaySign j m) (g : Grown s s') : s'.MaySign j m :=
  h.imp_left fun ⟨L, i, e, v⟩ => ⟨L, i, e, (g L).vouched _ v⟩

/-! ## The log holds only strings that the identity may sign -/
variable (j : Fin Y.n) (sk : G.Γ.SK) (k : Ring Y) (a : Rho × Mat)
theorem logged_up (p : Full.Code G X α) (log) : Leaves (fun r => r.2 = log) ((up p).serve (logged j sk k) log) := by
  rw [up, serve_via]
  exact leaves_serve_inv (I := (· = log)) (fun x s hs => by
    rw [serve_call]; exact RangeKeys.leaves_map _ fun _ => hs) p rfl
def Allowed (s : State Y) (log : Log G) : Prop := ∀ m ∈ log.map Prod.fst, s.MaySign j m
theorem logged_step (x : Move Y X) (s : State Y) (log) (hs : Sure a s) (h : Allowed j s log) :
    Leaves (fun r => Sure a r.1.2 ∧ Allowed j r.1.2 r.2) ((host a x s).serve (logged j sk k) log) := by
  have grow : Leaves (fun r => Sure a r.1.2 ∧ Grown s r.1.2) ((host a x s).serve (logged j sk k) log) :=
    leaves_serve (P := fun r : x.Reply × State Y => Sure a r.2 ∧ Grown s r.2) (host_sure a x hs) _ _
  have upper {β γ : Type} (p : Full.Code G X β) (f : β → γ) :
      Leaves (fun r => Allowed j s r.2) ((f <$> up p).serve (logged j sk k) log) := by
    rw [serve_map]; exact RangeKeys.leaves_bind (logged_up j sk k p log) fun r hr => by
      show Allowed j s r.2
      exact hr ▸ h
  have kept : Leaves (fun r => Allowed j s r.2) ((host a x s).serve (logged j sk k) log) := by
    cases x with
    | hash x => exact upper ..
    | commit | draw => exact upper ..
    | «open» κ L => exact h
    | turn L κ t => simp only [host]; split; exacts [upper .., h]
    | sign i m =>
      simp only [host]; split
      · rename_i may
        simp only [serve_map, serve_call, logged]; split
        · rename_i e
          refine RangeKeys.leaves_bind (P := fun r => Allowed j s r.2) (RangeKeys.leaves_map _ fun σ m' hm => ?_) fun _ => id
          rcases List.mem_cons.1 hm with rfl | hm
          · exact e ▸ may
          · exact h m' hm
        · exact RangeKeys.leaves_bind (P := fun r => Allowed j s r.2) (RangeKeys.leaves_map _ fun _ => h) fun _ => id
      · exact h
  exact leaves_mono (leaves_and grow kept) fun r hr => ⟨hr.1.1, fun m hm => (hr.2 m hm).mono hr.1.2⟩
theorem logged_run (p : Prog (Move Y X) Move.Reply α) :
    Leaves (fun r => Sure a r.1.2 ∧ Allowed j r.1.2 r.2) ((p.serve (host a) .empty).serve (logged j sk k) []) := by
  rw [serve_serve_pair]
  refine RangeKeys.leaves_bind (leaves_serve_inv (I := fun u : State Y × Log G => Sure a u.1 ∧ Allowed j u.1 u.2)
    (fun x u hu => ?_) p ⟨sure_empty a, fun _ hm => by simp at hm⟩) fun _ => id
  exact RangeKeys.leaves_bind (logged_step j sk k a x u.1 u.2 hu.1 hu.2) fun _ => id
/-- Without its log, the run is that of the protocol under the keys with `k₀` at identity `j`. -/
theorem logged_fst (k₀ : G.Γ.PK × G.Γ.SK) (p : Prog _ (Below Y X) α) (log) :
    Prod.fst <$> p.serve (logged j k₀.2 k) log = p.via (below fun i => (update k j k₀ i).2) := by
  induction p using Prog.induction_do generalizing log with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih, Common.via_bind, Common.via_sample]
  | hc x f ih =>
    simp only [serve_seq, serve_call, _root_.map_bind, ih, Common.via_bind, Common.via_call]
    rcases x with y | ⟨i, m⟩
    · simp only [logged, bind_map_left]; rfl
    · simp only [logged, below]; split
      · rename_i e; subst e; simp only [bind_map_left, update_self]
      · rename_i e; simp only [bind_map_left, update_of_ne e]
end RangeKeys.Lists
