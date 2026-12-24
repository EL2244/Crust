import RangeKeys.Proof.HashedPlan
import RangeKeys.Proof.OuterFixed
/-! # With digests as names: the game of forgery under one identity key, on the oracles of the protocol -/
noncomputable section
namespace RangeKeys.Hashed
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
open scoped ENNReal
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {Q α β : Type} {R : Q → Type}

instance countablePoint (z : Point B X) : Countable z.Ans := by
  rcases z with z | z
  · cases z <;> (dsimp only [Point.Ans, Two, Full.Point.Ans]; infer_instance)
  · dsimp only [Point.Ans, Two]; infer_instance
abbrev Table (B : Book G) (X : Full.Dealing G) := Tab (Point.Ans (B := B) (X := X))
/-- Calls of `H` go to `h`, and the other points are private. -/
def aloof (h : Bytes → Q) (m : ∀ x, R (h x) → Out) : (z : Point B X) → Prog (Q ⊕ Point B X) (Two R Point.Ans) z.Ans
  | .inl (.h x) => .ask (.inl (h x)) fun v => .ret (m x v)
  | z => call (Sum.inr z)
/-- Code of the game, with `H` below and a table for the other points. -/
def sink (o : Code B X α) (T : Table B X) : P (α × Table B X) := (o.via (aloof id fun _ => id)).serve (keeps Point.law) T
theorem sink_bind (o : Code B X α) (f : α → Code B X β) (T) : sink (o >>= f) T = sink o T >>= fun r => sink (f r.1) r.2 := by
  simp only [sink, Common.via_bind, serve_seq]
theorem sink_map (o : Code B X α) (f : α → β) (T) : sink (f <$> o) T = (fun r => (f r.1, r.2)) <$> sink o T := by
  simp only [sink, Common.via_map, serve_map]
theorem sink_sample (p : PMF α) (T) : sink (sample p : Code B X α) T = (·, T) <$> sample p := rfl
theorem sink_hash (p : P α) (T) : sink (onH p : Code B X α) T = (·, T) <$> p := by
  unfold onH
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [Common.via_bind, Common.via_sample, sink_bind, sink_sample, bind_map_left, ih, _root_.map_bind]
  | hc x k ih =>
    have : sink (call (Sum.inl (Full.Point.h x)) : Code B X Out) T = (·, T) <$> call x := rfl
    simp only [Common.via_bind, Common.via_call, sink_bind, this, bind_map_left, ih, _root_.map_bind]
def place : Point B X → Bytes ⊕ Point B X | .inl (.h x) => .inl x | z => .inr z
def placed : (z : Point B X) → Two (fun _ => Out) Point.Ans (place z) → z.Ans
  | .inl (.h _), v | .inl (.g ..), v | .inl (.draw ..), v | .inl (.seed _), v | .inl (.coef _), v | .inl (.mask ..), v
  | .inr _, v => v
theorem lazy_sink (o : Code B X α) :
    lazy (fun _ => unif Out) (Prod.fst <$> sink o fun _ => none) (fun _ => none) = lazy Point.law o fun _ => none := by
  rw [sink, moved, ← lazy_renamed (e := place) (m := placed)
    (ν' := fun | .inl _ => unif Out | .inr z => Point.law z) (T' := fun _ => none) ?_ ?_ o (fun _ => none) fun _ => rfl]
  · have : o.via (aloof id fun _ => id) = renamed place placed o := by
      rw [renamed, show (fun z (_ : Unit) => (fun v => (placed z v, ())) <$> call (place z)) =
        fun z s => (·, s) <$> aloof (B := B) (X := X) id (fun _ => id) z from funext fun z => by
          rcases z with z | z
          · cases z <;> rfl
          · rfl, serve_still]
      simp only [Functor.map_map, id_map']
    rw [this]; congr 1 <;> (funext c; rcases c with c | c <;> rfl)
  · intro x y h
    rcases x with x | x <;> rcases y with y | y
    · cases x <;> cases y <;> simp_all [place]
    · cases x <;> simp_all [place]
    · cases y <;> simp_all [place]
    · simp_all [place]
  · intro z
    rcases z with z | z
    · cases z <;> exact PMF.map_id _
    · exact PMF.map_id _

abbrev Log (G : Setting) := List (Bytes × Option G.Γ.Sig)
abbrev Ring (B : Book G) := Fin B.n → G.Γ.PK × G.Γ.SK
/-- The challenger's calls, with a log of what identity `j` signs under the key `sk`. -/
def logged (j : Fin B.n) (sk : G.Γ.SK) (k : Ring B) :
    (x : Point B X ⊕ Fin B.n × Bytes) → Log G → Code B X (Below B X x × Log G)
  | .inl z, log => (·, log) <$> call z
  | .inr (i, m), log => if i = j then (fun s => (s, (m, s) :: log)) <$> onH (G.Γ.sign sk m)
    else (·, log) <$> onH (G.Γ.sign (k i).2 m)
/-- The place of identity `j` in the card. -/
def Forgery.slot (f : Forgery B) (j : Fin B.n) : Fin G.D := if e : ∃ i, f.L.1 (f.who i) = some j then e.choose else 0
def lidOf (f : Forgery B) : Code B X Dig := call (Sum.inr (Name.list (.inl f.L)))
/-- The game of forgery under the key of identity `j`. -/
def eufGame (𝒜 : Adversary B X) (j : Fin B.n) : Code B X Prop := do
  let k₀ ← onH G.Γ.keygen; let a ← sample (unif (Rho × Mat)); let k ← each B.n fun _ => onH G.Γ.keygen
  let r ← ((𝒜 (a, update (fun i => (k i).1) j k₀.1)).serve (host a) .empty).serve (logged j k₀.2 k) []
  let d ← lidOf r.1.1
  let m := B.str d r.1.1.pk r.1.1.terms
  (· ∧ m ∉ r.2.map Prod.fst) <$> onH (G.Γ.verify k₀.1 m (r.1.1.vouches (r.1.1.slot j)))

section
variable (sk : G.Γ.SK)
abbrev Forging (B : Book G) (X : Full.Dealing G) :=
  Prog ((Bytes ⊕ Bytes) ⊕ Point B X) (Two (Two (fun _ => Out) fun _ : Bytes => Option G.Γ.Sig) Point.Ans)
def forging : (z : Point B X) → Forging B X z.Ans := aloof Sum.inl fun _ => id
/-- A forger's code, with its private table and the signing oracle. -/
def twice (p : Forging B X α) (T : Table B X) (log : Log G) : P ((α × Table B X) × Log G) :=
  (p.serve (keeps Point.law) T).serve (G.Γ.oracle sk) log
theorem twice_bind (p) (f : α → Forging B X β) (T log) :
    twice sk (p >>= f) T log = twice sk p T log >>= fun r => twice sk (f r.1.1) r.1.2 r.2 := by
  simp only [twice, serve_seq]
theorem twice_map (p : Forging B X α) (f : α → β) (T log) :
    twice sk (f <$> p) T log = (fun r => ((f r.1.1, r.1.2), r.2)) <$> twice sk p T log := by
  simp only [twice, serve_map]
theorem twice_point (z : Point B X) (T log) : twice sk (forging z) T log = (·, log) <$> sink (call z) T := by
  rcases z with z | z
  · cases z with
    | h x => rfl
    | _ => show Prog.serve _ (keeps _ _ T >>= _) _ = _ <$> (keeps _ _ T >>= _); simp only [keeps]; split <;> rfl
  · show Prog.serve _ (keeps _ _ T >>= _) _ = _ <$> (keeps _ _ T >>= _); simp only [keeps]; split <;> rfl
theorem twice_code (o : Code B X α) (T log) : twice sk (o.via forging) T log = (·, log) <$> sink o T := by
  induction o using Prog.induction_do generalizing T with
  | hp a => rfl
  | hs β l k ih =>
    have : twice sk (sample l : Forging B X β) T log = (fun b => ((b, T), log)) <$> sample l := rfl
    simp only [Common.via_bind, Common.via_sample, twice_bind, this, sink_bind, sink_sample, bind_map_left, ih, _root_.map_bind]
  | hc x k ih =>
    simp only [Common.via_bind, Common.via_call, twice_bind, twice_point, sink_bind, bind_map_left, ih, _root_.map_bind]
/-- The handler of `toEuf`. -/
def asking (j : Fin B.n) (k : Ring B) : (x : Point B X ⊕ Fin B.n × Bytes) → Forging B X (Below B X x)
  | .inr (i, m) => if i = j then call (Sum.inl (Sum.inr m)) else (onH (G.Γ.sign (k i).2 m)).via forging
  | .inl z => forging z
theorem twice_run (j : Fin B.n) (k : Ring B) (p : Upper B X α) (T log) :
    twice sk (p.via (asking j k)) T log = (fun r => ((r.1.1, r.2), r.1.2)) <$> sink (p.serve (logged j sk k) log) T := by
  induction p using Prog.induction_do generalizing T log with
  | hp a => rfl
  | hs β l f ih =>
    have : twice sk (sample l : Forging B X β) T log = (fun b => ((b, T), log)) <$> sample l := rfl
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
theorem toEuf_eq (𝒜 : Adversary B X) (j : Fin B.n) (pk) : toEuf 𝒜 j pk = aside Point.law
    (sample (unif (Rho × Mat)) >>= fun a => (each B.n fun _ => onH G.Γ.keygen).via forging >>= fun k =>
      ((𝒜 (a, update (fun i => (k i).1) j pk)).serve (host a) .empty).via (asking j k) >>= fun r =>
        (lidOf r.1).via forging >>= fun d => pure (B.str d r.1.pk r.1.terms, r.1.vouches (r.1.slot j))) := by
  have same {r : (z : Point B X) → Forging B X z.Ans} (h1 : ∀ z, r (.inl z) = forging (.inl z)) (h2 : ∀ z, r (.inr z) = forging (.inr z)) :
      r = forging := funext fun z => by rcases z with z | z; exacts [h1 z, h2 z]
  unfold toEuf
  refine congrArg (aside _) (congrArg (Prog.bind _) (funext fun a => ?_))
  refine congr (congrArg Prog.bind (congrArg (Prog.via · _) (same (fun z => by cases z <;> rfl) fun _ => rfl))) (funext fun k => ?_)
  refine congrArg (Prog.bind · _) (congrArg (Prog.via · _) (funext fun x => ?_))
  rcases x with (z | z) | ⟨i, m⟩
  · cases z <;> rfl
  · rfl
  · exact congrArg (fun r => if i = j then _ else Prog.via r _) (same (fun z => by cases z <;> rfl) fun _ => rfl)
theorem euf_eq (𝒜 : Adversary B X) (j : Fin B.n) :
    G.Γ.euf World.rom.env (toEuf 𝒜 j) = (lazy Point.law (eufGame 𝒜 j) (fun _ => none) True).toReal := by
  rw [← lazy_sink]
  refine congrArg (fun p : PMF Prop => (p True).toReal) ((Env.law_random ..).trans (congrArg (lazy _ · _) ?_))
  have run (k₀ : G.Γ.PK × G.Γ.SK) : (toEuf 𝒜 j k₀.1).serve (G.Γ.oracle k₀.2) [] =
      (fun r => (r.1.1, r.2)) <$> twice k₀.2 (sample (unif (Rho × Mat)) >>= fun a =>
        (each B.n fun _ => onH G.Γ.keygen).via forging >>= fun k =>
          ((𝒜 (a, update (fun i => (k i).1) j k₀.1)).serve (host a) .empty).via (asking j k) >>= fun r =>
            (lidOf r.1).via forging >>= fun d => pure (B.str d r.1.pk r.1.terms, r.1.vouches (r.1.slot j))) (fun _ => none) [] := by
    rw [toEuf_eq]; exact serve_map ..
  have one (k₀ : G.Γ.PK × G.Γ.SK) (T log) : twice k₀.2 (sample (unif (Rho × Mat)) : Forging B X _) T log =
      (fun b => ((b, T), log)) <$> sample (unif (Rho × Mat)) := rfl
  simp only [run, twice_bind, one, twice_code, twice_run, twice_map, eufGame, sink_bind, sink_hash, sink_sample, sink_map,
    bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc, Functor.map_map, bind_pure_comp]
/-- Without its log, the run is that of the protocol under the keys with `k₀` at identity `j`. -/
theorem logged_fst (j : Fin B.n) (k : Ring B) (k₀ : G.Γ.PK × G.Γ.SK) (p : Upper B X α) (log) :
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
end RangeKeys.Hashed
