import Freshet.Dealing.Proof.VouchBase
/-! # A vouch that no honest party made is a forgery under its identity key

After range keys' `RangeKeys.Proof.OuterEuf`. The forger `toEuf 𝒜 i` plays the game with party `i`'s identity key as the
challenge. Its run, with its signing oracle, is the game with a log of what party `i` signs (`euf_eq`), and the log holds
only strings that `i` vouched for or that have no form of a vouch (`logged_run`). -/
noncomputable section
namespace Freshet.Dealing
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type}

abbrev Log (G : Setting) := List (Bytes × Option G.Γ.Sig)
/-- The challenger's calls, with a log of what party `i` signs under the key `sk`. -/
def logged (i : Party G) (sk : G.Γ.SK) (k : Pairs G) :
    (x : Point G ⊕ Party G × Bytes) → Log G → O G (Below G x × Log G)
  | .inl y, log => (·, log) <$> read y
  | .inr (j, m), log => if j = i then (fun s => (s, (m, s) :: log)) <$> (G.Γ.sign sk m).via hashG
    else (·, log) <$> (G.Γ.sign (k j).2 m).via hashG
/-- The place of party `i` in the card. -/
def Forgery.slot (F : Forgery G) (i : Party G) : Fin G.D := if e : ∃ n, F.who n = i then e.choose else 0
/-- The game of forgery under the key of party `i`, on the oracles of the protocol. -/
def eufGame (𝒜 : Adversary G) (i : Party G) : O G Prop := do
  let k₀ ← G.Γ.keygen.via hashG; let a ← sample (unif (Rho × Mat)); let k ← each G.N fun _ => G.Γ.keygen.via hashG
  let r ← ((𝒜 (a, update (fun j => (k j).1) i k₀.1)).serve (host a) .empty).serve (logged i k₀.2 k) []
  let m := G.str r.1.1.pk r.1.1.terms
  (· ∧ m ∉ r.2.map Prod.fst) <$> (G.Γ.verify k₀.1 m (r.1.1.vouches (r.1.1.slot i))).via hashG

section
variable (sk : G.Γ.SK)
/-- `H`, for a forger. -/
def forgerH (G : Setting) (x : Bytes) : Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ : Bytes => Option G.Γ.Sig) Out :=
  call (Sum.inl x)
/-- A forger's code, with its private table and the signing oracle. -/
def twice (p : Prog ((Bytes ⊕ Bytes) ⊕ Point G) (Two (Two (fun _ => Out) fun _ : Bytes => Option G.Γ.Sig) Point.Ans) α)
    (T : Tab (Point.Ans (G := G))) (log : Log G) : P ((α × Tab (Point.Ans (G := G))) × Log G) :=
  (p.serve (keeps Point.law) T).serve (G.Γ.oracle sk) log
theorem twice_bind (p) (f : α → Prog _ _ β) (T log) :
    twice sk (p >>= f) T log = twice sk p T log >>= fun r => twice sk (f r.1.1) r.1.2 r.2 := by
  simp only [twice, serve_seq]
theorem twice_map (p) (f : α → β) (T log) :
    twice sk (f <$> p) T log = (fun r => ((f r.1.1, r.1.2), r.2)) <$> twice sk p T log := by
  simp only [twice, serve_map]
theorem twice_code (o : O G α) (T log) : twice sk (o.via (apart (forgerH G))) T log = (·, log) <$> down o T := by
  induction o using Prog.induction_do generalizing T with
  | hp a => rfl
  | hs β l k ih =>
    have : twice sk (sample l) T log = (fun b => ((b, T), log)) <$> sample l := rfl
    simp only [Common.via_bind, Common.via_sample, twice_bind, this, down_bind, down_sample, bind_map_left, ih, _root_.map_bind]
  | hc x k ih =>
    have : twice sk (apart (forgerH G) x) T log = (·, log) <$> down (call x) T := by
      cases x with
      | h x => rfl
      | _ => show Prog.serve _ (keeps _ _ T >>= _) _ = _ <$> (keeps _ _ T >>= _); simp only [keeps]; split <;> rfl
    simp only [Common.via_bind, Common.via_call, twice_bind, this, down_bind, bind_map_left, ih, _root_.map_bind]
/-- The handler of `toEuf`. -/
def asking (i : Party G) (k : Pairs G) : (x : Point G ⊕ Party G × Bytes) →
    Prog ((Bytes ⊕ Bytes) ⊕ Point G) (Two (Two (fun _ => Out) fun _ : Bytes => Option G.Γ.Sig) Point.Ans) (Below G x)
  | .inr (j, m) => if j = i then call (Sum.inl (Sum.inr m))
    else (below (fun j => (k j).2) (.inr (j, m))).via (apart (forgerH G))
  | .inl y => (read y).via (apart (forgerH G))
theorem twice_run (i : Party G) (k : Pairs G) (p : Prog _ (Below G) α) (T log) :
    twice sk (p.via (asking i k)) T log = (fun r => ((r.1.1, r.2), r.1.2)) <$> down (p.serve (logged i sk k) log) T := by
  induction p using Prog.induction_do generalizing T log with
  | hp a => rfl
  | hs β l f ih =>
    have : twice sk (sample l) T log = (fun b => ((b, T), log)) <$> sample l := rfl
    simp only [Common.via_bind, Common.via_sample, twice_bind, this, serve_seq, serve_sample, down_bind, down_sample,
      bind_map_left, ih, _root_.map_bind]
  | hc x f ih =>
    have : twice sk (asking i k x) T log = (fun r => ((r.1.1, r.2), r.1.2)) <$> down (logged i sk k x log) T := by
      rcases x with y | ⟨j, m⟩
      · simp only [asking, logged, twice_code, down_map, Functor.map_map]
      · simp only [asking, logged]; split
        · rw [down_map, down_hash, Functor.map_map, Functor.map_map]
          show (SigScheme.oracle G.Γ sk (.inr m) log >>= _) = _
          simp only [SigScheme.oracle, bind_map_left]; rfl
        · simp only [twice_code, down_map, Functor.map_map]; rfl
    simp only [Common.via_bind, Common.via_call, twice_bind, this, serve_seq, serve_call, down_bind, bind_map_left, ih,
      _root_.map_bind]
end
theorem euf_eq (𝒜 : Adversary G) (i : Party G) :
    G.Γ.euf World.rom.env (toEuf 𝒜 i) = (lazy Point.law (eufGame 𝒜 i) (fun _ => none) True).toReal := by
  rw [← lazy_down]
  refine congrArg (fun p : PMF Prop => (p True).toReal) ((Env.law_random ..).trans (congrArg (lazy _ · _) ?_))
  have run (k₀ : G.Γ.PK × G.Γ.SK) : (toEuf 𝒜 i k₀.1).serve (G.Γ.oracle k₀.2) [] =
      (fun r => (r.1.1, r.2)) <$> twice k₀.2 (sample (unif (Rho × Mat)) >>= fun a =>
        (each G.N fun _ => G.Γ.keygen.via hashG).via (apart (forgerH G)) >>= fun k =>
          ((𝒜 (a, update (fun j => (k j).1) i k₀.1)).serve (host a) .empty).via (asking i k) >>= fun r =>
            pure (G.str r.1.pk r.1.terms, r.1.vouches (r.1.slot i))) (fun _ => none) [] := serve_map ..
  have one (k₀ : G.Γ.PK × G.Γ.SK) (T log) : twice k₀.2 (sample (unif (Rho × Mat))) T log =
      (fun b => ((b, T), log)) <$> sample (unif (Rho × Mat)) := rfl
  simp only [run, twice_bind, one, twice_code, twice_run, twice_map, eufGame, down_bind, down_hash, down_sample, down_map,
    bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc, Functor.map_map, bind_pure_comp]
end Freshet.Dealing
