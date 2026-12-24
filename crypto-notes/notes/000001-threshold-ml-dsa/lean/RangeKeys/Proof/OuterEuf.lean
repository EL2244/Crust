import RangeKeys.Proof.OuterBase
/-! # A vouch that no honest party made is a forgery under its identity key -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type}

abbrev Log (G : Setting) := List (Bytes × Option G.Γ.Sig)
/-- The challenger's calls, with a log of what party `i` signs under the key `sk`. -/
def logged (i : Party G) (sk : G.Γ.SK) (A : Mat) (k : Pairs G) :
    (x : Need G ⊕ Party G × Bytes) → Log G → O G (Below G x × Log G)
  | .inl y, log => (·, log) <$> real A y
  | .inr (j, m), log => if j = i then (fun s => (s, (m, s) :: log)) <$> (G.Γ.sign sk m).via hash
    else (·, log) <$> (G.Γ.sign (k j).2 m).via hash
/-- The place of party `i` in the card. -/
def Forgery.slot (f : Forgery G) (i : Party G) : Fin G.D := if e : ∃ n, f.who n = i then e.choose else 0
/-- The game of forgery under the key of party `i`, on the oracles of the protocol. -/
def eufGame (𝒜 : Adversary G) (i : Party G) : O G Prop := do
  let k₀ ← G.Γ.keygen.via hash; let a ← sample (unif (Rho × Mat)); let k ← each G.N fun _ => G.Γ.keygen.via hash
  let r ← ((𝒜 (a, update (fun j => (k j).1) i k₀.1)).serve (host a) .empty).serve (logged i k₀.2 a.2 k) []
  let m := G.str r.1.1.pk r.1.1.terms
  (· ∧ m ∉ r.2.map Prod.fst) <$> (G.Γ.verify k₀.1 m (r.1.1.vouches (r.1.1.slot i))).via hash

section
variable (sk : G.Γ.SK)
/-- `H`, for a forger. -/
def forgerH (G : Setting) (x : Bytes) : Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ : Bytes => Option G.Γ.Sig) Out := call (Sum.inl x)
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
      | g e op => show Prog.serve _ (keeps _ _ T >>= _) _ = _ <$> (keeps _ _ T >>= _); simp only [keeps]; split <;> rfl
      | coins e => show Prog.serve _ (keeps _ _ T >>= _) _ = _ <$> (keeps _ _ T >>= _); simp only [keeps]; split <;> rfl
    simp only [Common.via_bind, Common.via_call, twice_bind, this, down_bind, bind_map_left, ih, _root_.map_bind]
/-- The handler of `toEuf`. -/
def asking (i : Party G) (A : Mat) (k : Pairs G) : (x : Need G ⊕ Party G × Bytes) →
    Prog ((Bytes ⊕ Bytes) ⊕ Point G) (Two (Two (fun _ => Out) fun _ : Bytes => Option G.Γ.Sig) Point.Ans) (Below G x)
  | .inr (j, m) => if j = i then call (Sum.inl (Sum.inr m)) else (below A (fun j => (k j).2) (.inr (j, m))).via (apart (forgerH G))
  | .inl y => (real A y).via (apart (forgerH G))
theorem twice_run (i : Party G) (A : Mat) (k : Pairs G) (p : Prog _ (Below G) α) (T log) :
    twice sk (p.via (asking i A k)) T log = (fun r => ((r.1.1, r.2), r.1.2)) <$> down (p.serve (logged i sk A k) log) T := by
  induction p using Prog.induction_do generalizing T log with
  | hp a => rfl
  | hs β l f ih =>
    have : twice sk (sample l) T log = (fun b => ((b, T), log)) <$> sample l := rfl
    simp only [Common.via_bind, Common.via_sample, twice_bind, this, serve_seq, serve_sample, down_bind, down_sample,
      bind_map_left, ih, _root_.map_bind]
  | hc x f ih =>
    have : twice sk (asking i A k x) T log = (fun r => ((r.1.1, r.2), r.1.2)) <$> down (logged i sk A k x log) T := by
      rcases x with y | ⟨j, m⟩
      · simp only [asking, logged, twice_code, down_map, Functor.map_map]
      · simp only [asking, logged]; split
        · rw [down_map, down_hash, Functor.map_map, Functor.map_map]
          show (SigScheme.oracle G.Γ sk (.inr m) log >>= _) = _
          simp only [SigScheme.oracle, bind_map_left]; rfl
        · simp only [twice_code, down_map, Functor.map_map]; rfl
    simp only [Common.via_bind, Common.via_call, twice_bind, this, serve_seq, serve_call, down_bind, bind_map_left, ih, _root_.map_bind]
end
theorem euf_eq (𝒜 : Adversary G) (i : Party G) :
    G.Γ.euf World.rom.env (toEuf 𝒜 i) = (lazy Point.law (eufGame 𝒜 i) (fun _ => none) True).toReal := by
  rw [← lazy_down]
  refine congrArg (fun p : PMF Prop => (p True).toReal) ((Env.law_random ..).trans (congrArg (lazy _ · _) ?_))
  have run (k₀ : G.Γ.PK × G.Γ.SK) : (toEuf 𝒜 i k₀.1).serve (G.Γ.oracle k₀.2) [] =
      (fun r => (r.1.1, r.2)) <$> twice k₀.2 (sample (unif (Rho × Mat)) >>= fun a =>
        (each G.N fun _ => G.Γ.keygen.via hash).via (apart (forgerH G)) >>= fun k =>
          ((𝒜 (a, update (fun j => (k j).1) i k₀.1)).serve (host a) .empty).via (asking i a.2 k) >>= fun r =>
            pure (G.str r.1.pk r.1.terms, r.1.vouches (r.1.slot i))) (fun _ => none) [] := serve_map ..
  have one (k₀ : G.Γ.PK × G.Γ.SK) (T log) : twice k₀.2 (sample (unif (Rho × Mat))) T log =
      (fun b => ((b, T), log)) <$> sample (unif (Rho × Mat)) := rfl
  simp only [run, twice_bind, one, twice_code, twice_run, twice_map, eufGame, down_bind, down_hash, down_sample, down_map,
    bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc, Functor.map_map, bind_pure_comp]

/-! ## The log holds only strings that the party may sign -/
theorem leaves_and {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw _ k ih => exact fun b => ih b (h b) (h' b)
  | ask _ k ih => exact fun b => ih b (h b) (h' b)
variable (i : Party G) (sk : G.Γ.SK) (A : Mat) (k : Pairs G) (a : Rho × Mat)
theorem logged_needs (p : Step G α) (log) :
    Leaves (fun r => r.2 = log) ((p.via fun y => call (Sum.inl y)).serve (logged i sk A k) log) := by
  rw [serve_via]
  exact leaves_serve_inv (I := (· = log)) (fun x s hs => by
    rw [serve_call]; exact leaves_map _ fun _ => hs) p rfl
def Allowed (s : State G) (log : Log G) : Prop :=
  ∀ m ∈ log.map Prod.fst, (i, m) ∈ s.vouched ∨ ∀ pk terms, m ≠ G.str pk terms
theorem logged_step (x : Move G) (s : State G) (log) (h : Allowed i s log) :
    Leaves (fun r => Allowed i r.1.2 r.2) ((host a x s).serve (logged i sk A k) log) := by
  have grow : Leaves (fun r => ∀ y ∈ s.vouched, y ∈ r.1.2.vouched) ((host a x s).serve (logged i sk A k) log) :=
    leaves_serve (P := fun r : x.Reply × State G => ∀ y ∈ s.vouched, y ∈ r.2.vouched)
      (leaves_mono (host_next a s x) fun r hr => hr.elim (fun e => e ▸ fun _ => id) fun ⟨_, _, _, n⟩ => n.le.vouched) _ _
  have kept : Leaves (fun r => Allowed i s r.2) ((host a x s).serve (logged i sk A k) log) := by
    cases x with
    | hash x => simp only [host, serve_map, serve_call]; exact leaves_map _ (fun _ => h) |> fun l => leaves_bind l fun _ => id
    | commit e op =>
      simp only [host, serve_map, serve_call]; exact leaves_map _ (fun _ => h) |> fun l => leaves_bind l fun _ => id
    | ask κ l x =>
      simp only [host]; split
      · exact h
      · exact leaves_mono (logged_needs i sk A k _ log) fun r hr => hr ▸ h
    | sign j m =>
      simp only [host]; split
      · rename_i may
        simp only [serve_map, serve_call, logged]; split
        · rename_i e
          refine leaves_bind (P := fun r => Allowed i s r.2) (leaves_map _ fun σ m' hm => ?_) fun _ => id
          rcases List.mem_cons.1 hm with rfl | hm
          · exact e ▸ may.2
          · exact h m' hm
        · exact leaves_bind (P := fun r => Allowed i s r.2) (leaves_map _ fun _ => h) fun _ => id
      · exact h
  exact leaves_mono (leaves_and grow kept) fun r hr m hm => (hr.2 m hm).imp_left (hr.1 _)
theorem logged_run (p : Prog (Move G) Move.Reply α) :
    Leaves (fun r => Allowed i r.1.2 r.2) ((p.serve (host a) .empty).serve (logged i sk A k) []) := by
  rw [serve_serve_pair]
  refine leaves_bind (leaves_serve_inv (I := fun u : State G × Log G => Allowed i u.1 u.2) (fun x u hu => ?_) p
    (fun _ hm => by simp at hm)) fun _ => id
  exact leaves_bind (logged_step i sk A k a x u.1 u.2 hu) fun _ => id
/-- Without its log, the run is that of the protocol under the keys with `k₀` at party `i`. -/
theorem logged_fst (k₀ : G.Γ.PK × G.Γ.SK) (p : Prog _ (Below G) α) (log) :
    Prod.fst <$> p.serve (logged i k₀.2 A k) log = p.via (below A fun j => (update k i k₀ j).2) := by
  induction p using Prog.induction_do generalizing log with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih, Common.via_bind, Common.via_sample]
  | hc x f ih =>
    simp only [serve_seq, serve_call, _root_.map_bind, ih, Common.via_bind, Common.via_call]
    rcases x with y | ⟨j, m⟩
    · simp only [logged, bind_map_left]; rfl
    · simp only [logged, below]; split
      · rename_i e; subst e; simp only [bind_map_left, update_self]
      · rename_i e; simp only [bind_map_left, update_of_ne e]
end RangeKeys
