import Nunatak.Engine.Proof.Wire.Mac
import Nunatak.Engine.Proof.Wire.Eager
import Nunatak.Engine.Proof.Glue
/-! # The byte game over hooks that follow one another -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Function Common Nunatak.Protocol
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {W : World} {F : Field₂} {M : EtaMac} {L : ℕ} {Q Q₁ Q' τ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R' : Q' → Type}

section Host
variable {σ₁ σ₂ : Type} {h₁ : Hook F M W Q₁ R₁ σ₁} {h₂ : Hook F M W Q R σ₂} {K : (x : Q₁) → τ → Prog Q R (R₁ x × τ)}
  {abs : σ₂ → σ₁ × τ} {hash₁ : (y : Hash) → Prog Q₁ R₁ y.Reply} {hash : (y : Hash) → Prog Q R y.Reply} (C : Code F M L)
theorem serve_then {α β : Type} {p : Prog Q₁ R₁ α} {p' : Prog Q R α} {t : τ} (e : p.serve K t = (·, t) <$> p')
    (f : α → Prog Q₁ R₁ β) : (p >>= f).serve K t = p' >>= fun a => (f a).serve K t := by rw [serve_seq, e, bind_map_left]
variable (hh : ∀ y t, (hash₁ y).serve K t = (·, t) <$> hash y)
include hh
theorem wrap_serve {pad₁ pad} (hp : ∀ nm i j t, (pad₁ nm i j).serve K t = (·, t) <$> pad nm i j) (k v b t) :
    (wrap C hash₁ k pad₁ v b).serve K t = (·, t) <$> wrap C hash k pad v b := by
  unfold wrap; dsimp only
  rw [serve_then (hh _ _), map_bind]; congr 1; funext nm
  rw [serve_then (hh _ _), map_bind]; congr 1; funext x
  rw [serve_then (hp ..), map_bind]; rfl
theorem unwrap_serve {pad₁ pad} (hp : ∀ nm i j t, (pad₁ nm i j).serve K t = (·, t) <$> pad nm i j) (k v x t) :
    (unwrap C hash₁ k pad₁ v x).serve K t = (·, t) <$> unwrap C hash k pad v x := by
  unfold unwrap; split
  swap; · rfl
  dsimp only
  rw [serve_then (hh _ _), map_bind]; congr 1; funext nm
  rw [serve_then (hp ..), map_bind]; congr 1; funext x
  rw [serve_then (hh _ _), map_bind]; rfl
variable {pad₁ : Party → Sid → Signer → Fin 1025 → Prog Q₁ R₁ (Fin L → Fin 256)}
  {pad : Party → Sid → Signer → Fin 1025 → Prog Q R (Fin L → Fin 256)}
  (hp : ∀ p nm i j t, (pad₁ p nm i j).serve K t = (·, t) <$> pad p nm i j) (S : Follows h₁ h₂ K abs)
include hp S
theorem answer_serve (i y) (z : RState F M) (s : σ₂) :
    (answer C h₁ hash₁ pad₁ i y (z, (abs s).1)).serve K (abs s).2 = up2 abs <$> answer C h₂ hash pad i y (z, s) := by
  unfold answer; dsimp only
  split
  swap; · rfl
  rw [serve_seq, S.src, bind_map_left, map_bind]; congr 1; funext r
  simp only [up]
  rw [serve_then (wrap_serve C hh (hp _) ..), map_bind]; rfl
omit hh hp S in
/-- A result of the second host as one of the first and the host below it. -/
def up3 (abs : σ₂ → σ₁ × τ) {α β γ : Type} (r : α × (β × σ₂) × γ) : (α × (β × σ₁) × γ) × τ :=
  ((r.1, (r.2.1.1, (abs r.2.1.2).1), r.2.2), (abs r.2.1.2).2)
theorem host_serve (A : Mat) (c : Corruption) (piece : Party → ModPair) (x) (z : RState F M) (s : σ₂) (f : Prop) :
    (host C h₁ hash₁ pad₁ A c piece x ((z, (abs s).1), f)).serve K (abs s).2 =
      up3 abs <$> host C h₂ hash pad A c piece x ((z, s), f) := by
  have an : ∀ i (f : Prop) (r : Option (Option (Body F) × Bool) × RState F M × σ₂),
      ((fun r => (r.1, (r.2, f))) <$> answer C h₁ hash₁ pad₁ i r.1 (r.2.1, (abs r.2.2).1)).serve K (abs r.2.2).2 =
        up3 abs <$> (fun r => (r.1, (r.2, f))) <$> answer C h₂ hash pad i r.1 r.2 := fun i f r => by
    rw [serve_map, answer_serve C hh hp S, Functor.map_map, Functor.map_map]; rfl
  rcases x with y | y | ⟨y, hy⟩ | ⟨i, x, mac⟩ | ⟨i, x⟩
  · simp only [host]; rw [serve_map, S.step, Functor.map_map, Functor.map_map]; rfl
  · simp only [host, S.hiddenKeys]; rw [serve_then (hh _ _), map_bind]; rfl
  · simp only [host]; rw [serve_map, S.step, Functor.map_map, Functor.map_map]; rfl
  · simp only [host]; rw [serve_seq, S.step, bind_map_left, map_bind]; congr 1; funext r; exact an i f r
  simp only [host]
  split
  swap; · rfl
  split
  swap; · rfl
  rw [serve_seq, S.src, bind_map_left, map_bind]; congr 1; funext r
  simp only [up]
  rw [serve_then (unwrap_serve C hh (hp _) ..), map_bind]; congr 1; funext o
  cases o
  · rfl
  · dsimp only
    rw [serve_seq, S.takeBody, bind_map_left, map_bind]; congr 1; funext r; exact an i _ r
end Host

section Play
variable [EarlyRule] (c : Corruption) (C : Code F M L) (Fw : PairKey → Sid → Record F M L)
/-- A hook for each public key, pieces and named keys. -/
abbrev Hooks (W : World) (F : Field₂) (M : EtaMac) (Q : Type) (R : Q → Type) :=
  Rho × Mat → Pair → (Party → ModPair) → (Party → PairKey) → Hook F M W Q R (RandState F M)
/-- The byte game over a family of hooks. -/
def playOn (hk : Hooks W F M Q R) (lift : (y : W.Q ⊕ Call F M) → Prog Q R (Two W.R (Call.Reply F M) y))
    (hash : (y : Hash) → Prog Q R y.Reply) (pad : Party → Sid → Signer → Fin 1025 → Prog Q R (Fin L → Fin 256))
    (strong : Bool) (B : Forger F M W) : Prog Q R Prop := do
  let a ← W.matrix.via fun y => lift (.inl y); let s ← sample Stock.key
  let (named, keys, x) ← (B.first (a, image a.2 s)).via fun y => lift (.inl y)
  let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ Finset.univ.erase c.party, named p)
  let pads (p : Party) (name : Sid) (i : Signer) (j : Fin 1025) : Prog Q R (Fin L → Fin 256) :=
    if hiddenKey c p then pad p name i j else pure ((Fw (keys p) name).2 i j)
  let ((m, σ), ((z, st), f)) ← (B.rest x).serve (host C (hk a s piece keys) hash pads a.2 c piece)
    ((RState.init F M, RandState.init), False)
  let ok ← (accepts W.hash 55 (.of a (image a.2 s)) m σ).via fun y => lift (.inl y)
  pure ((ok ∧ if strong then (m, some σ) ∉ st.proto.log else m ∉ st.proto.log.map Prod.fst) ∨ Bad z ∨ f)
theorem play_eq (lift hash seed pad strong) (B : Forger F M W) : play (Q := Q) (R := R) W c C Fw lift hash seed pad strong B =
    playOn c C Fw (hook W c Fw lift seed) lift hash pad strong B := rfl
omit [EarlyRule] in
theorem via_still {Z α : Type} {V : Z → Type} {K : (x : Q₁) → τ → Prog Q R (R₁ x × τ)} {l₁ : (y : Z) → Prog Q₁ R₁ (V y)}
    {l : (y : Z) → Prog Q R (V y)} (hl : ∀ y t, (l₁ y).serve K t = (·, t) <$> l y) (p : Prog Z V α) (t : τ) :
    (p.via l₁).serve K t = (·, t) <$> p.via l := by rw [serve_via, ← serve_still]; simp only [hl]
theorem playOn_serve {hk₁ : Hooks W F M Q₁ R₁} {hk : Hooks W F M Q R} {K : (x : Q₁) → τ → Prog Q R (R₁ x × τ)}
    (ab : RandState F M → τ) (S : ∀ a s piece keys, Follows (hk₁ a s piece keys) (hk a s piece keys) K fun st => (st, ab st))
    {lift₁ lift hash₁ hash pad₁ pad} (hl : ∀ y t, (lift₁ y).serve K t = (·, t) <$> lift y)
    (hh : ∀ y t, (hash₁ y).serve K t = (·, t) <$> hash y) (hp : ∀ p nm i j t, (pad₁ p nm i j).serve K t = (·, t) <$> pad p nm i j)
    (strong : Bool) (B : Forger F M W) :
    Prod.fst <$> (playOn c C Fw hk₁ lift₁ hash₁ pad₁ strong B).serve K (ab RandState.init) =
      playOn c C Fw hk lift hash pad strong B := by
  have hl' : ∀ (y : W.Q) t, (lift₁ (.inl y)).serve K t = (·, t) <$> lift (.inl y) := fun y t => hl _ t
  unfold playOn
  rw [serve_then (via_still hl' _ _), map_bind]; congr 1; funext a
  rw [serve_then (serve_sample ..), map_bind]; congr 1; funext s
  rw [serve_then (via_still hl' _ _), map_bind]; congr 1; funext ⟨named, keys, x⟩
  dsimp only
  generalize update named c.party _ = piece
  have e := serve_abs (fun t : U F M × Prop => (t, ab t.1.2))
    (h := host C (hk a s piece keys) hash (fun p name i j => if hiddenKey c p then pad p name i j else pure ((Fw (keys p) name).2 i j))
      a.2 c piece)
    (h' := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (host C (hk₁ a s piece keys) hash₁
      (fun p name i j => if hiddenKey c p then pad₁ p name i j else pure ((Fw (keys p) name).2 i j)) a.2 c piece x u.1).serve K u.2)
    (fun x ⟨⟨z, st⟩, f⟩ => by
      rw [host_serve C hh (pad := fun p name i j => if hiddenKey c p then pad p name i j else pure ((Fw (keys p) name).2 i j))
        (fun p nm i j t => by split; exacts [hp .., rfl]) (S a s piece keys) a.2 c piece x z st f,
        Functor.map_map]; rfl) (B.rest x) ((RState.init F M, RandState.init), False)
  rw [serve_seq, serve_serve_pair, ← e, Functor.map_map, bind_map_left, map_bind]; congr 1; funext ⟨⟨m, σ⟩, ⟨z, st⟩, f⟩
  dsimp only
  rw [serve_then (via_still hl' _ _), map_bind]; rfl
omit [EarlyRule] in
theorem via_eq_serve {α : Type} (G : (x : Q₁) → Prog Q R (R₁ x)) (p : Prog Q₁ R₁ α) :
    p.via G = Prod.fst <$> p.serve (fun x (t : Unit) => (·, t) <$> G x) () := by rw [serve_still, Functor.map_map]; simp
/-- The hook of the byte game under a host with no state. -/
theorem hook_via (G : (x : Q₁) → Prog Q R (R₁ x)) (lift seed) (a s piece keys) :
    Follows (hook W c Fw lift seed a s piece keys) (hook W c Fw (fun y => (lift y).via G) (fun p s => (seed p s).via G) a s piece keys)
      (fun x (t : Unit) => (·, t) <$> G x) fun st => (st, ()) where
  ora y st := by simp only [hook, serve_map, serve_still, Functor.map_map, up]
  hiddenKeys _ := rfl
  src p rq sd st := by
    simp only [hook]; split
    · simp only [serve_map, serve_still, Functor.map_map, up]
    · rfl
  sign x st := by simp only [hook, serve_map, serve_still, Functor.map_map, up, via_via]
  settle _ _ _ _ _ := rfl
theorem play_via (G : (x : Q₁) → Prog Q R (R₁ x)) (lift hash seed pad strong) (B : Forger F M W) :
    (play W c C Fw lift hash seed pad strong B).via G = play W c C Fw (fun y => (lift y).via G) (fun y => (hash y).via G)
      (fun p s => (seed p s).via G) (fun p nm i j => (pad p nm i j).via G) strong B := by
  rw [via_eq_serve, play_eq, play_eq]
  exact playOn_serve c C Fw (fun _ => ()) (hook_via c Fw G lift seed) (fun _ _ => serve_still ..) (fun _ _ => serve_still ..)
    (fun _ _ _ _ _ => serve_still ..) strong B
/-- The hook with random seeds, with its calls made by `lift`. -/
def randomOn (lift : (y : W.Q ⊕ Call F M) → Prog Q R (Two W.R (Call.Reply F M) y)) : Hooks W F M Q R := fun a s piece keys =>
  let h := Hook.random W c a s piece (seeds Fw) keys
  { ora := fun y st => (h.ora y st).via lift, hiddenKeys := h.hiddenKeys, src := fun p o sd st => (h.src p o sd st).via lift,
    sign := fun x st => (h.sign x st).via lift, settle := fun sP rq sd z st => (h.settle sP rq sd z st).via lift }
theorem random_follows (lift : (y : W.Q ⊕ Call F M) → Prog Q R (Two W.R (Call.Reply F M) y)) (a s piece keys) :
    Follows (Hook.random W c a s piece (seeds Fw) keys) (randomOn c Fw lift a s piece keys)
      (fun x (t : Unit) => (·, t) <$> lift x) fun st => (st, ()) :=
  ⟨fun _ _ => serve_still .., fun _ => rfl, fun _ _ _ _ => serve_still .., fun _ _ => serve_still .., fun _ _ _ _ _ => rfl⟩
theorem randomOn_lifts (a s piece keys) : Lifts c Fw a s piece keys (randomOn (W := W) c Fw (lift₂ (L := L)) a s piece keys) where
  engine x u := by
    rw [eng₂, via_eq_serve, (random_follows c Fw lift₂ a s piece keys).step a.2 c piece x u.1 u.2, Functor.map_map]; simp [up2]
  take z i r b st := by
    rw [via_eq_serve, (random_follows c Fw lift₂ a s piece keys).takeBody, Functor.map_map]; simp [up2]
  src _ _ _ _ := rfl
  hidden _ := rfl
theorem randomOn_via (G : (x : Q₁) → Prog Q R (R₁ x)) (lift) (a s piece keys) :
    Follows (randomOn (W := W) c Fw lift a s piece keys) (randomOn c Fw (fun y => (lift y).via G) a s piece keys)
      (fun x (t : Unit) => (·, t) <$> G x) fun st => (st, ()) where
  ora y st := by simp only [randomOn, serve_still, via_via]; rfl
  hiddenKeys _ := rfl
  src p rq sd st := by simp only [randomOn, serve_still, via_via]; rfl
  sign x st := by simp only [randomOn, serve_still, via_via]; rfl
  settle _ _ _ _ _ := rfl
/-- The hook that calls a random oracle for each hidden seed is the hook that draws it at its first read. -/
theorem hook_table (lift : (y : W.Q ⊕ Call F M) → Prog Q R (Two W.R (Call.Reply F M) y)) (a s piece keys) :
    Follows (hook W c Fw (fun y => (lift y).via fun q => call (R := Two R fun _ : Party × Sid => Seed F M) (Sum.inl q))
        (fun p sd => call (R := Two R fun _ : Party × Sid => Seed F M) (Sum.inr (p, sd))) a s piece keys)
      (randomOn c Fw lift a s piece keys) (keeps fun _ => unif (Seed F M)) fun st => (st, st.seeds) := by
  have hl : ∀ {α : Type} (p : Prog Q R α) T, (p.via fun q => call (R := Two R fun _ : Party × Sid => Seed F M) (Sum.inl q)).serve
      (keeps fun _ => unif (Seed F M)) T = (·, T) <$> p := fun p T => by
    rw [via_still (l := call) (fun y t => serve_call ..), via_self]
  refine ⟨fun y st => ?_, fun _ => rfl, fun p rq sd st => ?_, fun x st => ?_, fun _ _ _ _ _ => rfl⟩
  · simp only [hook, randomOn, Hook.random, serve_map, hl, via_map, via_call, Functor.map_map, up]
  · simp only [hook, randomOn, Hook.random]
    split
    swap; · rfl
    simp only [serve_map, serve_call, keeps]
    rcases e : st.seeds (p, sd) with _ | v
    · cases rq <;>
        simp only [via_bind, via_map, via_sample, via_pure, bind_map_left, Functor.map_map, bind_pure_comp, up, note] <;>
        congr 1 <;> funext v
      · congr; exact Subsingleton.elim _ _
      · split <;> congr <;> exact Subsingleton.elim _ _
    · have : update st.seeds (p, sd) (some v) = st.seeds := by rw [← e, update_eq_self]
      cases rq <;> simp only [pure_bind, via_pure, map_pure, up, note, this]
      split <;> rfl
  · simp only [hook, randomOn, Hook.random, serve_map, ← via_via, hl, via_map, Functor.map_map, up]
    simp only [via_via, via_call]
end Play
end Nunatak.Engine.Wire
