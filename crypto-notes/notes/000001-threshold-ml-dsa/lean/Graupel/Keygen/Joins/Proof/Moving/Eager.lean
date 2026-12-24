import Graupel.Keygen.Joins.Proof.Moving.Plan
import Graupel.Keygen.Joins.Proof.OneKey.Back
/-! # Resharing under one ML-KEM key: the game with all keys drawn first -/
noncomputable section
namespace Graupel.Reshare.Joins.Moving
open Classical Finset Function Common Common.Threshold Common.Channels Graupel.Keygen Graupel.Keygen.Joins
open Links.Joins.OneKey (Sender Exchanged Drawn Kept offering joint hosting under_answer under_last relabeled)
open MoulinUnaided.KeyChain (publicSide)
open AfterKeygen (Rings)
open IdealKeygen (fill)
open Strong
variable {E : Evaluator} {L : Line} {kem : Kem} {α β : Type} {C : Finset (Seat L)} {R : ℕ}
  {J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)} {σ : Slots} [AddCommGroup Key] {party : Fin σ.U → Fin (L.n 0)}
  {G : Key → MoulinUnaided.Written.Input (Links.OnKem.format J) (capsule kem) → Key} {F : Prims E L kem.CT} {c : Count}
  {win : Win E L (shown C J party G) α} {out : α → α}

/-! ## Two general steps -/
section
variable {Q Q₁ Q₂ Q₃ Q₄ τ τ' γ : Type} {RQ : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type} {R₄ : Q₄ → Type}
omit [AddCommGroup Key] in
theorem fixing {hw : (y : Q) → τ → Prog Q₁ R₁ (RQ y × τ)} {up : (y : Q₁) → Prog Q₂ R₂ (R₁ y)} {hh : (y : Q₂) → τ' → Prog Q₃ R₃ (R₂ y × τ')}
    {fx : (y : Q) → Prog Q₄ R₄ (RQ y)} {k : (y : Q₄) → τ → Prog Q₃ R₃ (R₄ y × τ)} {s : τ'}
    (e : ∀ y t, ((hw y t).via up).serve hh s = (·, s) <$> (fx y).serve k t) (p : Prog Q RQ γ) (t : τ) :
    ((p.serve hw t).via up).serve hh s = (·, s) <$> (p.via fx).serve k t := by
  induction p using Prog.induction_do generalizing t with
  | hp a => rfl
  | hs δ l f ih => simp only [serve_seq, serve_sample, via_bind, via_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih => simp only [serve_seq, serve_call, via_bind, via_call, e, bind_map_left, _root_.map_bind, ih]
omit [AddCommGroup Key] in
/-- A draw that each answer allows to come first may come before the run. -/
theorem serve_late {h : (x : Q) → τ → Prog Q₁ R₁ (RQ x × τ)} {h' : (x : Q) → τ' → Prog Q₁ R₁ (RQ x × τ')} {rd : τ → Prog Q₁ R₁ τ'}
    (e : ∀ x s (κ : RQ x × τ' → Prog Q₁ R₁ β), (h x s >>= fun r => rd r.2 >>= fun g => κ (r.1, g)).Same (rd s >>= fun g => h' x g >>= κ))
    (φ : γ × τ' → Prog Q₁ R₁ β) (p : Prog Q RQ γ) (s : τ) :
    (p.serve h s >>= fun r => rd r.2 >>= fun g => φ (r.1, g)).Same (rd s >>= fun g => p.serve h' g >>= φ) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => exact .refl _
  | hs δ l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    exact (Prog.Same.right _ fun b => ih b s).trans (.sample_comm _ _ _)
  | hc x f ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    exact (Prog.Same.right (h x s) fun r => ih r.1 r.2).trans (e x s fun r => (f r.1).serve h' r.2 >>= φ)
end

/-! ## The games on drawn keys -/
variable (C J party G F c win out) in
abbrev mover := moving (kem := shown C J party G) F C J.late c win out
variable (J kem σ) in
abbrev Org := Origins (capsule kem) σ (MoulinUnaided.KeyChain.Context J.plan (capsule kem) σ (Sender J (capsule kem) ⊕ Pairing kem.CT)) Key
variable (C J party G F) in
abbrev Plate := Board (kem := shown C J party G) F
variable (C J party G F) in
abbrev Waiting := List (Stored J.late.Hist) ⊕ Plate C J party G F
def placed (ek : Fin σ.U → kem.EK) (k : Rings L (shown C J party G)) : Rings L (shown C J party G) :=
  (fun s => if h : ∃ u, s = seat party u then (ek h.choose, 0) else k.1 s, k.2)
variable (w : Drawn (capsule kem) σ)
variable (c win out) in
def settle : Waiting C J party G F → Prog Oracles Oracles.Ans (Plate C J party G F) := Sum.elim (fun l =>
  sample (keys L (shown C J party G)) >>= fun k => pure (l.foldr (mover C J party G F c win out).store
    (Board.first (kem := shown C J party G) F C (placed (fun j => (w.1 j).1) k)))) pure
def relinked (b : Plate C J party G F) (m : Seat L) (r : ℕ) (x : Command (types L (shown C J party G).EK) ⊕ Input ⊕ Msg kem.CT) :
    Plate C J party G F :=
  if h : (∃ u, m = seat party u) ∧ Runs b.stored m ∧ Allowed (kem := shown C J party G) F b.g.log m r x then
    let z := b.g.state m; let v := wanted (kem := shown C J party G) F z r x
    { b with g.state := update b.g.state m (z.1, linked z.2.1 r v
      (fun k => (v k).elim 0 fun y => half F (kem.decaps (w.1 h.1.choose).2 y.1) y.2.1), z.2.2) }
  else b
variable (party G F) in
def side : (y : Channels.Public (capsule kem) σ (Sender J (capsule kem))) → Org kem J σ →
    Prog Oracles Oracles.Ans (Exchanged (capsule kem) σ _ y × Org kem J σ)
  | .keys, o => pure (fun j => (w.1 j).1, o) | .send a, o => pure ((w.2 a).1, o)
  | .half j x z, o => publicSide (joint party G fun k y => half F k y.1) w (.half j x (.inl z)) o
variable (c win out) in
def eager : (x : (held C J party G F c win out).Q) → Plate C J party G F × Org kem J σ →
    Prog Oracles Oracles.Ans ((held C J party G F c win out).R x × Plate C J party G F × Org kem J σ)
  | .inl (.inl (m, r, x)), s => (fun y => (y.1, y.2, s.2)) <$> (mover C J party G F c win out).answer (.inl (m, r, x)) (relinked w s.1 m r x)
  | .inl (.inr (.inl z)), s => (·, s) <$> call (Sum.inr z)
  | .inl (.inr (.inr _)), s => pure ((fun m => (s.1.rings.1 m).1, (issued C s.1.rings).2), s)
  | .inr y, s => (fun r => (r.1, s.1, r.2)) <$> side party G F w y s.2
variable (c win out) in
def lazy' : (x : (held C J party G F c win out).Q) → Waiting C J party G F × Org kem J σ →
    Prog Oracles Oracles.Ans ((held C J party G F c win out).R x × Waiting C J party G F × Org kem J σ)
  | .inl (.inl y), s => settle c win out w s.1 >>= fun b => (fun r => (r.1, .inr r.2.1, r.2.2)) <$> eager c win out w (.inl (.inl y)) (b, s.2)
  | .inl (.inr (.inl z)), s => (·, s) <$> call (Sum.inr z)
  | .inl (.inr (.inr u)), s => settle c win out w s.1 >>= fun b =>
      (fun r => (r.1, .inr r.2.1, r.2.2)) <$> eager c win out w (.inl (.inr (.inr u))) (b, s.2)
  | .inr y, s => (fun r => (r.1, s.1, r.2)) <$> side party G F w y s.2
/-- The ideal key generation before the answers ans and the stores store. -/
def host {S : Type} (ans : (x : (held C J party G F c win out).Q) → S → Prog Oracles Oracles.Ans ((held C J party G F c win out).R x × S))
    (store : Stored J.late.Hist → S → S) (K : Party × Party → Key) : (x : Ideal.Call (held C J party G F c win out)) →
    Ideal.Stage J.late.Hist × S → Prog Oracles Oracles.Ans (x.Ans × Ideal.Stage J.late.Hist × S)
  | .later x, (s, g) => (fun r => (r.1, s, r.2)) <$> ans x g
  | .oracle z, u => (·, u) <$> routing.up z
  | .choose h, (.choosing κ, g) => (fun κ => (some (κ.table.bodiesSk, κ.table.bodiesOk), .naming κ, g)) <$> sample (h.draw κ)
  | .choose _, u => pure (none, u)
  | .name d, (.naming κ, g) => pure ((), .storing κ d ∅, g)
  | .name _, u => pure ((), u)
  | .store i, (.storing κ d U, g) => pure ((), if i ∈ Whole.honest (L.n 0) (bad C 0) ∧ i ∉ U then
      (.storing κ d (insert i U), store (d.stored (L.t 0) (L.n 0) (bad C 0) κ K i) g) else (.storing κ d U, g))
  | .store _, u => pure ((), u)
variable (B : Ideal.Adversary (held C J party G F c win out))
def played {S : Type} (ans : (x : (held C J party G F c win out).Q) → S → Prog Oracles Oracles.Ans ((held C J party G F c win out).R x × S))
    (store : Stored J.late.Hist → S → S) (s : S) : Prog Oracles Oracles.Ans (α × Ideal.Stage J.late.Hist × S) :=
  (IdealKeygen.tiedKeys seeds).via routing.up >>= fun κ => sample (unif (Party × Party → Key)) >>= fun K =>
    (B (fill 0 κ.table)).serve (host ans store K) (.choosing κ, s)
variable (c win out) in
def storeL (y : Stored J.late.Hist) (s : Waiting C J party G F × Org kem J σ) : Waiting C J party G F × Org kem J σ :=
  (Sum.map (y :: ·) ((mover C J party G F c win out).store y) s.1, s.2)
variable (c win out) in
def storeE (y : Stored J.late.Hist) (s : Plate C J party G F × Org kem J σ) : Plate C J party G F × Org kem J σ :=
  ((mover C J party G F c win out).store y s.1, s.2)
abbrev lazyRun := played B (lazy' c win out w) (storeL c win out) (.inl [], fun _ => none)
abbrev eagerRun (k : Rings L (shown C J party G)) := played B (eager c win out w) (storeE c win out)
  (Board.first (kem := shown C J party G) F C (placed (fun j => (w.1 j).1) k), fun _ => none)

/-! ## The keys of the machines come first -/
theorem late_run (φ : α × Ideal.Stage J.late.Hist × Plate C J party G F × Org kem J σ → Prog Oracles Oracles.Ans β) :
    (lazyRun w B >>= fun r => settle c win out w r.2.2.1 >>= fun b => φ (r.1, r.2.1, b, r.2.2.2)).Same
      (sample (keys L (shown C J party G)) >>= fun k => eagerRun w B k >>= φ) := by
  let rd (s : Ideal.Stage J.late.Hist × Waiting C J party G F × Org kem J σ) := (fun b => (s.1, b, s.2.2)) <$> settle c win out w s.2.1
  have comm {γ δ : Type} (u) (q : Prog Oracles Oracles.Ans γ) (f : γ → Plate C J party G F → Prog Oracles Oracles.Ans δ) :
      (q >>= fun v => settle c win out w u >>= f v).Same (settle c win out w u >>= fun b => q >>= fun v => f v b) := by
    rcases u with l | b
    · simp only [settle, Sum.elim_inl, LawfulMonad.bind_assoc, pure_bind]
      exact (Prog.Same.sample_comm _ _ _).symm
    · exact .refl _
  have step (K) : ∀ x s (κ : _ → Prog Oracles Oracles.Ans β), (host (lazy' c win out w) (storeL c win out) K x s >>= fun r => rd r.2 >>= fun g =>
      κ (r.1, g)).Same (rd s >>= fun g => host (eager c win out w) (storeE c win out) K x g >>= κ) := by
    rintro x ⟨s, u, o⟩ κ
    simp only [rd, bind_map_left]
    rcases x with ((y | z | y) | y) | z | h | d | i
    · simp only [host, lazy', bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind, Functor.map_map, settle, Sum.elim_inr, pure_bind]
      exact .refl _
    · exact comm u (call (Sum.inr z)) fun v b => κ (v, s, b, o)
    · simp only [host, lazy', bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind, Functor.map_map, settle, Sum.elim_inr, pure_bind]
      exact .refl _
    · simp only [host, lazy', eager, bind_map_left, Functor.map_map]; exact comm u _ _
    · simp only [host, bind_map_left]; exact comm u _ _
    · cases s
      · simp only [host, bind_map_left]; exact comm u _ _
      all_goals exact .refl _
    · cases s <;> exact .refl _
    · cases s
      iterate 2 exact .refl _
      rename_i κ' d U
      by_cases m : i ∈ Whole.honest (L.n 0) (bad C 0) ∧ i ∉ U
      · simp only [host, if_pos m, pure_bind]
        rcases u with l | b
        · simp only [storeL, storeE, settle, Sum.elim_inl, LawfulMonad.bind_assoc, pure_bind]
          exact .refl _
        · exact .refl _
      · simp only [host, if_neg m, pure_bind]; exact .refl _
  simp only [lazyRun, eagerRun, played, LawfulMonad.bind_assoc]
  refine .trans (.right _ fun κ => ?_) (Prog.Same.sample_comm _ _ _).symm
  refine .trans (.right _ fun K => ?_) (Prog.Same.sample_swap _ _ _)
  refine .trans (.of_eq ?_) ((serve_late (step K) φ (B (fill 0 κ.table)) (.choosing κ, .inl [], fun _ => none)).trans (.of_eq ?_))
  · simp only [rd, bind_map_left]
  · simp only [rd, settle, Sum.elim_inl, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, map_pure]; rfl
end Graupel.Reshare.Joins.Moving
