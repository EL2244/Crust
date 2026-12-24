import Rime.Proof.Game.Face
import Rime.Proof.Game.SimBase
import Rime.Proof.Shake.ForgeHeld
import Rime.Proof.Shake.SwingChain
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Forge
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
open scoped ENNReal
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable (C : Whole.Coding (Tm W₀ lab σ)) (S : Coded C.L VK σ) (use : Bool) (i : HonestParty (Gm W₀ lab σ))
theorem below_countable (z : Ora (Tm W₀ lab σ) ⊕ Cell (Gm W₀ lab σ)) : Countable (Keygen.Below (Tm W₀ lab σ) z) := by
  rcases z with z | c
  · exact Small.ora_countable z
  · show Countable c.Ans
    cases c <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)
theorem hash_countable (L : ℕ) (z : Hash) : Countable (Ans L z) := by cases z <;> infer_instance
instance ground_countable (z) : Countable (GroundAns C z) := by
  rcases z with z | z
  · exact hash_countable _ z
  · exact below_countable z
abbrev Held := (Fin ρ.n → Key) × (chain C use).σ
def pFirst : Prog Ground (GroundAns C) (Model.Keys ρ (marked W₀ lab σ) × Held C use) := do
  let xi ← sample (unif (Fin ρ.n → Key))
  let vks ← hashes C (each ρ.n fun j => if j ∈ W₀.C then pure (lab 0) else S.key (xi j))
  (fun y => (y.1, xi, y.2)) <$> grounded C use ((chain C use).first fun j => vks j.1)
def pHost : (c : (Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) → Held C use →
    Prog Ground (GroundAns C) (Mid ρ (marked W₀ lab σ) σ C.L c × Held C use)
  | .inl (.inl z), s => (·, s) <$> call (Sum.inl z)
  | .inl (.inr y), s => (fun r => (r.1, s.1, r.2)) <$> grounded C use ((chain C use).host (.inr y) s.2)
  | .inr (j, y, rnd), s => (·, s) <$> if j ∈ W₀.C then pure none else hashes C (S.sign (s.1 j) y.1 y.2 rnd)
theorem probe_eq : probe C S use i = .on (groundLaw C) (pFirst C S use) (pHost C S use) fun f s => found C use i f s.2 := by
  unfold probe; congr 1
abbrev Listed := Held C use × VK × List Rime.Signed
def note : (c : (Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) → Mid ρ (marked W₀ lab σ) σ C.L c → List Rime.Signed → List Rime.Signed
  | .inr (j, y, _), o, l => if j = i.1 ∧ Option.isSome o then y :: l else l
  | .inl _, _, l => l
def lFirst : Prog Ground (GroundAns C) (Model.Keys ρ (marked W₀ lab σ) × Listed C use) :=
  (fun y => (y.1, y.2, (y.1 i.1).getD (lab 0), [])) <$> pFirst C S use
def lHost (c) (s : Listed C use) : Prog Ground (GroundAns C) (Mid ρ (marked W₀ lab σ) σ C.L c × Listed C use) :=
  (fun r => (r.1, r.2, s.2.1, note C i c r.1 s.2.2)) <$> pHost C S use c s.1
def pick (o : Option (Shell.Forged (Gm W₀ lab σ))) : Option (Rime.Signed × σ) :=
  o.bind fun y => if y.1 = i then y.2.2.2.map (y.2.1, ·) else none
def verdict (vk : VK) (l : List Rime.Signed) (a : Option (Rime.Signed × σ)) : Code C.L Bool :=
  a.elim (pure false) fun y => (fun b => b && decide (y.1 ∉ l)) <$> S.verify vk y.1.1 y.1.2 y.2
def lLast (f : Model.Output ρ (marked W₀ lab σ)) (s : Listed C use) : Prog Ground (GroundAns C) Bool :=
  grounded C use ((chain C use).last f s.1.2) >>= fun o => hashes C (verdict C S s.2.1 s.2.2 (pick i o))
theorem probe_le (Y) : (probe C S use i).chance Y ≤
    (Game.on (groundLaw C) (lFirst C S use i) (lHost C S use i) fun f s => found C use i f s.1.2).chance Y := by
  rw [probe_eq]
  refine on_le _ (fun _ s t => s = t.1) (fun g F F' e => ?_) (fun g x s t F F' r e => ?_) (fun g a s t r => r ▸ le_rfl) Y
  · rw [lFirst, fixed_map, avg_map]; exact avg_le_avg fun y _ => e _ _ _ rfl
  · rw [lHost, fixed_map, avg_map, r]; exact avg_le_avg fun y _ => e _ _ _ rfl

theorem Ends.pure_eq {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {a : α} (h : Ends (At g) p (· = a)) :
    fixed g p = .pure a := by
  induction p with
  | ret b => exact congrArg _ h
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b (h b))).trans (PMF.bind_const ..)
  | ask z k ih => exact ih _ (h _ rfl)
theorem serve_via {Q Q' Z Z' τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → V z}
    {g' : (z : Z') → V' z} {r : (x : Q) → Prog Q' R' (R x)} {r' : (x : Q) → Prog Z V (R x)}
    {h : (x : Q') → τ → Prog Z' V' (R' x × τ)} {t : τ}
    (e : ∀ x, fixed g' ((r x).serve h t) = (fixed g (r' x)).map (·, t)) (p : Prog Q R α) :
    fixed g' ((p.via r).serve h t) = (fixed g (p.via r')).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine (congrArg _ (Law.serve_bind ..)).trans ((fixed_bind ..).trans ?_)
    rw [e, PMF.bind_map]
    exact (congrArg _ (funext fun a => ih a)).trans ((PMF.map_bind ..).symm.trans (congrArg _ (fixed_bind ..).symm))
abbrev Turned := (Ora (Tm W₀ lab σ) ⊕ Cell (Gm W₀ lab σ)) ⊕ Hash
abbrev TurnedAns : Turned (W₀ := W₀) (lab := lab) (σ := σ) → Type := Two (Keygen.Below (Tm W₀ lab σ)) (Ans C.L)
def turnBack : (z : Ground) → TurnedAns C z.swap → GroundAns C z | .inl _, v => v | .inr _, v => v
def table (g : (z : Turned) → TurnedAns C z) (z : Ground) : GroundAns C z := turnBack C z (g z.swap)
variable {C} (g : (z : Turned) → TurnedAns C z) {τ : Type}
  (h : (c : Hash ⊕ Rime.Signed × Key) → τ → Code C.L (Signs C.L σ c × τ)) (one : ∀ z t, h (.inl z) t = (·, t) <$> call z) (t : τ)
theorem fixed_second (p : Code C.L α) : fixed g (second p) = fixed (table C g) (hashes C p) :=
  (Sim.fixed_via (g' := fun z => g (.inr z)) (fun _ => rfl) p).trans (Sim.fixed_via (fun _ => rfl) p).symm
include one
theorem fixed_asked (p : Code C.L α) :
    fixed g ((asked C p).serve (Hop.under _ h) t) = (fixed (table C g) (hashes C p)).map (·, t) :=
  serve_via (fun z => by
    show fixed g (second (h (.inl z) t) >>= fun r => pure (r.1, r.2)) = _
    rw [one]; exact (PMF.pure_map (·, t) _).symm) p
theorem fixed_route (p : Prog _ (Two (Signing (marks lab σ) (HonestParty (Gm W₀ lab σ))) (chain C use).V) α) :
    fixed g ((p.via (route C use)).serve (Hop.under _ h) t) = (fixed (table C g) (grounded C use p)).map (·, t) := by
  rw [grounded, Swing.via_via]
  refine serve_via (fun c => ?_) p
  rcases c with ⟨j, y, r⟩ | e | e | y | e | z | c
  · exact (PMF.pure_map (·, t) _).symm
  · exact e.elim
  · exact e.elim
  · exact (PMF.pure_map (·, t) _).symm
  · exact e.elim
  · have e : route C use (.inr (.inr (.inr (.inr (.inr (.inl z)))))) = pull C z := by generalize h : pull C z = u; unfold route; exact h
    rw [e, pull]
    split_ifs
    · exact (fixed_asked g h one t _).trans (congrArg (fun p => (fixed (table C g) p).map (·, t))
        (Swing.via_via (fun z => (.ask (.inl (.inl z)) .ret : Solving C _)) (ground C) (text C z)).symm)
    · exact (PMF.pure_map (·, t) _).symm
  · exact (PMF.pure_map (·, t) _).symm
end Rime.Shake.Forge
