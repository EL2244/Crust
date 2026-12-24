import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Model.Bytes.Wire
import MoulinMajority.Proof.Packed.Base
noncomputable section
namespace MoulinMajority.ByteMove.YCount
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Common
variable {G : Setup} {β γ : Type}

def Ends {Q : Type} {R : Q → Type} (P : β → Prop) : Prog Q R β → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Ends P (k b)
  | .ask _ k => ∀ r, Ends P (k r)
theorem Ends.mono {Q : Type} {R : Q → Type} {P P' : β → Prop} {p : Prog Q R β} (h : Ends P p) (u : ∀ r, P r → P' r) :
    Ends P' p := by
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
theorem ends_bind {Q : Type} {R : Q → Type} {P : γ → Prop} {p : Prog Q R β} {f : β → Prog Q R γ} (h : Ends (fun r => Ends P (f r)) p) :
    Ends P (p >>= f) := by
  show Ends P (p.bind f)
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
theorem spends_ends {Q : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R β} {n : ℕ} {P : β → ℕ → Prop} {P' : β → Prop}
    (h : Law.Spends c p n P) (e : Ends P' p) : Law.Spends c p n fun r m => P r m ∧ P' r := by
  induction p generalizing n with
  | ret a => exact ⟨h, e⟩
  | draw q k ih => exact fun b hb => ih b (h b hb) (e b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (e r)⟩
def RN (N : ℕ) (p : W G β) (d : ℕ) : Prop := ∀ s : Wires G, s.stored.length ≤ N → Ends (fun r => r.2.stored.length ≤ N + d) (p s)
theorem rn_pure (N d : ℕ) (x : β) : RN N (pure x : W G β) d := fun s h => show s.stored.length ≤ N + d by omega
theorem rn_fail (N d : ℕ) : RN N (failure : W G β) d := fun s h => show s.stored.length ≤ N + d by omega
theorem rn_bind {N a b : ℕ} {p : W G β} {f : β → W G γ} (h : RN N p a) (u : ∀ x, RN (N + a) (f x) b) : RN N (p >>= f) (a + b) :=
  fun s hs => ends_bind ((h s hs).mono fun r hr => by
    rcases r with ⟨_ | x, s'⟩
    · show s'.stored.length ≤ N + (a + b); simp only at hr; omega
    · exact ((u x) s' hr).mono fun r' e => by omega)
theorem rn_mono {N d d' : ℕ} {p : W G β} (h : RN N p d) (l : d ≤ d') : RN N p d' := fun s hs => (h s hs).mono fun r e => by omega
theorem rn_then {N d : ℕ} {p : W G β} {f : β → W G γ} (h : RN N p 0) (u : ∀ x, RN N (f x) d) : RN N (p >>= f) d := by
  have := rn_bind h (b := d) (fun x => by simpa using u x); simpa using this
theorem rn_map {N d : ℕ} {p : W G β} {f : β → γ} (h : RN N p d) : RN N (f <$> p) d := by
  have := rn_bind (f := fun x => (pure (f x) : W G γ)) h (b := 0) (fun x => rn_pure _ _ _); simpa using this
theorem rn_get {N d : ℕ} {f : Wires G → W G β} (h : ∀ s : Wires G, s.stored.length ≤ N → RN N (f s) d) : RN N (get >>= f) d :=
  fun s hs => h s hs s hs
theorem rn_set {N d : ℕ} {s' : Wires G} {f : Unit → W G β} (e : s'.stored.length ≤ N) (h : RN N (f ()) d) : RN N (set s' >>= f) d :=
  fun _ _ => h s' e
theorem rn_modify {N e d : ℕ} {u : Wires G → Wires G} {f : Unit → W G β} (i : ∀ s : Wires G, s.stored.length ≤ N → (u s).stored.length ≤ N + e)
    (h : RN (N + e) (f ()) d) : RN N (modify u >>= f) (e + d) := fun s hs => (h (u s) (i s hs)).mono fun r h => by omega
theorem rn_down {N d : ℕ} (x : Vault G) : RN N (down x) d := fun s hs => fun r => show s.stored.length ≤ N + d by omega
theorem rn_need {N d : ℕ} (q : Prop) : RN N (need' q : W G Unit) d := by
  unfold need'; split_ifs; exacts [rn_pure _ _ _, rn_fail _ _]
theorem rn_mapM {ι : Type} {N : ℕ} {f : ι → W G β} (h : ∀ i, RN N (f i) 0) (L : List ι) : RN N (L.mapM f) 0 := by
  induction L with
  | nil => exact rn_pure _ _ _
  | cons i L ih => rw [List.mapM_cons]; exact rn_then (h i) fun _ => rn_then ih fun _ => rn_pure _ _ _
end MoulinMajority.ByteMove.YCount
