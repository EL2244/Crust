import Common.Tools.Coupled
import Common.Tools.Calls
import SeedEngine.Keyed.Statement.Parts
import SeedEngine.Statement.Simulator

/-! # Calls with weights, and the weights that the simulator of the engine spends -/
noncomputable section
namespace MoulinTables.Opened
open Finset Function Classical Common SeedEngine SeedEngine.Setting
set_option linter.unusedSectionVars false

namespace Spend
variable {Q Q' α β σ ι : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ} {w' : Q' → ℕ}
theorem mono {p : Prog Q R α} {a b : ℕ} (h : p.Spent w a) (l : a ≤ b) : p.Spent w b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (h x) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem pure (a : α) (m : ℕ) : (Pure.pure a : Prog Q R α).Spent w m := trivial
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} {a b m : ℕ} (hp : p.Spent w a) (hf : ∀ x, (f x).Spent w b) (l : a + b ≤ m) :
    (p >>= f).Spent w m := by
  induction p generalizing a m with
  | ret x => exact mono (hf x) (by omega)
  | draw q k ih => exact fun x => ih x (hp x) l
  | ask x k ih => exact ⟨hp.1.trans (by omega), fun r => ih r (hp.2 r) (by have := hp.1; omega)⟩
theorem zero {p : Prog Q R α} {f : α → Prog Q R β} {m : ℕ} (hp : p.Spent w 0) (hf : ∀ x, (f x).Spent w m) : (p >>= f).Spent w m :=
  bind hp hf (by omega)
theorem last {p : Prog Q R α} {f : α → Prog Q R β} {m : ℕ} (hp : p.Spent w m) (hf : ∀ x, (f x).Spent w 0) : (p >>= f).Spent w m :=
  bind hp hf (by omega)
theorem map {p : Prog Q R α} {f : α → β} {a : ℕ} (hp : p.Spent w a) : (f <$> p).Spent w a := by
  rw [map_eq_pure_bind]; exact last hp fun _ => trivial
theorem call {x : Q} {m : ℕ} (h : w x ≤ m) : (Common.call x : Prog Q R (R x)).Spent w m := ⟨h, fun _ => trivial⟩
theorem sample (p : PMF α) (m : ℕ) : (Common.sample p : Prog Q R α).Spent w m := fun _ => trivial
theorem ite {c : Prop} [Decidable c] {p p' : Prog Q R α} {m : ℕ} (h : p.Spent w m) (h' : p'.Spent w m) :
    (if c then p else p').Spent w m := by split <;> assumption
theorem none (p : Prog Q R α) (h : ∀ x, w x = 0) (m : ℕ) : p.Spent w m := by
  induction p generalizing m with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x m
  | ask x k ih => exact ⟨by simp [h], fun r => ih r _⟩
theorem of_le {v : Q → ℕ} (h : ∀ x, v x ≤ w x) {p : Prog Q R α} {a : ℕ} (hp : p.Spent w a) : p.Spent v a := by
  induction p generalizing a with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (hp x)
  | ask x k ih => exact ⟨(h x).trans hp.1, fun r => mono (ih r (hp.2 r)) (Nat.sub_le_sub_left (h x) _)⟩
theorem add {v : Q → ℕ} {p : Prog Q R α} {a b : ℕ} (h : p.Spent w a) (h' : p.Spent v b) : p.Spent (fun x => w x + v x) (a + b) := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (h x) (h' x)
  | ask x k ih => exact ⟨Nat.add_le_add h.1 h'.1, fun r => mono (ih r (h.2 r) (h'.2 r)) (by have := h.1; have := h'.1; dsimp only; omega)⟩
theorem times (c : ℕ) {o : Q → Bool} {p : Prog Q R α} {a : ℕ} (h : p.Calls o a) : p.Spent (fun x => c * (o x).toNat) (c * a) := by
  induction p generalizing a with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (h x)
  | ask x k ih => exact ⟨Nat.mul_le_mul_left _ h.1, fun r => mono (ih r (h.2 r)) (by dsimp only; rw [Nat.mul_sub])⟩
theorem calls {o : Q → Bool} {p : Prog Q R α} {a : ℕ} (h : p.Spent (fun x => (o x).toNat) a) : p.Calls o a := by
  induction p generalizing a with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (h x)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Spent w' (w x)) {p : Prog Q R α} {m : ℕ} (hp : p.Spent w m) (s : σ) :
    (p.serve h s).Spent w' m := by
  induction p generalizing m s with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact bind (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)
theorem via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Spent w' (w x)) {p : Prog Q R α} {m : ℕ} (hp : p.Spent w m) :
    (p.via g).Spent w' m := by
  induction p generalizing m with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact bind (hg x) (fun r => ih r (hp.2 r)) (by have := hp.1; omega)
theorem each {n a : ℕ} {f : Fin n → Prog Q R α} (hf : ∀ i, (f i).Spent w a) : (Common.each n f).Spent w (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih => exact bind (hf 0) (fun _ => last (ih fun i => hf i.succ) fun _ => trivial) (by ring_nf; rfl)
theorem every {n : ℕ} {γ : Fin n → Type} {f : (i : Fin n) → Prog Q R (γ i)} {a : Fin n → ℕ} (hf : ∀ i, (f i).Spent w (a i)) :
    (Keyed.every n f).Spent w (∑ i, a i) := by
  induction n with
  | zero => trivial
  | succ n ih => exact bind (hf 0) (fun _ => last (ih fun i => hf i.succ) fun _ => trivial) (Fin.sum_univ_succ a).ge
theorem forM {f : ι → Prog Q R PUnit} (hf : ∀ i, (f i).Spent w 0) (l : List ι) : (l.forM f).Spent w 0 := by
  induction l with
  | nil => trivial
  | cons i l ih => exact zero (hf i) fun _ => ih
theorem aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {m : ℕ}
    (hp : p.Spent (Sum.elim w fun _ => 0) m) : (Common.aside ν p).Spent w m := by
  refine map (serve ?_ hp _)
  rintro (x | z) T
  · exact map (call le_rfl)
  · simp only [keeps]; split
    exacts [trivial, map (sample _ _)]
theorem fetch {L : Type} {Y : L → Type} (ν : (l : L) → PMF (Y l)) (l : L) (T) (m : ℕ) : (Keyed.fetch ν l T : Prog Q R _).Spent w m := by
  unfold Keyed.fetch; split
  exacts [trivial, map (sample _ _)]
end Spend

/-! ## The simulator -/
variable {G : Setting} [G.Chosen]
/-- The calls that name streams, ask for a name or ask for a first coin. -/
def rare : G.Adv → Bool | .fix _ | .hash (.name _) | .hash (.coin _ false _) => true | _ => false
variable {u : G.Adv → ℕ} (h : ∀ z, rare z = false → u z = 0)
namespace Spend
include h
theorem plain {z : G.Adv} (e : rare z = false) : (Common.call z : G.Acts _).Spent u 0 := call (h z e).le
theorem grow (g : G.Dg) (j : G.H) {part : ℕ → (ℕ → G.K.Λ) → G.Acts (G.K.Λ × G.K.Λ)} (hp : ∀ i z, (part i z).Spent u 0) (n : ℕ) :
    (Setting.grow (fun c => (Common.call (Adv.hash c) : G.Acts _)) g j part n).Spent u 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact zero ih fun _ => zero (hp ..) fun _ => zero (plain h rfl) fun _ => trivial
theorem trees (P : G.Program) (g : G.Dg) (m : G.Msg) (l : List G.H) :
    (Setting.trees (fun c => (Common.call (Adv.hash c) : G.Acts _)) P g m l).Spent u 0 := by
  induction l with
  | nil => trivial
  | cons j l ih => exact zero (grow h g j (fun _ _ => pure _ 0) _) fun _ => zero ih fun _ => trivial
theorem advance {k : ℕ} (hk : ∀ r o, u (.hash (.coin r false o)) ≤ k) (X : G.Profile) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    (Setting.advance (fun c => (Common.call (Adv.hash c) : G.Acts _)) X P j v sent e).Spent u k := by
  unfold Setting.advance
  dsimp only
  split
  · trivial
  · refine ite trivial (zero (plain h rfl) fun _ => ?_)
    refine ite (last (map (call (hk ..))) fun y => ?_) (mono (ite (zero (map (plain h rfl)) fun y => ?_) (zero trivial fun y => ?_)) (Nat.zero_le _)) <;>
      exact ite (zero (trees h ..) fun _ => trivial) trivial
theorem spoils (M : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) : (Setting.spoils M P t rid T).Spent u 0 := by
  unfold Setting.spoils
  refine ite (zero (plain h rfl) fun a => ?_) trivial
  split
  · trivial
  · split
    · exact map (sample _ 0)
    · trivial
theorem follows (P : G.Program) (v : G.View) (T : G.Track) : (Setting.follows P v T).Spent u 0 := by
  unfold Setting.follows
  dsimp only
  refine ite (zero (plain h rfl) fun _ => zero (sample _ _) fun _ => zero trivial fun _ => ?_) (zero trivial fun _ => ?_) <;>
    exact ite (zero (plain h rfl) fun _ => trivial) trivial
theorem fails (s : G.Sim) (i : G.H) (n : ℕ) : (Setting.fails s i n).Spent u 0 := map (plain h rfl)
variable {i : G.H} {n : ℕ}
theorem sendsRound (s : G.Sim) (L : G.Copy) (T : G.Track) : (Setting.sendsRound s i n L T).Spent u 0 := by
  unfold Setting.sendsRound
  exact zero (plain h rfl) fun _ => zero (plain h rfl) fun _ => zero (sample _ _) fun _ => zero (sample _ _) fun _ =>
    zero (plain h rfl) fun _ => zero (grow h _ _ (fun _ _ => ite (pure _ 0) (sample _ 0)) _) fun _ => trivial
theorem sends (X : G.Profile) (M : G.Matching) (s : G.Sim) (L : G.Copy) (T : G.Track) : (Setting.sends X M s i n L T).Spent u 0 := by
  unfold Setting.sends
  exact ite (ite (zero (sendsRound h ..) fun _ => trivial) trivial)
    (zero (plain h rfl) fun _ => zero (plain h rfl) fun _ => zero (sample _ _) fun _ => trivial)
variable (X : G.Profile) (M : G.Program → G.Matching) (s : G.Sim)
theorem join (y) : (simulator X M (.join i n y) s).Spent u 0 := by
  simp only [simulator]
  split
  · split
    · exact ite (zero (plain h rfl) fun _ => sends h ..) (map (fails h ..))
    · trivial
  · trivial
theorem reply {k : ℕ} (hk : ∀ r o, u (.hash (.coin r false o)) ≤ k) (e) : (simulator X M (.reply i n e) s).Spent u k := by
  simp only [simulator]
  split
  · split
    · refine ite (last (advance h hk ..) fun a => ?_) (mono (map (fails h ..)) (Nat.zero_le _))
      split
      · exact map (fails h ..)
      · exact ite (zero (zero (follows h ..) fun _ => spoils h ..) fun _ => sends h ..) (zero trivial fun _ => sends h ..)
    · trivial
  · trivial
theorem verdict (y) : (simulator X M (.verdict i n y) s).Spent u 0 := by
  simp only [simulator]
  split
  · split
    · exact zero (plain h rfl) fun _ => ite (zero (plain h rfl) fun _ => trivial) (map (fails h ..))
    · trivial
  · trivial
theorem apart (p y) : (simulator X M (.aside i n p y) s).Spent u 0 := by
  simp only [simulator]
  split
  · exact ite trivial (map (fails h ..))
  · trivial
omit h in
theorem started (x rid) : (simulator X M (.started i n x rid) s).Spent u 0 := by
  simp only [simulator]
  split
  · trivial
  · exact zero (sample _ _) fun _ => trivial
end Spend

end MoulinTables.Opened
