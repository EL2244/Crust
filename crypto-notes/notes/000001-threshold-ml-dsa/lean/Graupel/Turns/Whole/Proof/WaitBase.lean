import Graupel.Proof.UpWaitBase
import Graupel.Proof.UpWaitStep
import Graupel.Turns.Whole.Proof.Fresh
import Graupel.Turns.Whole.Proof.WaitSafe
/-! Graupel with tokens: the members' steps on secrets under fixed oracles. -/
open Common Common.Hop Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens.Wait
open Classical Finset Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Up.Tokens
open Graupel.Turns (Token)
open Graupel.Turns.Whole (drop)
open Common.Hop (val)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Common (via_call via_each)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Values handing)
open Graupel.Proof.Up.Wait (Reads fixed_each Streams)
open scoped ENNReal
variable {Q σ : Type} {V : Q → Type} {h : (x : Q) → σ → PMF (V x × σ)} {E : Sign.Engine} {S : Up.Setup E} (R : Rosters S) (N : Links S)
  {C : Caps}

structure Serves (h : (x : Q) → σ → PMF (V x × σ)) (up : (z : Sign.Top) → Prog Q V (z.Ans E)) (draw : (c : Draws) → Prog Q V c.Ans)
    (read : Offsets.Cell 128 → Prog Q V (S.Share × Values)) (pad : Input S → Graupel.Party → Prog Q V Pads) (next : Input S → σ → σ)
    (o : (z : Sign.Top) → z.Ans E) (d : (c : Draws) → c.Ans) (b : Offsets.Cell 128 → S.Share × Values)
    (p : Input S → Graupel.Party → Pads) : Prop where
  (up : Reads h up o) (draw : Reads h draw d) (read : Reads (V := fun _ => S.Share × Values) h read b)
  (pad : ∀ x j F s, Hop.val h F (pad x j) s = F (p x j) (next x s))
section
variable {up draw read pad next o d b p} (u : Serves (S := S) h up draw read pad next o d b p)
include u
theorem Serves.noise (r i k n F s) : Hop.val (α := Fin n → ℤ) h F (draw (r, i, .noise k n)) s = F (d (r, i, .noise k n)) s := u.draw ..
theorem Serves.token (r i k F s) : Hop.val (α := Token k) h F (draw (r, i, .token k)) s = F (d (r, i, .token k)) s := u.draw ..
end
variable (o : (z : Sign.Top) → z.Ans E) (d : (c : Draws) → c.Ans) (b : Offsets.Cell 128 → S.Share × Values)
  (p : Input S → Graupel.Party → Pads) (T : Table E)
def three : (z : Draws ⊕ Sign.Top ⊕ Offsets.Cell 128) → Two Up.Tokens.Draws.Ans (Held.Both S) z
  | .inl c => d c | .inr (.inl z) => o z | .inr (.inr c) => b c
def passing (C : Caps) (s1 : Vec 5 Fq) (x : Pass S) (k : Store S) : PMF (x.ask.Reply × Store S) := fixed (three o d b)
  (handing R C s1 T (fun z => call (Sum.inr (Sum.inl z))) (fun c => call (Sum.inr (Sum.inr c))) (fun c => call (Sum.inl c)) x.ask k)
theorem val_pass {up draw read pad next o d b p} (u : Serves (S := S) h up draw read pad next o d b p) (s1) (x : Pass S) (k F s) :
    Hop.val h F (handing R C s1 T up read draw x.ask k) s = avg (passing R o d b T C s1 x k) (F · s) := by
  let r : (z : Draws ⊕ Sign.Top ⊕ Offsets.Cell 128) → Prog Q V (Two Up.Tokens.Draws.Ans (Held.Both S) z) :=
    fun | .inl c => draw c | .inr (.inl z) => up z | .inr (.inr c) => read c
  have e : Reads h r (three o d b) := by rintro (c | z | c); exacts [u.draw c, u.up z, u.read c]
  rw [passing, ← e.via, via_handing]
  simp only [Common.via_call]; rfl
variable (sh : Task → Graupel.Party → S.Share) (a : At S)
def digitsAt (B : Fixed S) : Dig × Rounded :=
  (0, roundCoarse (drop #B.task.set) ((Common.image T.A (halves (noisy S q .nonce (S.ofX B.task.set (sh B.task) a.b (position a.i) a.party)
    (d (a.run, a.i, .noise .nonce _)))), 0) + p (.w B a.i) a.party + a.toward ((Input.w B a.i).name N) : Pads).1)
theorem digitsAt_share {sh' : Task → Graupel.Party → S.Share} {B : Fixed S} (e : sh B.task a.party = sh' B.task a.party) :
    digitsAt N d p T sh a B = digitsAt N d p T sh' a B := by
  simp only [digitsAt, Two.Up.Setup.ofX, Two.Up.Setup.phaseShare, e]
theorem val_digits {up draw read pad next o d b p} (u : Serves (S := S) h up draw read pad next o d b p) (e B F s) :
    Hop.val h F (a.digits N (added T e) sh draw pad B) s = F (digitsAt N d p T sh a B) (next (.w B a.i) s) := by
  simp only [At.digits, At.dither, At.noise, At.padded, val_bind, val_map, val_pure, u.noise, u.pad]; rfl
theorem val_told (W r c) : ∃ v, ∀ (Q σ : Type) (V : Q → Type) (h : (x : Q) → σ → PMF (V x × σ)) up draw read pad next,
    Serves h up draw read pad next o d b p → ∀ F s, Hop.val h F (a.told N T sh draw pad W r c) s = F v (next (a.onL T W r c) s) :=
  ⟨_, fun _ _ _ _ _ _ _ _ _ u F s => by simp only [At.told, At.noise, At.padded, val_bind, val_map, u.noise, u.pad]; rfl⟩
theorem val_closed (W r c ls l) : ∃ v, ∀ (Q σ : Type) (V : Q → Type) (h : (x : Q) → σ → PMF (V x × σ)) up draw read pad next,
    Serves h up draw read pad next o d b p → ∀ F s, Hop.val h F (a.closed N T sh up draw pad W r c ls l) s =
      F v (next (a.onLock T W r c ls l) s) :=
  ⟨_, fun _ _ _ h up _ _ _ _ u F s => by
    have m (τ n l F s) : Hop.val h F (multipliers up τ n l) s = F (fun k => o (.inl (.inl (.inr ⟨(τ, n), lockTag k l⟩)))) s := by
      rw [show multipliers up τ n l = (multipliers call τ n l).via up by simp only [multipliers, via_each, Common.via_call], u.up.via,
        multipliers, fixed_each fun _ => rfl, avg_pure]
    simp only [At.closed, At.noise, At.padded, val_bind, val_map, m, u.noise, u.token, u.pad]; rfl⟩
theorem val_accepts (W x) : ∃ v, ∀ (Q σ : Type) (V : Q → Type) (h : (x : Q) → σ → PMF (V x × σ)) up draw read pad next,
    Serves h up draw read pad next o d b p → ∀ F s, Hop.val h F (a.accepts draw W x) s = F v s :=
  ⟨_, fun _ _ _ _ _ _ _ _ _ u F s => by simp only [At.accepts, val_map, u.token]; rfl⟩
theorem val_responded (s1 W r c ls) : ∃ v, ∀ (Q σ : Type) (V : Q → Type) (h : (x : Q) → σ → PMF (V x × σ)) up draw read pad next,
    Serves h up draw read pad next o d b p → ∀ F s, Hop.val h F (a.responded R N T s1 sh draw pad W r c ls) s =
      F v (next (a.onZ T W r c ls) s) := by
  by_cases e : W.task.exact = true
  · exact ⟨_, fun _ _ _ _ _ _ _ _ _ u F s => by
      simp only [At.responded, At.dither, At.noise, At.padded, if_pos e, val_bind, val_map, val_pure, u.noise, u.pad]; rfl⟩
  · exact ⟨_, fun _ _ _ _ _ _ _ _ _ u F s => by
      simp only [At.responded, At.dither, At.noise, At.padded, if_neg e, val_bind, val_map, u.noise, u.pad]; rfl⟩

abbrev Bodies (C : Caps) (S : Up.Setup E) := Handle (seals C E) → Option (At S × Fixed S × (Dig × Rounded))
structure Tied (v : At S → Fixed S → Dig × Rounded) (d : Store S) (σ : State (seals C E)) (f : Up.Wait.Streams C E)
    (k : Bodies C S) (l m : List (Input S)) : Prop where
  kept : ∀ h, f h = (k h).map fun y => y.2.2 - v y.1 y.2.1
  coin : ∀ h, h.1 = none → k h = none
  body : ∀ h st c, h.1 ≠ none → σ.stage h = .sealed st c → k h ≠ none
  named : ∀ h y, k h = some y → Input.w y.2.1 y.1.i ∈ l ∧ Stands d y.2.1.task y.1.party
  inside : ∀ x ∈ m, x ∈ l
namespace Tied
variable {σ σ' : State (seals C E)} {v v'} {d d' : Store S} {f : Up.Wait.Streams C E} {k : Bodies C S} {l m : List (Input S)}
  (t : Tied v d σ f k l m)
include t
theorem logs (l' m') (a : ∀ x ∈ l, x ∈ l') (b : ∀ x ∈ m', x ∈ m ∨ x ∈ l') : Tied v d σ f k l' m' :=
  ⟨t.kept, t.coin, t.body, fun h y e => (t.named h y e).imp_left (a _), fun x e => (b x e).elim (fun e => a _ (t.inside x e)) id⟩
theorem grown (g : Grows d d') (e : ∀ a B, Stands d B.task a.party → v' a B = v a B) : Tied v' d' σ f k l m := by
  refine ⟨fun h => ?_, t.coin, t.body, fun h y u => (t.named h y u).imp_right g.stands, t.inside⟩
  rw [t.kept]
  rcases u : k h with _ | y
  exacts [rfl, by rw [Option.map_some, Option.map_some, e _ _ (t.named h y u).2]]
theorem stages (a : ∀ h st c, h.1 ≠ none → σ'.stage h = .sealed st c → σ.stage h = .sealed st c) : Tied v d σ' f k l m :=
  ⟨t.kept, t.coin, fun h st c n e => t.body h st c n (a h st c n e), t.named, t.inside⟩
theorem opened (h st y n) : Tied v d (σ.openAt h st y n) f k l m := t.stages fun h' st c _ e => by
  by_cases d : h' = h
  · simp [d, State.openAt] at e
  · simpa [State.openAt, d] using e
variable {i i' : DecidableEq (Handle (seals C E))}
theorem coined {h} (n : h.1 = none) (st c) : Tied v d (σ.sealAt h st c) (@update _ _ i f h none) k l m := by
  rw [show @update _ _ i f h none = f from update_eq_self_iff.2 (by rw [t.kept, t.coin h n]; rfl)]
  refine t.stages fun h' _ _ n' e => ?_
  have d : h' ≠ h := fun d => n' (d ▸ n)
  simpa [State.sealAt, d] using e
theorem fixed {h} (n : h.1 ≠ none) (st c) {a B} (s : Stands d B.task a.party) (b) : Tied v d (σ.sealAt h st c)
    (@update _ _ i f h (some (b - v a B))) (@update _ _ i' k h (some (a, B, b))) (.w B a.i :: l) m := by
  refine ⟨fun h' => ?_, fun h' n' => ?_, fun h' st' c' n' e => ?_, fun h' y e => ?_, fun x e => .tail _ (t.inside x e)⟩ <;>
    by_cases d : h' = h
  · simp [d]
  · simp [d, t.kept]
  · exact (n (d ▸ n')).elim
  · simp [d, t.coin h' n']
  · simp [d]
  · simpa [d] using t.body h' st' c' n' (by simpa [State.sealAt, d] using e)
  · rw [d, update_self] at e; cases e; exact ⟨.head _, s⟩
  · exact (t.named h' y (by simpa [d] using e)).imp_left (.tail _)
end Tied
end Graupel.Proof.Two.Whole.Wide.Tokens.Wait
