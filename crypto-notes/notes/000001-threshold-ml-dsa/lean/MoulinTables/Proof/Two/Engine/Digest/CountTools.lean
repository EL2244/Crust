import MoulinTables.Proof.Two.Engine.Digest.Defs
import MoulinTables.Proof.Engine.Opened.StepCounts

/-! # Weights on honest code in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Hashing.Count
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Layer
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} {α β : Type}

section General
variable {Q Q' σ γ : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ}
theorem free_each {n : ℕ} {f : Fin n → Prog Q R α} (hf : ∀ i, (f i).Spent w 0) : (each n f).Spent w 0 := Spend.mono (Spend.each hf) (by simp)
/-- A step may take from the stock after its first part. -/
theorem stock_falls {x : Prog Q R γ} {c m φ : ℕ} {Φ : α → ℕ} (hx : x.Spent w c) {J : γ → Prop} (hJ : Leaves J x) {y : γ → Prog Q R α}
    (hy : ∀ g, J g → ∃ d, d ≤ φ ∧ (y g).Spent w d ∧ Leaves (Φ · ≤ φ - d) (y g)) {f : α → Prog Q R β} (hf : ∀ r, (f r).Spent w (m + Φ r)) :
    ((x >>= y) >>= f).Spent w (c + m + φ) := by
  induction x generalizing c with
  | ret g =>
    obtain ⟨d, le, s, l⟩ := hy g hJ
    exact Spend.mono (stock_stays s l hf) (by omega)
  | draw l k ih => exact fun b => ih b (hx b) (hJ b)
  | ask z k ih => exact ⟨hx.1.trans (by omega), fun r => Spend.mono (ih r (hx.2 r) (hJ r)) (by have := hx.1; omega)⟩
variable {ask : (z : L.Ask) → Prog Q R z.Ans} (h : ∀ z, (ask z).Spent w 0)
include h
theorem free_pads (k j l) : (L.pads ask k j l).Spent w 0 := free_each fun i => by
  cases k i; exacts [trivial, Spend.map (h _)]
theorem free_parts (k j a) : (L.parts ask k j a).Spent w 0 := by
  have b (κ : Option L.Secret) (g l) : (Option.elim κ (pure 0) fun κ => do
      let x : F.R.K ← ask (.part κ a g l false); let y : F.R.K ← ask (.part κ a g l true); pure fun b => if b then y else x : Prog Q R (Bool → F.R.K)).Spent w 0 := by
    cases κ; exacts [trivial, Spend.zero (h _) fun _ => Spend.zero (h _) fun _ => trivial]
  exact Spend.zero (free_each fun _ => b ..) fun _ => Spend.zero (free_each fun _ => b ..) fun _ => trivial
end General
/-- The parties that have not read their keys. -/
def unread (k : L.Rings) : ℕ := #{j | k j = none}
theorem unread_update {k : L.Rings} {j} (e : k j = none) (r) : unread (update k j (some r)) + 1 = unread k := by
  have : ({l | update k j (some r) l = none} : Finset p.Party) = ({l | k l = none} : Finset p.Party).erase j := by
    ext l; by_cases d : l = j <;> simp [d]
  rw [unread, this, unread, card_erase_add_one (by simpa using e)]
theorem unread_first : unread (L := L) (fun _ => none) = p.N := by simp [unread]
theorem falls {k : L.Rings} {j} (e : k j = none) (r) (n : ℕ) : n ≤ n * unread k ∧ n * unread (update k j (some r)) ≤ n * unread k - n := by
  rw [← unread_update e r, Nat.mul_add]; omega

/-! ## Honest code -/
section Code
variable {Q : Type} {A : Q → Type} {w : (Q ⊕ Bytes) ⊕ Wire.Table F.R → ℕ} (hH : ∀ z, w (.inl (.inr z)) = 0) (hT : ∀ z, w (.inr (.hash z)) = 0)
include hT in
theorem free_look (z : Wire.Hash F.R) : (look (.hash z) : F.Code Q A _).Spent w 0 := Spend.call (hT z).le
theorem free_all {ι : Type} [Fintype ι] {f : ι → F.Code Q A β} (h : ∀ i, (f i).Spent w 0) : (all f).Spent w 0 := Spend.map (free_each fun _ => h _)
include hT in
theorem free_bare (D) (m : Mine F.R) (j chals t l) : (m.bare D j chals t l : F.Code Q A _).Spent w 0 := by
  cases l
  · exact Spend.ite (Spend.map (Spend.zero (free_all fun _ => Spend.map (free_look hT _)) fun _ => Spend.zero (free_all fun _ => Spend.map (free_look hT _)) fun _ =>
      Spend.zero (free_all fun _ => Spend.map (free_look hT _)) fun _ => trivial)) trivial
  · trivial
  · exact Spend.map (free_each fun i => Spend.ite (Spend.map (free_look hT _)) trivial)
include hT in
theorem free_streams (m : Mine F.R) (j t l) : (m.streams j t l : F.Code Q A _).Spent w 0 := by
  cases l
  · exact Spend.ite (Spend.map (free_all fun y : Cell p × p.Party => free_look hT (.row _ j y.1 y.2 _))) trivial
  · trivial
  · exact Spend.map (free_each fun i => Spend.ite (free_look hT _) trivial)
include hH
theorem free_hashed (z) : (hashed z : F.Code Q A _).Spent w 0 := Spend.call (hH z).le
theorem free_accepts (k m s) : (accepts hashed 55 k m s : F.Code Q A Prop).Spent w 0 := by
  have a : (accepts hashed 55 k m s : F.Code Q A Prop) = (accepts call 55 k m s).via hashed := by simp only [via_accepts', via_call]
  exact a ▸ Spend.via (w := fun _ => 0) (free_hashed hH) (Spend.none _ (fun _ => rfl) 0)
end Code

/-- The moves that run the code of `Frame.turn`. -/
def Plain : F.Turn C C' L.Post → Prop | .commit .. | .late _ | .fix _ => False | _ => True
/-- The one call that a move hands on. -/
def handed (w : Big L → ℕ) : F.Turn C C' L.Post → ℕ
  | .draw j => w (.inl (.inl (.inl (.inl (.inr (.draw j (V.beside j))))))) | .start j x => w (.inl (.inl (.inl (.inl (.inr (.run (.start j x ())))))))
  | .engine (.inl z) => w (.inl (.inl (.inl z.call))) | .engine (.inr z) => w (.inl (.inl (.inr z))) | _ => 0
theorem spent_top {w : Big L → ℕ} (c : V.Call) {n} (h : w (.inl (.inl (.inl c))) ≤ n) :
    (port (F := F) (L.lift (call (R := Outer.Ans V.O.Ans) c))).Spent w n := by
  rw [port, Layers.lift, via_call, via_call]; exact Spend.call h
theorem spent_ask {w : Big L → ℕ} (z : L.Ask) {n} (h : w (.inl (.inl (.inr z))) ≤ n) : (L.ask z).Spent w n := by
  rw [Layers.ask, port, via_call]; exact Spend.call h
variable {N : ℕ} {key : Key} {υ : F.Dg → F.Rounds}
theorem turn_spent {w : Big L → ℕ} (hT : ∀ z, w (.inr (.hash z)) = 0) (store : ∀ k l v y, w (.inl (.inl (.inl (.inl (.inr (.run (.store k l v y))))))) = 0)
    (result : ∀ j n, w (.inl (.inl (.inl (.inl (.inr (.run (.result j n))))))) = 0) {x} (hx : Plain x) (s) :
    (Frame.turn N L.ports key υ x s).Spent w (handed w x) := by
  cases x with
  | commit | late | fix => exact hx.elim
  | hash z => exact Spend.map (free_look hT z)
  | key named ring gram =>
    simp only [Frame.turn]
    exact Spend.ite trivial (Spend.ite (Spend.zero (Spend.forM (fun _ => spent_top _ (store ..).le) _) fun _ =>
      Spend.zero (Spend.forM (fun _ => spent_top _ (store ..).le) _) fun _ => trivial) trivial)
  | read => trivial
  | draw j => exact Spend.ite trivial (Spend.map (spent_top _ le_rfl))
  | start j x => exact Spend.ite (Spend.map (spent_top _ le_rfl)) trivial
  | collect j n =>
    simp only [Frame.turn]
    cases s.runs j n
    exacts [trivial, Spend.map (spent_top _ (result ..).le)]
  | «show» => trivial
  | engine z => cases z; exacts [Spend.map (spent_top _ le_rfl), Spend.map (spent_ask _ le_rfl)]

end MoulinTables.Two.Run.Hashing.Count
