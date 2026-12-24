import LargeTables.Proof.Join.Keeps.Defs
import LargeTables.Proof.Join.Keeps.Lands
import MoulinTables.Proof.Engine.Kernel

/-! # The middle game and the translator on true values: pairs of programs, desks, and the relation -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open LargeTables.Wire (Mine Desk Stock Named Move With)
open MoulinTables (Name Item Shares)

/-! ## Pairs of programs -/
section Paired
variable {Q α β γ δ : Type} {R : Q → Type}
/-- Under each host the two programs give related values, and equal states of the host unless the left value is lost. -/
def Paired (Rel : α → β → Prop) (Lost : α → Prop) (x : Prog Q R α) (y : Prog Q R β) : Prop := ∀ (σ : Type) (h : (z : Q) → σ → PMF (R z × σ)) (s : σ),
  Coupled (fun r r' => Rel r.1 r'.1 ∧ r.2 = r'.2 ∨ Lost r.1) 1 0 (lawWith h x s) (lawWith h y s)
namespace Paired
variable {Rel Rel' : α → β → Prop} {Lost Lost' : α → Prop} {x x' : Prog Q R α} {y y' : Prog Q R β}
theorem pure {a : α} {b : β} (h : Rel a b ∨ Lost a) : Paired Rel Lost (Pure.pure a : Prog Q R α) (Pure.pure b) := fun _ _ _ =>
  Coupled.pure (h.imp (⟨·, rfl⟩) id)
theorem mono (c : Paired Rel Lost x y) (h : ∀ a b, Rel a b → Rel' a b ∨ Lost' a) (l : ∀ a, Lost a → Lost' a) : Paired Rel' Lost' x y := fun σ g s =>
  (c σ g s).mono (fun _ _ r => r.elim (fun r => (h _ _ r.1).imp (⟨·, r.2⟩) id) fun r => .inr (l _ r)) le_rfl le_rfl
theorem refl (x : Prog Q R α) : Paired Eq Lost x x := fun _ _ _ => (Coupled.refl _).mono (fun _ _ e => .inl (by simp [e])) le_rfl le_rfl
theorem same (c : Paired Rel Lost x y) (e : x'.Same x) (e' : y'.Same y) : Paired Rel Lost x' y' := fun σ g s => by rw [e σ g s, e' σ g s]; exact c σ g s
theorem lost (h : Lands Lost x) (y : Prog Q R β) : Paired Rel Lost x y := fun _ g s F F' _ hF => by
  rw [one_mul, add_zero]
  calc mean (lawWith g x s) F ≤ ⨅ b, F' b := mean_le _ fun a ha => le_iInf fun b => hF a b (.inr (h.mem g s a ha))
    _ ≤ _ := le_mean _ fun b _ => iInf_le _ b
theorem lost' {σ : Type} {g : (z : Q) → σ → PMF (R z × σ)} (h : Lands Lost x) (y : Prog Q R β) (s t : σ) :
    Coupled (fun r r' => Rel r.1 r'.1 ∧ r.2 = r'.2 ∨ Lost r.1) 1 0 (lawWith g x s) (lawWith g y t) := fun F F' _ hF => by
  rw [one_mul, add_zero]
  calc mean (lawWith g x s) F ≤ ⨅ b, F' b := mean_le _ fun a ha => le_iInf fun b => hF a b (.inr (h.mem g s a ha))
    _ ≤ _ := le_mean _ fun b _ => iInf_le _ b
theorem bind {f : α → Prog Q R γ} {f' : β → Prog Q R δ} {Rel₂ : γ → δ → Prop} {Lost₂ : γ → Prop} (c : Paired Rel Lost x y)
    (h : ∀ a b, Rel a b → Paired Rel₂ Lost₂ (f a) (f' b)) (l : ∀ a, Lost a → Lands Lost₂ (f a)) : Paired Rel₂ Lost₂ (x >>= f) (y >>= f') := fun σ g s => by
  rw [lawWith_seq, lawWith_seq]
  refine MoulinCores.coupled_seq (c σ g s) fun r r' e => ?_
  rcases e with ⟨e, e'⟩ | e
  · rw [← e']; exact h _ _ e σ g r.2
  · exact lost' (l _ e) _ _ _
theorem bind' {f : α → Prog Q R γ} {f' : β → Prog Q R δ} {Rel₂ : γ → δ → Prop} {Lost₂ : γ → Prop} (c : Paired Rel (fun _ => False) x y)
    (h : ∀ a b, Rel a b → Paired Rel₂ Lost₂ (f a) (f' b)) : Paired Rel₂ Lost₂ (x >>= f) (y >>= f') := c.bind h fun _ e => e.elim
theorem after {f : α → Prog Q R γ} {f' : α → Prog Q R δ} {Rel₂ : γ → δ → Prop} {Lost₂ : γ → Prop} (x : Prog Q R α)
    (h : ∀ a, Paired Rel₂ Lost₂ (f a) (f' a)) : Paired Rel₂ Lost₂ (x >>= f) (x >>= f') := (refl x).bind' fun a _ e => e ▸ h a
theorem map {f : α → γ} {f' : β → δ} {Rel₂ : γ → δ → Prop} {Lost₂ : γ → Prop} (c : Paired (fun a b => Rel₂ (f a) (f' b)) (fun a => Lost₂ (f a)) x y) :
    Paired Rel₂ Lost₂ (f <$> x) (f' <$> y) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact c.bind (fun _ _ e => pure (.inl e)) fun _ e => e
theorem leaves {P : α → Prop} (c : Paired Rel Lost x y) (h : Lands P x) : Paired (fun a b => Rel a b ∧ P a) (fun a => Lost a ∧ P a) x y := fun σ g s F F' h1 hF => by
  have := c σ g s (fun r => if P r.1 then F r else 0) F' (fun r => by split_ifs; exacts [h1 r, zero_le]) fun r r' e => by
    split_ifs with hp
    · exact hF r r' (e.imp (fun e => ⟨⟨e.1, hp⟩, e.2⟩) (⟨·, hp⟩))
    · exact zero_le
  exact (mean_mono _ fun r hr => by rw [if_pos (h.mem g s r hr)]).trans this
theorem sample {l : PMF α} {l' : PMF β} (c : Coupled Rel 1 0 l l') : Paired Rel Lost (Common.sample l : Prog Q R α) (Common.sample l') := fun _ _ s => by
  rw [lawWith_sample, lawWith_sample]; exact Coupled.map (c.mono (fun _ _ e => .inl ⟨e, rfl⟩) le_rfl le_rfl)
theorem serve {Q' σ τ : Type} {R' : Q' → Type} {k : (z : Q') → σ → Prog Q R (R' z × σ)} {k' : (z : Q') → τ → Prog Q R (R' z × τ)} {Inv : σ → τ → Prop}
    {Bad : σ → Prop} (step : ∀ z s t, Inv s t → Paired (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (fun r => Bad r.2) (k z s) (k' z t))
    (stays : ∀ z s, Bad s → Lands (fun r => Bad r.2) (k z s)) (D : Prog Q' R' α) :
    (∀ s, Bad s → Lands (fun r => Bad r.2) (D.serve k s)) ∧
    ∀ s t, Inv s t → Paired (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (fun r => Bad r.2) (D.serve k s) (D.serve k' t) := by
  induction D with
  | ret a => exact ⟨fun _ h => h, fun _ _ h => pure (.inl ⟨rfl, h⟩)⟩
  | draw l f ih => exact ⟨fun s h b _ => (ih b).1 s h, fun s t h => (refl (Common.sample l)).bind' fun a b e => e ▸ (ih a).2 s t h⟩
  | ask z f ih =>
    refine ⟨fun s h => Lands.bind (stays z s h) fun r hr => (ih r.1).1 _ hr, fun s t h => ?_⟩
    refine (step z s t h).bind (fun r r' e => ?_) fun r hr => (ih r.1).1 _ hr
    have := (ih r.1).2 _ _ e.2; rwa [e.1] at this ⊢
end Paired
end Paired

/-! ## Desks -/
section Desks
variable {p : Profile} {R : Wire.Rings p}
/-- The two memories agree on an item. -/
def SameAt (m m' : Mine R) : Item → Prop
  | .attempt a => m.attempt a = m'.attempt a ∧ m.places a = m'.places a | .kit κ => m.kit κ = m'.kit κ ∧ m.lane κ = m'.lane κ | .coin n => m.coin n = m'.coin n
/-- The memory m with the entry of an item from T. -/
def graft (T m : Mine R) : Item → Mine R
  | .attempt a => { m with places := update m.places a (T.places a), attempt := update m.attempt a (T.attempt a) }
  | .kit κ => { m with lane := update m.lane κ (T.lane κ), kit := update m.kit κ (T.kit κ) }
  | .coin n => { m with coin := update m.coin n (T.coin n) }
/-- An open list has positions, and its items have marks. -/
def Listed (B : Book p) : Prop := ∀ j n o, B.lists j n = some o → o.view.list.positions ≠ [] ∧ ∀ y ∈ o.view.list.all, B.mark j y ≠ none
/-- The desk with another set of drawn items, flag and memory. -/
def adjust (W : Desk R) (made : Set Item) (keyed : Prop) (mine : p.Party → Mine R) : Desk R := { W with book := { W.book with made, keyed }, mine }
/-- What a move leaves in place. -/
structure Still (W W' : Desk R) : Prop where
  mine : W'.mine = W.mine
  key : W'.book.key = W.book.key
  made : W'.book.made = W.book.made
  mark : ∀ j y, W'.book.mark j y = none ↔ W.book.mark j y = none
  listed : Listed W'.book
/-- The mark of an item at a pass. -/
def fresh : Item → Mark | .attempt _ => .waits | _ => .free
/-- The stock after party j has held the items in L, with the memories T. -/
structure Held (j : p.Party) (L : List Item) (T : p.Party → Mine R) (w w' : Stock R) : Prop where
  shared : w'.shared = w.shared
  desk : w'.desk.committed = w.desk.committed ∧ w'.desk.shifts = w.desk.shifts
  book : w'.desk.book = { w.desk.book with
    made := w.desk.book.made ∪ {z | z ∈ L}, mark := update w.desk.book.mark j fun y => if y ∈ L then some (fresh y) else w.desk.book.mark j y }
  others : ∀ i ≠ j, w'.desk.mine i = w.desk.mine i
  key : (w'.desk.mine j).key = (w.desk.mine j).key
  mine : ∀ z, SameAt (w'.desk.mine j) (if z ∈ L then T j else w.desk.mine j) z
  wires : ∀ z, w'.wires z = if z ∈ L then some (fun i m => graft (T i) m z) else w.wires z
end Desks

/-! ## Items -/
variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (key : KeyOnly.Key)
variable (F) in
/-- The item has a name of the batch g. -/
def Under (g : F.Dg) (z : Item) : Prop := ∃ a, z ∈ [Item.attempt (F.name g a), .coin (F.name g a), .kit (F.name g a)]
/-- What a party learns of the batch g on the values d. -/
def target (f : F.setting.Func) (g : F.Dg) (o : F.Order) (m : ℕ) (d : Items F) (j : p.Party) : Mine F.rings :=
  learn {} g (refill C' f g (itemSlots key.2 f g m d) j) o
/-- The outputs under g are those of the program of the order o. -/
def Outputs (f : F.setting.Func) (g : F.Dg) (o : F.Order) : Prop := ∃ P w y, X.program o = some P ∧ f.made g = some (P.outs C' w y)
/-- The turns on messages for a batch of items. -/
def turnsOf (f : F.setting.Func) (g : F.Dg) (o : F.Order) (m : ℕ) (j : p.Party) : List (Wire.Turn F.rings) :=
  (o.items g).map .make ++ (List.finRange F.most).flatMap fun a =>
    ((o.items g).filter fun z => z ∈ [Item.attempt (F.name g a), .coin (F.name g a), .kit (F.name g a)]).map fun z => .hold j (namedFor f g o m a z)

end LargeTables.Run.Sim
