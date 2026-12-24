import Ml87.Glaze.Moulin.Proof.Engine.RedrawHalt
import Ml87.Glaze.Moulin.Proof.Engine.RunInvStep
-- A copy of `Moulin.Proof.Engine.RedrawCalc`, cut to what is used here, with no constant changed.
open Common Shared.Circuit
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α α' β β' : Type}

abbrev Hist (G : Setup) := List (Sent G × Got G)
inductive Obeys (S : Hist G → Sent G → Prop) (T : Hist G → α → Prop) : Hist G → PartyProg G α → Prop
  | ret {hs a} : T hs a → Obeys S T hs (.ret a)
  | coin {hs n k} : (∀ i, Obeys S T hs (k i)) → Obeys S T hs (.coin n k)
  | draw {hs l k} : (∀ z, Obeys S T hs (k z)) → Obeys S T hs (.ask (.draw l) k)
  | fly {hs m k} : S hs m → (∀ r, Obeys S T (hs ++ [(m, r)]) (k r)) → Obeys S T hs (.ask (.send m) k)
section
variable {S : Hist G → Sent G → Prop} {T T' : Hist G → α → Prop} {hs : Hist G} {p : PartyProg G α}
theorem Obeys.mono (h : Obeys S T hs p) (hT : ∀ hs' a, hs <+: hs' → T hs' a → T' hs' a) : Obeys S T' hs p := by
  induction h with
  | ret h => exact .ret (hT _ _ (List.prefix_refl _) h)
  | coin _ ih => exact .coin fun i => ih i hT
  | draw _ ih => exact .draw fun z => ih z hT
  | fly h _ ih => exact .fly h fun r => ih r fun hs' a hp => hT hs' a ((List.prefix_append _ _).trans hp)
theorem Obeys.bind {V : Hist G → β → Prop} {f : α → PartyProg G β} (h : Obeys S (fun hs a => Obeys S V hs (f a)) hs p) :
    Obeys S V hs (p >>= f) := by
  induction h with
  | ret h => exact h
  | coin _ ih => exact .coin ih
  | draw _ ih => exact .draw ih
  | fly h _ ih => exact .fly h ih
theorem Obeys.still (h : Quiet p) (hT : ∀ a, T hs a) : Obeys S T hs p := by
  induction p with
  | ret a => exact .ret (hT a)
  | coin n k ih => exact .coin fun i => ih i (h i)
  | ask x k ih => cases x with
    | draw l => exact .draw fun z => ih z (h.2 z)
    | send m => exact absurd h.1 (by simp)
theorem Obeys.run_bind {V : Hist G → Option β → Prop} (hV : ∀ hs, V hs none) {p : Steps G α} {f : α → Steps G β}
    (h : Obeys S (fun hs o => ∀ a ∈ o, Obeys S V hs (f a).run) hs p.run) : Obeys S V hs (p >>= f).run :=
  Obeys.bind (h.mono fun hs o _ t => match o with | none => .ret (hV hs) | some a => t a rfl)
theorem Obeys.next (h : Obeys S T hs p) {y} (hy : Next p y) :
    y.elim (T hs) fun z => S hs z.1 ∧ ∀ r, Obeys S T (hs ++ [(z.1, r)]) (z.2 r) := by
  induction hy with
  | ret a => cases h with | ret h => exact h
  | coin i _ ih => cases h with | coin h => exact ih (h i)
  | draw z _ ih => cases h with | draw h => exact ih (h z)
  | fly m k => cases h with | fly h h' => exact ⟨h, h'⟩
end

def Alike (Δ : Points G) (m m' : Sent G) : Prop := m' = { m with dealing := m.dealing + if m.echo = some .one then Δ else 0 }
def Akin (δ : Dealt) (e : Option Echo) (r r' : Got G) : Prop :=
  r' = { r with given := r'.given } ∧ (e = some .one → r'.given = r.given + δ)
inductive Twin (Δ : Points G) (δ : Dealt) (L : α → Prop) (L' : α' → Prop) (T : α → α' → Prop) :
    PartyProg G α → PartyProg G α' → Prop
  | ret {a a'} : T a a' → Twin Δ δ L L' T (.ret a) (.ret a')
  | coin {n k k'} : (∀ i, Twin Δ δ L L' T (k i) (k' i)) → Twin Δ δ L L' T (.coin n k) (.coin n k')
  | draw {l k k'} : (∀ z, Twin Δ δ L L' T (k z) (k' z)) → Twin Δ δ L L' T (.ask (.draw l) k) (.ask (.draw l) k')
  | fly {m k m' k'} : Alike Δ m m' → (∀ r r', Akin δ m.echo r r' → Twin Δ δ L L' T (k r) (k' r')) →
      Twin Δ δ L L' T (.ask (.send m) k) (.ask (.send m') k')
  | apart {p p'} : (∀ a, Leaf p a → L a) → (∀ a', Leaf p' a' → L' a') → Twin Δ δ L L' T p p'
section
variable {Δ : Points G} {δ : Dealt} {L M : α → Prop} {L' M' : α' → Prop} {T V : α → α' → Prop}
  {p : PartyProg G α} {p' : PartyProg G α'}
theorem Twin.mono (h : Twin Δ δ L L' T p p') (hL : ∀ a, L a → M a) (hL' : ∀ a, L' a → M' a) (hT : ∀ a a', T a a' → V a a') :
    Twin Δ δ M M' V p p' := by
  induction h with
  | ret h => exact .ret (hT _ _ h)
  | coin _ ih => exact .coin ih
  | draw _ ih => exact .draw ih
  | fly h _ ih => exact .fly h ih
  | apart h h' => exact .apart (fun a l => hL a (h a l)) fun a l => hL' a (h' a l)
theorem Twin.bind {N : β → Prop} {N' : β' → Prop} {W : β → β' → Prop} {f : α → PartyProg G β} {f' : α' → PartyProg G β'}
    (h : Twin Δ δ (fun a => ∀ b, Leaf (f a) b → N b) (fun a => ∀ b, Leaf (f' a) b → N' b)
      (fun a a' => Twin Δ δ N N' W (f a) (f' a')) p p') : Twin Δ δ N N' W (p >>= f) (p' >>= f') := by
  induction h with
  | ret h => exact h
  | coin _ ih => exact .coin ih
  | draw _ ih => exact .draw ih
  | fly h _ ih => exact .fly h ih
  | apart h h' =>
    exact .apart (fun b l => let ⟨a, la, lb⟩ := leaf_bind.1 l; h a la b lb) fun b l => let ⟨a, la, lb⟩ := leaf_bind.1 l; h' a la b lb
theorem Twin.still {L' : α → Prop} {T : α → α → Prop} (h : Quiet p) (hT : ∀ a, T a a) : Twin Δ δ L L' T p p := by
  induction p with
  | ret a => exact .ret (hT a)
  | coin n k ih => exact .coin fun i => ih i (h i)
  | ask x k ih => cases x with
    | draw l => exact .draw fun z => ih z (h.2 z)
    | send m => exact absurd h.1 (by simp)
theorem Twin.run_bind {N : Option β → Prop} {N' : Option β' → Prop} {W : Option β → Option β' → Prop} (hN : N none)
    (hN' : N' none) (hW : W none none) {p : Steps G α} {p' : Steps G α'} {f : α → Steps G β} {f' : α' → Steps G β'}
    (h : Twin Δ δ (fun o => ∀ a ∈ o, ∀ b, Leaf (f a).run b → N b) (fun o => ∀ a ∈ o, ∀ b, Leaf (f' a).run b → N' b)
      (Option.Rel fun a a' => Twin Δ δ N N' W (f a).run (f' a').run) p.run p'.run) :
    Twin Δ δ N N' W (p >>= f).run (p' >>= f').run := by
  refine Twin.bind (h.mono (fun o t b l => ?_) (fun o t b l => ?_) fun o o' t => ?_)
  · cases o with
    | none => cases l; exact hN
    | some a => exact t a rfl b l
  · cases o with
    | none => cases l; exact hN'
    | some a => exact t a rfl b l
  · cases t with
    | none => exact .ret hW
    | some t => exact t
def Marked (L : α → Prop) (y : Halt G α) : Prop := y.elim L fun z => ∀ r a, Leaf (z.2 r) a → L a
theorem Marked.next (h : ∀ a, Leaf p a → L a) {y} (hy : Next p y) : Marked L y := by
  induction hy with
  | ret a => exact h a (.ret a)
  | coin i _ ih => exact ih fun a l => h a (.coin i l)
  | draw z _ ih => exact ih fun a l => h a (.ask z l)
  | fly m k => exact fun r a l => h a (.ask r l)
def Meets (Δ : Points G) (δ : Dealt) (L : α → Prop) (L' : α' → Prop) (T : α → α' → Prop) :
    Halt G α → Halt G α' → Prop
  | .inl a, .inl a' => T a a'
  | .inr z, .inr z' => Alike Δ z.1 z'.1 ∧ ∀ r r', Akin δ z.1.echo r r' → Twin Δ δ L L' T (z.2 r) (z'.2 r')
  | _, _ => False
theorem advance_support {H : Bytes → Out} {U : Upper F} {exact : Bool} {w : U.σ} {r}
    (h : r ∈ (lawU H U (advance exact p) w).support) : r.2 = w ∧ Next p r.1 := by
  refine ⟨?_, next_of_leaf (leaf_of_lawU H U h)⟩
  induction p with
  | ret a => exact congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 h)
  | coin n k ih => obtain ⟨i, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact ih i h
  | ask x k ih => cases x with
    | draw l =>
      rw [advance, lawU_bind, lawU_draw, PMF.bind_map] at h
      obtain ⟨z, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact ih z h
    | send m => exact congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 h)
theorem Twin.advance (h : Twin Δ δ L L' T p p') (H : Bytes → Out) (U : Upper F) (exact : Bool) (w w' : U.σ) :
    Joint (lawU H U (Engine.advance exact p) w) (lawU H U (Engine.advance exact p') w') fun r r' => r.2 = w ∧ r'.2 = w' ∧
      (Meets Δ δ L L' T r.1 r'.1 ∨ Marked L r.1 ∧ Marked L' r'.1) := by
  induction h with
  | ret h => exact .pure ⟨rfl, rfl, .inl h⟩
  | coin _ ih => exact .draw _ fun i _ => ih i
  | draw _ ih =>
    rw [Engine.advance, Engine.advance, lawU_bind, lawU_bind, lawU_draw, lawU_draw, PMF.bind_map, PMF.bind_map]
    exact .draw _ fun z _ => ih z
  | fly h h' _ => exact .pure ⟨rfl, rfl, .inl ⟨h, h'⟩⟩
  | apart h h' => exact .all fun r hr r' hr' => ⟨(advance_support hr).1, (advance_support hr').1,
      .inr ⟨.next h (advance_support hr).2, .next h' (advance_support hr').2⟩⟩
theorem Twin.next {L' : α → Prop} {T : α → α → Prop} (h : Twin Δ δ L L' T p p) {m k} (hy : Next p (.inr (m, k))) :
    ∀ r r', Akin δ m.echo r r' → Twin Δ δ L L' T (k r) (k r') := by
  generalize e : (.inr (m, k) : Halt G α) = y at hy
  have far {p : PartyProg G α} (hy : Next p y) (h : ∀ a, Leaf p a → L a) (h' : ∀ a, Leaf p a → L' a) (r r' : Got G) :
      Twin Δ δ L L' T (k r) (k r') := by
    subst e; exact .apart (Marked.next h hy r) (Marked.next h' hy r')
  induction hy with
  | ret a => cases e
  | coin i hy ih => cases h with
    | coin h => exact ih (h i) e far
    | apart h h' => exact fun r r' _ => far (.coin i hy) h h' r r'
  | draw z hy ih => cases h with
    | draw h => exact ih (h z) e far
    | apart h h' => exact fun r r' _ => far (.draw z hy) h h' r r'
  | fly m k => cases e; cases h with
    | fly _ h => exact h
    | apart h h' => exact fun r r' _ => far (.fly _ _) h h' r r'
end
end Moulin.Engine.Redraw
