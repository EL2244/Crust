import Moulin.Proof.Majority.Grant.UpperBase
open Common Common.Coin
noncomputable section
namespace Moulin.Proof.Taken.Grant
open Shared.Games Common List
open Common (Layer)
open Moulin.Proof.Tally (Tallies)
variable {I Q I' Q' Z E α α' β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

def Once (S T : Q → Prop) : Common.Prog Q R β → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Once S T (k b)
  | .ask x k => (S x ∧ ∀ r, Once S T (k r)) ∨ T x ∧ ∀ r, Asks S (k r)
variable {S T : Q → Prop} {S' T' : Q' → Prop}
theorem Asks.once {p : Common.Prog Q R β} (h : Asks S p) : Once S T p := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact .inl ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Once.pure (b : β) : Once S T (Pure.pure b : Common.Prog Q R β) := trivial
theorem Once.call {x : Q} (h : T x) : Once S T (Common.call x : Common.Prog Q R (R x)) := .inr ⟨h, fun _ => trivial⟩
theorem Once.late {p : Common.Prog Q R β} {f : β → Common.Prog Q R γ} (h : Asks S p) (hf : ∀ b, Once S T (f b)) : Once S T (p >>= f) := by
  induction p with
  | ret b => exact hf b
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact .inl ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Once.early {p : Common.Prog Q R β} {f : β → Common.Prog Q R γ} (h : Once S T p) (hf : ∀ b, Asks S (f b)) : Once S T (p >>= f) := by
  induction p with
  | ret b => exact (hf b).once
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact h.imp (fun h => ⟨h.1, fun r => ih r (h.2 r)⟩) fun h => ⟨h.1, fun r => (h.2 r).bind hf⟩
theorem Once.map {p : Common.Prog Q R β} {f : β → γ} (h : Once S T p) : Once S T (f <$> p) := h.early fun _ => trivial
theorem Once.ite {p p' : Common.Prog Q R β} {c : Prop} {i : Decidable c} (h : c → Once S T p) (h' : ¬ c → Once S T p') :
    Once S T (if c then p else p') := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem Once.serve {h : (x : Q) → σ → Common.Prog Q' R' (R x × σ)} {p : Common.Prog Q R β} (hp : Once S T p)
    (hS : ∀ x s, S x → Asks S' (h x s)) (hT : ∀ x s, T x → Once S' T' (h x s)) (s) : Once S' T' (p.serve h s) := by
  induction p generalizing s with
  | ret b => trivial
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact hp.elim (fun a => .late (hS x s a.1) fun r => ih r.1 (a.2 r.1) r.2)
                    fun a => .early (hT x s a.1) fun r => (a.2 r.1).serve hS r.2
theorem Once.via {f : (x : Q) → Common.Prog Q' R' (R x)} {p : Common.Prog Q R β} (hp : Once S T p) (hS : ∀ x, S x → Asks S' (f x))
    (hT : ∀ x, T x → Once S' T' (f x)) : Once S' T' (p.via f) := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact hp.elim (fun a => .late (hS x a.1) fun r => ih r (a.2 r)) fun a => .early (hT x a.1) fun r => (a.2 r).via hS

def Single (S T : Q → Prop) (p : Coin.Prog Q R β) : Prop := Once S T (ofCoins p)
theorem Coins.single {p : Coin.Prog Q R β} (h : Coins S p) : Single S T p := h.once
theorem Single.pure (b : β) : Single S T (Pure.pure b : Coin.Prog Q R β) := trivial
theorem Single.call {x : Q} (h : T x) : Single S T (Coin.call x : Coin.Prog Q R (R x)) := .inr ⟨h, fun _ => trivial⟩
theorem Single.late {p : Coin.Prog Q R β} {f : β → Coin.Prog Q R γ} (h : Coins S p) (hf : ∀ b, Single S T (f b)) :
    Single S T (p >>= f) := (congrArg (Once S T) (ofCoins_bind p f)).mpr (.late h hf)
theorem Single.early {p : Coin.Prog Q R β} {f : β → Coin.Prog Q R γ} (h : Single S T p) (hf : ∀ b, Coins S (f b)) :
    Single S T (p >>= f) := (congrArg (Once S T) (ofCoins_bind p f)).mpr (.early h hf)
theorem Single.now {x : Q} {f : R x → Coin.Prog Q R γ} (h : T x) (hf : ∀ b, Coins S (f b)) :
    Single S T (Coin.call x >>= f) := .inr ⟨h, hf⟩
theorem Single.map {p : Coin.Prog Q R β} {f : β → γ} (h : Single S T p) : Single S T (f <$> p) := h.early fun _ => trivial
theorem Single.ite {p p' : Coin.Prog Q R β} {c : Prop} {i : Decidable c} (h : c → Single S T p) (h' : ¬ c → Single S T p') :
    Single S T (if c then p else p') := by
  split
  exacts [h ‹_›, h' ‹_›]

variable {note : Q → List E} {note' : Q' → List E}
def Noted (note : Q → List E) (P : α → List E → Prop) (B : I → Common.Prog Q R α) : Prop := ∀ i, Tallies (adds note) (B i) [] P
def Among (note : Q → List E) (l : List E) : Q ⊕ Z → Prop | .inl y => note y <+ l | .inr _ => True
theorem Asks.still {p : Common.Prog (Q ⊕ Z) (Two R V) β} (h : Asks (Among note []) p) (m) :
    Tallies (Tally.below (adds note)) p m fun _ o => o = m := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | z
    · intro r
      show Tallies _ _ (note x ++ m) _
      rw [sublist_nil.1 h.1]
      exact ih r (h.2 r)
    · exact fun r => ih r (h.2 r)
theorem Once.tallies {l} {p : Common.Prog (Q ⊕ Z) (Two R V) β} (h : Once (Among note []) (Among note l) p) (m) :
    Tallies (Tally.below (adds note)) p m fun _ o => o <+ l ++ m := by
  induction p with
  | ret b => exact sublist_append_right ..
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | z <;> rcases h with h | h <;> intro r
    · show Tallies _ _ (note x ++ m) _
      rw [sublist_nil.1 h.1]
      exact ih r (h.2 r)
    · exact ((h.2 r).still _).mono fun _ _ e => e ▸ Sublist.append_right h.1 m
    · exact ih r (h.2 r)
    · exact ((h.2 r).still _).mono fun _ _ e => e ▸ sublist_append_right ..
theorem Noted.thins {P P'} {A : I → Common.Prog Q R α} (L : Layer I R α I' R' α') (f : α → α') (hA : Noted note P A)
    (first : ∀ j, Asks (Among note' []) (L.first j)) (host : ∀ x s, Once (Among note' []) (Among note' (note x)) (L.host x s))
    (last : ∀ a s, L.last a s = pure (f a)) (down : ∀ a m o, P a m → o <+ m → P' (f a) o) : Noted note' P' (L.run A) :=
  Tallies.layer L (fun _ m o => o <+ m) hA (fun j => ((first j).still _).mono fun _ _ e => e ▸ .slnil)
    (fun x s _ _ j => ((host x s).tallies _).mono fun _ _ e => e.trans (j.append_left _)) fun a s m o h j => last a s ▸ down a m o h j
end Moulin.Proof.Taken.Grant
