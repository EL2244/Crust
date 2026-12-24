import Refine.MoulinSealedBound.AdaptiveMoves.Proof.AloneCode
/-! # A step reads and writes one process -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden downTable upHandle upRing upRecord upPurse upState Fills SameStep)
open MoulinMajority (decodeParts Fun Vals fixedPoint collision)
open MoulinMajority.Adaptive (Setup Party KeyInfo lossFalls forgerFallsLate)
open MoulinMajority.Adaptive.Sessions (types)
open MoulinMajority.Adaptive.Sealed (oldTypes upRequest)
open Refine.Moulin (Tables Rest upper part)
open Moulin.Proof.Box (Ora)
open Aeneas.Std moulin_majority
open scoped ENNReal
variable {G : Setup} {α : Type}

namespace Local
variable {W : Gear G} {i : Party G} {armed : List (Request (types G Unit))} {named : List (Bytes × Record G)}
  {l l₀ : ℕ → Option (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Seat G)} {p : ℕ}
/-- The desk u, with the other processes taken from l. -/
def beside (l : ℕ → Option (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Seat G)) (p : ℕ) (y : Said G × Desk G) : Said G × Desk G := (y.1, { y.2 with procs := update l p (y.2.procs p) })
/-- The order touches process p alone. -/
def At (p : ℕ) : Command (types G Unit) ⊕ Order G → Prop
  | .inl _ => True | .inr (.start q ..) | .inr (.give q _) | .inr (.feed q _) => q = p | .inr (.copy q q') => q = p ∧ q' = p
theorem over_same (h : l₀ p = l p) (y : Said G) (a s) : (pure (y, (⟨a, s, l⟩ : Desk G)) : Acts G _) = beside l p <$> pure (y, ⟨a, s, l₀⟩) := by
  simp only [map_pure, beside, h, update_eq_self]
theorem over_put (y : Said G) (a s o) : (pure (y, (⟨a, s, update l p o⟩ : Desk G)) : Acts G _) = beside l p <$> pure (y, ⟨a, s, update l₀ p o⟩) := by
  simp only [map_pure, beside, update_self]
theorem bind_over {β γ δ : Type} {u : Acts G β} {f : β → Acts G δ} {f₀ : β → Acts G γ} {g : γ → δ} (h : ∀ x, f x = g <$> f₀ x) : u >>= f = g <$> (u >>= f₀) := by
  rw [_root_.map_bind]; exact congrArg _ (funext h)
theorem ite_over {γ δ : Type} {c : Prop} {_ : Decidable c} {a b : Acts G δ} {a₀ b₀ : Acts G γ} {g : γ → δ} (h : a = g <$> a₀) (h' : b = g <$> b₀) :
    (if c then a else b) = g <$> (if c then a₀ else b₀) := by split_ifs; exacts [h, h']
theorem give_over (h : l₀ p = l p) (x) : Desk.give W i ⟨armed, named, l⟩ p x = beside l p <$> Desk.give W i ⟨armed, named, l₀⟩ p x := by
  have no := over_same h {} armed named
  simp only [Desk.give, h]
  rcases l p with _ | a
  · exact no
  refine bind_over fun y => ?_
  rcases y with _ | ⟨w, b, y⟩
  exacts [no, over_put ..]
theorem step_over (h : l₀ p = l p) (x) (hx : At p x) : Desk.step W i ⟨armed, named, l⟩ x = beside l p <$> Desk.step W i ⟨armed, named, l₀⟩ x := by
  have no := over_same h {} armed named
  rcases x with c | ⟨q, t, s, parts⟩ | ⟨q, q'⟩ | ⟨q, x⟩ | ⟨q, y⟩
  · cases c <;> exact over_same h ..
  · subst hx
    have e : Desk.holds W i ⟨armed, named, l⟩ t parts = Desk.holds W i ⟨armed, named, l₀⟩ t parts := rfl
    simp only [Desk.step, e, h]
    generalize Desk.holds W i ⟨armed, named, l₀⟩ t parts = o
    rcases o with _ | y
    · exact no
    exact ite_over (bind_over fun ok => ite_over no (bind_over fun u => bind_over fun c => over_put ..)) no
  · obtain ⟨rfl, rfl⟩ := hx
    simp only [Desk.step, update_eq_self, ite_self]
    exact no
  · subst hx; exact give_over h x
  · subst hx
    simp only [Desk.step, h, give_over h, _root_.map_bind, bind_map_left, map_pure]
    refine congrArg _ (funext fun x => congrArg _ (funext fun z => congrArg pure ?_))
    obtain ⟨⟨w, _⟩, _⟩ := z
    cases w <;> simp only [beside, Desk.face, Desk.byPlace, update_self]
theorem order_at (o : (z : Octet G) → Octet.Ans G z) (pk cx l) (x : Given G) (h : place x = some p) :
    At p (Hop.eval o ((upBidden x).elim (pure ∘ .inl) fun b => .inr <$> order pk cx i l b : Octets G (Command (types G Unit) ⊕ Order G))) := by
  rcases x with c | ⟨q, task, period, u, joins⟩ | _ | ⟨q, y⟩ | ⟨q, k, report, y⟩
  · trivial
  all_goals cases h
  all_goals simp only [upBidden, Sum.map_inr, Sum.elim_inr, Hop.eval_map, MoulinMajority.Sealed.OnBytes.Moves.Making.Bid.up]
  · rw [order]; unfold startOn
    repeat' first | exact ⟨rfl, rfl⟩ | exact rfl | rw [Hop.eval_map] | split
  · cases y <;> first | exact rfl | (simp only [MoulinMajority.Sealed.OnBytes.Feed.up, order, Hop.eval_pure]; split_ifs; exacts [⟨rfl, rfl⟩, rfl])
  · rw [order]; erw [Hop.eval_map]; split_ifs; exacts [rfl, ⟨rfl, rfl⟩]
theorem eval_link {T : Site} {K : MoulinMajority.Kem} (o) (bad u) (p : Octets G α) : Hop.eval o ((onOracles p).serve ((onBytes T K G).link bad i) u) = (Hop.eval o p, u) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask z k ih => exact ih _
theorem serve_map' {Q Q' σ β γ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : β → γ) (u : Prog Q R β) (s) :
    (f <$> u).serve h s = (fun y => (f y.1, y.2)) <$> u.serve h s := Law.serve_bind ..
end Local
open Local in
theorem alonePart : AlonePart := fun G x p hx => by
  refine ⟨fun T X pk i seed hedge d => step_back (l₀ := (alone d p).procs) (if_pos rfl) x ?_, fun T K o i s d => ?_⟩
  · rcases x with c | _ | _ | _ | _ <;> first | trivial | cases hx
    all_goals rfl
  obtain ⟨armed, named, l⟩ := d
  have at' := fun cx => order_at (i := i) o s.2.pk cx (named.map fun y => (y.1, y.2.1)) x hx
  unfold stepAt
  dsimp only
  erw [eval_link, eval_link]
  simp only [Hop.eval_bind, Hop.eval_map, apart]
  generalize Hop.eval o (T.cohorts s.2.pk) = cx at at' ⊢
  have a := at' cx
  generalize Hop.eval o ((upBidden x).elim (pure ∘ .inl) fun b => .inr <$> order s.2.pk cx i (named.map fun y => (y.1, y.2.1)) b : Octets G (Command (types G Unit) ⊕ Order G)) = y at a ⊢
  simp only [running, step_over (l := l) (l₀ := fun q => if q = p then l p else none) (if_pos rfl) y a, Hop.via_map, serve_map', Hop.eval_map]
  rfl
end Refine.MoulinSealedBound.AdaptiveMoves
