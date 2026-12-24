import RobustTables.Proof.Coded.Plan

/-! # The game on data along a whole run -/
noncomputable section
namespace RobustTables.Coded.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Checks Accounting holding only veil Mask)
open Adaptive.Records (Scheme)
open Firm Firm.Ledger
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}

section General
variable {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f}
instance spotFintype (z : Coded.Spot G) : Fintype z.Val := match z with | .inl _ => inferInstanceAs (Fintype (Pieces G)) | .inr _ => inferInstanceAs (Fintype (Veil G))
instance spotNonempty (z : Coded.Spot G) : Nonempty z.Val := match z with | .inl _ => ⟨(0 : Pieces G)⟩ | .inr _ => ⟨(0 : Veil G)⟩
theorem spot_law (z : Coded.Spot G) : z.law = unif z.Val := by cases z <;> rfl
/-- The answers from a whole table. -/
def fromTable {Q S : Type} {R : Q → Type} {U : S → Type} (T : (s : S) → U s) : (z : Q ⊕ S) → Prog Q R (Two R U z) | .inl z => call z | .inr s => pure (T s)
theorem eager_by (eager : Eager) {Q S B α : Type} {R : Q → Type} {U : S → Type} [Fintype S] [∀ s, Fintype (U s)] [∀ s, Nonempty (U s)] [Fintype B] [Nonempty B]
    (e : B ≃ ((s : S) → U s)) (ν : (s : S) → PMF (U s)) (h : ∀ s, ν s = unif (U s)) (P : Prog (Q ⊕ S) (Two R U) α) :
    (aside ν P).Same (sample (unif B) >>= fun T => P.via (fromTable (e T))) := by
  obtain rfl : ν = fun s => unif (U s) := funext h
  refine (eager _ _ _ _ _ P).trans ((Prog.Same.sample_unif_equiv e _).symm.trans (.right _ fun T => .of_eq ?_))
  congr 1
theorem unif_pair {Q A B α : Type} {R : Q → Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (f : A × B → Prog Q R α) :
    (sample (unif (A × B)) >>= f).Same (sample (unif A) >>= fun a => sample (unif B) >>= fun b => f (a, b)) := by
  refine .trans ?_ (Prog.Same.sample_pair _ _ fun a b => f (a, b)).symm
  rw [← unif_prod]
end General
variable (Y C) in
/-- A whole table of streams is a value for each label. -/
def tabs : Y.Streams C ≃ ((z : Label Y C) → z.Val) where
  toFun := tab
  invFun g := (fun j st => g (.inl (j, st)), fun j sm => g (.inr (j, sm)))
  left_inv _ := rfl
  right_inv g := by funext z; cases z <;> rfl
/-- The values under labels of both tables. -/
abbrev Twice : Label Y C ⊕ Label Y C → Type := Two Coded.Spot.Val Coded.Spot.Val
instance twiceFintype (z : Label Y C ⊕ Label Y C) : Fintype (Twice z) := match z with | .inl z => spotFintype z | .inr z => spotFintype z
instance twiceNonempty (z : Label Y C ⊕ Label Y C) : Nonempty (Twice z) := match z with | .inl z => spotNonempty z | .inr z => spotNonempty z
variable (Y C) in
/-- The hidden and the known table as one. -/
def pairs : Y.Streams C × Y.Streams C ≃ ((z : Label Y C ⊕ Label Y C) → Twice z) where
  toFun u := fun | .inl z => tab u.2 z | .inr z => tab u.1 z
  invFun g := ((tabs Y C).symm fun z => g (.inr z), (tabs Y C).symm fun z => g (.inl z))
  left_inv _ := rfl
  right_inv g := by funext z; rcases z with (z | z) | (z | z) <;> rfl

theorem drawing_same (eager : Eager) {α : Type} (x : Prog (Inside Y C ⊕ Y.Γ.Call p.N) (Two Inside.Val (Scheme.Call.Reply Y.Γ p.N)) α) :
    ((drawing x).via renamed).Same (sample (unif (Y.Streams C)) >>= fun t => sample (unif (Y.Streams C)) >>= fun T => x.via (tabled T t)) := by
  rw [drawing]
  refine ((eager_by eager (U := Twice) (pairs Y C) _ (fun z => by rcases z with z | z <;> exact spot_law z) _).via renamed).trans ?_
  rw [via_bind, via_sample]
  refine (unif_pair _).trans (.right _ fun t => .right _ fun T => .of_eq ?_)
  rw [via_via, via_via]
  congr 1
  funext z
  rcases z with (z | z | z) | z
  · simp only [lift, via_call, tabled, fromTable]
  · simp only [own, via_call, tabled, fromTable]; rfl
  · simp only [own, via_call, tabled, fromTable]; rfl
  · simp only [lift, via_call, tabled, fromTable]

theorem gameSame_of (eager : Eager) (follows : Follows) (kept : Kept) (a : GameProve) (b : GameAnswer) (c : GameRest) : GameSame := by
  intro p X _ Y _ C C' Q key α A test ok
  rw [tested]
  refine (drawing_same eager _).trans ?_
  rw [Ledger.tested]
  refine .right _ fun t => ?_
  simp only [decoded, serve_seq, serve_sample, bind_map_left, via_bind, via_sample, LawfulMonad.bind_assoc]
  refine .right _ fun T => ?_
  have run := follows _ _ _ _ _ α _ _ (fun x s => (steps (host C' Q key x s)).via (tabled T t))
    (fun x s => ((decoding T x).serve (Ledger.host C' Q key) s).via (Accounting.real (fun r g e => lift (extra (.inl (.step r g e)))) t.1 t.2))
    (fun s => (s.1, s.2.read T)) id (fun s => s.2.Good) (fun x s s' good e => by
      subst e
      by_cases h : IsProve x
      · exact (a p X Y C C' Q key T t x s.1 s.2 ok h good).imp (fun e => e.trans (.of_eq (id_map' _).symm)) id
      by_cases h' : IsAnswer x
      · exact (b p X Y C C' Q key T t x s.1 s.2 ok h' good).imp (fun e => e.trans (.of_eq (id_map' _).symm)) id
      · exact (c p X Y C C' Q key T t x s.1 s.2 ok ⟨h, h'⟩ good).imp (fun e => e.trans (.of_eq (id_map' _).symm)) id)
    A (({}, {}, {}), {}) (({}, {}, {}), {}) nofun rfl
  have end' := run.left fun r => lift (V := Scheme.Call.Reply Y.Γ p.N) (routed (Y := Y) (C := C) (test r.1 r.2.1.1 r.2.1.2.1.toCore r.2.1.2.2))
  simp only [bind_map_left] at end'
  rw [steps, via_serve, via_serve, serve_via, via_serve]
  simp only [(kept p X Y C T t).1]
  exact end'

end RobustTables.Coded.Sworn
