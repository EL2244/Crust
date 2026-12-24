-- Counterpart under static corruption: `MoulinMajority.Proof.LinkMachBase`.
import Common.Hops.Proof.LawVal
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Adaptive.OnBytes.Proof.LinkWatch
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Linking.Mch
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
variable {Q Q' Z Z' α β γ σ ι : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

def At (g : (z : Z) → V z) (P : α → Prop) (p : Prog Z V α) : Prop := ∀ r ∈ (fixed g p).support, P r
variable {g : (z : Z) → V z} {P P' : α → Prop} {U : β → Prop}
theorem at_pure {a : α} (h : P a) : At g P (pure a) := fun r m => by
  rw [fixed_pure, PMF.mem_support_pure_iff] at m; exact m ▸ h
theorem at_bind {p : Prog Z V α} {f : α → Prog Z V β} (h : At g P p) (h' : ∀ a, P a → At g U (f a)) : At g U (p >>= f) := fun r m => by
  rw [fixed_bind, PMF.mem_support_bind_iff] at m
  obtain ⟨a, m, m'⟩ := m; exact h' a (h a m) r m'
theorem at_map {p : Prog Z V α} {f : α → β} (h : At g (fun a => U (f a)) p) : At g U (f <$> p) := at_bind h fun _ u => at_pure u
theorem At.mono {p : Prog Z V α} (h : At g P p) (u : ∀ a, P a → P' a) : At g P' p := fun r m => u r (h r m)
theorem at_true (p : Prog Z V α) : At g (fun _ => True) p := fun _ _ => trivial
theorem at_any {p : Prog Z V α} (h : ∀ a, P a) : At g P p := fun r _ => h r
theorem at_draw {p : PMF β} {f : β → Prog Z V α} (h : ∀ b, At g P (f b)) : At g P (.draw p f) := fun r m => by
  rw [fixed, PMF.mem_support_bind_iff] at m
  obtain ⟨b, -, m⟩ := m; exact h b r m
theorem at_self (p : Prog Z V α) : At g (· ∈ (fixed g p).support) p := fun _ m => m
theorem fixed_via (r : (z : Z) → Prog Z' V' (V z)) (g : (z : Z) → V z) (g' : (z : Z') → V' z) (h : ∀ z, fixed g' (r z) = .pure (g z))
    (p : Prog Z V β) : fixed g' (p.via r) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact (fixed_bind g' (r z) _).trans (by rw [h, PMF.pure_bind]; exact ih _)
theorem chance_zero [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V Bool) (h : ∀ g, At g (· = false) p) :
    lazy ν p (fun _ => none) true = 0 := by
  have := lazy_le ν p (pure false) (pure false) 1 0 fun g => by
    rw [(PMF.apply_eq_zero_iff _ _).2 fun m => by simpa using h g true m]; exact zero_le
  simpa [lazy_pure] using this

def Only (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw _ f => ∀ b, Only ok (f b) | .ask x f => ok x ∧ ∀ y, Only ok (f y)
variable {ok : Q → Prop}
theorem only_pure (a : α) : Only ok (pure a : Prog Q R α) := trivial
theorem only_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Only ok p) (h' : ∀ a, Only ok (f a)) : Only ok (p >>= f) := by
  show Only ok (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem only_map {p : Prog Q R α} (f : α → β) (h : Only ok p) : Only ok (f <$> p) := only_bind h fun _ => trivial
theorem only_seq {p : Prog Q R (α → β)} {q : Prog Q R α} (h : Only ok p) (h' : Only ok q) : Only ok (p <*> q) :=
  only_bind h fun _ => only_map _ h'
theorem only_mapM {l : List ι} {f : ι → Prog Q R α} (h : ∀ i, Only ok (f i)) : Only ok (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact only_bind (h i) fun _ => only_bind ih fun _ => trivial
theorem only_ite {c : Prop} [Decidable c] {p q : Prog Q R α} (h : Only ok p) (h' : Only ok q) : Only ok (if c then p else q) := by
  split_ifs <;> assumption
theorem at_only {h : (x : Q) → σ → Prog Z V (R x × σ)} (part : σ → γ) (keep : ∀ x s, ok x → At g (fun r => part r.2 = part s) (h x s))
    {p : Prog Q R α} (u : Only ok p) (s : σ) : At g (fun r => part r.2 = part s) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact at_pure rfl
  | draw p k ih => exact at_draw fun b => ih b (u b) s
  | ask x k ih => exact at_bind (keep x s u.1) fun r e => (ih r.1 (u.2 r.1) r.2).mono fun _ e' => e'.trans e

theorem serve_bind' (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := Law.serve_bind ..
theorem serve_map (h : (x : Q) → σ → Prog Z V (R x × σ)) (f : α → β) (p : Prog Q R α) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := Law.serve_bind ..
theorem serve_one (h : (x : Q) → σ → Prog Z V (R x × σ)) (x : Q) (s : σ) : (Prog.ask x .ret).serve h s = h x s := bind_pure (h x s)
theorem serve_via (r : (x : Q) → Prog Q' R' (R x)) (h : (x : Q') → σ → Prog Z V (R' x × σ)) (p : Prog Q R α) (s : σ) :
    (p.via r).serve h s = p.serve (fun x s => (r x).serve h s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (Law.serve_bind ..).trans (congrArg _ (funext fun y => ih y.1 y.2))
theorem aside_via (ν : (z : Z) → PMF (V z)) (p : Prog Q R α) : aside ν (p.via (R' := Two R V) fun y => .ask (.inl y) .ret) = p := by
  have e (T) : (p.via (R' := Two R V) fun y => .ask (.inl y) .ret).serve (keeps ν) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  rw [aside, e, Functor.map_map]; exact id_map p
variable {G : Setup} (k : Kit G)
theorem wire_run (A : ByteAdversary G α) (pk) : (wire k α).run A pk = Prod.fst <$> (A pk).serve (Wires.answer k) { pk := pk } := by
  refine Eq.trans (congrArg (aside _) ?_) (aside_via _ _)
  rw [Hop.via_map, Hop.via_serve]; rfl
theorem vault_run (b : Bool) (B : Above G α) (pk) : (vault b _ α).run B pk = (B pk).via (Vault.answer b) := by
  refine Eq.trans (congrArg (aside _) ?_) (aside_via _ _)
  show ((B pk).serve (vault b _ α).host () >>= fun r => pure r.1) = _
  induction B pk with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext ih)
  | ask x f ih =>
    refine (Law.bind_assoc ..).trans ((Law.map_bind ..).trans ?_)
    exact Eq.trans (congrArg _ (funext ih)) (Hop.via_bind _ (x.answer b) _).symm
instance oraCountable : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
instance cellCountable : ∀ z : Cell, Countable z.Ans := fun z => by rcases z with (_ | _ | _) | _ | _ | _ <;> infer_instance
instance bothCountable : ∀ z, Countable (Two Ora.Ans Cell.Ans z) := fun | .inl _ | .inr _ => inferInstance
def hostM (x : Vault G) (σ : Mach G) : Mc (x.Reply × Mach G) :=
  (fun r => (r.1, r.2, σ.2.note σ.1.1 σ.1.2.1 x r.1)) <$> (x.answer false).serve (low k) σ.1
def firstM : Mc ((Party G → Bytes) × Mach G) := (fun r => (r.1, (.init, r.2), {})) <$> begin k
theorem mach_eq (last : α → Stand G → X Bool) (fin : Bool → Mach G → Prop) : mach k last fin =
  .on (laws Ora.law Cell.law) (firstM k) (hostM k) fun a σ => (fun b => decide (fin b σ)) <$> onOra (last a σ.1.1) := rfl
end MoulinMajority.Adaptive.OnBytes.Linking.Mch
