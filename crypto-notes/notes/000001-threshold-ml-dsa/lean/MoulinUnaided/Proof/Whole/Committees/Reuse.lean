import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawPlay
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinUnaided.Whole.Digest.Codes
import MoulinUnaided.Whole.Pairwise.Hosts
open _root_.Common Common.Hop Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Parts.Walk
open Classical Shared.Games _root_.Common
variable {I I' Q Q' Z α α' β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

def Paths : Prog Q R α → List Q → (List Q → Prop) → Prop
  | .ret _, l, E => E l
  | .draw p f, l, E => ∀ b ∈ p.support, Paths (f b) l E
  | .ask x f, l, E => ∀ r, Paths (f r) (x :: l) E
theorem Paths.imp {p : Prog Q R α} {l E E'} (h : Paths p l E) (e : ∀ l, E l → E' l) : Paths p l E' := by
  induction p generalizing l with
  | ret => exact e _ h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact fun r => ih r (h r)
def Only (good : Q' → Prop) : Prog (Q' ⊕ Z) (Two R' V) β → (β → Prop) → Prop
  | .ret b, P => P b
  | .draw _ f, P => ∀ b, Only good (f b) P
  | .ask (.inl y) f, P => good y ∧ ∀ r, Only good (f r) P
  | .ask (.inr _) f, P => ∀ r, Only good (f r) P
theorem Only.bind {good} {p : Prog (Q' ⊕ Z) (Two R' V) β} {f : β → Prog _ _ γ} {P P'} (h : Only good p P)
    (h' : ∀ b, P b → Only good (f b) P') : Only good (p >>= f) P' := by
  induction p with
  | ret b => exact h' b h
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih => cases y; exacts [⟨h.1, fun r => ih r (h.2 r)⟩, fun r => ih r (h r)]
def Trail : Prog (Q' ⊕ Z) (Two R' V) β → List Q' → (β → List Q' → Prop) → Prop
  | .ret b, l, P => P b l
  | .draw p f, l, P => ∀ b ∈ p.support, Trail (f b) l P
  | .ask (.inl y) f, l, P => ∀ r, Trail (f r) (y :: l) P
  | .ask (.inr _) f, l, P => ∀ r, Trail (f r) l P
theorem Trail.bind {p : Prog (Q' ⊕ Z) (Two R' V) β} {f : β → Prog _ _ γ} {l P P'} (h : Trail p l P)
    (h' : ∀ b l, P b l → Trail (f b) l P') : Trail (p >>= f) l P' := by
  induction p generalizing l with
  | ret b => exact h' b l h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => cases y <;> exact fun r => ih r (h r)
theorem Only.lists {good} {p : Prog (Q' ⊕ Z) (Two R' V) β} {P l} (h : Only good p P) (hl : ∀ y ∈ l, good y) :
    Trail p l fun b l => P b ∧ ∀ y ∈ l, good y := by
  induction p generalizing l with
  | ret b => exact ⟨h, hl⟩
  | draw q k ih => exact fun b _ => ih b (h b) hl
  | ask y k ih => cases y; exacts [fun r => ih r (h.2 r) (List.forall_mem_cons.2 ⟨h.1, hl⟩), fun r => ih r (h r) hl]
theorem Trail.paths {p : Prog (Q' ⊕ Z) (Two R' V) β} (ν) {l E} (h : Trail p l fun _ => E) : Paths (aside ν p) l E := by
  unfold aside
  generalize (fun _ => none : Tab V) = T
  induction p generalizing l T with
  | ret b => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb) T
  | ask y k ih =>
    rcases y with y | z
    · exact fun r => ih r (h r) T
    · simp only [Prog.serve, keeps]
      cases T z
      exacts [fun v _ => ih v (h v) _, ih _ (h _) T]
end MoulinUnaided.Whole.Parts.Walk

namespace MoulinUnaided.Whole.DigestLayer.OnHosts
open Classical _root_.Common
open MoulinUnaided.Whole.Parts.Walk (Paths)
variable {G : Setup} {It Pad Share Long P ι : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long] {A : P → Codes G It Pad Share Long}

theorem reuse_zero (hA : ∀ p l, ¬ (A p).Reused l) {D : Caller fun y : ι × P × In G It Pad Share Long => y.2.2.Val}
    (h : Paths (D ()) [] fun l => ∀ y ∈ l, ∀ z ∈ l, y.2.1 = z.2.1) : reuse A D = 0 := by
  have all (p : Prog (ι × P × In G It Pad Share Long) (fun y => y.2.2.Val) Bool) (l : List (ι × P × In G It Pad Share Long))
      (T) (h : Paths p l fun l => ∀ y ∈ l, ∀ z ∈ l, y.2.1 = z.2.1) :
      ∀ r ∈ (lazy (V := Reads (Pad := Pad) (Share := Share) (Long := Long) ι) (fun _ => unif _)
        ((·.2) <$> p.serve (fun y l => (·, y.2 :: l) <$> ask A y) (l.map (·.2))) T).support, ∀ y ∈ r, ∀ z ∈ r, y.1 = z.1 := by
    induction p generalizing l T with
    | ret a =>
      intro r e
      rw [(PMF.mem_support_pure_iff _ _).1 e]
      simp only [List.mem_map]
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      exact h y hy z hz
    | draw q f ih => exact fun r e => let ⟨b, hb, e⟩ := (PMF.mem_support_bind_iff ..).1 e; ih b l T (h b hb) r e
    | ask y f ih =>
      intro r e
      change r ∈ (lazy _ (.ask _ _) T).support at e
      unfold lazy at e
      split at e
      · exact ih _ (y :: l) T (h _) r e
      · exact let ⟨_, _, e⟩ := (PMF.mem_support_bind_iff ..).1 e; ih _ (y :: l) _ (h _) r e
  rw [reuse, odds, fixed_map, asked, fixed_aside, raise_lower]
  refine congrArg ENNReal.toReal ((PMF.apply_eq_zero_iff ..).2 fun e => ?_)
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 e
  have s := all _ [] _ h r hr
  rcases of_decide_eq_true e with ⟨y, hy, z, hz, n⟩ | ⟨y, -, u⟩
  exacts [n (s y hy z hz), hA _ _ u]
end MoulinUnaided.Whole.DigestLayer.OnHosts

namespace MoulinUnaided.Whole.Parts.Walk
open Classical Shared.Games _root_.Common
variable {I I' Q Q' Z α α' β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem Only.map {good : Q' → Prop} {p : Prog (Q' ⊕ Z) (Two R' V) β} {f : β → γ} {P : γ → Prop} (h : Only good p fun _ => True)
    (hf : ∀ b, P (f b)) : Only good (f <$> p) P := h.bind fun b _ => hf b
theorem only_via {good : Q' → Prop} {Q₀ : Type} {R₀ : Q₀ → Type} (p : Prog Q₀ R₀ β)
    {g : (x : Q₀) → Prog (Q' ⊕ Z) (Two R' V) (R₀ x)} (hg : ∀ x, Only good (g x) fun _ => True) : Only good (p.via g) fun _ => True := by
  induction p with
  | ret => trivial
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact (hg x).bind fun r _ => ih r
theorem only_serve {good : Q' → Prop} {Q₀ : Type} {R₀ : Q₀ → Type} (p : Prog Q₀ R₀ β) {τ : Type}
    {h : (x : Q₀) → τ → Prog (Q' ⊕ Z) (Two R' V) (R₀ x × τ)} (hh : ∀ x t, Only good (h x t) fun _ => True) (t : τ) :
    Only good (p.serve h t) fun _ => True := by
  induction p generalizing t with
  | ret => trivial
  | draw q k ih => exact fun b => ih b t
  | ask x k ih => exact (hh x t).bind fun r _ => ih r.1 r.2
theorem through_at (L : Layer I R α I' R' α') {κ : Type} (key : L.σ → κ) {good : κ → Q' → Prop}
    (first : ∀ i, Only (fun _ => False) (L.first i) fun _ => True)
    (host : ∀ x s, Only (good (key s)) (L.host x s) fun r => key r.2 = key s)
    (last : ∀ a s, Only (good (key s)) (L.last a s) fun _ => True) (A : I → Prog Q R α) (i) :
    Paths (L.run A i) [] fun l => ∃ c, ∀ y ∈ l, good c y := by
  have serve (p : Prog Q R α) (c s l) (hs : key s = c) (hl : ∀ y ∈ l, good c y) :
      Trail (p.serve L.host s) l fun r l => key r.2 = c ∧ ∀ y ∈ l, good c y := by
    induction p generalizing s l with
    | ret a => exact ⟨hs, hl⟩
    | draw q f ih => exact fun b _ => ih b s l hs hl
    | ask x f ih =>
      subst hs
      exact ((host x s).lists hl).bind fun r l' u => ih r.1 r.2 l' u.1 u.2
  refine Trail.paths _ (((first i).lists (l := []) nofun).bind fun y l u =>
    (serve _ (key y.2) y.2 l rfl fun q hq => (u.2 q hq).elim).bind fun r l' u' => ?_)
  exact bind_pure (L.last r.1 r.2) ▸ ((last r.1 r.2).lists (u'.1 ▸ u'.2)).bind fun _ _ w => ⟨key r.2, w.2⟩
end MoulinUnaided.Whole.Parts.Walk

namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical
open _root_.Common (ofCoins Two)
open _root_.Common (Layer Nothing)
open MoulinUnaided.Whole.Parts.Walk (Paths Only)
variable {G : Setup} {T : Kinds} {α β ι Q' : Type} {R' : Q' → Type} {I Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I R₀}
  {N : Hosts G} {K : Kem} {nb : ℕ} {f : Public N → Prf G T} {Λ : Layer I R₀ α (Public N) Nothing Bool} {S : Sight B Λ.σ}
theorem only_inside {good : Q' → Prop} (p : Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β) :
    Only good (inside (T := T) (R' := R') (N := N) Λ p) fun _ => True :=
  Parts.Walk.only_via _ fun _ _ => trivial
theorem atop_one {level : ℕ} {start : ι → Above Λ T R' (Drawn N)} {ora : Drawn N → (y : Ora N T) → Above Λ T R' y.Reply}
    {good : Drawn N → Q' → Prop} (hs : ∀ i, Only (fun _ => False) (start i) fun _ => True)
    (ho : ∀ k y, Only (good k) (ora k y) fun _ => True) (A : I × (Host N → Bytes) → Prog (Up B N) (Up.Reply B N) α) (i) :
    Paths ((atop K nb f Λ S level start ora).run A i) [] fun l => ∃ k, ∀ y ∈ l, good k y := by
  refine Parts.Walk.through_at (atop K nb f Λ S level start ora) (fun s => s.1) (fun i => (hs i).bind fun _ _ => (only_inside _).bind fun _ _ => trivial)
    (fun x s => Parts.Walk.Only.map (Parts.Walk.only_serve _ (fun y w => ?_) _) fun _ => rfl)
    (fun a s => Parts.Walk.Only.map (only_inside _) fun _ => trivial) A i
  rcases y with _ | _ | _ | _ | _ | _ | _ | _ <;> obtain ⟨m, z, v⟩ := w
  all_goals first
    | trivial
    | exact Parts.Walk.Only.map (only_inside _) fun _ => trivial
    | exact Parts.Walk.Only.map (Parts.Walk.only_via _ (ho _)) fun _ => trivial
variable (N K nb f Λ S)
theorem hosts_only {good : Q' → Prop} {Z : Type} {V : Z → Type} :
    Only good (hosts K : Prog (Q' ⊕ Z) (Two R' V) (Drawn N)) fun _ => True :=
  Parts.Walk.Only.map (fun _ => trivial) fun _ => trivial
theorem table_one (A : I × (Host N → Bytes) → Prog (Up B N) (Up.Reply B N) α) :
    Paths ((toTable N K nb f Λ S).run A ()) [] fun l => ∀ y ∈ l, ∀ z ∈ l, y.2.1 = z.2.1 := by
  refine Parts.Walk.Paths.imp (atop_one (good := fun k y => y.2.1 = k.pk) (fun _ => hosts_only N K) (fun k y => ?_) A ())
    fun l ⟨c, h⟩ y hy z hz => (h y hy).trans (h z hz).symm
  cases y
  exacts [trivial, ⟨rfl, fun _ => trivial⟩, trivial]
theorem pair_one (A : I × (Host N → Bytes) → Prog (Up B N) (Up.Reply B N) α) :
    Paths ((toPair N K nb f Λ S).run A ()) [] fun l => ∀ y ∈ l, ∀ z ∈ l, y.2.1 = z.2.1 := by
  refine Parts.Walk.Paths.imp (atop_one (good := fun k y => y.2.1 = k.pk) (fun _ => hosts_only N K) (fun k y => ?_) A ())
    fun l ⟨c, h⟩ y hy z hz => (h y hy).trans (h z hz).symm
  cases y
  exacts [trivial, fun _ => trivial, ⟨rfl, fun _ => trivial⟩]
end MoulinUnaided.Whole.Pairwise.OnHosts
