import Graupel.Adaptive.Quantum.Proof.Strong.Plan
/-! # The strong forms, the join: the record of points on the game on sums -/
noncomputable section
namespace Graupel.Falls.Wide.Pointed
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Scene Judge
open Graupel.Falls.Wide.Steady (eagerExtra gather points toss pieces still_behind)
open Graupel.Release.Marks (Points)
open scoped ENNReal
attribute [local irreducible] each
variable {E : Evaluator} {α β : Type}

/-! ## Programs that make allowed calls alone -/
section
variable {Q : Type} {R : Q → Type} (A : Q → Prop)
/-- Each call is allowed, and each result meets L. -/
def Only (L : α → Prop) : Prog Q R α → Prop
  | .ret a => L a
  | .draw d k => ∀ b ∈ d.support, Only L (k b)
  | .ask x k => A x ∧ ∀ r, Only L (k r)
variable {A} {L : α → Prop} {p : Prog Q R α}
theorem Only.bind {M : β → Prop} {f : α → Prog Q R β} (h : Only A L p) (k : ∀ a, L a → Only A M (f a)) : Only A M (p >>= f) := by
  induction p with
  | ret a => exact k a h
  | draw q g ih => exact fun b v => ih b (h b v)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.and {M : α → Prop} (h : Only A L p) (l : Leaves M p) : Only A (fun a => L a ∧ M a) p := by
  induction p with
  | ret a => exact ⟨h, l⟩
  | draw q g ih => exact fun b v => ih b (h b v) (l b)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r) (l r)⟩
theorem Only.mono {M : α → Prop} (h : Only A L p) (k : ∀ a, L a → M a) : Only A M p := by
  simpa only [bind_pure] using h.bind (f := pure) k
theorem Only.map {M : β → Prop} {f : α → β} (h : Only A L p) (k : ∀ a, L a → M (f a)) : Only A M (f <$> p) := h.bind k
theorem Only.holds {τ : Type} {H : (x : Q) → τ → PMF (R x × τ)} {T : τ → Prop} (step : ∀ x, A x → ∀ w, T w → ∀ r ∈ (H x w).support, T r.2)
    (h : Only A L p) : ∀ w, T w → ∀ r ∈ (lawWith H p w).support, L r.1 ∧ T r.2 := by
  induction p with
  | ret a => intro w t r u; obtain rfl := (PMF.mem_support_pure_iff ..).1 u; exact ⟨h, t⟩
  | draw q g ih => intro w t r u; obtain ⟨b, v, u⟩ := (PMF.mem_support_bind_iff ..).1 u; exact ih b (h b v) w t r u
  | ask x g ih => intro w t r u; obtain ⟨b, v, u⟩ := (PMF.mem_support_bind_iff ..).1 u; exact ih b.1 (h.2 _) b.2 (step x h.1 w t b v) r u
/-- The same, with no condition on results. -/
abbrev Free (A : Q → Prop) (p : Prog Q R α) : Prop := Only A (fun _ => True) p
theorem free_pure (a : α) : Free (R := R) A (pure a) := trivial
theorem free_sample (d : PMF α) : Free (R := R) A (sample d) := fun _ _ => trivial
theorem free_each : ∀ {n : ℕ} {f : Fin n → Prog Q R α}, (∀ i, Free A (f i)) → Free A (each n f)
  | 0, _, _ => by unfold each; trivial
  | _ + 1, _, h => by unfold each; exact (h 0).bind fun _ _ => (free_each fun i => h i.succ).bind fun _ _ => trivial
theorem free_ite {c : Prop} [Decidable c] {q : Prog Q R α} (h : Free A p) (h' : Free A q) : Free A (if c then p else q) := by
  split_ifs; exacts [h, h']
theorem free_elim {o : Option β} {f : β → Prog Q R α} (h : Free A p) (h' : ∀ b, Free A (f b)) : Free A (o.elim p f) := by
  cases o; exacts [h, h' _]
theorem free_map {f : α → β} (h : Free A p) : Free A (f <$> p) := h.map fun _ _ => trivial
theorem free_bind {f : α → Prog Q R β} (h : Free A p) (h' : ∀ a, Free A (f a)) : Free A (p >>= f) := h.bind fun a _ => h' a
theorem Free.leaves (h : Free A p) (l : Leaves L p) : Only A L p := (h.and l).mono fun _ => And.right
/-- This as a judgement on one program. -/
def only (A : Q → Prop) : Judge R R where
  W := Unit
  J _ p _ post := Only A (fun a => ∃ b, post a b ()) p
  ret h := ⟨_, h⟩
  bind h k := h.bind fun a ⟨b, u⟩ => k a b _ u
  draw _ _ _ _ k := k
end

/-! ## The record as a function of the replies -/
variable (G : Scene E)
/-- The point that a rounded w picks. -/
def pointV (mu : Bytes) (w : Rounded) : Option Bytes :=
  let y := rankedPoints G.P.T.A mu w; (firstGood fun j => sampleInBall (hashV G.top (take 48 (hashV G.top (y j))))).map y
def next (t t' : Low) (p : Points) : (x : Sums.Call) → x.Reply → Points
  | .moment y, some w => { p with point := update p.point y.τ (pointV G (digestV G.top G.P.T.pk y.m) (roundTo 14 (w + y.uo) + y.sh)) }
  | .lock τ .., _ => if t.2.length < t'.2.length then { p with freed := τ :: p.freed } else p
  | _, _ => p
def star (x : Sums.Call) (w : Low × Points) : PMF (x.Reply × Low × Points) :=
  (G.sums x w.1).map fun r => (r.1, r.2, next G w.1 r.2 w.2 x r.1)
def under := Up.beside G.own (star G)
theorem forget (p : Wide.Below α) (w : Low × Points) : lawWith G.right p w.1 = (lawWith (under G) p w).map fun r => (r.1, r.2.1) := by
  refine (lawWith_abs Prod.fst (fun y w => ?_) p w).symm
  rcases y with x | z
  · exact ((PMF.map_comp ..).trans (PMF.map_id _))
  · exact PMF.pure_map ..
/-- The test for a release holds at all honest signers of the attempt. -/
def Opens (t : Low) (τ : Sign.Name) (l' : Fin P4) : Prop := ∃ h, t.1.kept τ = some h ∧
  ∀ k ∈ h.x.S \ t.1.fallen, Sums.Holds E G.P.T G.κ.1.x' k (E.eval G.P.T h.α) h.x.τ.2 h.c l'
variable (N : Sign.Name → Fin P4 → Prop)
/-- No w is fixed, and a lock is asked for only where N holds. -/
def Allowed : Sums.Call ⊕ Wide.Cell → Prop | .inl (.moment _) => False | .inl (.lock τ _ l' _) => N τ l' | _ => True
/-- The points stay, and each new entry comes from such a lock, which opened. -/
structure Noted (w w' : Low × Points) : Prop where
  (point : w'.2.point = w.2.point) (kept : w'.1.1.kept = w.1.1.kept) (fallen : w.1.1.fallen ⊆ w'.1.1.fallen)
  freed : ∀ τ ∈ w'.2.freed, τ ∈ w.2.freed ∨ ∃ l', N τ l' ∧ Opens G w'.1 τ l'
theorem Noted.refl (w) : Noted G N w w := ⟨rfl, rfl, Subset.rfl, fun _ => .inl⟩
variable {G N}
theorem took {t t' : Sums.Tries (Vec 5 Fq)} {H f} (e : t.take H f = some t') : t'.kept = t.kept ∧ t'.fallen = t.fallen := by
  unfold Sums.Tries.take at e; dsimp only at e; split_ifs at e; cases e; exact ⟨rfl, rfl⟩
theorem noted_step {w₀} (y) (a : Allowed N y) (w) (h : Noted G N w₀ w) : ∀ r ∈ (under G y w).support, Noted G N w₀ r.2 := by
  rcases y with x | z
  swap; · intro r u; obtain rfl := (PMF.mem_support_pure_iff ..).1 u; exact h
  intro r u
  obtain ⟨⟨t, l⟩, p⟩ := w
  obtain ⟨r, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
  clear u
  have all : Leaves (fun r : x.Reply × Low => r.2.1.kept = t.kept ∧ t.fallen ⊆ r.2.1.fallen ∧
      ∀ τ j l' c, x = .lock τ j l' c → l.length < r.2.2.length → Opens G r.2 τ l') (G.real.serve E G.P.T G.n x (t, l)) := by
    clear v
    rcases x with _ | _ | _ | _ | _ | ⟨τ, j, l', c⟩ | _ | _ <;> simp only [Sums.Code.serve]
    case moment => exact a.elim
    case ora => exact leaves_map _ fun _ => ⟨rfl, Subset.rfl, nofun⟩
    case more =>
      split_ifs; swap; · exact ⟨rfl, Subset.rfl, nofun⟩
      exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨rfl, Subset.rfl, nofun⟩
    case tell =>
      repeat' split
      all_goals first | exact ⟨rfl, Subset.rfl, nofun⟩ | skip
      rename_i e _; exact leaves_map _ fun _ => ⟨(took e).1, (took e).2.ge, nofun⟩
    case «seal» =>
      repeat' split
      all_goals first | exact ⟨rfl, Subset.rfl, nofun⟩ | skip
      rename_i e; exact leaves_map _ fun _ => ⟨(took e).1, (took e).2.ge, nofun⟩
    case fall => split_ifs; exacts [leaves_map _ fun _ => ⟨rfl, subset_insert .., nofun⟩, ⟨rfl, Subset.rfl, nofun⟩]
    case look => split_ifs; exacts [leaves_map _ fun _ => ⟨rfl, Subset.rfl, nofun⟩, ⟨rfl, Subset.rfl, nofun⟩]
    case lock =>
      repeat' split
      all_goals first | exact ⟨rfl, Subset.rfl, fun _ _ _ _ _ q => (lt_irrefl _ q).elim⟩ | skip
      rename_i h keys e₁ _ _ t' e _
      refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_)
        (P := fun r => l.length < r.2.length → ∀ k ∈ h.x.S \ t.fallen, Sums.Holds E G.P.T G.κ.1.x' k (E.eval G.P.T h.α) h.x.τ.2 h.c l')
        fun r q => ⟨(took e).1, (took e).2.ge, ?_⟩
      · show l.length < List.length (ite _ _ _) → _
        split_ifs with q; exacts [fun _ => q, fun d => (lt_irrefl _ d).elim]
      · rintro _ _ _ _ ⟨⟩ d
        exact ⟨h, (congrFun (took e).1 τ).trans e₁, (took e).2 ▸ q d⟩
  obtain ⟨k, f, o⟩ := fixed_leaves all r v
  have old (τ) (q : τ ∈ p.freed) : τ ∈ w₀.2.freed ∨ ∃ l', N τ l' ∧ Opens G r.2 τ l' := (h.freed τ q).imp_right fun ⟨l', a, h', b, c⟩ =>
    ⟨l', a, h', k ▸ b, fun j u => c j (sdiff_subset_sdiff Subset.rfl f u)⟩
  have same (e : next G (t, l) r.2 p x r.1 = p) : Noted G N w₀ (r.2, next G (t, l) r.2 p x r.1) := by
    rw [e]; exact ⟨h.point, k.trans h.kept, h.fallen.trans f, old⟩
  clear v
  rcases x with _ | _ | _ | _ | _ | ⟨τ, j, l', c⟩ | _ | _
  case moment => exact a.elim
  case lock =>
    by_cases q : l.length < r.2.2.length
    swap; · exact same (if_neg q)
    have e : next G (t, l) r.2 p (.lock τ j l' c) r.1 = { p with freed := τ :: p.freed } := if_pos q
    rw [e]
    exact ⟨h.point, k.trans h.kept, h.fallen.trans f, List.forall_mem_cons.2 ⟨.inr ⟨l', a, o _ _ _ _ rfl q⟩, old⟩⟩
  all_goals exact same rfl
theorem Only.noted {L : α → Prop} {p : Wide.Below α} (h : Only (Allowed N) L p) (w) :
    ∀ r ∈ (lawWith (under G) p w).support, L r.1 ∧ Noted G N w r.2 := h.holds noted_step w (.refl G N w)
end Graupel.Falls.Wide.Pointed
