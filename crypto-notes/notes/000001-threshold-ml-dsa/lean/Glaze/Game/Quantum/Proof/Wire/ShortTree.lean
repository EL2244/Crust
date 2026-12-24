import Glaze.Game.Quantum.Proof.Tosses.Packed
import Glaze.Game.Quantum.Proof.Joined.Tools
import Quantum.Extract.Statement
/-! # A tree whose calls are sent on by a fixed route -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Short
open Common hiding Vec
open Common.Hop Classical Function _root_.Quantum Sessions.Desks
variable {Q Q' Q'' Z Z₀ Z₁ Z₂ Y α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type}
  {V₂ : Z₂ → Type} {U : Y → Type} {S : Regs}

/-- Each call, classical or in a routine, is replaced by its route. -/
def reroute (ρ : (x : Q) → Prog Q' R' (R x)) : Tree S Q R α → Tree S Q' R' α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => reroute ρ (k b)
  | .ask x k => _root_.Quantum.after (ρ x) fun r => reroute ρ (k r)
  | .act m op k => .act m op fun o => reroute ρ (k o)
  | .layer l f k => .layer l (fun x => (f x).via ρ) (reroute ρ k)
variable (ρ : (x : Q) → Prog Q' R' (R x))
theorem reroute_after (p : Prog Q R β) (k : β → Tree S Q R α) : reroute ρ (_root_.Quantum.after p k) = _root_.Quantum.after (p.via ρ) fun b => reroute ρ (k b) := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg (Tree.draw q) (funext ih)
  | ask x f ih => exact (congrArg (_root_.Quantum.after (ρ x)) (funext ih)).trans (after_bind ..).symm
theorem shadow_reroute (t : Tree S Q R α) (ψ) : (reroute ρ t).shadow ψ = (t.shadow ψ).via ρ := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b ψ)
  | ask x k ih => exact (shadow_after ..).trans (congrArg (ρ x).bind (funext fun r => ih r ψ))
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun o => ih o _)
  | layer l f k ih =>
    show _root_.Quantum.every _ >>= _ = Prog.via ρ (_root_.Quantum.every f >>= _)
    rw [Common.via_bind, _root_.Quantum.every, _root_.Quantum.every, Common.via_map, via_each]
    exact congrArg _ (funext fun v => ih _)
theorem skel_reroute (t : Tree S Q R α) : (reroute ρ t).skel = t.skel.via ρ := by
  induction t with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact (skel_after ..).trans (congrArg (ρ x).bind (funext ih))
  | act m op k ih => exact congrArg (Prog.draw _) (funext ih)
  | layer l f k ih => exact ih
theorem serve_after (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (fin : α → σ → Prog Q' R' γ) (p : Prog Q R β) (k : β → Tree S Q R α) (s : σ) :
    (_root_.Quantum.after p k).serve h fin s = _root_.Quantum.after (p.serve h s) fun r => (k r.1).serve h fin r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg (Tree.draw q) (funext fun b => ih b s)
  | ask x f ih => exact (congrArg (_root_.Quantum.after (h x s)) (funext fun r => ih r.1 r.2)).trans (after_bind ..).symm
theorem serve_reroute (h : (x : Q') → σ → Prog Q'' R'' (R' x × σ)) (fin : α → σ → Prog Q'' R'' γ) (t : Tree S Q R α) (s : σ) :
    (reroute ρ t).serve h fin s = t.serve (fun x s => (ρ x).serve h s) fin s := by
  induction t generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b s)
  | ask x k ih => exact (serve_after ..).trans (congrArg (_root_.Quantum.after _) (funext fun r => ih r.1 r.2))
  | act m op k ih => exact congrArg (Tree.act m op) (funext fun o => ih o s)
  | layer l f k ih => exact congrArg₂ (Tree.layer l) (funext fun x => by rw [Common.serve_via]) (ih s)
theorem reroute_serve (ρ' : (x : Q') → Prog Q'' R'' (R' x)) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (fin : α → σ → Prog Q' R' γ) (t : Tree S Q R α) (s : σ) :
    reroute ρ' (t.serve h fin s) = t.serve (fun x s => (h x s).via ρ') (fun a s => (fin a s).via ρ') s := by
  induction t generalizing s with
  | ret a => exact reroute_after ..
  | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b s)
  | ask x k ih => exact (reroute_after ..).trans (congrArg (_root_.Quantum.after _) (funext fun r => ih r.1 r.2))
  | act m op k ih => exact congrArg (Tree.act m op) (funext fun o => ih o s)
  | layer l f k ih => exact congrArg₂ (Tree.layer l) (funext fun x => by rw [Common.via_map, Common.via_serve]) (ih s)
/-- A host that commutes with two routes. -/
theorem serve_commutes {G G' : Type} {RG : G → Type} {RG' : G' → Type} {ρ' : (x : G) → Prog G' RG' (RG x)} {h : (x : Q) → σ → Prog G RG (R x × σ)}
    {h' : (x : Q') → σ → Prog G' RG' (R' x × σ)} (e : ∀ x s, (ρ x).serve h' s = (h x s).via ρ') (t : Tree S Q R α) (s : σ) :
    (reroute ρ t).serve h' (fun a _ => pure a) s = reroute ρ' (t.serve h (fun a _ => pure a) s) := by
  rw [serve_reroute, reroute_serve, funext₂ e]; rfl
/-- A host that keeps its state on the calls of a route. -/
theorem serve_still {g : (z : Z) → Prog Q R (V z)} {g' : (z : Z) → Prog Q' R' (V z)} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {s : σ}
    (e : ∀ z, (g z).serve h s = (·, s) <$> g' z) (p : Prog Z V β) : (p.via g).serve h s = (·, s) <$> p.via g' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih =>
    show Prog.serve h (g z >>= _) s = _ <$> (g' z >>= _)
    rw [serve_seq, e, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext ih)

/-! ## The database -/
/-- The route begins with a call. -/
def Calling : Prop := ∀ x, ∃ y k, ρ x = .ask y k
section
open Extract
variable {C T H : Type}
/-- The route on the other calls of a player. -/
def past : (x : Extract.Call C T Q) → Extract.Code C T H R' (x.Reply H R)
  | .hash c => call (R := Extract.Call.Reply H R') (.hash c) | .extract t => call (R := Extract.Call.Reply H R') (.extract t) | .other x => Extract.lift (ρ x)
variable [Fintype C] [LinearOrder C] [Fintype H] [Inhabited H] {ρ} (u : Calling ρ)
include u
omit [Fintype C] [LinearOrder C] [Fintype H] in
theorem hashed_past (f : Extract.Code C T H R S.V) (D : Extract.DB C H) : Extract.hashed (f.via (past ρ)) D = Extract.hashed f D := by
  rcases f with a | ⟨q, k⟩ | ⟨c | t | x, k⟩
  · rfl
  · rfl
  · rw [show Prog.via (past ρ) (.ask (.hash c) k) = .ask (.hash c) fun y => (k y).via (past ρ) from rfl]
    simp only [Extract.hashed]
    rcases k ((D c).getD default) with a | ⟨q, k⟩ | ⟨c | t | x, k⟩
    iterate 4 rfl
    obtain ⟨y, g, e⟩ := u x
    simp only [Prog.via, past, e]; rfl
  · rfl
  · obtain ⟨y, g, e⟩ := u x
    simp only [Prog.via, past, e]; rfl
omit [Fintype C] [LinearOrder C] [Fintype H] in
theorem rest_past (f : Extract.Code C T H R S.V) : Extract.rest (f.via (past ρ)) = (Extract.rest f).via ρ := by
  let strip {Q : Type} {R : Q → Type} : (x : Extract.Call C T Q) → Prog Q R (x.Reply H R) := fun | .hash _ => pure default | .extract _ => pure none | .other x => call x
  have all (f : Extract.Code C T H R S.V) : (f.via (past ρ)).via strip = (f.via strip).via ρ := by
    rw [via_via, via_via]
    refine congrArg f.via (funext fun x => ?_)
    rcases x with c | t | x
    · rfl
    · rfl
    · show (Extract.lift (ρ x)).via strip = (call x).via ρ
      rw [Extract.lift, via_via, via_call]; exact via_self _
  rcases f with a | ⟨q, k⟩ | ⟨c | t | x, k⟩
  · rfl
  · exact all _
  · rfl
  · exact all _
  · obtain ⟨y, g, e⟩ := u x
    refine .trans ?_ (all (.ask (.other x) k))
    simp only [Prog.via, past, e]; rfl
theorem compress_past (mark : C → H → T) (t : Extract.Player S C T H R α) (L : Finset C) :
    Extract.compress mark (reroute (past ρ) t) L = reroute ρ (Extract.compress mark t L) := by
  have lifted {β : Type} (p : Prog Q' R' β) (k : β → Extract.Player S C T H R' α) (L) : Extract.compress mark (_root_.Quantum.after (Extract.lift p) k) L = _root_.Quantum.after p fun b => Extract.compress mark (k b) L := by
    induction p with
    | ret a => rfl
    | draw q f ih => exact congrArg (Tree.draw q) (funext ih)
    | ask x f ih => exact congrArg (Tree.ask x) (funext ih)
  induction t generalizing L with
  | ret a => rfl
  | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b L)
  | ask x k ih =>
    rcases x with c | t | x
    · exact congrArg (Tree.act _ _) (funext fun o => ih _ _)
    · exact congrArg (Tree.act _ _) (funext fun o => ih _ _)
    · exact (lifted ..).trans (congrArg (_root_.Quantum.after _) (funext fun r => ih r L))
  | act m op k ih => exact congrArg (Tree.act m _) (funext fun o => ih o L)
  | layer l f k ih =>
    have a : Extract.adds l (fun x => (f x).via (past ρ)) = Extract.adds l f := by funext z z'; simp only [Extract.adds, hashed_past u]
    show Tree.act 0 (fun _ => Extract.query L l _) _ = Tree.act 0 (fun _ => Extract.query L l f) _
    rw [Extract.query, a, ← Extract.query]
    exact congrArg (Tree.act 0 _) (funext fun _ => congrArg₂ (Tree.layer (S := Extract.regs S C H) l) (funext fun x => rest_past (S := Extract.regs S C H) u (f x)) (ih L))
end

/-! ## Routes on one family among others, and two routes with one distribution -/
variable (τ : (z : Z₀) → Prog Z V (V₀ z))
/-- The route on the right family, and on the left one. -/
def own (R : Q → Type) : (x : Q ⊕ Z₀) → Prog (Q ⊕ Z) (Two R V) (Two R V₀ x)
  | .inl x => call (R := Two R V) (.inl x)
  | .inr z => (τ z).via fun y => call (R := Two R V) (.inr y)
def wider (U : Y → Type) : (x : Z₀ ⊕ Y) → Prog (Z ⊕ Y) (Two V U) (Two V₀ U x)
  | .inl z => (τ z).via fun y => call (R := Two V U) (.inl y)
  | .inr y => call (R := Two V U) (.inr y)
variable {τ}
theorem Calling.own (u : Calling τ) : Calling (own τ R) := by
  rintro (x | z)
  · exact ⟨_, _, rfl⟩
  · obtain ⟨y, k, e⟩ := u z; exact ⟨.inr y, _, by rw [Short.own, e]; rfl⟩
theorem Calling.wider (u : Calling τ) : Calling (wider τ U) := by
  rintro (z | y)
  · obtain ⟨y, k, e⟩ := u z; exact ⟨.inl y, _, by rw [Short.wider, e]; rfl⟩
  · exact ⟨_, _, rfl⟩
/-- Each program has one distribution under both routes. -/
def Trades (ν₁ : (z : Z₁) → PMF (V₁ z)) (τ₁ : (z : Z₀) → Prog Z₁ V₁ (V₀ z)) (ν₂ : (z : Z₂) → PMF (V₂ z)) (τ₂ : (z : Z₀) → Prog Z₂ V₂ (V₀ z)) : Prop :=
  ∀ (β : Type) (p : Prog Z₀ V₀ β), lazy ν₁ (p.via τ₁) (fun _ => none) = lazy ν₂ (p.via τ₂) fun _ => none
theorem serve_own (g : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z₀) (Two R V₀) β) (s : σ) :
    (p.via (own τ R)).serve (inlined g) s = (p.serve (inlined g) s).via τ := by
  rw [Common.serve_via, Common.via_serve]
  refine congrArg (Prog.serve · p s) (funext₂ fun y s => ?_)
  rcases y with x | z
  · exact congrArg (Prog.draw _) (funext fun _ => rfl)
  · refine (serve_still (g' := call) (fun _ => rfl) _).trans ?_
    rw [via_self, inlined, Common.via_map, via_call]
variable {ν₁ : (z : Z₁) → PMF (V₁ z)} {τ₁ : (z : Z₀) → Prog Z₁ V₁ (V₀ z)} {ν₂ : (z : Z₂) → PMF (V₂ z)} {τ₂ : (z : Z₀) → Prog Z₂ V₂ (V₀ z)}
theorem Trades.same (u : Trades ν₁ τ₁ ν₂ τ₂) (p : Prog (Q ⊕ Z₀) (Two R V₀) β) :
    Same (aside ν₁ (p.via (own τ₁ R))) (aside ν₂ (p.via (own τ₂ R))) := fun _ g s => by
  rw [lawWith_aside, lawWith_aside, serve_own, serve_own, u]
theorem both_laws (ν₁ : (z : Z₁) → PMF (V₁ z)) (ν₂ : (z : Z₂) → PMF (V₂ z)) : both ν₁ ν₂ = laws ν₁ ν₂ := funext fun y => by cases y <;> rfl
theorem Trades.left (u : Trades ν₁ τ₁ ν₂ τ₂) (μ : (y : Y) → PMF (U y)) : Trades (laws μ ν₁) (own τ₁ U) (laws μ ν₂) (own τ₂ U) := fun β p => by
  rw [← ExpandA.Swap.lazy_aside, ← ExpandA.Swap.lazy_aside]
  exact ExpandA.Swap.lazy_same _ (u.same p) _
/-- The two families change places. -/
def turned : (x : Z ⊕ Y) → Two U V x.swap → Two V U x | .inl _, y | .inr _, y => y
theorem lazy_turned (ν : (z : Z) → PMF (V z)) (μ : (y : Y) → PMF (U y)) (τ : (z : Z₀) → Prog Z V (V₀ z)) (p : Prog (Z₀ ⊕ Y) (Two V₀ U) β) :
    lazy (laws ν μ) (p.via (wider τ U)) (fun _ => none) = lazy (laws μ ν) ((p.via (sent Sum.swap turned)).via (own τ U)) fun _ => none := by
  have e : Embeds (laws ν μ) (laws μ ν) Sum.swap turned := ⟨Sum.swap_leftInverse.injective, by rintro (z | y) <;> exact PMF.map_id _⟩
  rw [← e.keep, via_via, via_via]
  congr 2; funext x
  rcases x with z | y
  · show ((τ z).via _).via _ = ((τ z).via _ >>= _)
    rw [via_via]; exact (bind_pure _).symm
  · rfl
theorem Trades.right (u : Trades ν₁ τ₁ ν₂ τ₂) (μ : (y : Y) → PMF (U y)) : Trades (laws ν₁ μ) (wider τ₁ U) (laws ν₂ μ) (wider τ₂ U) := fun β p => by
  rw [lazy_turned, lazy_turned]; exact u.left μ _ _

/-! ## Counts pass back along a route of single calls -/
/-- Each call goes on as one call, and each answer is met. -/
def Single : Prop := ∀ x, ∃ (y : Q') (m : R' y → R x), Surjective m ∧ ρ x = .ask y fun r => .ret (m r)
theorem Single.own (u : Single τ) : Single (own τ R) := by
  rintro (x | z)
  · exact ⟨.inl x, id, surjective_id, rfl⟩
  · obtain ⟨y, m, s, e⟩ := u z; exact ⟨.inr y, m, s, by rw [Short.own, e]; rfl⟩
theorem Single.wider (u : Single τ) : Single (wider τ U) := by
  rintro (z | y)
  · obtain ⟨y, m, s, e⟩ := u z; exact ⟨.inl y, m, s, by rw [Short.wider, e]; rfl⟩
  · exact ⟨.inr y, id, surjective_id, rfl⟩
/-- One call under `own`, with the mark of the call that it stands for. -/
theorem single_own (u : Single τ) (c : Q → Bool) (b : Bool) (x : Q ⊕ Z₀) : ∃ (y : Q ⊕ Z) (m : Two R V y → Two R V₀ x), Surjective m ∧
    own τ R x = .ask y (fun r => .ret (m r)) ∧ Sum.elim c (fun _ => b) y = Sum.elim c (fun _ => b) x := by
  rcases x with x | z
  · exact ⟨.inl x, id, surjective_id, rfl, rfl⟩
  · obtain ⟨y, m, s, e⟩ := u z; exact ⟨.inr y, m, s, by rw [Short.own, e]; rfl, rfl⟩
theorem calls_back (u : Single τ) (c : Q → Bool) (b : Bool) {p : Prog (Q ⊕ Z₀) (Two R V₀) β} {n : ℕ}
    (h : Law.Calls (Sum.elim c fun _ => b) (p.via (own τ R)) n) : Law.Calls (Sum.elim c fun _ => b) p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun v hv => ih v (h v hv)
  | ask x k ih =>
    obtain ⟨y, m, s, e, w⟩ := single_own (R := R) u c b x
    simp only [Prog.via, e] at h
    exact ⟨w ▸ h.1, fun r => by obtain ⟨r, rfl⟩ := s r; exact ih _ (w ▸ h.2 r)⟩
theorem plain_back (u : Single τ) (c : Q → Bool) {p : Prog (Q ⊕ Z₀) (Two R V₀) β} {n : ℕ}
    (h : Law.Plain (Sum.elim c fun _ => true) (p.via (own τ R)) n) : Law.Plain (Sum.elim c fun _ => true) p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact h.elim
  | ask x k ih =>
    obtain ⟨y, m, s, e, w⟩ := single_own (R := R) u c true x
    simp only [Prog.via, e] at h
    exact ⟨w ▸ h.1, h.2.1, fun r => by obtain ⟨r, rfl⟩ := s r; exact ih _ (h.2.2 r)⟩
theorem caps_back (u : Single τ) (c : Q → Bool) {t : Tree S (Q ⊕ Z₀) (Two R V₀) α} {j q d h : ℕ} (w : (reroute (own τ R) t).Caps (Sum.elim c fun _ => true)
    (Law.Plain (Sum.elim c fun _ => true) · j) q d h) : t.Caps (Sum.elim c fun _ => true) (Law.Plain (Sum.elim c fun _ => true) · j) q d h := by
  induction t generalizing q d h with
  | ret a => trivial
  | draw p k ih => exact fun v hv => ih v (w v hv)
  | ask x k ih =>
    obtain ⟨y, m, s, e, v⟩ := single_own (R := R) u c true x
    simp only [reroute, e] at w
    exact ⟨v ▸ w.1, fun r => by obtain ⟨r, rfl⟩ := s r; exact ih _ (v ▸ w.2 r)⟩
  | act m op k ih => exact ⟨w.1, fun i => ih i (w.2 i)⟩
  | layer l f k ih => exact ⟨fun x => plain_back u c (w.1 x), w.2.1, w.2.2.1, ih w.2.2.2⟩
end Glaze.Game.Quantum.Tossing.Short
