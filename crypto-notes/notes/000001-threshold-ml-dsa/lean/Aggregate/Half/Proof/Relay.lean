import Aggregate.Half.Statement.QuantumJoin
import Aggregate.Proof.QuantumPseudo
import Fips204.Proof.Derived.Around
open Quantum Quantum.Extract

/-! # Programs whose other calls are rerouted, and bounds with signed terms -/

noncomputable section
namespace Aggregate.Quantum
open Classical Common Function _root_.Quantum Aggregate.Quantum.Tables
open Quantum.Extract (Ends DB)
set_option linter.unusedSectionVars false
variable {C V W Q Q' α β γ : Type} [Fintype C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W] {K : ℕ}
  {A : Q → Type} {A' : Q' → Type} (ρ : (x : Q) → Prog Q' A' (A x))

/-- The routines, with the calls of the hash passed on. -/
def lifted : (x : Q ⊕ C) → Prog (Q' ⊕ C) (Two A' fun _ => V) (Two A (fun _ => V) x)
  | .inl x => lower (ρ x)
  | .inr c => query c
/-- A tree with its calls answered by the routines. -/
abbrev through {S : Regs} (t : Quantum.Tree S Q A α) : Quantum.Tree S Q' A' α :=
  t.serve (fun x (u : Unit) => (·, u) <$> ρ x) (fun a _ => .ret a) ()
omit [Fintype C] [Fintype V] [AddCommGroup V] in
theorem others_lower (p : Prog Q A α) : others (lower (C := C) (V := V) p) = p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
omit [Fintype C] [Fintype V] [Inhabited V] [AddCommGroup V] in
theorem lower_calls {o : Q ⊕ C → Bool} {p : Prog Q A α} {n} (h : p.Calls (fun x => o (.inl x)) n) :
    (lower (V := V) p).Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw μ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem none_calls (p : Prog Q A α) : p.Calls (fun _ => false) 0 := by
  induction p with
  | ret a => trivial
  | draw μ k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
omit [Fintype C] [Fintype V] [AddCommGroup V] in
theorem not_query {f : C → Prog (Q ⊕ C) (Two A fun _ => V) V} (h : ¬ f = query) (g : C → Prog Q' A' V) :
    ¬ (fun c => lower (g c)) = (query : C → Prog (Q' ⊕ C) (Two A' fun _ => V) V) := fun e => h (funext fun c => by
  have := lower_calls (C := C) (V := V) (o := Sum.isRight) (none_calls (g c))
  rw [congrFun e c] at this
  exact absurd this.1 (by simp))
theorem through_after {S : Regs} (p : Prog Q' A' β) (k : β → Quantum.Tree S Q' A' α) (g : β → γ) (k' : γ → Quantum.Tree S Q' A' α)
    (e : ∀ b, k' (g b) = k b) : after (g <$> p) k' = after p k := by
  induction p with
  | ret a => exact e a
  | draw μ f ih => exact congrArg (Tree.draw μ) (funext ih)
  | ask x f ih => exact congrArg (Tree.ask x) (funext ih)
theorem via_serve' (f : Prog Q A β) : Prod.fst <$> f.serve (fun x (u : Unit) => (·, u) <$> ρ x) () = f.via ρ :=
  (via_eq ρ f).symm

theorem reroute_after (r : Prog (Q ⊕ C) (Two A fun _ => V) β) (k : β → Program C V W K Q A α) :
    reroute ρ (after r k) = after (r.via (lifted ρ)) fun b => reroute ρ (k b) := by
  have two {δ : Type} (p : Prog (Q' ⊕ C) (Two A' fun _ => V) δ) (f : δ → Prog _ _ β) (k' : β → Program C V W K Q' A' α) :
      after (p.bind f) k' = after p fun x => after (f x) k' := by
    induction p with
    | ret a => rfl
    | draw μ g ih => exact congrArg (Tree.draw μ) (funext ih)
    | ask x g ih => exact congrArg (Tree.ask x) (funext ih)
  induction r with
  | ret b => rfl
  | draw μ f ih => exact congrArg (Tree.draw μ) (funext ih)
  | ask x f ih =>
    rcases x with x | c
    · exact (congrArg (after _) (funext ih)).trans (two _ _ _).symm
    · exact congrArg (Tree.ask (R := Two A' fun _ => V) (.inr c)) (funext ih)
theorem reroute_closing (fin : α → Prog (Q ⊕ C) (Two A fun _ => V) β) (p : Program C V W K Q A α) :
    reroute ρ (closing fin p) = closing (fun a => (fin a).via (lifted ρ)) (reroute ρ p) := by
  have one {δ : Type} (r : Prog (Q' ⊕ C) (Two A' fun _ => V) δ) (k : δ → Program C V W K Q' A' α) (fin') :
      closing (β := β) fin' (after r k) = after r fun x => closing fin' (k x) := by
    induction r with
    | ret a => rfl
    | draw μ g ih => exact congrArg (Tree.draw μ) (funext ih)
    | ask x g ih => exact congrArg (Tree.ask x) (funext ih)
  induction p with
  | ret a => exact reroute_after ρ _ _
  | draw μ k ih => exact congrArg (Tree.draw μ) (funext ih)
  | ask x k ih =>
    rcases x with x | c
    · exact (congrArg (after _) (funext ih)).trans (one _ _ _).symm
    · exact congrArg (Tree.ask (R := Two A' fun _ => V) (.inr c)) (funext ih)
  | act m op k ih => exact congrArg (Tree.act m op) (funext ih)
  | layer l f k ih => exact congrArg (Tree.layer l _) ih
theorem closing_map (fin : α → Prog (Q ⊕ C) (Two A fun _ => V) β) (g : β → γ) (p : Program C V W K Q A α) :
    closing (fun a => g <$> fin a) p = relabel g (closing fin p) := by
  have one (r : Prog (Q ⊕ C) (Two A fun _ => V) β) :
      (after (g <$> r) .ret : Program C V W K Q A γ) = relabel g (after r .ret) := by
    induction r with
    | ret a => rfl
    | draw μ f ih => exact congrArg (Tree.draw μ) (funext ih)
    | ask x f ih => exact congrArg (Tree.ask x) (funext ih)
  induction p with
  | ret a => exact one _
  | draw μ k ih => exact congrArg (Tree.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Tree.ask x) (funext ih)
  | act m op k ih => exact congrArg (Tree.act m op) (funext ih)
  | layer l f k ih => exact congrArg (Tree.layer l f) ih
theorem hashed_reroute (g : C → V) (out : α → β) (p : Program C V W K Q A α) :
    Quantum.Tables.hashed g out (reroute ρ p) = through ρ (Quantum.Tables.hashed g out p) := by
  have one {δ : Type} (r : Prog Q' A' δ) (k : δ → Program C V W K Q' A' α) :
      Quantum.Tables.hashed g out (after (lower r) k) = after r fun x => Quantum.Tables.hashed g out (k x) := by
    induction r with
    | ret a => rfl
    | draw μ f ih => exact congrArg (Tree.draw μ) (funext ih)
    | ask x f ih => exact congrArg (Tree.ask x) (funext ih)
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Tree.draw μ) (funext ih)
  | ask x k ih =>
    rcases x with x | c
    · exact (one _ _).trans (through_after _ _ _ _ fun b => (ih b).symm).symm
    · exact ih _
  | act m op k ih => exact congrArg (Tree.act m op) (funext ih)
  | layer l f k ih =>
    by_cases h : f = query
    · rw [reroute, if_pos h, Quantum.Tables.hashed, if_pos rfl, Quantum.Tables.hashed, if_pos h, ih]; rfl
    · rw [reroute, if_neg h, Quantum.Tables.hashed, if_neg (not_query h _), Quantum.Tables.hashed, if_neg h, ih]
      exact congrArg (Tree.layer l · _) (funext fun c => (others_lower _).trans (via_serve' ρ _).symm)
section Ordered
variable [LinearOrder C]
theorem stepped_reroute (out : α → (C → Option V) → DB C V → β) (p : Program C V W K Q A α) (R L) :
    Steps.stepped out (reroute ρ p) R L = through ρ (Steps.stepped out p R L) := by
  have one {δ : Type} (r : Prog Q' A' δ) (k : δ → Program C V W K Q' A' α) (R L) :
      Steps.stepped out (after (lower r) k) R L = after r fun x => Steps.stepped out (k x) R L := by
    induction r with
    | ret a => rfl
    | draw μ f ih => exact congrArg (Tree.draw μ) (funext ih)
    | ask x f ih => exact congrArg (Tree.ask x) (funext ih)
  induction p generalizing R L with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Tree.draw μ) (funext fun b => ih b R L)
  | ask x k ih =>
    rcases x with x | c
    · exact (one _ _ _ _).trans (through_after _ _ _ _ fun b => (ih b R L).symm).symm
    · exact congrArg (Tree.act _ _) (funext fun _ => ih _ _ _)
  | act m op k ih => exact congrArg (Tree.act m _) (funext fun i => ih i R L)
  | layer l f k ih =>
    by_cases h : f = query
    · rw [reroute, if_pos h, Steps.stepped, if_pos rfl, Steps.stepped, if_pos h, ih]; rfl
    · rw [reroute, if_neg h, Steps.stepped, if_neg (not_query h _), Steps.stepped, if_neg h, ih]
      refine congrArg₂ (Tree.layer (S := dbRegs C V W K) l) (funext fun c => ?_) rfl
      exact (others_lower _).trans (via_serve' ρ _).symm
theorem stepped_relabel (out : β → (C → Option V) → DB C V → γ) (φ : α → β) (p : Program C V W K Q A α) (R L) :
    Steps.stepped out (relabel φ p) R L = Steps.stepped (fun a => out (φ a)) p R L := by
  induction p generalizing R L with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Tree.draw μ) (funext fun b => ih b R L)
  | ask x k ih =>
    rcases x with x | c
    · exact congrArg (Tree.ask x) (funext fun r => ih r R L)
    · exact congrArg (Tree.act _ _) (funext fun _ => ih _ _ _)
  | act m op k ih => exact congrArg (Tree.act m _) (funext fun i => ih i R L)
  | layer l f k ih => rw [relabel, Steps.stepped, Steps.stepped, ih]

/-! ## Counts -/
theorem spends_reroute {ok ok'} (hok : ∀ f, ok f → ok' (f.via ρ)) {p : Program C V W K Q A α} {q d n t e}
    (hp : Spends ok p q d n t e) : Spends ok' (reroute ρ p) q d n t e := by
  have one {δ : Type} (r : Prog Q' A' δ) (k : δ → Program C V W K Q' A' α) {q d n t e} (hk : ∀ x, Spends ok' (k x) q d n t e) :
      Spends ok' (after (lower r) k) q d n t e := by
    induction r with
    | ret a => exact hk a
    | draw μ f ih => exact fun b _ => ih b
    | ask x f ih => exact ⟨Nat.zero_le _, ih⟩
  induction p generalizing q d n t e with
  | ret a => trivial
  | draw μ k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih =>
    rcases x with x | c
    · exact one _ _ fun r => ih r (hp.2 r)
    · exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
  | act m op k ih => exact ⟨hp.1, fun i => ih i (hp.2 i)⟩
  | layer l f k ih =>
    by_cases h : f = query
    · rw [Spends, if_pos h] at hp
      rw [reroute, if_pos h, Spends, if_pos rfl]
      exact ⟨hp.1, hp.2.1, ih hp.2.2⟩
    · rw [Spends, if_neg h] at hp
      rw [reroute, if_neg h, Spends, if_neg (not_query h _)]
      exact ⟨fun x => ⟨(others_lower (C := C) (V := V) _).symm ▸ hok _ (hp.1 x).1, lower_calls (none_calls _)⟩,
        hp.2.1, hp.2.2.1, ih hp.2.2.2⟩
end Ordered
theorem ends_reroute {P : α → Prop} {p : Program C V W K Q A α} (hp : Extract.Ends P p) : Extract.Ends P (reroute ρ p) := by
  have one {δ : Type} (r : Prog (Q' ⊕ C) (Two A' fun _ => V) δ) (k : δ → Program C V W K Q' A' α) (hk : ∀ x, Extract.Ends P (k x)) :
      Extract.Ends P (after r k) := by
    induction r with
    | ret a => exact hk a
    | draw μ f ih => exact fun b _ => ih b
    | ask x f ih => exact ih
  induction p with
  | ret a => exact hp
  | draw μ k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih =>
    rcases x with x | c
    · exact one _ _ fun r => ih r (hp r)
    · exact fun r => ih r (hp r)
  | act m op k ih => exact fun i => ih i (hp i)
  | layer l f k ih => exact ih hp
theorem ends_mono {S : Regs} {P P' : α → Prop} (h : ∀ a, P a → P' a) {t : Quantum.Tree S Q A α} (ht : Extract.Ends P t) : Extract.Ends P' t := by
  induction t with
  | ret a => exact h a ht
  | draw μ k ih => exact fun b hb => ih b (ht b hb)
  | ask x k ih => exact fun r => ih r (ht r)
  | act m op k ih => exact fun i => ih i (ht i)
  | layer l f k ih => exact ih ht
theorem plain_via {o : Q → Bool} {o' : Q' → Bool} (h : ∀ x, o x → Law.Plain o' (ρ x) 1) {f : Prog Q A β}
    (hf : Law.Plain o f 1) : Law.Plain o' (f.via ρ) 1 :=
  via_serve' ρ f ▸ _root_.Quantum.plain_served (k := 1) (fun x _ hx => ⟨_, h x hx, rfl⟩) hf ()
theorem once_calls {o : Q → Bool} {x : Q} {n} (f : A x → β) (h : (o x).toNat ≤ n) :
    (Prog.ask x fun r => .ret (f r) : Prog Q A β).Calls o n := ⟨h, fun _ => trivial⟩
theorem skel_reroute (p : Program C V W K Q A α) : (reroute ρ p).skel = p.skel.via (lifted ρ) := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih =>
    rcases x with x | c
    · exact (skel_after _ _).trans (congrArg (Prog.bind _) (funext ih))
    · exact congrArg (Prog.ask (R := Two A' fun _ => V) (.inr c)) (funext ih)
  | act m op k ih => exact congrArg (Prog.draw _) (funext ih)
  | layer l f k ih => exact ih
theorem law_bind {o : Q → Bool} {p : Prog Q A α} {f : α → Prog Q A β} {m n} (hp : Law.Calls o p m)
    (hf : ∀ a, Law.Calls o (f a) n) : Law.Calls o (p.bind f) (m + n) := by
  induction p generalizing m with
  | ret a => exact law_mono (hf a) (by omega)
  | draw μ k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact ⟨hp.1.trans (by omega), fun r => law_mono (ih r (hp.2 r)) (by have := hp.1; omega)⟩
/-- Three kinds of calls, with their weights under a host. -/
theorem law_serve {σ : Type} {o₁ o₂ o₃ : Q → Bool} {o' : Q' → Bool} {a b c : ℕ} {h : (x : Q) → σ → Prog Q' A' (A x × σ)}
    (hh : ∀ x s, (h x s).Calls o' (a * (o₁ x).toNat + b * (o₂ x).toNat + c * (o₃ x).toNat)) {p : Prog Q A α} {l m n : ℕ}
    (h1 : Law.Calls o₁ p l) (h2 : Law.Calls o₂ p m) (h3 : Law.Calls o₃ p n) (s : σ) :
    Law.Calls o' (p.serve h s) (a * l + b * m + c * n) := by
  induction p generalizing s l m n with
  | ret a => trivial
  | draw μ k ih => exact fun x hx => ih x (h1 x hx) (h2 x hx) (h3 x hx) s
  | ask x k ih =>
    refine law_mono (law_bind (law_calls (hh x s)) fun r => ih r.1 (h1.2 r.1) (h2.2 r.1) (h3.2 r.1) r.2) ?_
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h1.1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h2.1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h3.1
    simp only [Nat.add_sub_cancel_left, Nat.mul_add]; omega
theorem law_via {o : Q → Bool} {o' : Q' → Bool} (hh : ∀ x, (ρ x).Calls o' (o x).toNat) {p : Prog Q A α} {n : ℕ}
    (h : Law.Calls o p n) : Law.Calls o' (p.via ρ) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw μ k ih => exact fun x hx => ih x (h x hx)
  | ask x k ih => exact law_mono (law_bind (law_calls (hh x)) fun r => ih r (h.2 r)) (by have := h.1; omega)
theorem law_ends {S : Regs} {o : Q' → Bool} {σ : Type} {P : α → Prop} {h : (x : Q) → σ → Prog Q' A' (A x × σ)}
    {fin : α → σ → Prog Q' A' β} {t : Quantum.Tree S Q A α} (hE : Extract.Ends P t) {n m} (hl : ∀ r s, P r → Law.Calls o (fin r s) n) (s : σ)
    (ht : Law.Calls o (t.skel.serve h s) m) : Law.Calls o (t.serve h fin s).skel (m + n) := by
  have one {δ : Type} (r : Prog Q' A' δ) (f : δ → Prog Q' A' (α × σ)) (g : δ → Prog Q' A' β) {m}
      (u : Law.Calls o (r.bind f) m) (v : ∀ x m, Law.Calls o (f x) m → Law.Calls o (g x) (m + n)) :
      Law.Calls o (r.bind g) (m + n) := by
    induction r generalizing m with
    | ret a => exact v a m u
    | draw μ k ih => exact fun b hb => ih b (u b hb)
    | ask x k ih => exact ⟨u.1.trans (by omega), fun y => law_mono (ih y (u.2 y)) (by have := u.1; omega)⟩
  induction t generalizing s m with
  | ret r => exact (skel_after (fin r s) .ret).symm ▸ law_mono (law_bind (n := 0) (hl r s hE) fun _ => trivial) (by omega)
  | draw μ f ih => exact fun b hb => ih b (hE b hb) s (ht b hb)
  | ask x f ih => exact (skel_after (h x s) _).symm ▸ one _ _ _ ht fun r m u => ih r.1 (hE r.1) r.2 u
  | act k op f ih => exact fun i hi => ih i (hE i) s (ht i hi)
  | layer l f g ih => exact ih hE s ht
end Aggregate.Quantum

namespace Aggregate.Quantum.Tables
open Classical Common Function _root_.Quantum Aggregate.Form Quantum.Form
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} {Y : Layout F}
  {P : Lazy.Pointwise D} {R : Core U Y} {M : F.Machine U} {t e m L : ℕ}
/-- With no salt to draw, the tester on a table is the test around the core on that table. -/
theorem tester_at (hs : ∀ s s' : F.Salt, s = s') (hP : P.Lawful) (hL : Y.Local) (hM : R.Plays M) (hR : R.Reads t e m L)
    (aim users good) (T₀ : D.Table) (s : F.Salt) : wp (Form.tester M aim users good T₀) ind =
      wp (((R.inside (testing P aim users good)).shadow ()).via fun z => (.ret (Y.both T₀ s z) : Closed _)) ind := by
  have hp : ∀ (keys : Fin U → Γ.PK × Γ.SK) z, Law.Plain (fun _ => true) (passes (Y := Y) P (aim (pub keys)) z) 1 := by
    rintro _ (β | y) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  rw [Same.wp' (around_via hL hM hR hp _ (fun keys => D.shift (aim (pub keys)) T₀) (fun _ => s) (by
      rintro keys (β | y)
      · rw [hP.2]; rfl
      · rfl) ()) ind]
  simp only [Form.tester, bind_eq, pure_eq, wp_bind, wp_ret, Lazy.Proof.via_inside, inside_closed, Lazy.Proof.via_sample,
    sample_bind, wp_draw, (local_only hL _ _ _).1, id]
  refine congrArg _ (funext fun keys => ?_)
  have one (f : F.Salt → ENNReal) : ∑' s', unif F.Salt s' * f s' = f s := by
    rw [tsum_congr fun s' => show _ * f s' = _ * f s by rw [hs s' s], ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact one _
end Aggregate.Quantum.Tables

namespace Aggregate.Proof
open Classical Common Aggregate.Form
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
/-- The chances that a test accepts a uniform table and a planted table. -/
def onUniform (test : D.Table → Closed Prop) : ℝ := chance do test (← sample (unif D.Table))
@[inherit_doc onUniform] def onPlanted (test : D.Table → Closed Prop) : ℝ := chance do test (← sample D.world).2
variable (M : F.Machine U) (aim : (Fin U → Γ.PK) → Place) (users : Fin U → Prop)
theorem uniform_eq (good) : onUniform (tester M aim users good) =
    (onTables M (fun _ => unif D.Table) fun k T s r => ind (Hit aim users good (pub k) T s r)).toReal := by
  rw [onUniform, chance_eq]; congr 1
  simp only [tester, bind_eq, sample_bind, wp_draw, wp_bind, pure_eq, wp_ret, ← wp_tsum, onTables, Hit]
  refine congrArg _ (funext fun k => ?_)
  exact unif_perm (D.shift (aim (pub k))) fun T => ∑' s, unif F.Salt s * wp (play M k T s) fun r =>
    ind ((r.target aim users (pub k)).isSome ∧ good (F.stmt T s r.sub) r.wit)
theorem planted_eq (good) : onPlanted (tester M aim users good) = (inWorld M aim fun k z s r =>
    ind (Hit aim users good (pub k) (D.shift (aim (pub k)) z.2) s r)).toReal := by
  rw [onPlanted, chance_eq]; congr 1
  simp only [tester, bind_eq, sample_bind, wp_draw, wp_bind, pure_eq, wp_ret, ← wp_tsum, inWorld, Hit]
variable [Inhabited Γ.Sig] {addr : Γ.PK → Place} (hp : ∀ o e, F.place o e = addr e.1) {narrow} (hb : D.Binds narrow)
  (hf : F.Faithful)
include hp hb hf
/-- One proof with a digest, with signed terms and the error paid once. The forgers may run on a second machine. -/
theorem signed_once (M' : F.Machine U) (good : F.Stmt → F.proof.Wit → Prop) (hg : good = F.proof.rel)
    (hd : ∀ aim u, inWorld M aim (fun k z _ r => ind (Decodes aim (· = u) u (pub k) z.1 (D.shift (aim (pub k)) z.2) r)) =
      inWorld M' aim fun k z _ r => ind (Decodes aim (· = u) u (pub k) z.1 (D.shift (aim (pub k)) z.2) r)) :
    let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
    advantage M ≤ unextracted M + ∑ u, (onUniform (tester M (aim u) (· = u) good) - onPlanted (tester M (aim u) (· = u) good) +
      Γ.euf .closed (forger M' (aim u) (· = u) u) + D.wide narrow) := by
  intro aim
  subst hg
  refine (split M aim (fun u => (· = u)) _ fun r pk u e hf => ⟨u, rfl, by rw [hp, hf.2.2.1]⟩).trans
    (add_le_add_right (Finset.sum_le_sum fun u _ => ?_) _)
  have : onPlanted (tester M (aim u) (· = u) F.proof.rel) ≤ D.wide narrow + Γ.euf .closed (forger M' (aim u) (· = u) u) := by
    rw [planted_eq, ← inWorld_wide M (aim u) narrow]
    refine le_trans (real_le (b := inWorld M (aim u) fun _ z _ _ => ind (¬ narrow z.1 z.2)) (c := fun _ : Unit => inWorld M (aim u) fun k z _ r =>
      ind (Decodes (aim u) (· = u) u (pub k) z.1 (D.shift (aim u (pub k)) z.2) r)) ?_
      (inWorld_le_one _ _ fun _ _ _ _ => ind_le_one _) fun _ => inWorld_le_one _ _ fun _ _ _ _ => ind_le_one _) ?_
    · rw [← inWorld_sum M (aim u), ← inWorld_add]
      refine inWorld_mono _ _ fun k z s r hz ha => ind_le (ι := Unit) ?_
      rintro ⟨ht, hg⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ht
      obtain ⟨hu, hy', hpl⟩ := target_spec _ _ hy
      by_cases hv : Valid Γ y.2.1 y.2.2 (decoded z.1 (D.shift (aim u (pub k)) z.2) r.sub r.wit y.2)
      · exact .inr ⟨(), y.2, hu ▸ hy, hv⟩
      · refine .inl fun hn => ?_
        obtain ⟨h1, h2, X, hX, hV⟩ := hf _ s _ _ _ _ (ha hy'.1) hg hy'.2.1
        simp only [← hpl] at hX hv
        exact no_opening hb hz hn h1 h2 hv hX hV
    · rw [Finset.univ_unique, Finset.sum_singleton, hd]
      exact add_le_add_right (forger_wins M' (aim u) (· = u) u) _
  rw [← uniform_eq]; linarith
/-- The same with the error paid for each key. -/
theorem signed_each (hd : ∀ o w w' e, F.digest o w e = F.digest o w' e) :
    let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
    advantage M ≤ ∑ u, (onUniform (tester M (aim u) (· = u) ⊤) - onPlanted (tester M (aim u) (· = u) ⊤) +
      Γ.euf .closed (forger M (aim u) (· = u) u) + (unsound M (aim u) + D.wide narrow)) := by
  intro aim
  refine (split M aim (fun u => (· = u)) ⊤ fun r pk u e hf => ⟨u, rfl, by rw [hp, hf.2.2.1]⟩).trans ?_
  have h0 : Form.failure M (fun _ => unif D.Table) (fun x w => ¬ (⊤ : F.Stmt → F.proof.Wit → Prop) x w) = 0 := by
    rw [failure_eq]
    simp [onTables, ind, wp_const]
  rw [h0, zero_add]
  refine Finset.sum_le_sum fun u _ => ?_
  have : onPlanted (tester M (aim u) (· = u) ⊤) ≤ unsound M (aim u) + (D.wide narrow +
      Γ.euf .closed (forger M (aim u) (· = u) u)) := by
    rw [planted_eq, ← inWorld_wide M (aim u) narrow, unsound, failure_eq, onTables_world]
    refine le_trans (real_le (b := inWorld M (aim u) fun k z s r => ind (r.accepted ∧
      ∀ w, ¬ F.proof.rel (F.stmt (D.shift (aim u (pub k)) z.2) s r.sub) w)) (c := fun j : Bool => inWorld M (aim u) fun k z _ r => ind (if j then ¬ narrow z.1 z.2 else
      Decodes (aim u) (· = u) u (pub k) z.1 (D.shift (aim u (pub k)) z.2) r)) ?_
      (inWorld_le_one _ _ fun _ _ _ _ => ind_le_one _) fun _ => inWorld_le_one _ _ fun _ _ _ _ => ind_le_one _) ?_
    · rw [← inWorld_sum M (aim u), ← inWorld_add]
      refine inWorld_mono _ _ fun k z s r hz ha => ind_le ?_
      rintro ⟨ht, -⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ht
      obtain ⟨hu, hy', hpl⟩ := target_spec _ _ hy
      by_cases hv : Valid Γ y.2.1 y.2.2 (decoded z.1 (D.shift (aim u (pub k)) z.2) r.sub r.wit y.2)
      · exact .inr ⟨false, y.2, hu ▸ hy, hv⟩
      by_cases hn : narrow z.1 z.2
      · refine .inl ⟨hy'.1, fun w hw => ?_⟩
        obtain ⟨h1, h2, X, hX, hV⟩ := hf _ s _ _ w _ (ha hy'.1) hw hy'.2.1
        simp only [← hpl] at hX hv
        exact no_opening hb hz hn h1 h2 hv (hd _ w _ _ ▸ hX) hV
      · exact .inr ⟨true, hn⟩
    · rw [Fintype.sum_bool]
      exact add_le_add_right (add_le_add_right (forger_wins M (aim u) (· = u) u) _) _
  rw [← uniform_eq]; linarith
omit hp hb hf [Inhabited Γ.Sig] in
theorem advantage_nonneg : 0 ≤ advantage M := ENNReal.toReal_nonneg
end Aggregate.Proof

namespace Aggregate.Quantum.Tables
open Classical Common Function _root_.Quantum Aggregate.Form Quantum.Form Aggregate.Proof
variable {Γ : Scheme} [Inhabited Γ.Sig] {Place W : Type} [Fintype Place] [Fintype W] {D : DigestScheme Place} {F : Form Γ D}
  {U K : ℕ} {Y : Layout F} [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out]
/-- The bounds for readers with the digest in the clear, with signed terms. -/
theorem signed_readers {P : Lazy.Pointwise D} (B : Reader U Y W K) {g : Budget} {ext ε} (hP : P.Lawful) (hL : Y.Local)
    (hB : B.Meets g) (hE : ∀ T s, QExtracts (F.at T s) ext ε) {addr : Γ.PK → Place} (hp : ∀ o e, F.place o e = addr e.1)
    (hd : ∀ o w w' e, F.digest o w e = F.digest o w' e) {narrow wide} (hb : D.Binds narrow) (hw : D.wide narrow ≤ wide)
    (hf : F.Faithful) {kh kc} (w₀) (wc : Keyed.Wise kc (2 * g.t + (g.m + 2 * g.L))) (wh : Keyed.Wise kh (2 * g.q + (g.n + g.c))) :
    let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
    let term (M : F.Machine U) (strict : Prop) (u : Fin U) := let X := Form.tester M (aim u) (· = u) fun x w => strict → F.proof.rel x w
      onUniform X - onPlanted X + (ENNReal.ofReal (Γ.euf .closed (forger P (B.hashing kh w₀) (aim u) (· = u) u kc).shadow)).toReal + wide
    advantage B.whole.shadow.machine ≤ ε g.q g.d g.n + ∑ u, term (B.whole.machine ext) True u ∧
    advantage B.whole.shadow.machine ≤ U * ε g.q g.d g.n +
      ∑ u, term (fun pk T s => (fun r => (r.1, r.2.1, w₀)) <$> B.whole.shadow.machine pk T s) False u := by
  intro aim term
  have hA := (given_claim B g hB).1
  have C := (cores_claim B g hL hB).2 kh w₀ wh
  have tab := Quantum.tabled B.whole ext ε _ _ _ hE hA
  have un u := unread_proof U F hd B.whole.shadow.machine w₀ (aim u) (· = u) u
  have uf u : Γ.euf .closed (Form.forger B.whole.shadow.machine (aim u) (· = u) u) =
      (ENNReal.ofReal (Γ.euf .closed (forger P (B.hashing kh w₀) (aim u) (· = u) u kc).shadow)).toReal := by
    rw [ENNReal.toReal_ofReal (by exact ENNReal.toReal_nonneg), (un u).1]
    exact (forger_eq hP hL C.2 C.1 u kc (by rwa [show g.m + g.L + g.L = g.m + 2 * g.L by omega])).2
  constructor
  · refine (recorded_claim _ ext _ _ _ hA).le.trans ((signed_once _ hp hb hf B.whole.shadow.machine
      (fun x w => True → F.proof.rel x w) (funext₂ fun _ _ => propext ⟨(· trivial), fun v _ => v⟩)
      fun aim u => decodes_eq F U W K B.whole ext hA hd aim _ u).trans (add_le_add tab.1 (Finset.sum_le_sum fun u _ => ?_)))
    rw [uf]; exact add_le_add le_rfl hw
  · refine (signed_each _ hp hb hf hd).trans ?_
    rw [show (U : ℝ) * ε g.q g.d g.n = ∑ _u : Fin U, ε g.q g.d g.n by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have top : (fun x w => False → F.proof.rel x w) = ⊤ := funext₂ fun _ _ => propext ⟨fun _ => trivial, fun _ v => v.elim⟩
    have := tab.2 (aim u)
    simp only [term, top, ← (un u).2, ← uf]
    linarith
end Aggregate.Quantum.Tables
