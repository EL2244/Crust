import Sylvanite.Proof.Math.Quantum.ZkTwo
import Sylvanite.Proof.Math.Quantum.Closure
import Sylvanite.Proof.Math.Final.LazyCosts
import Sylvanite.Proof.Math.Final.LazySame
/-! The simulator that programs two points reads only what matters, and few strings. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Quantum Final Bridge Merkle
open Sylvanite.Comp hiding pure eval_bind subst_bind run_bind

section Patch
variable {Q : Type} {R : Q → Type} [DecidableEq Q] {α β : Type}

theorem patch_reads (c : Comp Q R α) (E : Log Q R) : (reads c).sim patch E =
    (·, E) <$> c.subst fun q => (E.get q).elim (ask q) pure := by
  have e : ∀ q, patch (.ask q) E = (·, E) <$> (E.get q).elim (ask q) pure := fun q => by
    simp only [patch]; cases E.get q <;> rfl
  induction c with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
  | query q k ih =>
    simp only [reads] at ih
    simp only [reads, subst_query, askP, sim_bind, sim_ask, e, map_def, bind_assoc', pure_bind', ih]

theorem patch_progAll (E' E : Log Q R) : (progAll E').sim patch E = pure ((), E' ++ E) := by
  induction E' with
  | nil => rfl
  | cons e E' ih => simp only [progAll, sim_bind, ih]; rfl

theorem eval_patch_reads (c : Comp Q R α) (E : Log Q R) (H) :
    ((reads c).sim patch E).eval H = (c.eval (E.overlay H)).map (·, E) := by
  rw [patch_reads, eval_map]
  exact congrArg _ (eval_subst_of _ _ _ (fun q => by cases e : E.get q <;> simp [e, Log.overlay]) c)
end Patch

variable {St Wit Coins Msg Part Leaf X : Type} [Inhabited X] [Inhabited Msg] [Inhabited Leaf]
  [Fintype X] [Fintype Coins] [Nonempty Coins] [DecidableEq (Q St Msg Leaf Digest)]
  {P : Iop St Wit Coins Msg Part Leaf X} {enc : ℕ → Msg → Prop}
  {H H' : ∀ q, Ans St Msg Leaf Digest X q}

theorem Near.overlay (h : Near P.grind P.pos enc (fnOracle H) (fnOracle H'))
    (E : Log _ (Ans St Msg Leaf Digest X)) :
    Near P.grind P.pos enc (fnOracle (E.overlay H)) (fnOracle (E.overlay H')) := by
  have k : ∀ q, H q = H' q → E.overlay H q = E.overlay H' q := fun q e => by simp [Log.overlay, e]
  refine ⟨fun _ => k _ (h.init _), fun _ _ => k _ (h.root ..), fun i hi _ => k _ (h.leaf i hi _),
    fun i hi _ _ => k _ (h.node i hi ..), fun i hi _ _ e => k _ (h.absorb i hi _ _ e),
    fun i hi _ => k _ (h.chal i hi _), fun d n hn => ?_⟩
  have := h.query d n hn
  change P.grind (E.overlay H (.inr (.query d n))) = P.grind (E.overlay H' (.inr (.query d n))) ∧
    P.pos (E.overlay H (.inr (.query d n))) = P.pos (E.overlay H' (.inr (.query d n)))
  simp only [Log.overlay]
  cases E.get (.inr (.query d n))
  exacts [this, ⟨rfl, rfl⟩]

/-- Calls that are not pinned. -/
def simFree (b : Bool) (d : Digest) (x : X) (H : ∀ q, Ans St Msg Leaf Digest X q) :
    Sim (Comp _ (Ans St Msg Leaf Digest X)) Id where
  rel c y := ∀ E, (c.sim (pin b d x) E).eval H = PMF.pure (y.run, E)
  pure _ _ := rfl
  bind h1 h2 E := by rw [sim_bind, eval_bind, h1, PMF.pure_bind]; exact h2 _ E

theorem free_nonce (b d x h₀ r s) :
    (simFree b d x H).rel (P.findNonce romOracle h₀ r s) (P.findNonce (fnOracle H) h₀ r s) := by
  induction r generalizing s with
  | zero => exact (simFree b d x H).pure _
  | succ r ih =>
    refine (simFree b d x H).bind (fun _ => rfl) fun y => ?_
    split
    exacts [(simFree b d x H).pure _, ih _]

variable (h : Near P.grind P.pos enc (fnOracle H) (fnOracle H')) (hf : P.Fit enc)
include h hf

theorem pin_rounds (b d x st w c r h₀ xs E) (hr : xs.length + r ≤ P.n) : ∃ o,
    ((P.rounds romOracle st w c r h₀ (P.transcript st w c xs) xs).sim (pin b d x) E).eval H = PMF.pure o ∧
    ((P.rounds romOracle st w c r h₀ (P.transcript st w c xs) xs).sim (pin b d x) E).eval H' = PMF.pure o := by
  induction r generalizing h₀ xs E with
  | zero => exact ⟨_, rfl, rfl⟩
  | succ r ih =>
    have := hf.n
    have one : ∀ q E, H q = H' q → ∃ o, (pin b d x q E).eval H = PMF.pure o ∧
        (pin b d x q E).eval H' = PMF.pure o := fun q E e => by
      rcases pin_cases (P := P) b d x q with ⟨-, r, e', -⟩ | ⟨-, r, e', -⟩ | ⟨-, -, e'⟩ <;> rw [e']
      exacts [⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨(H q, E), rfl, by rw [e]; rfl⟩]
    obtain ⟨⟨y, E₁⟩, a1, a2⟩ := one (.inr (.chal xs.length h₀)) E (h.chal _ (by omega) _)
    simp only [Iop.rounds, romOracle, sim_bind, sim_ask, eval_bind, a1, a2, PMF.pure_bind]
    split
    · rename_i hk
      rw [← P.transcript_concat] at hk ⊢
      obtain ⟨⟨z, E₂⟩, b1, b2⟩ := one (.inl (.absorb xs.length h₀ (P.msg st w c (xs ++ [y])))) E₁
        (h.absorb _ (by omega) _ _ (hf.msg _ _ _ _ _ (by simp) (by omega) hk))
      simp only [sim_bind, sim_ask, eval_bind, b1, b2, PMF.pure_bind]
      exact ih _ _ _ (by simp; omega)
    · exact ⟨_, rfl, rfl⟩

theorem same_pin (b d x st w c h₀) : SameLaw H H' ((P.body st w c h₀).sim (pin b d x) []) := by
  have hN := hf.logN
  have l : ∀ H, (simFree b d x H).rel (P.hashLeaves romOracle (P.leaf st w c))
      (P.hashLeaves (fnOracle H) (P.leaf st w c)) := fun H => sim_mapM _ (fun _ _ => rfl) _
  have t : ∀ H ds, (simFree b d x H).rel
      (Merkle.build (fun i a b => (romOracle (St := St) (Msg := Msg) (Leaf := Leaf) (X := X)).hash (.node i a b)) P.logN ds)
      (Merkle.build (fun i a b => (fnOracle H).hash (.node i a b)) P.logN ds) :=
    fun H ds => (simFree b d x H).build (by intro _ _ _ _; rfl) _ _
  have e1 : P.hashLeaves (fnOracle H) (P.leaf st w c) = P.hashLeaves (fnOracle H') (P.leaf st w c) :=
    (mapM_id _ _).trans ((List.map_congr_left fun i hi =>
      h.leaf _ (by have := List.mem_range.1 hi; omega) _).trans (mapM_id _ _).symm)
  have e2 := fun l => build_near (f := fun i a b => (fnOracle H).hash (.node i a b))
    (g := fun i a b => (fnOracle H').hash (.node i a b)) (N := 2 ^ 32)
    (fun i hi => by funext a b; exact h.node i hi a b) P.logN (by omega) l
  have r : ∀ H a b' E, (((romOracle (St := St) (Msg := Msg) (Leaf := Leaf) (X := X)).hash (.root a b')).sim
      (pin b d x) E).eval H = PMF.pure ((fnOracle H).hash (.root a b'), E) := fun _ _ _ _ => rfl
  unfold SameLaw
  simp only [Iop.body, Iop.afterLeaves, sim_bind, eval_bind, l H [], l H' [], PMF.pure_bind, t H _ [],
    t H' _ [], r, e1, e2, h.root]
  generalize (fnOracle H').hash (.root _ _) = h₁
  obtain ⟨⟨o, E⟩, a1, a2⟩ := pin_rounds h hf b d x st w c P.n h₁ [] [] (by simp)
  erw [a1, a2]
  simp only [PMF.pure_bind]
  rcases o with _ | ⟨h₂, ms, xs⟩
  · rfl
  have e4 := h.findNonce h₂ P.maxNonce 0 (by simpa using hf.nonce)
  simp only [sim_bind, eval_bind, free_nonce b d x h₂ _ _ E, PMF.pure_bind]
  generalize P.findNonce (fnOracle H) h₂ _ _ = a at e4 ⊢
  generalize P.findNonce (fnOracle H') h₂ _ _ = a' at e4 ⊢
  rcases a with _ | ⟨n, y⟩ <;> rcases a' with _ | ⟨n', y'⟩ <;> try cases e4
  · rfl
  obtain ⟨rfl, e5⟩ := Prod.mk.inj (Option.some.inj e4)
  dsimp only [Id.run] at e5 ⊢
  rw [e5]
  split <;> rfl

theorem same_two (st x w E) : SameLaw H H' ((P.two (D := Digest) st x w).sim patch E) := by
  have n := h.overlay E
  unfold SameLaw
  simp only [Iop.two, sim_bind, eval_bind, eval_patch_reads, sim_map, patch_progAll, PMF.bind_map]
  refine congrArg (PMF.bind · _) ?_
  have := (SameLaw.ask (H := E.overlay H) (H' := E.overlay H') (q := .inl (.init st)) (n.init st)).bind (f := fun h₀ => coin (U (Coins × Digest)) >>= fun ch : Coins × Digest =>
    (P.body st w ch.1 h₀).sim (pin true ch.2 x) []) fun h₀ =>
    (SameLaw.coin _).bind fun ch => same_pin n hf _ _ _ _ _ _ _
  unfold SameLaw at this
  simp only [eval_bind] at this
  exact this

end Sylvanite.Nizk

/-! ### Strings asked, and strings needed to write the entries -/
namespace Sylvanite.Final
open Quantum Nizk Bridge Merkle
open Sylvanite.Comp hiding pure

section Pay
variable {Q : Type} {R : Q → Type} [DecidableEq Q] (ι : ∀ q, Comp Bytes (RB Bytes Block) (R q))
  (pr : Q → ℕ) {α β : Type}

def logPrice (E : Log Q R) : ℕ := (E.map fun e => pr e.1).sum

/-- `k` pays for the strings asked and for the new entries. -/
def Pays (d : Comp (AP R) APR α) (k : ℕ) : Prop :=
  ∀ (E : Log Q R) (γ : Type) (f : α × Log Q R → Comp Bytes (RB Bytes Block) γ) m,
    (∀ o, (f o).QBound (logPrice pr o.2 + m)) →
    ((d.sim patch E).subst ι >>= f).QBound (k + logPrice pr E + m)

variable {ι pr}
theorem Pays.pure (a : α) (k) : Pays ι pr (Pure.pure a) k :=
  fun E _ _ m hf => (hf (a, E)).mono (by dsimp only; omega)

theorem Pays.mono {d : Comp (AP R) APR α} {j k} (h : Pays ι pr d j) (e : j ≤ k) : Pays ι pr d k :=
  fun E _ f m hf => (h E _ f m hf).mono (by omega)

theorem Pays.bind {d : Comp (AP R) APR α} {g : α → Comp (AP R) APR β} {j k} (h : Pays ι pr d j)
    (hg : ∀ a, Pays ι pr (g a) k) : Pays ι pr (d >>= g) (j + k) := fun E γ f m hf => by
  rw [sim_bind, Comp.subst_bind, bind_assoc]
  exact (h E γ _ (k + m) fun o => (hg o.1 o.2 γ f m hf).mono (by omega)).mono (by omega)

theorem Pays.map {d : Comp (AP R) APR α} {k} (h : Pays ι pr d k) (g : α → β) : Pays ι pr (g <$> d) k :=
  h.bind (k := 0) fun _ => .pure _ _

theorem Pays.coin (p : PMF α) : Pays ι pr (Comp.coin p) 0 :=
  fun E _ _ m hf => .sample _ _ _ fun a => (hf (a, E)).mono (by dsimp only; omega)

theorem Pays.retryN {d : Comp (AP R) APR (Option α)} {k} (h : Pays ι pr d k) (n) :
    Pays ι pr (Suite.retryN d n) (n * k) := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih =>
    refine (h.bind (k := n * k) fun o => ?_).mono (by rw [Nat.succ_mul]; omega)
    cases o
    exacts [ih.map _, .pure _ _]

theorem Pays.progAll (E' : Log Q R) : Pays ι pr (progAll E') (logPrice pr E') := fun E _ f m hf => by
  rw [patch_progAll]
  exact (hf ((), E' ++ E)).mono (by simp [logPrice])

/-- The reader when the entries `E` are programmed. -/
def underLog (ι : ∀ q, Comp Bytes (RB Bytes Block) (R q)) (E : Log Q R) (q : Q) :
    Comp Bytes (RB Bytes Block) (R q) := (E.get q).elim (ι q) Pure.pure

theorem Pays.reads {c : Comp Q R α} {k} (h : ∀ E, Asks (underLog ι E) c k) : Pays ι pr (reads c) k :=
  fun E γ f m hf => by
    have e : (c.subst fun q => (E.get q).elim (ask q) Pure.pure).subst ι = c.subst (underLog ι E) := by
      rw [subst_subst]; congr 1; funext q
      unfold underLog; cases E.get q
      exacts [subst_ask .., rfl]
    rw [patch_reads, subst_map, e, bind_map_left]
    exact (Cost.bind (m := logPrice pr E + m) (h E) fun a => hf (a, E)).mono (by omega)

theorem under_le {q n} (h : (ι q).QBound n) (E) : (underLog ι E q).QBound n := by
  unfold underLog; cases Log.get E q
  exacts [h, .pure _ _]
end Pay

variable {St Wit Coins Msg Part Leaf : Type} {B dom g : ℕ} [Inhabited (Raw B)] [Inhabited Msg]
  [Inhabited Leaf] [Fintype Coins] [Nonempty Coins] [DecidableEq (Q St Msg Leaf Digest)]
  (P : Iop St Wit Coins Msg Part Leaf (Raw B))
  {ι : ∀ q, Comp Bytes (RB Bytes Block) (Ans St Msg Leaf Digest (Raw B) q)} {pr : Q St Msg Leaf Digest → ℕ}

theorem findNonce_under (hB : B ≠ 0) (hg : P.grind = Raw.grind g)
    (hι : ∀ h n, ι (.inr (.query h n)) = askNonce B dom g h n) (E h r s) :
    Asks (underLog ι E) (P.findNonce romOracle h r s) (r + num(nonceBlocks)) := by
  induction r generalizing s with
  | zero => exact .pure ..
  | succ r ih =>
    unfold Asks
    rw [Iop.findNonce, Comp.subst_bind, show (romOracle.xof (.query h s)).subst (underLog ι E) = _ from
      subst_ask .., underLog]
    cases Log.get E (.inr (.query h s)) with
    | some y =>
      simp only [Option.elim, pure_bind]
      split
      exacts [.pure .., (ih _).mono (by omega)]
    | none =>
    rw [Option.elim, hι, askNonce, bind_assoc]
    refine (askUsed_cost (n := 1) fun _ => le_rfl).bind' (m := r + num(nonceBlocks)) (fun b => ?_) (by omega)
    have e : ∀ f : ℕ → Block, P.grind (fun _ j => Function.update f 0 b j) =
        decide (Sampler.low g (b 0) = 0) := fun f => by
      simp [hg, Raw.grind, Raw.stream, Hash.flat, Sampler.extend, Nat.pos_of_ne_zero hB]
    dsimp only
    split
    · rename_i c
      simp only [bind_assoc, pure_bind, e, c, decide_true, if_true]
      exact (askBlocks_cost (a := 1) (fun _ _ => le_rfl) num(nonceBlocks)).bind' (m := 0)
        (fun _ => .pure ..) (by omega)
    · rename_i c
      simp only [pure_bind, e, c, decide_false]
      exact ih _

variable (ι pr) in
/-- The same for programs whose pinned calls are noted and programmed later. -/
def gradedPin (d : Digest) (x : Raw B) : Graded (Comp _ (Ans St Msg Leaf Digest (Raw B))) where
  le c k := ∀ E (γ : Type) (f : _ → Comp (AP _) APR γ) j, (∀ o, Pays ι pr (f o) (logPrice pr o.2 + j)) →
    Pays ι pr (reads (c.sim (pin true d x) E) >>= f) (k + logPrice pr E + j)
  pure a k E _ _ j hf := (hf (a, E)).mono (by dsimp only; omega)
  bind {_ _ _ _ i k} h1 h2 E γ f j hf := by
    rw [sim_bind, reads, Comp.subst_bind, bind_assoc]
    exact (h1 E γ _ (k + j) fun o => (h2 o.1 o.2 γ f j hf).mono (by omega)).mono (by omega)
  mono h e E γ f j hf := (h E γ f j hf).mono (by omega)

theorem pays_two (hB : B ≠ 0) (hg : P.grind = Raw.grind g) (hm : P.maxNonce = 2 ^ 32)
    (h1 : ∀ q, (ι (.inl q)).QBound 1 ∧ pr (.inl q) ≤ 1)
    (h2 : ∀ i d, (ι (.inr (.chal i d))).QBound (2 * B) ∧ pr (.inr (.chal i d)) ≤ 2 * B)
    (h3 : ∀ h n, ι (.inr (.query h n)) = askNonce B dom g h n) (st x w) :
    Pays ι pr (P.two (D := Digest) st x w) (provePrice P.logN P.n B + 1) := by
  have one : ∀ d q n, (ι q).QBound n → pr q ≤ n → (gradedPin ι pr d x).le (ask q) n := by
    intro d q n a b E γ f j hf
    rw [sim_ask]
    rcases pin_cases (P := P) true d x q with ⟨-, r, e, -⟩ | ⟨-, r, e, -⟩ | ⟨-, -, e⟩ <;> rw [e]
    iterate 2 exact (hf (r, ⟨q, r⟩ :: E)).mono (by simp [logPrice]; omega)
    rw [reads, subst_map, bind_map_left]
    exact ((Pays.reads fun E' => Asks.ask (under_le a E')).bind (k := logPrice pr E + j)
      fun r => hf (r, E)).mono (by omega)
  have nonce : ∀ d h, (gradedPin ι pr d x).le (P.findNonce romOracle h P.maxNonce 0) (2 ^ 32 + num(nonceBlocks)) := by
    intro d h E γ f j hf
    have e : ∀ r s, (P.findNonce romOracle h r s).sim (pin true d x) E =
        (·, E) <$> P.findNonce romOracle h r s := fun r => by
      induction r with
      | zero => exact fun _ => rfl
      | succ r ih =>
        refine fun s => congrArg (Comp.query _) (funext fun y => ?_)
        change Comp.sim _ (if _ then _ else _) E = _ <$> (if _ then _ else _)
        split
        exacts [rfl, ih _]
    rw [e, reads, subst_map, bind_map_left, hm]
    exact ((Pays.reads fun E' => findNonce_under P hB hg h3 E' h _ 0).bind (k := logPrice pr E + j)
      fun r => hf (r, E)).mono (by omega)
  have body : ∀ d c h₀, (gradedPin ι pr d x).le (P.body st w c h₀) (provePrice P.logN P.n B) := by
    intro d c h₀
    let O : Oracle (Comp _ (Ans St Msg Leaf Digest (Raw B))) St Msg Leaf Digest (Raw B) :=
      ⟨fun | .init _ => pure h₀ | q => romOracle.hash q, romOracle.xof⟩
    have := weighted_prove (G := gradedPin ι pr d x) (O := O) (a := 2 * B) (b := 2 ^ 32 + num(nonceBlocks))
      (fun q => by
        cases q
        case init => exact (gradedPin ι pr d x).pure _ _
        all_goals exact one d _ 1 (h1 _).1 (h1 _).2)
      (fun i h => one d _ _ (h2 i h).1 (h2 i h).2) P (fun h => by
        have : ∀ r s, P.findNonce O h r s = P.findNonce romOracle h r s := fun r => by
          induction r with
          | zero => exact fun _ => rfl
          | succ r ih => intro s; simp only [Iop.findNonce, ih]; rfl
        rw [this]; exact nonce d h) st w c
    have r : ∀ r h ms xs, P.rounds O st w c r h ms xs = P.rounds romOracle st w c r h ms xs := fun r => by
      induction r with
      | zero => exact fun _ _ _ => rfl
      | succ r ih => intro h ms xs; simp only [Iop.rounds, ih]; rfl
    have n : ∀ h r s, P.findNonce O h r s = P.findNonce romOracle h r s := fun h r => by
      induction r with
      | zero => exact fun _ => rfl
      | succ r ih => intro s; simp only [Iop.findNonce, ih]; rfl
    simp only [Iop.prove, r, n] at this
    exact this
  suffices ∀ k, (∀ d c h₀, (gradedPin ι pr d x).le (P.body st w c h₀) k) →
      Pays ι pr (P.two (D := Digest) st x w) (k + 1) from this _ body
  intro k body
  rw [Iop.two, reads, Comp.subst_bind, bind_assoc]
  refine ((Pays.reads fun E => Asks.ask (under_le (h1 _).1 E)).bind (k := k) fun h₀ => ?_).mono (by omega)
  rw [Comp.subst_bind, bind_assoc]
  refine ((Pays.coin _).bind (k := k) fun ch => ?_).mono (by omega)
  exact body ch.2 ch.1 h₀ [] _ _ 0 fun o => (Pays.progAll _).map _

end Sylvanite.Final
