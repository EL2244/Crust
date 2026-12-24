import Nilas.Statement.Side
import Nilas.Main
import Common.Ladder.Proof.Published
/-! # Nilas's vouch in the chain's format: proofs -/
noncomputable section
namespace Nilas
open Common Classical Finset Function

theorem ascii_len : (Consensus.ascii "simplex-lists").length = 13 := by decide
theorem be_len (k n : ℕ) : (Consensus.be k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [Consensus.be, ih]
theorem chainVouch_kind (S : Consensus.Suite) (d : Consensus.Digest) (j : ℕ) (M : Bytes) : KindEight (chainVouch S d j M) := by
  have hd : d.1.length = 48 := d.2
  have ha := ascii_len
  have hb := be_len 4 j
  simp only [KindEight, chainVouch, Consensus.plain, List.append_assoc]
  refine ⟨?_, ?_⟩
  · rw [List.take_succ_cons, List.take_succ_cons, List.take_left' ha]
  · rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    simp [ha, hd, hb]
theorem chainVouch_inj {S : Consensus.Suite} {d d' : Consensus.Digest} {j j' : ℕ} {M M' : Bytes}
    (h : chainVouch S d j M = chainVouch S d' j' M') :
    d = d' ∧ S.hash (Consensus.ascii "side-signer/vouch") M = S.hash (Consensus.ascii "side-signer/vouch") M' := by
  have hd : d.1.length = 48 := d.2
  have hd' : d'.1.length = 48 := d'.2
  simp only [chainVouch, Consensus.plain, List.append_assoc, List.cons.injEq, true_and, List.append_cancel_left_eq] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hd, hd'])
  obtain ⟨-, h3⟩ := List.append_inj h2 (by rw [be_len, be_len])
  simp only [List.cons.injEq, true_and] at h3
  exact ⟨Subtype.ext h1, Subtype.ext h3⟩
theorem vouchContext_len : vouchContext.length = 11 := by decide
theorem vouchOf_formatted (M : Bytes) : vouchOf (formatted vouchContext M) = some M := by
  have e : (formatted vouchContext M).drop (2 + vouchContext.length) = M := by
    simp [formatted, vouchContext_len]
  simp only [vouchOf, e, if_true]
theorem eq_of_vouchOf {m M : Bytes} (h : vouchOf m = some M) : m = formatted vouchContext M := by
  unfold vouchOf at h
  split_ifs at h with e
  · cases h; exact e.symm
theorem vouchOf_none_of_kind {m : Bytes} (h : KindEight m) : vouchOf m = none := by
  cases e : vouchOf m with
  | none => rfl
  | some M =>
    have := h.1
    rw [eq_of_vouchOf e] at this
    simp only [formatted] at this
    have h2 := congrArg (fun l : Bytes => l[1]?) this
    simp only [List.getElem?_take, show (1 : ℕ) < 15 from by omega, if_true] at h2
    rw [List.getElem?_append_left (by simp)] at h2
    simp [vouchContext_len] at h2

/-! ## Programs that ask the vote key to sign -/
section Asking
variable (S : Consensus.Suite) {α β : Type}
theorem calls_via_sample (sk : Bytes) (p : Prog Bytes (fun _ => Option Bytes) α) :
    Prog.Calls (R := fun _ : Bytes => Out) (fun _ => true) (p.via fun x => sample (S.sign sk x)) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem fst_serve_noting (sk : Bytes) (p : Prog Bytes (fun _ => Option Bytes) α) (l : List (Bytes × Option Bytes)) :
    Prod.fst <$> p.serve (signNoting S sk) l = p.via fun x => sample (S.sign sk x) := by
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b l)
  | ask x k ih => exact congrArg (Prog.draw (S.sign sk x)) (funext fun σ => ih σ _)
/-- Each string that the program asks for meets `φ`. -/
def Asks (φ : Bytes → Prop) : Prog Bytes (fun _ => Option Bytes) α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Asks φ (k b)
  | .ask x k => φ x ∧ ∀ r, Asks φ (k r)
theorem asks_bind {φ : Bytes → Prop} {p : Prog Bytes (fun _ => Option Bytes) α} {f : α → Prog Bytes (fun _ => Option Bytes) β}
    (hp : Asks φ p) (hf : ∀ a, Asks φ (f a)) : Asks φ (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem asks_each {φ : Bytes → Prop} : ∀ (n : ℕ) (f : Fin n → Bytes), (∀ i, φ (f i)) →
    Asks φ (each n fun i => (call (f i) : Prog Bytes (fun _ => Option Bytes) (Option Bytes)))
  | 0, _, _ => trivial
  | n + 1, f, h => ⟨h 0, fun a => asks_bind (f := fun v => pure (Fin.cons (α := fun _ => Option Bytes) a v))
      (asks_each n (fun i => f i.succ) fun i => h i.succ) fun _ => trivial⟩
theorem asks_signAll (d : Consensus.Digest) (M : Bytes) : Asks (fun t => ∃ j : ℕ, t = chainVouch S d j M) (signAll S d M) :=
  asks_bind (asks_each 128 (fun j => chainVouch S d j M) fun j => ⟨j, rfl⟩) fun _ => trivial
theorem leaves_noting {φ : Bytes → Prop} (sk : Bytes) {p : Prog Bytes (fun _ => Option Bytes) α} (hp : Asks φ p)
    (l₀ l : List (Bytes × Option Bytes)) (h : ∀ t ∈ l.map Prod.fst, t ∈ l₀.map Prod.fst ∨ φ t) :
    Leaves (fun r => ∀ t ∈ r.2.map Prod.fst, t ∈ l₀.map Prod.fst ∨ φ t) (p.serve (signNoting S sk) l) := by
  induction p generalizing l with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (hp b) l h
  | ask x k ih =>
    refine fun σ => ih σ (hp.2 σ) ((x, σ) :: l) fun t ht => ?_
    rcases List.mem_cons.1 ht with rfl | ht
    · exact .inr hp.1
    · exact h t ht
theorem fixed_seq {Q : Type} {R : Q → Type} (g : (x : Q) → R x) (p : Prog Q R α) (f : α → Prog Q R β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
/-- One part of many signatures is one signature. -/
theorem part_each (sk : Bytes) (H : Bytes → Out) : ∀ (n : ℕ) (f : Fin n → Bytes) (j : Fin n),
    (fixed H ((each n fun i => (call (f i) : Prog Bytes (fun _ => Option Bytes) (Option Bytes))).via
      fun x => sample (S.sign sk x))).map (· j) = S.sign sk (f j)
  | 0, _, j => j.elim0
  | n + 1, f, j => by
    have e : fixed H ((each (n + 1) fun i => (call (f i) : Prog Bytes (fun _ => Option Bytes) (Option Bytes))).via
        fun x => sample (S.sign sk x)) = (S.sign sk (f 0)).bind fun a =>
        (fixed H ((each n fun i => (call (f i.succ) : Prog Bytes (fun _ => Option Bytes) (Option Bytes))).via
          fun x => sample (S.sign sk x))).map (Fin.cons (α := fun _ => Option Bytes) a) := by
      refine congrArg (S.sign sk (f 0)).bind (funext fun a => ?_)
      show fixed H (((each n fun i => (call (f i.succ) : Prog Bytes (fun _ => Option Bytes) (Option Bytes))) >>=
        fun v => pure (Fin.cons (α := fun _ => Option Bytes) a v)).via fun x => sample (S.sign sk x)) = _
      rw [via_bind, fixed_seq]
      rfl
    rw [e, PMF.map_bind]
    refine Fin.cases ?_ (fun i => ?_) j
    · refine (congrArg _ (funext fun a => ?_)).trans (PMF.bind_pure _)
      rw [PMF.map_comp]
      exact PMF.map_const _ a
    · refine (congrArg _ (funext fun a => ?_)).trans (PMF.bind_const _ _)
      rw [PMF.map_comp]
      exact part_each sk H n (fun i => f i.succ) i
end Asking

theorem sideBounded (S : Consensus.Suite) : Bounded (sideScheme S) 0 := by
  refine ⟨fun _ => trivial, fun k m => ?_, fun pk m s => trivial⟩
  show Prog.Calls _ (match vouchOf m with
    | some M => some <$> (signAll S (domainOf M) M).via fun x => sample (S.sign k x)
    | none => if KindEight m then pure none else (Option.map fun s _ => s) <$> sample (S.sign k m)) 0
  split
  · exact (calls_via_sample S k _).map
  · split
    · trivial
    · exact fun _ => trivial
theorem sideReads : SideReads := fun S M j => by
  refine ⟨fun sk H => ?_, fun pk sig h => ?_⟩
  · simp only [sideScheme, vouchOf_formatted, signAll]
    rw [← part_each S sk H 128 (fun i => chainVouch S (domainOf M) i M) j, ← bind_pure_comp, ← bind_pure_comp, via_bind,
      LawfulMonad.bind_assoc, fixed_seq, PMF.map_bind, PMF.map_comp]
    refine congrArg _ (funext fun t => ?_)
    exact PMF.pure_map _ _
  · simp only [sideScheme, vouchOf_formatted]
    exact congrArg pure (eq_true ⟨j, h⟩)

/-! ## A private random oracle in a closed game -/
/-- The calls of a program with no oracle of its own and a private `H`, with `H` made public. -/
def openH : (c : Empty ⊕ Bytes) → Prog Bytes (fun _ => Out) (Two (fun _ => Unit) (fun _ => Out) c)
  | .inl e => e.elim
  | .inr y => call y
theorem fixed_aside {α : Type} (P' : Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Out) α) (T : Bytes → Option Out) :
    fixed (fun _ => ()) (Prod.fst <$> P'.serve (keeps fun _ => unif Out) T) = lazy (fun _ => unif Out) (P'.via openH) T := by
  induction P' generalizing T with
  | ret a => rfl
  | draw p k ih =>
    show fixed _ (Prod.fst <$> Prog.draw p fun b => (k b).serve _ T) = lazy _ (Prog.draw p fun b => (k b).via openH) T
    exact congrArg p.bind (funext fun b => ih b T)
  | ask c k ih =>
    rcases c with e | y
    · exact e.elim
    · show fixed _ (Prod.fst <$> ((keeps (fun _ => unif Out) (.inr y) T).bind fun r => (k r.1).serve _ r.2)) =
        lazy _ (Prog.ask y fun r => (k r).via openH) T
      cases e : T y with
      | some v =>
        simp only [keeps, e, lazy]
        exact ih v T
      | none =>
        simp only [keeps, e, lazy]
        exact congrArg (PMF.bind _) (funext fun v => ih v _)
theorem pr_aside_open (P' : Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Out) Prop) :
    Env.closed.Pr (aside (fun _ => unif Out) P') = (Env.random fun _ => unif Out).Pr (P'.via openH) := by
  simp only [Env.Pr, Env.closed, Common.Ladder.law_fixed, Common.Ladder.law_random, aside, ← fixed_aside]

/-! ## Answering the calls of a program that keeps a private oracle -/
section Commute
variable {X : Type} {YX : X → Type} {σ α : Type} (ν : (z : Bytes) → PMF Out)
/-- A program that calls nothing, on a family of calls that includes a private `H`. -/
def liftE {γ : Type} (q : Prog Empty (fun _ => Unit) γ) : Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Out) γ :=
  q.via fun e => e.elim
theorem serve_liftE {γ : Type} (q : Prog Empty (fun _ => Unit) γ) (T : Bytes → Option Out) :
    (liftE q).serve (keeps ν) T = (fun b => (b, T)) <$> q := by
  induction q with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask e k ih => exact e.elim
/-- The host `h` below a private `H`: it answers the outer calls as `h` does and passes a call of `H` on. -/
def liftHost (h : (x : X) → σ → Prog Empty (fun _ => Unit) (YX x × σ)) :
    (c : X ⊕ Bytes) → σ → Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Out) (Two YX (fun _ => Out) c × σ)
  | .inl x, s => liftE (h x s)
  | .inr z, s => (·, s) <$> call (R := Two (fun _ => Unit) fun _ => Out) (.inr z)
theorem serve_aside_gen (h : (x : X) → σ → Prog Empty (fun _ => Unit) (YX x × σ))
    (p : Prog (X ⊕ Bytes) (Two YX fun _ => Out) α) (s : σ) (T : Bytes → Option Out) :
    (Prod.fst <$> p.serve (keeps ν) T).serve h s = Prod.fst <$> (p.serve (liftHost h) s).serve (keeps ν) T := by
  induction p generalizing s T with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s T)
  | ask c k ih =>
    rcases c with x | z
    · show (Prod.fst <$> ((keeps ν (.inl x) T).bind fun r => (k r.1).serve (keeps ν) r.2)).serve h s =
        Prod.fst <$> ((liftE (h x s)).bind fun r => (k r.1).serve (liftHost h) r.2).serve (keeps ν) T
      simp only [keeps, ← bind_eq, serve_seq, serve_map, serve_call, serve_liftE, _root_.map_bind, bind_map_left]
      exact congrArg (h x s >>= ·) (funext fun r => (serve_map h _ Prod.fst r.2).symm.trans (ih r.1 r.2 T))
    · show (Prod.fst <$> ((keeps ν (.inr z) T).bind fun r => (k r.1).serve (keeps ν) r.2)).serve h s =
        Prod.fst <$> ((((·, s) <$> call (R := Two (fun _ => Unit) fun _ => Out) (.inr z)).bind fun r =>
          (k r.1).serve (liftHost h) r.2)).serve (keeps ν) T
      cases e : T z with
      | some v =>
        simp only [keeps, e, ← bind_eq, serve_seq, serve_map, serve_call, bind_map_left, pure_bind]
        exact (serve_map h _ Prod.fst s).symm.trans (ih v s T)
      | none =>
        simp only [keeps, e, ← bind_eq, serve_seq, serve_map, serve_call, serve_sample, _root_.map_bind, bind_map_left]
        exact congrArg (sample (ν z) >>= ·) (funext fun v => (serve_map h _ Prod.fst s).symm.trans (ih v s _))
end Commute

/-! ## The game of the forger, with both logs -/
section Main
attribute [local irreducible] signAll
variable (S : Consensus.Suite)
/-- A forger's output. -/
abbrev Forged (S : Consensus.Suite) := Bytes × (sideScheme S).Sig
/-- One run of the forger with the vote key's own secret, both logs kept. -/
def coupled (B : (sideScheme S).Forger (Forged S)) : Prog Bytes (fun _ => Out) ((Bytes × Bytes) × (Forged S × Logs S)) := do
  let k ← sample S.keygen
  let r ← (B k.1).serve (sideHost S k.2) ([], [])
  pure (k, r)
/-- The forger wins against `sideScheme`. -/
def EI (x : (Bytes × Bytes) × (Forged S × Logs S)) : Prop :=
  (match vouchOf x.2.1.1 with
    | some M => ∃ j : Fin 128, S.verify x.1.1 (chainVouch S (domainOf M) j M) (x.2.1.2 j) = true
    | none => ¬ KindEight x.2.1.1 ∧ S.verify x.1.1 x.2.1.1 (x.2.1.2 0) = true) ∧ x.2.1.1 ∉ x.2.2.1.map Prod.fst
theorem abs_oracle (sk : Bytes) (x : Bytes ⊕ Bytes) (st : Logs S) :
    (fun r => (r.1, r.2.1)) <$> sideHost S sk x st = (sideScheme S).oracle sk x st.1 := by
  obtain ⟨a, b⟩ := st
  rcases x with y | m
  · rfl
  · simp only [sideHost, SigScheme.oracle, sideScheme]
    split
    · rw [← fst_serve_noting S sk _ b]
      simp only [Functor.map_map]
    · split
      · rfl
      · simp only [Functor.map_map]
theorem euf_eq (B : (sideScheme S).Forger (Forged S)) :
    (sideScheme S).euf (Env.random fun _ => unif Out) B = (Env.random fun _ => unif Out).Pr (EI S <$> coupled S B) := by
  simp only [SigScheme.euf, coupled]
  congr 1
  simp only [_root_.map_bind, map_pure]
  refine congrArg (sample S.keygen >>= ·) (funext fun k0 => ?_)
  have e := serve_abs Prod.fst (abs_oracle S k0.2) (B k0.1) ([], [])
  dsimp only at e ⊢
  refine (congrArg (· >>= _) e.symm).trans ((bind_map_left _ _ _).trans ?_)
  rfl
/-- The last step of `toVoteKey`: Nilas's vouch string becomes the chain's. -/
def post (pk : Bytes) (r : Forged S) : Bytes × Bytes := match vouchOf r.1 with
  | some M => (chainVouch S (domainOf M) (placeOf S pk M r.2) M, r.2 (placeOf S pk M r.2))
  | none => (r.1, r.2 0)
/-- The vote key's game wins: the chain's string of the output verifies and was not signed. -/
def ES (x : (Bytes × Bytes) × (Forged S × Logs S)) : Prop :=
  S.verify x.1.1 (post S x.1.1 x.2.1).1 (post S x.1.1 x.2.1).2 = true ∧ (post S x.1.1 x.2.1).1 ∉ x.2.2.2.map Prod.fst
theorem via_liftE {γ : Type} (q : Prog Empty (fun _ => Unit) γ) :
    (liftE q).via openH = q.via fun e => e.elim := by
  induction q with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask e k ih => exact e.elim
theorem serve_signer {γ : Type} (sk : Bytes) (p : Prog Bytes (fun _ => Option Bytes) γ) (l : List (Bytes × Option Bytes)) :
    ((p.via fun x => call (R := Two (Two (fun _ => Unit) fun _ => Option Bytes) fun _ => Out) (.inl (.inr x))).serve
      (liftHost (S.scheme.oracle sk)) l).via openH = p.serve (signNoting S sk) l := by
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b l)
  | ask x k ih => exact congrArg (Prog.draw (S.sign sk x)) (funext fun σ => ih σ _)
/-- The host that the vote key's game is for the forger's calls, with `H` made public. -/
def signerHost (sk : Bytes) (x : Bytes ⊕ Bytes) (s : List (Bytes × Option Bytes)) :
    Prog Bytes (fun _ => Out) (Two (fun _ => Out) (fun _ => Option (sideScheme S).Sig) x × List (Bytes × Option Bytes)) :=
  ((sideCalls S x).serve (liftHost (S.scheme.oracle sk)) s).via openH
theorem signer_vouch (sk m : Bytes) (p : Prog Bytes (fun _ => Option Bytes) (Fin 128 → Bytes))
    (a : List (Bytes × Option (Fin 128 → Bytes))) (b : List (Bytes × Option Bytes)) :
    (fun r : Option (Fin 128 → Bytes) × List (Bytes × Option (Fin 128 → Bytes)) × List (Bytes × Option Bytes) => (r.1, r.2.2)) <$>
      ((fun r => (some r.1, (m, some r.1) :: a, r.2)) <$> p.serve (signNoting S sk) b) =
    ((some <$> p.via fun x => call (R := Two (Two (fun _ => Unit) fun _ => Option Bytes) fun _ => Out) (.inl (.inr x))).serve
      (liftHost (S.scheme.oracle sk)) b).via openH := by
  rw [← serve_signer S sk p b]
  erw [serve_map, via_map, Functor.map_map]
  rfl
theorem abs_signer (sk : Bytes) (x : Bytes ⊕ Bytes) (st : Logs S) :
    (fun r => (r.1, r.2.2)) <$> sideHost S sk x st = signerHost S sk x st.2 := by
  obtain ⟨a, b⟩ := st
  rcases x with y | m
  · rfl
  · simp only [sideHost, signerHost, sideCalls]
    split
    · exact signer_vouch S sk _ _ a b
    · split
      · rfl
      · rfl
theorem law_aside_open {γ : Type} (P' : Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Out) γ) :
    Env.closed.law (aside (fun _ => unif Out) P') = (Env.random fun _ => unif Out).law (P'.via openH) := by
  simp only [Env.closed, Common.Ladder.law_fixed, Common.Ladder.law_random, aside, ← fixed_aside]
theorem vote_eq (B : (sideScheme S).Forger (Forged S)) (k : Bytes × Bytes) :
    Env.closed.law ((((toVoteKey S B) k.1).serve (S.scheme.oracle k.2) []) >>= fun x =>
      S.scheme.verify k.1 x.1.1 x.1.2 >>= fun v => pure (v ∧ x.1.1 ∉ x.2.map Prod.fst)) =
    (Env.random fun _ => unif Out).law ((B k.1).serve (sideHost S k.2) ([], []) >>= fun r => pure (ES S (k, r))) := by
  have e1 : ((toVoteKey S B) k.1).serve (S.scheme.oracle k.2) [] =
      aside (fun _ => unif Out) ((((B k.1).via (sideCalls S)).bind fun r => pure (post S k.1 r)).serve
        (liftHost (S.scheme.oracle k.2)) []) :=
    serve_aside_gen (fun _ => unif Out) (S.scheme.oracle k.2) _ [] (fun _ => none)
  rw [e1]
  have e2 := Common.Ladder.aside_seq (fun _ : Bytes => unif Out)
    ((((B k.1).via (sideCalls S)).bind fun r => pure (post S k.1 r)).serve (liftHost (S.scheme.oracle k.2)) [])
    (f := fun x => pure (S.verify k.1 x.1.1 x.1.2 = true ∧ x.1.1 ∉ x.2.map Prod.fst))
    (g := fun x => S.scheme.verify k.1 x.1.1 x.1.2 >>= fun v => pure (v ∧ x.1.1 ∉ x.2.map Prod.fst)) (fun _ _ => rfl)
  rw [← e2, law_aside_open]
  congr 1
  simp only [← bind_eq]
  erw [serve_seq, serve_via]
  show Prog.via openH (((B k.1).serve (fun x s => (sideCalls S x).serve (liftHost (S.scheme.oracle k.2)) s) [] >>=
      fun r => pure (post S k.1 r.1, r.2)) >>= fun x => pure (S.verify k.1 x.1.1 x.1.2 = true ∧ x.1.1 ∉ x.2.map Prod.fst)) = _
  erw [LawfulMonad.bind_assoc]
  show Prog.via openH ((B k.1).serve (fun x s => (sideCalls S x).serve (liftHost (S.scheme.oracle k.2)) s) [] >>=
      fun r => pure (S.verify k.1 (post S k.1 r.1).1 (post S k.1 r.1).2 = true ∧ (post S k.1 r.1).1 ∉ r.2.map Prod.fst)) = _
  erw [via_bind, via_serve]
  show (B k.1).serve (signerHost S k.2) [] >>= (fun r => pure (S.verify k.1 (post S k.1 r.1).1 (post S k.1 r.1).2 = true ∧
        (post S k.1 r.1).1 ∉ r.2.map Prod.fst)) = _
  have e3 := serve_abs Prod.snd (abs_signer S k.2) (B k.1) ([], [])
  dsimp only at e3
  refine (congrArg (· >>= _) e3.symm).trans ((bind_map_left _ _ _).trans ?_)
  rfl

/-! ## What a run keeps -/
theorem leaves_mono_side {Q γ : Type} {R : Q → Type} {P P' : γ → Prop} {p : Prog Q R γ} (h : Leaves P p) (i : ∀ a, P a → P' a) :
    Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
theorem side_leaves_bind {Q γ δ : Type} {R : Q → Type} {P : δ → Prop} (p : Prog Q R γ) (f : γ → Prog Q R δ)
    (h : Leaves (fun a => Leaves P (f a)) p) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
theorem law_support_of_leaves {Q γ : Type} {R : Q → Type} (E : Env Q R) {P : γ → Prop} {p : Prog Q R γ} (hp : Leaves P p) :
    ∀ a ∈ (E.law p).support, P a := by
  intro a ha
  simp only [Env.law, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ha
  obtain ⟨s, -, r, hr, rfl⟩ := ha
  exact lawWith_leaves hp s r hr
/-- Each string that the vote key signed comes from a request: the chain's string of a vouch at some index, or a request
that is neither a vouch nor of kind 8. -/
def Inv (st : Logs S) : Prop := ∀ t ∈ st.2.map Prod.fst, ∃ m ∈ st.1.map Prod.fst,
  (∃ M j, vouchOf m = some M ∧ t = chainVouch S (domainOf M) j M) ∨ (¬ KindEight m ∧ t = m)
theorem leaves_fmap_side {Q γ δ : Type} {R : Q → Type} {P : δ → Prop} {f : γ → δ} {p : Prog Q R γ}
    (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) := side_leaves_bind p _ h
theorem inv_step (sk : Bytes) (x : Bytes ⊕ Bytes) (st : Logs S) (h : Inv S st) :
    Leaves (fun r => Inv S r.2) (sideHost S sk x st) := by
  obtain ⟨a, b⟩ := st
  rcases x with y | m
  · exact fun _ => h
  · simp only [sideHost]
    split
    · rename_i M e
      have h0 := leaves_noting S sk (asks_signAll S (domainOf M) M) b b fun t ht => .inl ht
      generalize signAll S (domainOf M) M = p at h0 ⊢
      refine leaves_fmap_side (leaves_mono_side h0 fun r hr t ht => ?_)
      rcases hr t ht with ht | ⟨j, rfl⟩
      · obtain ⟨m', hm', h1⟩ := h t ht
        exact ⟨m', List.mem_cons_of_mem _ hm', h1⟩
      · exact ⟨m, List.mem_cons_self .., .inl ⟨M, j, e, rfl⟩⟩
    · split
      · intro t ht
        obtain ⟨m', hm', h1⟩ := h t ht
        exact ⟨m', List.mem_cons_of_mem _ hm', h1⟩
      · rename_i hk
        intro σ t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨_, List.mem_cons_self .., .inr ⟨hk, rfl⟩⟩
        · obtain ⟨m', hm', h1⟩ := h t ht
          exact ⟨m', List.mem_cons_of_mem _ hm', h1⟩
theorem inv_serve (sk : Bytes) {γ : Type}
    (p : Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Option (sideScheme S).Sig) γ) (st : Logs S) (h : Inv S st) :
    Leaves (fun r => Inv S r.2) (p.serve (sideHost S sk) st) := by
  induction p generalizing st with
  | ret a => exact h
  | draw q f ih => exact fun b => ih b st h
  | ask x f ih =>
    refine side_leaves_bind _ _ ?_
    refine leaves_mono_side (inv_step S sk x st h) fun r hr => ih r.1 r.2 hr

/-! ## Collisions -/
/-- The pair that the finder outputs for a run. -/
def pairOf (r : Forged S × Logs S) : (Bytes × Bytes) × (Bytes × Bytes) :=
  let label := Consensus.ascii "side-signer/vouch"
  let xs : List Bytes := (r.1.1 :: r.2.1.map Prod.fst).filterMap vouchOf
  (((xs ×ˢ xs : List (Bytes × Bytes))).find? fun x : Bytes × Bytes => x.1 ≠ x.2 ∧ S.hash label x.1 = S.hash label x.2).elim
    (([], []), ([], [])) fun x => ((label, x.1), (label, x.2))
/-- The finder wins on the run. -/
def EF (x : (Bytes × Bytes) × (Forged S × Logs S)) : Prop :=
  (pairOf S x.2).1 ≠ (pairOf S x.2).2 ∧ S.hash (pairOf S x.2).1.1 (pairOf S x.2).1.2 = S.hash (pairOf S x.2).2.1 (pairOf S x.2).2.2
theorem ef_of (x : (Bytes × Bytes) × (Forged S × Logs S)) {M M' : Bytes}
    (hM : M ∈ (x.2.1.1 :: x.2.2.1.map Prod.fst).filterMap vouchOf) (hM' : M' ∈ (x.2.1.1 :: x.2.2.1.map Prod.fst).filterMap vouchOf)
    (hne : M ≠ M') (hh : S.hash (Consensus.ascii "side-signer/vouch") M = S.hash (Consensus.ascii "side-signer/vouch") M') :
    EF S x := by
  unfold EF pairOf
  dsimp only
  set xs := (x.2.1.1 :: x.2.2.1.map Prod.fst).filterMap vouchOf
  set L := Consensus.ascii "side-signer/vouch"
  have hx : (M, M') ∈ (xs ×ˢ xs : List (Bytes × Bytes)) := List.mem_product.2 ⟨hM, hM'⟩
  have hsome : (List.find? (fun x : Bytes × Bytes => decide (x.1 ≠ x.2 ∧ S.hash L x.1 = S.hash L x.2))
      (xs ×ˢ xs)).isSome := List.find?_isSome.2 ⟨(M, M'), hx, by simp [hne, hh]⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
  have py := List.find?_some hy
  simp only [decide_eq_true_eq] at py
  rw [hy]
  simp only [Option.elim, ne_eq, Prod.mk.injEq, true_and]
  exact ⟨py.1, py.2⟩
theorem placeOf_passes {pk M : Bytes} {sig : (sideScheme S).Sig}
    (h : ∃ j : Fin 128, S.verify pk (chainVouch S (domainOf M) j M) (sig j) = true) :
    S.verify pk (chainVouch S (domainOf M) (placeOf S pk M sig) M) (sig (placeOf S pk M sig)) = true := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, List.mem_finRange j, hj⟩ :
    ((List.finRange 128).find? fun j : Fin 128 => S.verify pk (chainVouch S (domainOf M) j M) (sig j)).isSome)
  have e : placeOf S pk M sig = i := by rw [placeOf, hi]; rfl
  rw [e]
  exact List.find?_some (p := fun j : Fin 128 => S.verify pk (chainVouch S (domainOf M) j M) (sig j)) hi
theorem imp (k : Bytes × Bytes) (r : Forged S × Logs S) (hi : Inv S r.2) (he : EI S (k, r)) : ES S (k, r) ∨ EF S (k, r) := by
  obtain ⟨⟨m, σ⟩, a, b⟩ := r
  obtain ⟨hv, hm⟩ := he
  simp only at hv hm hi
  cases e : vouchOf m with
  | some M =>
    simp only [e] at hv
    have hp : post S k.1 (m, σ) = (chainVouch S (domainOf M) (placeOf S k.1 M σ) M, σ (placeOf S k.1 M σ)) := by
      simp only [post, e]
    by_cases hc : chainVouch S (domainOf M) (placeOf S k.1 M σ) M ∈ b.map Prod.fst
    · obtain ⟨m', hm', ⟨M', j, e', h1⟩ | ⟨hk, h1⟩⟩ := hi _ hc
      · obtain ⟨-, hh⟩ := chainVouch_inj h1
        by_cases hMM : M = M'
        · subst hMM
          exact absurd (by rw [eq_of_vouchOf e, ← eq_of_vouchOf e']; exact hm') hm
        · refine .inr (ef_of S (k, ((m, σ), a, b)) (M := M) (M' := M') ?_ ?_ hMM hh)
          · exact List.mem_filterMap.2 ⟨m, List.mem_cons_self .., e⟩
          · exact List.mem_filterMap.2 ⟨m', List.mem_cons_of_mem _ hm', e'⟩
      · exact absurd (h1 ▸ chainVouch_kind S _ _ _) hk
    · exact .inl ⟨by rw [hp]; exact placeOf_passes S hv, by rw [hp]; exact hc⟩
  | none =>
    simp only [e] at hv
    have hp : post S k.1 (m, σ) = (m, σ 0) := by simp only [post, e]
    refine .inl ⟨by rw [hp]; exact hv.2, by
      rw [hp]
      intro hc
      obtain ⟨m', hm', ⟨M', j, -, h1⟩ | ⟨-, h1⟩⟩ := hi _ hc
      · exact hv.1 (by rw [show m = _ from h1]; exact chainVouch_kind S _ _ _)
      · exact hm (by rw [show m = m' from h1]; exact hm')⟩

theorem via_inr_open {γ : Type} (p : Prog Bytes (fun _ => Out) γ) :
    (p.via fun y => call (R := Two (fun _ => Unit) fun _ => Out) (.inr y)).via openH = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
theorem coll_eq (B : (sideScheme S).Forger (Forged S)) :
    S.coll (sideFinder S B) = (Env.random fun _ => unif Out).Pr (EF S <$> coupled S B) := by
  unfold Consensus.Suite.coll collision sideFinder
  let G' : Prog Bytes (fun _ => Out) ((Bytes × Bytes) × (Bytes × Bytes)) := do
    let k ← sample S.keygen
    let r ← (B k.1).serve (sideHost S k.2) ([], [])
    pure (pairOf S r)
  let chk : (Bytes × Bytes) × (Bytes × Bytes) → Prog Empty (fun _ => Unit) Prop := fun p =>
    pure (p.1 ≠ p.2 ∧ S.hash p.1.1 p.1.2 = S.hash p.2.1 p.2.2)
  show Env.closed.Pr (aside (fun _ => unif Out) (G'.via fun y => call (R := Two (fun _ => Unit) fun _ => Out) (.inr y)) >>= chk) = _
  have e := Common.Ladder.aside_seq (fun _ : Bytes => unif Out)
    (G'.via fun y => call (R := Two (fun _ => Unit) fun _ => Out) (.inr y)) (f := fun p => liftE (chk p)) (g := chk)
    (fun a T' => by rw [serve_liftE, Functor.map_map]; rfl)
  rw [← e, pr_aside_open]
  congr 1
  erw [via_bind, via_inr_open]
  show G' >>= (fun p => pure (p.1 ≠ p.2 ∧ S.hash p.1.1 p.1.2 = S.hash p.2.1 p.2.2)) = _
  simp only [G', coupled, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, map_pure]
  rfl

theorem vote_pr (B : (sideScheme S).Forger (Forged S)) :
    S.euf (toVoteKey S B) = (Env.random fun _ => unif Out).Pr (ES S <$> coupled S B) := by
  unfold Consensus.Suite.euf SigScheme.euf
  show (Env.closed.law (sample S.keygen >>= fun k => ((toVoteKey S B) k.1).serve (S.scheme.oracle k.2) [] >>= fun x =>
      S.scheme.verify k.1 x.1.1 x.1.2 >>= fun v => pure (v ∧ x.1.1 ∉ x.2.map Prod.fst)) True).toReal = _
  rw [Env.law_sample_seq]
  unfold Env.Pr coupled
  rw [Env.law_map, Env.law_sample_seq, PMF.map_bind]
  refine congrArg (fun μ : PMF Prop => (μ True).toReal) (congrArg S.keygen.bind (funext fun k => ?_))
  rw [vote_eq, ← Env.law_map]
  congr 1
  erw [_root_.map_bind]
  rfl
theorem leaves_coupled (B : (sideScheme S).Forger (Forged S)) :
    Leaves (fun x => Inv S x.2.2) (coupled S B) := by
  refine side_leaves_bind _ _ (fun k => ?_)
  exact side_leaves_bind _ _ (leaves_mono_side (inv_serve S k.2 (B k.1) ([], []) (fun t ht => by simp at ht)) fun r hr => hr)
theorem sideEuf : SideEuf := fun S B => by
  rw [euf_eq, vote_pr, coll_eq]
  refine Env.pr_le_add_of_imp _ _ fun x hx h => ?_
  exact imp S x.1 x.2 (law_support_of_leaves _ (leaves_coupled S B) x hx) h

theorem sideBound : SideBound := fun P S W eS μ n q qS U w 𝒜 fit hc => by
  have h := Nilas.bound P (sideScheme S) W eS μ n q qS U w 0 𝒜 fit (sideBounded S) hc
  have hs : ∑ p ∈ Finset.range n, (sideScheme S).euf (Env.random fun _ => unif Out) (toEuf P (sideScheme S) n p 𝒜) ≤
      ∑ p ∈ Finset.range n, (S.euf (toVoteKey S (toEuf P (sideScheme S) n p 𝒜)) +
        S.coll (sideFinder S (toEuf P (sideScheme S) n p 𝒜))) :=
    Finset.sum_le_sum fun p _ => sideEuf S _
  linarith
end Main
end Nilas
