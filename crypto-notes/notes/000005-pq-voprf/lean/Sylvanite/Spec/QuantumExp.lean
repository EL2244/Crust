import Sylvanite.Spec.QuantumSeek
import Sylvanite.Spec.QuantumMulti
import Sylvanite.Spec.QuantumTry
import Sylvanite.Spec.QuantumRun
import Sylvanite.Spec.Math.Quantum.PrfEffDefs
import Sylvanite.Spec.Math.Quantum.TableLaw
/-!
The two searches behind pseudorandomness, on strings. The inner oracle holds the Merkle tree and the
check hashes of the keys. The outer one holds strings and a random table of the keys' tag hashes,
input hashes and outputs.
-/
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Seeding Bridge Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  (E : (C.suite N).cl.Thin) {u : ℕ} {M : Reg Bytes} {α : Type}

variable (u) in
abbrev In := E.T ⊕ HC (C.suite N) u
variable (u) in
abbrev InR : In E u → Type := SumR (fun _ => E.D) (RC (C.suite N) u)
noncomputable instance : DecidableEq (In E u) := Classical.decEq _
noncomputable instance (q : In E u) : Fintype (InR E u q) := by cases q <;> infer_instance
instance (q : In E u) : Nonempty (InR E u q) := by cases q <;> infer_instance
variable (C N u) in
abbrev Out := Bytes ⊕ Ent (C.suite N) u
variable (C N u) in
abbrev OutR : Out C N u → Type := SumR (RB Bytes Block) (EntR (C.suite N) u)
noncomputable instance : DecidableEq (Out C N u) := Classical.decEq _

variable (u M) in
noncomputable abbrev regE : Reg (In E u) := M.on (((carve T.β E).dom M).disjSum Finset.univ)
variable (C N u M) in
noncomputable abbrev domO : Finset (Out C N u) := M.D.disjSum Finset.univ
variable (u M) in
abbrev EM := MProg (E.Tab ⊕ Chunks (C.suite N)) (InR E u) (OutR C N u) (regE T E u M) (domO C N u M) 4
  (Out C N u ⊕ (C.suite N).SymQ) (SumR (OutR C N u) fun _ => (C.suite N).P.F)

/-- Block `a` of string `i` of the query `q`, changed so that the answer is `r`. -/
noncomputable def putAt (q : (C.seeding N).Q) (i : T.β.I q) (r : (C.seeding N).R q) (a : Block) : Block :=
  (T.β.split q).symm (r, (T.β.split q fun _ => a).2) i

variable (K : Keys (C.suite N) u) (G : Syms (C.suite N) u)

/-- The inner input of a check hash under one of the keys. -/
noncomputable def hcOf : (C.suite N).HQ → Option (HC (C.suite N) u)
  | .hc kid t ct y c => (K.idx kid).map fun i => some (((i, t), ct), y, c)
  | _ => none

/-- The answer that the table `τ` or the check hash `c` gives in state `s`. -/
noncomputable def given (s : St (C.suite N) u) (τ : ∀ x, EntR (C.suite N) u x)
    (c : HC (C.suite N) u → (C.suite N).H.Dig) : ∀ h : (C.suite N).HQ, Option ((C.suite N).HR h)
  | .hc kid t ct y z => (hcOf K (.hc kid t ct y z)).map c
  | h => fixd (RR := RR C N) K (outsOf τ) (etaOf τ) (Shown G s) (.inl h)

/-- How a string is answered in state `s`. -/
noncomputable def overE (s : St (C.suite N) u) : Overlay (RB Bytes Block) (InR E u) (OutR C N u) 4 where
  inner b := match T.β.dec b with
    | some ⟨.inl (.inl h), _⟩ => (hcOf K h).map .inr
    | _ => ((carve T.β E).src b).map .inl
  outer b := Fin.cons (some (.inl b)) fun j => match T.β.dec b with
    | some ⟨.inl (.inl h), _⟩ => (needs (QR := QR C N) K (.inl h) j).map .inr
    | _ => none
  val b A H := some <| match T.β.dec b with
    | some ⟨.inl (.inl h), i⟩ => (given K G s (fun x => H (.inr x)) (fun p => A (.inr p)) h).elim
        (H (.inl b)) fun r => putAt T (.inl (.inl h)) i r (H (.inl b))
    | _ => (carve T.β E).join (fun t => A (.inl t)) (fun b => H (.inl b)) b
  idle := true
  reads b A A' H H' h h' := by
    have e : H (.inl b) = H' (.inl b) := h' 0 _ rfl
    have h'' := fun j => h' (Fin.succ j)
    simp only [Fin.cons_succ] at h''
    revert h h''
    split
    · rename_i q i _
      intro h h''
      rw [e]; congr 2
      cases q
      case hc => simp only [given]; cases g : hcOf K _; exacts [rfl, congrArg some (h _ (congrArg (Option.map _) g))]
      all_goals
        exact fixd_needs (τ := fun x => H (.inr x)) (τ' := fun x => H' (.inr x)) K (Shown G s)
          fun j x a => h'' j _ (congrArg (Option.map _) a)
    · intro h _
      simp only [Carve.join, e]
      cases g : (carve T.β E).src b
      exacts [rfl, congrArg (fun d => some ((carve T.β E).put b d _)) (h _ (congrArg (Option.map _) g))]

theorem overE_dom (s) : (overE T E K G s).Dom M (regE T E u M).D (domO C N u M) := fun b hb => by
  refine ⟨fun t h => ?_, Fin.cases (fun c h => by cases h; simpa using hb) fun j c h => ?_⟩
  · simp only [overE] at h
    split at h <;> obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 h
    · simp
    · simpa using ((carve T.β E).dom_dom M x).2 ⟨b, hb, e⟩
  · simp only [overE, Fin.cons_succ] at h
    split at h
    · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp
    · cases h

variable (ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q))

noncomputable def strs {β} (p : Comp Bytes (RB Bytes Block) β) : EM T E u M β :=
  p.subst fun b => MProg.call (.inl (.inl b))
noncomputable def entryM (x : Ent (C.suite N) u) : EM T E u M (EntR _ u x) := 
  MProg.call (Sum.inl (Sum.inr x) : Out C N u ⊕ _)
noncomputable def symsM {β} (c : (C.suite N).Sym β) : EM T E u M β := c.subst fun q => MProg.call (.inr q)
noncomputable def askC (p : HC (C.suite N) u) : EM T E u M (C.suite N).H.Dig := MProg.op (.ap (.ask (Sum.inr p : In E u)))
noncomputable def peekT (t : E.T) : EM T E u M (Option E.D) := MProg.op (.peek (Sum.inl t : In E u))
noncomputable def measT (g : Part (fun _ : E.T => E.D) → E.Tab) : EM T E u M E.Tab :=
  Sum.elim id (fun _ => g fun _ => none) <$> MProg.op (.meas fun p => .inl (g fun t => p (.inl t)))

/-- `given`, by reads. An input of H2 also reads the spare check input. -/
noncomputable def givenM (s : St (C.suite N) u) :
    ∀ h : (C.suite N).HQ, EM T E u M (Option ((C.suite N).HR h))
  | .hc kid t ct y z => (hcOf K (.hc kid t ct y z)).elim (pure none) fun p => some <$> askC T E p
  | h => do
    let rd := fun j => (needs (QR := QR C N) K (.inl h) j).elim (pure none) fun x =>
      (fun r => some (⟨x, r⟩ : Σ x, EntR _ u x)) <$> entryM T E x
    let a ← rd 0; let b ← rd 1; let c ← rd 2
    if h matches .h2 .. then (fun _ => ()) <$> askC T E none
    pure (given K G s (Slots.tab ![a, b, c]) (fun _ => Classical.arbitrary _) h)

/-- A string or a typed query. -/
noncomputable def readE (s : St (C.suite N) u) : ∀ q : TQ C N, EM T E u M (TR C N q)
  | .inl b => strs T E (ask b) >>= fun a => match T.β.dec b with
    | some ⟨.inl (.inl h), i⟩ => (·.elim a fun r => putAt T (.inl (.inl h)) i r a) <$> givenM T E K G s h
    | _ => ((carve T.β E).src b).elim (pure a) fun t =>
      (fun o => (carve T.β E).put b (o.getD (Classical.arbitrary _)) a) <$> peekT T E t
  | .inr (.inl (.inl h)) => givenM T E K G s h >>= (·.elim (strs T E (ρ (.inl (.inl h)))) pure)
  | .inr (.inl (.inr (.inl q))) =>
      Prod.fst <$> E.tryOwn (fun q => strs T E (ρ (.inl (.inr (.inl q))))) (peekT T E) q
  | .inr q => strs T E (ρ q)

variable (C N u M) in
/-- The calls of the adversary with the server's state, and those of the server. -/
abbrev WF := (St (C.suite N) u × ((Op (RB Bytes Block) M ⊕ TQ C N) ⊕
  ClSt (C.suite N).H × (C.suite N).cl.Proof)) ⊕ IQ (C.suite N) u
abbrev WFR : WF C N u M → Type :=
  SumR (fun x => SumR (SumR OpR (TR C N)) (fun _ => Option (C.suite N).P.ClWit) x.2) (IR _ u)

/-- The adversary joined with the server, up to its first corruption of key `i`. -/
noncomputable def wireF (i : Fin u) : ∀ x : FQ C N u M, St (C.suite N) u →
    Comp (WF C N u M) WFR (Option (FR x × St (C.suite N) u))
  | .inl x, s => (fun r => some (r, s)) <$> ask (R := WFR) (.inl (s, .inl x))
  | .inr (.inl v), s => (fun r => some (r, s)) <$> ask (R := WFR) (.inl (s, .inr v))
  | .inr (.inr y), s => open Classical in if y = .corrupt i then pure none else
      some <$> (server K y s).subst fun z => ask (R := WFR) (.inr z)

/-- The hash outside the client's proof that a string or typed query stands for. -/
noncomputable def outside : TQ C N → Option (Q₂ C N)
  | .inl b => (T.β.dec b).bind fun x => ((toV C N).dec x.1).bind (·.1.getRight?)
  | .inr q => ((toV C N).dec q).bind (·.1.getRight?)

/-- The calls at which the first search (`false`) or the second may stop. -/
noncomputable def wStop : Bool → WF C N u M → ℕ
  | false, .inl (_, .inl (.inl (.query _))) => 1
  | false, .inl (_, .inl (.inr q)) => match outside T q with
    | some (.inl (.h2 ..)) | some (.inl (.hc ..)) => 1
    | _ => 0
  | false, .inr (.hc ..) => 1
  | true, .inr (.hide ..) => 1
  | _, _ => 0

variable (ctx : ClSt (C.suite N).H → (C.suite N).P.FullKey) (i : Fin u)

/-- One call. The state lists the check values whose inputs are not yet known. -/
noncomputable def execF : ∀ x : WF C N u M, List (Sess (C.suite N) u × (C.suite N).H.Dig) →
    EM T E u M (WFR x × List (Sess (C.suite N) u × (C.suite N).H.Dig))
  | .inl (_, .inl (.inl (.act I))), V => (·, V) <$> MProg.op (.act (M := regE T E u M) I)
  | .inl (s, .inl (.inl (.query q))), V => (·, V) <$>
      MProg.op (.query ((overE T E K G s).multi (overE_dom T E K G s) q))
  | .inl (s, .inl (.inr q)), V => (·, V) <$> readE T E K G ρ s q
  | .inl (_, .inr v), V => (fun o => (o.join, V)) <$> E.tryCheck
      (fun q => strs T E (ρ (.inl (.inr (.inl q))))) (peekT T E) (measT T E) v.1 (ctx v.1) v.2
  | .inr (.ht g), V => (·, V) <$> entryM T E (.inl g)
  | .inr (.sym j q), V => if j = i then (·, V) <$> symsM T E (ask q) else pure (G j q, V)
  | .inr (.reveal ..), V => pure ((), V)
  | .inr (.out p), V => (·, V) <$> entryM T E (.inr (.inr p))
  | .inr (.hc _ x c), V => (·, V) <$> askC T E (x.pt c)
  | .inr (.hide _ x), V => (fun d => (d, (x, d) :: V)) <$> coin (PMF.uniformOfFintype _)
  | .inr (.unveil x c), V => match V.lookup x with
    | some d => (·, V.filter (·.1 ≠ x)) <$> MProg.op (.ap (.prog (Sum.inr (x.pt c) : In E u) d))
    | none => pure ((), V)

/-- Is the input a hidden input of key `i`? -/
noncomputable def testE (s : St (C.suite N) u) : Q₂ C N → EM T E u M Bool
  | .inl (.h2 kid t x v) => do
    let a ← entryM T E (.inl (i, t)); let b ← entryM T E (.inr (.inl (i, t, x)))
    symsM T E (testHit (QR := QR C N) K (fun _ => a, fun _ => b) i s (.inl (.h2 kid t x v)))
  | c => symsM T E (testHit K (Classical.arbitrary _) i s c)

open Classical in
/-- The test at the call where the search stops. The first measures the adversary's register and
tests the input that the call reads; the second measures the check inputs known for the session. -/
noncomputable def finalE : Bool → WF C N u M → EM T E u M Bool
  | false, .inl (s, .inl (.inl (.query q))) =>
    MProg.op (.act (M := regE T E u M) (Instr.readOut M.W)) >>= fun j : Fin (Fintype.card M.W) =>
      ((q.at' ((Fintype.equivFin M.W).symm j)).bind fun b => outside T (.inl b)).elim (pure false)
        (testE T E K i s)
  | false, .inl (s, .inl (.inr q)) => (outside T q).elim (pure false) (testE T E K i s)
  | false, .inr (.hc s x c) => testE T E K i s (hcIn K x c)
  | true, .inr (.hide s y) => if y.i = i ∧ s.Pending y then do
      let l ← MProg.op (.meas fun p => .inr (Finset.univ.filter fun c => p (.inr (y.pt c)) ≠ none))
      (fun c => decide (c ∈ l.getRight?.getD ∅)) <$> symsM T E (chunksS y) else pure false
  | _, _ => pure false

variable (d : (C.suite N).ServerKey)

/-- The search on a public key: it runs `A` up to a uniform one of its first `n` stops and tests. -/
noncomputable def expG (J : Maker C N) (A : RestS T M α) (two : Bool) (n : ℕ) [NeZero n] :
    (C.suite N).Pub → EM T E (u + 1) M Bool :=
  amongS T d J (via₂ fun q => strs T E (ρ q)) fun ks i => do
    let K := keysOf (sks (u + 1) d ks)
    let m ← coin (PMF.uniformOfFintype (Fin n))
    let o ← (stopAt (wStop T two) ((advF T d A ks (secs (u + 1) ks)).simE (wireF K i) {}) m).sim
      (execF T E K (update (symsOf (sks (u + 1) d ks)) i 0) ρ
        (ctxOf fun j => (sks (u + 1) d ks j).pub) i) []
    o.1.elim (pure false) (finalE T E K i two)

noncomputable abbrev expS (A : RestS T M α) := expG (u := u) T E ρ d (.plain T) A

/-- The same on two lists, for `V` superposition queries. -/
noncomputable def expRunG (J : Maker C N) {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]
    (κ₁ : (regE T E (u + 1) M).D ↪ K₁) (κ₂ : domO C N (u + 1) M ↪ K₂) (V : ℕ) (A : RestS T M α)
    (two : Bool) (n : ℕ) [NeZero n] : Run C N := fun k L =>
  Algo.den ((expG T E ρ d J A two n k).algo κ₁ κ₂ (2 * V + 1) (16 * V + 1) (onLeftLog L))

noncomputable abbrev expRun {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]
    (κ₁ : (regE T E (u + 1) M).D ↪ K₁) (κ₂ : domO C N (u + 1) M ↪ K₂) (V : ℕ) (A : RestS T M α) :=
  expRunG T E ρ d (.plain T) κ₁ κ₂ V A

variable (u M) in
abbrev EX := MOp (E.Tab ⊕ Chunks (C.suite N)) (InR E u) (OutR C N u) (regE T E u M) (domO C N u M) 4 ⊕
  (Out C N u ⊕ (C.suite N).SymQ)

end Sylvanite.Final.QPrf
