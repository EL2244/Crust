import Sylvanite.Spec.Lemmas.Math.Quantum.SimReads
import Sylvanite.Spec.Lemmas.Math.Quantum.MultiLocalMore
/-! The calls of the thin simulator. -/
noncomputable section
namespace Sylvanite.Final.QPrf.TS
open Quantum Suite Suite.QPrf Seeding Bridge Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (E : (C.suite N).cl.Thin) {M : Reg Bytes} {α : Type}

variable (K : Keys (C.suite N) u) (G : Syms (C.suite N) u) (s : Kept (N := N) u)

def layer (hT : Tags T) (n : Fin 3) : Overlay (RB Bytes Block) (InR E u) (OutR N u) 67 :=
  ⟨innerOf T E K n, outerOf T K s, valS T E K G s n, n = 1, valS_reads T E K G s hT n⟩

theorem layer_dom (hT n) : (layer T E K G s hT n).Dom M (inD T u E M) (outD T u M) :=
  dom_of T E K s n

variable (u M) in
abbrev SimM := MProg (E.Tab ⊕ Option (Tr C N u)) (InR E u) (OutR N u) (M.on (inD T u E M)) (outD T u M) 67
  (Out C N u) (OutR N u)

variable (ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q))

def opM (o : MOp (E.Tab ⊕ Option (Tr C N u)) (InR E u) (OutR N u) (M.on (inD T u E M)) (outD T u M) 67) :
    SimM T u E M (MOpR o) := MProg.op o
def callM (y : Out C N u) : SimM T u E M (OutR N u y) := MProg.call y
def strs (c : Comp Bytes (RB Bytes Block) α) : SimM T u E M α := c.subst fun b => callM T E (.inl b)
def readH1 (p : Tr C N u) : SimM T u E M (C.suite N).H.R1 := opM T E (.ap (.ask (.inr p)))
def peekT (t : E.T) : SimM T u E M (Option E.D) := opM T E (.peek (.inl t))
def buy (p : Tr C N u) : SimM T u E M (Option (C.suite N).H.Out) :=
  callM T E (.inr p)

open Classical in
/-- A classical call of a protocol hash whose value on strings is `y`. -/
def hashM (q : (C.suite N).HQ) (y : (C.suite N).HR q) : SimM T u E M ((C.suite N).HR q) :=
  match K.tri (QR := QR C N) (.inl q) with
  | none => pure (s.side.1.overlay (only q y) (.inl q))
  | some (p, none) => (fun r => K.join (fun _ => r) (only q y) (.inl q)) <$> readH1 T E p
  | some (p, some v) => do
    let r ← readH1 T E p
    if p.1 ∈ s.st.cor then
      let a ← strs T E (ρ (.inl (.inl (.ht (K.kid p.1) p.2.1))))
      let o ← buy T E p
      pure (K.over (fun _ _ => if Correct G p.1 a r v then o else none) (only q y) (.inl q))
    else pure (K.over (gated s.st s.z s.look) (only q y) (.inl q))

/-- A string or a typed query; `none` gives up. -/
def readM : ∀ q : TQ C N, SimM T u E M (Option (TR C N q))
  | .inl b => strs T E (ask b) >>= fun a => match T.β.dec b with
    | some ⟨.inl (.inl q), i⟩ => (fun r => some (setIn T q i a r)) <$>
        hashM T E K G s ρ q (valIn T q a)
    | _ => ((carve T.β E).src b).elim (pure (some a)) fun t =>
        Option.map (fun d => (carve T.β E).put b d a) <$> peekT T E t
  | .inr (.inl (.inl q)) => some <$> (strs T E (ρ (.inl (.inl q))) >>= hashM T E K G s ρ q)
  | .inr (.inl (.inr (.inl q))) =>
      E.tryRead (fun q => strs T E (ρ (.inl (.inr (.inl q))))) (peekT T E) q
  | .inr q => some <$> strs T E (ρ q)

variable (Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F)

/-- What the server asks. A revealed point opens the input that hashes to it and buys its output. -/
def worldM : ∀ q : IQ (C.suite N) u, Kept (N := N) u →
    SimM T u E M (IR (C.suite N) u q × Kept (N := N) u)
  | .ht g, s => (·, s) <$> strs T E (ρ (.inl (.inl (.ht (K.kid g.1) g.2))))
  | .sym i q, s => pure (G i q, s)
  | .reveal g a, s => do
    let o : E.Tab ⊕ Option (Tr C N u) ← opM T E (.meas fun v => .inr (Pt.find g a fun p => v (.inr p)))
    let some p := o.getRight?.join.filter fun p => Pt.grp p = g | pure ((), s)
    let y ← buy T E p
    pure ((), { s with op := (p, a) :: s.op, paid := (p, y) :: s.paid })
  | .out p, s => (fun o => (o.getD (Classical.arbitrary _), s)) <$> buy T E p
  | .hc _ x c, s => (fun r => ((s.side.1.get (hcIn K x c)).getD r, s)) <$>
      strs T E (ρ (.inl (.inl (.hc (K.kid x.i) x.tag x.ct x.y c))))
  | .hide _ x, s => (fun d => (d, { s with side := (s.side.1, (x, d) :: s.side.2) })) <$>
      coin (PMF.uniformOfFintype (C.suite N).H.Dig)
  | .unveil x c, s => pure ((), { s with side := s.side.unveil K x c })

variable (hT : Tags T) (ctx : ClSt (C.suite N).H → (C.suite N).P.FullKey)

/-- One call of the front. -/
def stepM : ∀ x : FQ C N u M, Kept (N := N) u →
    SimM T u E M (Option (FR x × Kept (N := N) u))
  | .inl (.inl (.act I)), s => (fun j => some (j, s)) <$> opM T E (.act (M := M.on _) I)
  | .inl (.inl (.query q)), s => do
    opM T E (.query ((layer T E K G s hT 0).multi (layer_dom T E K G s hT 0) q))
    opM T E (.query ((layer T E K G s hT 1).multi (layer_dom T E K G s hT 1) q))
    opM T E (.query ((layer T E K G s hT 2).multi (layer_dom T E K G s hT 2) q))
    pure (some ((), s))
  | .inl (.inr q), s => Option.map (·, s) <$> readM T E K G s ρ q
  | .inr (.inl v), s => Option.map (·, s) <$>
      E.tryCheck (fun q => strs T E (ρ (.inl (.inr (.inl q))))) (peekT T E) (fun g =>
        (fun o : E.Tab ⊕ Option (Tr C N u) => o.getLeft?.getD (g fun _ => none)) <$>
          opM T E (.meas fun v => .inl (g fun t => v (.inl t)))) v.1 (ctx v.1) v.2
  | .inr (.inr y), s => (fun o => some (o.1.1, { o.2 with st := o.1.2 })) <$>
      (server K y s.st).sim (worldM T E K G ρ Pt) s

/-! ### The simulator -/

variable (d : (C.suite N).ServerKey)

/-- A program of the front, for the keys `ks`. -/
def runM (ks : List (Made C N)) (c : FProg C N u M α) (s : Kept (N := N) u) :
    SimM T u E M (Option (α × Kept (N := N) u)) :=
  c.simE (stepM T E (keysOf (sks u d ks)) (symsOf (sks u d ks)) ρ Pt hT (ctxOf (pubs (u := u) d ks))) s

variable (u) in
/-- The keys, the corrupt ones, the last request if it was accepted, and the rest of the state, which is `none`
once the simulator has given up. -/
structure Thinned where
  ks : List (Made C N) := []
  cs : List ℕ := []
  acc : Option (Acc C N u) := none
  live : Option (Kept (N := N) u × Log (In E u) (InR E u)) := some ({}, [])

variable {K₁ : Type} [LinearOrder K₁] (κ : (M.on (inD T u E M)).D ↪ K₁) (n : ℕ)

abbrev regO : Reg (Out C N u) := Reg.listed κ (InR E u) (OutR N u) (outD T u M) 67 n
@[reducible] def regL : Reg (Bytes ⊕ Triple) where
  W := (regO T E κ n).W
  dec := (regO T E κ n).dec
  D := (outD T u M).image (Sum.map id (enc T))
  init := (regO T E κ n).init
abbrev SimL := Quantum.Prog (SimR (RB Bytes Block)) (regL T E κ n) (Bytes ⊕ Triple) (SimR (RB Bytes Block))

def askL (x : Op (SimR (RB Bytes Block)) (regL T E κ n) ⊕ (Bytes ⊕ Triple)) :
    SimL T E κ n (SumR OpR (SimR (RB Bytes Block)) x) := ask (R := SumR OpR (SimR (RB Bytes Block))) x

/-- Outputs come from the random function. -/
def pullS (H : ∀ q, SimR (RB Bytes Block) q) : ∀ q : Out C N u, OutR N u q
  | .inl b => H (.inl b)
  | .inr p => (H (.inr (enc T p))).bind (partialInv encD)

def routeS : ∀ x : Op (OutR N u) (regO T E κ n) ⊕ Out C N u, SimL T E κ n (SumR OpR (OutR N u) x)
  | .inl (.act I) => askL T E κ n (.inl (.act I))
  | .inl (.query q) => askL T E κ n (.inl (.query
      { at' w := (q.at' w).map (Sum.map id (enc T))
        σ H := q.σ (pullS T H)
        dom w c h := by
          obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 h
          exact Finset.mem_image_of_mem _ (q.dom w x e)
        reads H H' w h := q.reads _ _ w fun c e => by
          have := h _ (congrArg (Option.map _) e)
          cases c; exacts [this, congrArg (Option.bind · _) this]
        keeps H w := by rw [q.keeps] }))
  | .inr (.inl b) => askL T E κ n (.inr (.inl b))
  | .inr (.inr p) => (fun o : Option Bytes => o.bind (partialInv encD)) <$>
      askL T E κ n (.inr (.inr (enc T p)))

/-- The same on the list of at most `n` entries; `a` is the answer after giving up. -/
def Thinned.run (s : Thinned u E) (a : α) (c : FProg C N u M α) :
    SimL T E κ n (α × Thinned u E) :=
  s.live.elim (pure (a, s)) fun l =>
    (fun o => (o.bind fun o => o.1.map fun r => (r.1, { s with live := some (r.2, o.2) })).getD
      (a, { s with live := none })) <$>
      ((runM T E ρ Pt hT d s.ks c l.1).onList κ n l.2).subst (routeS T E κ n)

def strsL (c : Comp Bytes (RB Bytes Block) α) : SimL T E κ n α :=
  c.subst fun b => askL T E κ n (.inr (.inl b))

/-- The calls of the ideal world; `mk` makes a key. -/
def callL (mk : Comp (Q₂ C N) (R₂ C N) (Made C N)) : ∀ q : SimQ, Thinned u E → SimL T E κ n (q.Ans ℕ × Thinned u E)
  | .key _, s => (fun k => (([k.1], k.2.map fun k => (k.2, kref C k.1.1.kid)),
      { s with ks := s.ks ++ [k], live := k.2.bind fun _ => s.live })) <$>
      strsL T E κ n (mk.subst (via₂ ρ))
  | .corrupt i, s => (fun o => (o.1, { o.2 with cs := ((pos u s.ks i).map (·.1)).toList ++ s.cs })) <$>
      s.run T E ρ Pt hT d κ n none
        ((transC T (pos u s.ks) (pubs d s.ks) (secs u s.ks) id (.corrupt i)).subst toF)
  | .upkeep i, s => s.run T E ρ Pt hT d κ n ([], none)
      ((transC T (pos u s.ks) (pubs d s.ks) (secs u s.ks) id (.upkeep i)).subst toF)
  | .accept i t req, s => (fun o => ((o.1.1, o.1.2.isSome), { o.2 with acc := o.1.2 })) <$>
      s.run T E ρ Pt hT d κ n ([], none) ((check T (Par.real T d Pt) s.ks i t req).subst toF)
  | .respond .., s => s.acc.elim (pure ([], s)) fun a =>
      (fun o => ((Option.map T.W.resp o.1).getD [], o.2)) <$>
        s.run T E ρ Pt hT d κ n none (fcall (.inr (.inr (.eval a.1 a.2.1 a.2.2.1 a.2.2.2))))
  | .permit i t len, s => (pos u s.ks i).elim (pure (([], false), s)) fun j =>
      (partialInv T.W.tag t).elim (pure (([0], false), s)) fun t =>
        if 65535 ≤ len then pure (([0], false), s) else
        (fun r : (C.suite N).H.RT => (([0], ((C.suite N).H.toH r).isSome), s)) <$>
          strsL T E κ n (ρ (.inl (.inl (.ht (pubs d s.ks j).kid t))))
  | .verdict .., s => pure ([], s)
  | .session .., s => pure (([], none, none, false), s)
  | .start .., s => pure (([], none), s)
  | .finish .., s => pure (([], false), s)

instance : DecidableEq (Held (OutR N u) (outD T u M) 67 ×
  SDb (M := (M.on (inD T u E M)).held (OutR N u) (outD T u M) 67) (InR E u) κ n) := Classical.decEq _

abbrev eL : (regL T E κ n).W ≃ M.W × (Held (OutR N u) (outD T u M) 67 ×
    SDb (M := (M.on (inD T u E M)).held (OutR N u) (outD T u M) 67) (InR E u) κ n) :=
  listE (R₁ := InR E u) (R₂ := OutR N u) (D₂ := outD T u M) (k := 67) κ n

end Sylvanite.Final.QPrf.TS
