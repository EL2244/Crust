import Frm.KeyAff
namespace Frm.Key
open Skel Comp Classical Lean.Grind
variable {Pt Pb L X O A C M : Type}

/-- Ideal tags: a check passes if each member of W is corrupt or has sent this message. -/
noncomputable def tags (cor : Pt → Bool) : Res ((Pt × M) ⊕ (List Pt × M)) Bool Unit (List (Pt × M)) where
  σ := List (Pt × M)
  init := .pure []
  hon l q := match q with
    | .inl x => .pure (true, x :: l)
    | .inr x => .pure (decide (∀ j ∈ x.1, cor j = true ∨ (j, x.2) ∈ l), l)
  adv l _ := .pure (l, l)

/-- S beside a mask with the distribution D and the public data p. The adversary names the holders of the mask (record 0), which is
drawn at its first read. -/
noncomputable def masked (D : Dist X) (p : Pb) : Proto (Pt × Nat) (Option (Pb × X)) Pt Unit (Pt × Nat) (Option (Pb × X)) where
  τ := Option X × List Pt
  t0 := (none, [])
  hon s q := match q.2 with
    | 0 => if q.1 ∈ s.2 then (match s.1 with
        | some x => .ret (some (p, x), s)
        | none => .coin D fun x => .ret (some (p, x), (some x, s.2))) else .ret (none, s)
    | g + 1 => (call (q.1, g)).map fun a => (a, s)
  net s i := .ret ((), (s.1, i :: s.2))

inductive MvA (Pt : Type) | touch (i : Pt) | give (i : Pt)
/-- S with more holders of the key: a party marked nw holds record 0 once the adversary gives it, which needs that an old party
has read it. touch lets an old party read the key and reveals its public data. -/
noncomputable def moved (nw : Pt → Bool) : Proto (Pt × Nat) (Option (Pb × X)) (MvA Pt) (Option Pb) (Pt × Nat) (Option (Pb × X)) where
  τ := Cache Pb X × List Pt
  t0 := (fun _ => none, [])
  hon s q := if q.2 = 0 then
      (if nw q.1 then .ret (if q.1 ∈ s.2 then s.1 0 else none, s)
       else (read1 s.1 q.1 0).map fun x => (if x.1.isSome then x.2 0 else none, (x.2, s.2)))
    else (call q).map fun a => (a, s)
  net s q := match q with
    | .touch i => if nw i then .ret (none, s) else (read1 s.1 i 0).map fun x => (x.1, (x.2, s.2))
    | .give i => .ret (none, if (s.1 0).isSome then (s.1, i :: s.2) else s)

variable (K : Type) [CommRing K] [Mod K X] [Mod K O]
/-- A linear way to write a value of X as a value of O, and back. -/
structure Code (X O : Type) [Mod K X] [Mod K O] where
  enc : X → O
  dec : O → X
  lin : ∀ a b (r : K), enc (a + Mod.smul r b) = enc a + Mod.smul r (enc b)
  dec_enc : ∀ a, dec (enc a) = a
/-- The distribution is preserved by x ↦ a − x. -/
def Flip (D : Dist X) : Prop := ∀ (a : X) (G : X → Rat), D.E (fun x => G (sub K a x)) = D.E G

abbrev RL (Pt L X O : Type) := Option (Req Pt L X O)
def up (nw : Bool) (g : Nat) : Nat := if nw = true ∧ g = 0 then 0 else g + 1
def tr (nw : Bool) (r : Req Pt L X O) : Req Pt (RL Pt L X O) X O := ⟨some r, r.W, r.G.map (up nw), fun v => r.fn fun g => v (up nw g)⟩
variable {K}
def rq (e : Code K X O) (W : List Pt) : Req Pt (RL Pt L X O) X O := ⟨none, W, [1, 0], fun v => e.enc (sub K (v 1) (v 0))⟩
def at0 (d : X) : Nat → X := fun g => if g = 0 then d else 0
inductive RAct (Pt Pb X : Type) | deal (W : List Pt) | tell (W : List Pt) | take (W : List Pt) (p : Pb) (d : X)
abbrev Tg (Pt Pb X : Type) := List Pt × Pb × X
abbrev LP (Pt Pb L X O α : Type) := Prog (BH Pt (RL Pt L X O) X O) (BB Pb O) α
abbrev RQ (Pt Pb L X O : Type) := BH Pt (RL Pt L X O) X O ⊕ ((Pt × Tg Pt Pb X) ⊕ (List Pt × Tg Pt Pb X))
def pubOf (i : Pt) (g : Nat) : LP Pt Pb L X O (Option Pb) := .ask (.info i g) fun a => match a with | .pub o => .ret o | _ => .ret none
def loadAll (i : Pt) : List Nat → LP Pt Pb L X O Unit
  | [] => .ret ()
  | g :: l => (pubOf i g).bind fun o => if o.isSome then loadAll i l else .ret ()
variable (K)
def shiftBy (nw : Bool) (d : X) (r : Req Pt L X O) : O := if nw = true ∧ 0 ∈ r.G then r.fn (at0 (K := K) d) else 0

/-- A call of the party i from above, on the public data and the value that it took. -/
noncomputable def above (cor nw : Pt → Bool) (Q : List Pt → Prop) (s : Option (Pb × X)) : BH Pt L X O → LP Pt Pb L X O (BB Pb O)
  | .info i g => if nw i = true ∧ g = 0 then .ret (.pub (s.map (·.1))) else call (.info i (up (nw i) g))
  | .opn i r =>
    if cor i = false ∧ i ∈ r.W ∧ Q r.W ∧ Lin K r.G r.fn then
      (if nw i = true ∧ s = none ∧ 0 ∈ r.G then (loadAll i ((r.G.takeWhile (· ≠ 0)).map (up true))).map fun _ => .bit false
       else call (.opn i (tr (nw i) r)))
    else .ret (.bit false)
  | .get i r => (call (.get i (tr (nw i) r))).map fun a => match a with
    | .val o => .val (o.map (· + shiftBy K (nw i) ((s.map (·.2)).getD 0) r))
    | a => a
variable {K}
/-- A step of the honest party i in the resharing. -/
noncomputable def step (e : Code K X O) (nw : Pt → Bool) (Q : List Pt → Prop) (i : Pt) (s : Option (Pb × X)) :
    RAct Pt Pb X → Prog (RQ Pt Pb L X O) (BB Pb O ⊕ Bool) (Bool × Option (Pb × X))
  | .deal W => if nw i then .ret (false, s) else
      (inL (call (.opn i (rq e W)))).map fun a => (match a with | .bit b => b | _ => false, s)
  | .tell W => if nw i then .ret (false, s) else (inL (call (.get i (rq e W)))).bind fun a => match a with
      | .val (some d) => (inL (pubOf i 1)).bind fun o => match o with
        | some p => (inR (call (.inl (i, (W, p, e.dec d))))).map fun _ => (true, s)
        | none => .ret (false, s)
      | _ => .ret (false, s)
  | .take W p d => if nw i = true ∧ s = none ∧ Q W then (inR (call (.inr (W, (W, p, d))))).bind fun b =>
      if b then (inL (pubOf i 0)).map fun o => if o.isSome then (true, some (p, d)) else (false, s) else .ret (false, s)
    else .ret (false, s)
def who : BH Pt L X O → Pt | .info i _ => i | .opn i _ => i | .get i _ => i
/-- **The parties' code.** nw marks the parties that get the key by resharing. -/
noncomputable def reshare (e : Code K X O) (cor nw : Pt → Bool) (Q : List Pt → Prop) :
    Proto (BH Pt L X O) (BB Pb O) (Pt × RAct Pt Pb X) Bool (RQ Pt Pb L X O) (BB Pb O ⊕ Bool) where
  τ := Pt → Option (Pb × X)
  t0 := fun _ => none
  hon s q := (inL (above K cor nw Q (s (who q)) q)).map fun a => (a, s)
  net s q := if cor q.1 then .ret (false, s) else (step e nw Q q.1 (s q.1) q.2).map fun x => (x.1, put s q.1 x.2)
noncomputable def withResh {A C : Type} (e : Code K X O) (cor nw : Pt → Bool) (Q : List Pt → Prop)
    (R : Res (BH Pt (RL Pt L X O) X O) (BB Pb O) A C) := (reshare (L := L) e cor nw Q).on (R.par (tags cor))

abbrev Ent (Pt L X O : Type) := Pt × Req Pt L X O × O
structure RS (Pt Pb L X O : Type) where
  log : List (Ent Pt (RL Pt L X O) X O) := []
  seen : Nat := 0
  allowed : List (Pt × Req Pt (RL Pt L X O) X O) := []
  tg : List (Pt × Tg Pt Pb X) := []
  held : List Pt := []
  got : List Pt := []
  /-- key minus mask -/
  d : Option X := none
variable (K) in
def ent (nw : Pt → Bool) (d : Option X) (x : Ent Pt L X O) : Ent Pt (RL Pt L X O) X O :=
  (x.1, tr (nw x.1) x.2.1, sub K x.2.2 (shiftBy K (nw x.1) (d.getD 0) x.2.1))
variable (K) in
def RS.sync (nw : Pt → Bool) (s : RS Pt Pb L X O) (l : List (Ent Pt L X O)) : RS Pt Pb L X O :=
  { s with log := (l.take (l.length - s.seen)).map (ent K nw s.d) ++ s.log, seen := l.length }
abbrev OutA (Pt Pb L X O A : Type) := (Pt × RAct Pt Pb X) ⊕ ((BN Pt (RL Pt L X O) X O ⊕ (Pt ⊕ A)) ⊕ Unit)
abbrev OutC (Pt Pb L X O C : Type) := Bool ⊕ ((BD Pt (RL Pt L X O) X O ⊕ (Unit ⊕ C)) ⊕ List (Pt × Tg Pt Pb X))
abbrev InA (Pt L X O A : Type) := BN Pt L X O ⊕ (MvA Pt ⊕ A)
abbrev InC (Pt Pb L X O C : Type) := BD Pt L X O ⊕ (Option Pb ⊕ C)
def mv (q : MvA Pt) : Prog (InA Pt L X O A) (InC Pt Pb L X O C) (Option Pb) := inR (inL (call q))
noncomputable def simStep (e : Code K X O) (D : Dist X) (cor nw : Pt → Bool) (Q : List Pt → Prop) (s : RS Pt Pb L X O) :
    OutA Pt Pb L X O A → Prog (InA Pt L X O A) (InC Pt Pb L X O C) (OutC Pt Pb L X O C × RS Pt Pb L X O)
  | .inl (i, .deal W) => if cor i = false ∧ nw i = false ∧ i ∈ W ∧ Q W then (mv (.touch i)).bind fun o =>
      if o.isSome ∧ i ∈ s.held then (match s.d with
        | some d => .ret (.inl true, { s with log := (i, rq e W, e.enc d) :: s.log })
        | none => .coin D fun d => .ret (.inl true, { s with log := (i, rq e W, e.enc d) :: s.log, d := some d }))
      else .ret (.inl false, s) else .ret (.inl false, s)
  | .inl (i, .tell W) => if cor i = false ∧ nw i = false ∧ (i, rq e W) ∈ s.allowed then (mv (.touch i)).map fun o => match o with
      | some p => (.inl true, { s with tg := (i, (W, p, s.d.getD 0)) :: s.tg })
      | none => (.inl false, s) else .ret (.inl false, s)
  | .inl (i, .take W p d) =>
    if cor i = false ∧ nw i = true ∧ i ∉ s.got ∧ Q W ∧ (∀ j ∈ W, cor j = true ∨ (j, (W, p, d)) ∈ s.tg) ∧ i ∈ s.held then
      (mv (.give i)).map fun _ => (.inl true, { s with got := i :: s.got }) else .ret (.inl false, s)
  | .inr (.inl (.inl .log)) => .ret (.inr (.inl (.inl (.log s.log))), s)
  | .inr (.inl (.inl (.allow i r))) =>
    if (∃ v, (i, r, v) ∈ s.log) ∧ ∀ j ∈ r.W, cor j = false → ∃ v, (j, r, v) ∈ s.log then
      (match r.lab with | some x => (inL (call (BN.allow i x))).map fun _ => () | none => .ret ()).map fun _ =>
        (.inr (.inl (.inl (.bit true))), { s with allowed := (i, r) :: s.allowed })
    else .ret (.inr (.inl (.inl (.bit false))), s)
  | .inr (.inl (.inr (.inl i))) => .ret (.inr (.inl (.inr (.inl ()))), { s with held := i :: s.held })
  | .inr (.inl (.inr (.inr a))) => (inR (inR (call a))).map fun c => (.inr (.inl (.inr (.inr c))), s)
  | .inr (.inr _) => .ret (.inr (.inr s.tg), s)
noncomputable def simResh (e : Code K X O) (D : Dist X) (cor nw : Pt → Bool) (Q : List Pt → Prop) (A C : Type) :
    Simu (OutA Pt Pb L X O A) (OutC Pt Pb L X O C) (InA Pt L X O A) (InC Pt Pb L X O C) where
  τ := RS Pt Pb L X O
  t0 := {}
  step s q := (inL (call .log)).bind fun a => match a with
    | .log l => simStep e D cor nw Q (s.sync K nw l) q
    | .bit _ => Prog.fail

end Frm.Key
