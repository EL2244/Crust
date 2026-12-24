import Signer.LazyLevel
import Leaky.RedDef
import Prob.Reads
/-! The classical reductions as one run of the adversary through a wrapper that reads entries of the tables for ExpandA and
SampleInBall. An entry is drawn when it is first read. -/
namespace MlDsa.Signer.Lazy
open Skel Classical Spec Reads
open Problems (Y Env Key Rho Mat Sb Sol bytesOf rhoBytes tOf unifT keyLaw matLaw)
open Modular (Fq)

/-- The entry at ρ is a matrix with its strings, the entry at c~ is a stream. -/
abbrev Point := Rho ⊕ Name
abbrev Cell := Mat × List Bytes × Stream
abbrev Rd := Reads Point Cell
def named (b : Bytes) : Point := .inr fun i => Fin.ofNat 256 (b.getD i 0)
def point : XQ → Point
  | (.shake128, x, _) => .inl (Fin.ofNat _ ((x.take 32).foldr (fun b a => b + 256 * a) 0))
  | (_, x, _) => named x
noncomputable def law (sb : Name → Dist Stream) : Point → Dist Cell
  | .inl _ => matLaw.bind fun A => strings.map fun s => (A, s, fun _ => 0)
  | .inr c => (sb c).map fun s => (fun _ _ => 0, [], s)
def blank : Cell := (fun _ _ => 0, [], fun _ => 0)

/-- What differs between the reductions: the wrapper down to the specification for key g, the answer to make, and the events of a
signing call. -/
structure Kind (X : Type) : Type 1 where
  front : Nat → Wrapper (Cmd × X) Ans Cmd Ans
  make : Key → Top → Prog Low LowAns (Ans × Top)
  tell : Key → Bool → List (View × Pass) → Events

variable {X : Type} (K : Kind X) (M : Mat) (k : Key)
/-- Tables with the one entry x, and M at ρ. -/
def env (x : Cell) : Env := Env.plant ⟨fun _ => x.1, fun _ => x.2.2⟩ k.ρ M
noncomputable def pass (v : View) : Rd Low LowAns (View × Pass) := (read (named (bytesOf v.y))).map fun x => (v, passOf (env M k x) k v)
/-- Signer.wrap and Leaky.wrap. -/
noncomputable def wrap (w : Top) : Cmd → Rd Low LowAns (Ans × Top)
  | .xof p => (if Quant.held p then (read (point p)).map fun x => Orc.known (env M k x) (fun _ => x.2.1) p else .ret none).bind fun o =>
      up ((o.elim (askH p) .ret).map fun y => (.y y, w))
  | .make => up (K.make k w)
  | .sign g quick ext msg rnd => match g, w.tr with
    | 0, some tr =>
      if Refused ext msg.nat then .ret (.seen [.reply [] []], w) else
      (up (if ext then .ret msg.nat else (askH (hpt (bytesOf tr ++ msg.nat))).map bytesOf)).bind fun μ =>
      ((w.memo.lookup (rnd, μ)).elim (upTo (·.2.stops) (fun _ => (up (askR { μ })).bind (pass M k)) 1024 0) (·.mapM (pass M k))).map fun l =>
        (.seen ((K.tell k quick l).map outside), { w with memo := ((rnd, μ), l.map (·.1)) :: w.memo })
    | _, _ => .ret (.seen [], w)
  | .again _ | .expose _ => Prog.fail
/-- simStep. Reads are passed on. -/
noncomputable def serve (l : Book) : Low ⊕ Point → Rd XQ Y ((LowAns ⊕ Cell) × Book)
  | .inr j => (read j).map fun x => (.inr x, l)
  | .inl (.inl p) => up ((l.read p).map fun y => (.inl (.inl y), l))
  | .inl (.inr r) => .coin (unifT Y) fun y => (read (named (bytesOf y))).bind fun x =>
      .coin (simView M (env M k x).chal k.t r y) fun v => .ret (.inl (.inr v.1), ((r, v.1), v.2) :: l)
/-- **The wrapper.** -/
noncomputable def wrapper (g : Nat) : Wrapper (Cmd × X) Ans (XQ ⊕ Point) (Y ⊕ Cell) :=
  ((K.front g).over ⟨_, {}, wrap K M k⟩).over ⟨_, [], serve M k⟩
/-- **The one run of A**, and its forgery as a claimed solution. -/
noncomputable def simulate (A : Prog (Cmd × X) Ans Forgery) (g : Nat) : Rd XQ Y (Sol × Book) :=
  ((wrapper K M k g).run A).bind fun (f, (_, w), l) =>
    ((read (named (Sig.Encode.sigC f.2.2.nat))).bind fun x => up (claim (env M k x) k ((if f.1 = g then 0 else 1, f.2), w))).via (serve M k) l
noncomputable def free (r : Sol × Book) : Rd XQ Y Bool :=
  if (look r.2.ov (solPt r.1)).isSome then .ret false else (up (.ask (solPt r.1) .ret)).bind fun y =>
    (read (named (bytesOf y))).map fun x => decide (r.1.Ok M k.t ((env M k x).chal y))
noncomputable def gap (r : Sol × Book) : Rd XQ Y (Nat → Int) :=
  match r.2.find? fun e => hpt (e.1.1.μ ++ e.1.2.w1) = solPt r.1 with
  | some e => (read (named (bytesOf e.1.2.y))).map fun x => Signer.gap (env M k x) M k.t r
  | none => .ret fun _ => 0

variable (A : Prog (Cmd × X) Ans Forgery) (g : Nat)
noncomputable def decides : Rd XQ Y Bool := (simulate K M k A g).bind (free M k)
noncomputable def solves : Rd XQ Y Sol := (simulate K M k A g).map (·.1)
noncomputable def shortens : Rd XQ Y (Nat → Int) := (simulate K M k A g).bind (gap M k)
/-- ρ is uniform, and entries are drawn as they are read; sb c is the law of the stream at c. -/
noncomputable def start {α : Type} (sb : Name → Dist Stream) (t : List Fq) (T : Key → Rd XQ Y α) : Orc α :=
  .coin (unifT Rho) fun ρ => drawn (law sb) (T ⟨ρ, t⟩)
noncomputable def red : Red where
  dist M t := (start (fun _ => unifT _) t (decides K M · A g)).out ⟨_, .pure [], lazy (FinSum.univ Y)⟩
  solve sb M t := ((start (fun c => .pure (sb c)) t (solves K M · A g)).via (Quant.spare inH) []).map (·.1)
  short M := (Prog.coin keyLaw fun s => start (fun _ => unifT _) (tOf M s) (shortens K M · A g)).out ⟨_, .pure [], lazy (FinSum.univ Y)⟩

noncomputable def machine {ι : Type} (code : Entry → Lang.Proc) (tr : ι → Processor.Trs Entry) : Kind (ι × Processor.Shell Entry) where
  front g := Wrapper.over (.over ⟨_, (), fun w c => .ask c.1 fun a => .ret (toMachine tr w c a)⟩
    ⟨_, (), addLeak fun e => Processor.opened (code e)⟩) ⟨_, ({}, .seen []), absorb g⟩
  make k w := Signer.wrap (env (fun _ _ => 0) k blank) (fun _ => []) k w .make
  tell k quick l := .reveal (rhoBytes k.ρ) :: events quick (l.map (·.2))
noncomputable def leaky : Kind Unit where
  front g := ⟨_, ({}, .seen []), fun w c => Leaky.absorb g w c.1⟩
  make k w := Leaky.wrap (env (fun _ _ => 0) k blank) (fun _ => []) k w .make
  tell _ _ l := Leaky.events (l.map fun (v, p) => (p, Leaky.shows p v.w1 v.fz v.fr))

/-- T reads at most c entries, and calls the hash functions at most c times. -/
def Few {α : Type} (c : Nat) (T : Rd XQ Y α) : Prop := T.Budget isRead c ∧ ∀ sb, (drawn (law sb) T).Budget (fun _ => 1) c
/-- The reductions R have the meaning of red K, and these make few reads and calls. -/
def Drawn (R : Prog (Cmd × X) Ans Forgery → Nat → Red) : Prop := ∀ A g M,
  (Dist.Eqv ((R A g).short M) ((red K A g).short M) ∧ ∀ t, Dist.Eqv ((R A g).dist M t) ((red K A g).dist M t) ∧
    ∀ sb, ((R A g).solve sb M t).Alike ((red K A g).solve sb M t)) ∧
  ∀ q m n, A.Budget (·.1.isXof) q → A.Budget (·.1.isMake) m → A.Budget (·.1.isSign) n → ∀ k, let c := all q m n
    Few c (decides K M k A g) ∧ Few c (solves K M k A g) ∧ Few c (shortens K M k A g)
end MlDsa.Signer.Lazy
