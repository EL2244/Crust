import Model.Skel.Pick
namespace Skel
open Dist Prog

/-- The public functions for one public key. -/
structure Pubs (Msg X Y W1 I B F : Type) where
  /-- outputs of H -/
  uY : List Y
  /-- the challenge filter of Pick, read on the hash value -/
  pass : Y → Bool
  tr : Y
  /-- entries of H fixed with the key (tr = H(pk)) -/
  tbl0 : Table X Y
  /-- the input tr‖M' -/
  muPt : Msg → X
  /-- the input μ‖w1Encode(w1) -/
  chPt : Y → W1 → X
  /-- whether Open answered (it refuses a spent, void or unknown attempt) -/
  opened : B → Bool
  /-- the candidates w1 of Pick, from the adversary's part and the shown part of w -/
  cands : I → B → List W1
  unit : B
  msg : F → Msg
  /-- UseHint(h, Az - c t1 2^d) of a claimed signature -/
  w1 : F → W1
  /-- the verifier's norm checks and c~ = the hash value -/
  ok : F → Y → Bool

/-- The real block with hidden state σ.  Calls other than Open read, for each attempt, the hash
value that Pick chose (Release compares the tested challenge with it). -/
structure Block (J I O Y B σ : Type) where
  init : Dist σ
  opn : σ → J → I → Dist (B × σ)
  oth : σ → (J → Option Y) → O → Dist (B × σ)

/-- The adversary's queries. -/
inductive AQ (Msg X J I O KQ : Type) where
  | hash : X → AQ Msg X J I O KQ
  | opn : Nat → J → Msg → I → AQ Msg X J I O KQ
  | oth : Nat → O → AQ Msg X J I O KQ
  | kg : KQ → AQ Msg X J I O KQ

/-- The calls of a block once the challenge is fixed before w: Open is told the hash value,
`kill` says that Pick found no challenge. -/
inductive CQ (J I O Y : Type) where
  | opn : J → I → Y → CQ J I O Y
  | kill : J → CQ J I O Y
  | oth : O → CQ J I O Y

/-- The calls of a block that draws the hash value itself and shows it with w. -/
inductive DQ (J I O : Type) where
  | opn : J → I → DQ J I O
  | kill : J → DQ J I O
  | oth : O → DQ J I O

def AQ.isHash {Msg X J I O KQ : Type} : AQ Msg X J I O KQ → Nat | .hash _ => 1 | _ => 0
def AQ.isOpen {Msg X J I O KQ : Type} : AQ Msg X J I O KQ → Nat | .opn .. => 1 | _ => 0

def upd {J Y : Type} [DecidableEq J] (r : J → Option Y) (j : J) (v : Option Y) : J → Option Y :=
  fun j' => if j' = j then v else r j'

theorem upd_upd {J Y : Type} [DecidableEq J] (r : J → Option Y) (j : J) (a b : Option Y) :
    upd (upd r j a) j b = upd r j b := by
  funext j'; unfold upd; split <;> rfl

variable {Msg X Y W1 J I O KQ B F σ : Type}
  [DecidableEq X] [DecidableEq Y] [DecidableEq Msg] [DecidableEq J]

namespace Pubs
variable (P : Pubs Msg X Y W1 I B F)

/-- The points that Pick may hash. -/
def pts (μ : Y) (inp : I) (b : B) : List X :=
  if P.opened b then (P.cands inp b).map (P.chPt μ) else []

/-- Verify_internal through the oracle: chance that the claimed signature is accepted. -/
def verify (τ : Table X Y) (f : F) : Rat :=
  (lazy P.uY τ (P.muPt (P.msg f))).E (fun r =>
    (lazy P.uY r.2 (P.chPt r.1 (P.w1 f))).E (fun r' => ind (P.ok f r'.1)))

/-- The real block, told the hash value at Open.  It ignores the value when it draws w. -/
@[reducible] def told (Bk : Block J I O Y B σ) : Sys (CQ J I O Y) B where
  σ := σ × (J → Option Y)
  init := Bk.init.map (fun s => (s, fun _ => none))
  step := fun s q => match q with
    | .opn j inp cs => (Bk.opn s.1 j inp).map (fun w =>
        (w.1, (w.2, if P.opened w.1 then upd s.2 j (some cs) else s.2)))
    | .kill j => Dist.pure (P.unit, (s.1, upd s.2 j none))
    | .oth o => (Bk.oth s.1 s.2 o).map (fun r => (r.1, (r.2, s.2)))

/-- Draw the hash value inside the block, from the law of a value that passes the filter, and
show it beside the answer of Open.  The strategy does not choose it. -/
@[reducible] def inner (S : Sys (CQ J I O Y) B) : Sys (DQ J I O) (B × Y) where
  σ := S.σ
  init := S.init
  step := fun s q => match q with
    | .opn j inp => (condPass P.uY P.pass).bind (fun cs =>
        (S.step s (.opn j inp cs)).map (fun r => ((r.1, cs), r.2)))
    | .kill j => (S.step s (.kill j)).map (fun r => ((r.1, P.tr), r.2))
    | .oth o => (S.step s (.oth o)).map (fun r => ((r.1, P.tr), r.2))

/-- Key generation's calls, with the same type of answers as the blocks. -/
@[reducible] def liftK (S : Sys KQ B) : Sys KQ (B × Y) where
  σ := S.σ
  init := S.init
  step := fun s q => (S.step s q).map (fun r => ((r.1, P.tr), r.2))

/-- State of the games above the blocks: the oracle's table and the signed messages. -/
abbrev Top (Msg X Y : Type) := Table X Y × List Msg

/-- **The real game's challenger.**  Open computes μ, draws w, runs Pick through H, records its
result for Release and marks the message as signed. -/
def realStep (KR : Sys KQ B) (Bk : Block J I O Y B σ) :
    Step (Top Msg X Y × (KR.σ × List (σ × (J → Option Y)))) (AQ Msg X J I O KQ) (Y ⊕ B) :=
  fun s q => match q with
  | .hash x => (lazy P.uY s.1.1 x).map (fun r => (.inl r.1, ((r.2, s.1.2), s.2)))
  | .kg q => (KR.step s.2.1 q).map (fun r => (.inr r.1, (s.1, (r.2, s.2.2))))
  | .oth i o => (vecStep (P.told Bk).step s.2.2 (i, .oth o)).map
      (fun r => (.inr r.1, (s.1, (s.2.1, r.2))))
  | .opn i j m inp =>
    match s.2.2[i]? with
    | none => Dist.zero
    | some e => (lazy P.uY s.1.1 (P.muPt m)).bind (fun r =>
        ((Bk.opn e.1 j inp).bind (fun w =>
          ((pickProg P.pass (P.pts r.1 inp w.1)).run (lazy P.uY) r.2).map (fun u => (w, u)))).map
        (fun z => (.inr z.1.1,
          ((z.2.2, if P.opened z.1.1 then m :: s.1.2 else s.1.2),
           (s.2.1, s.2.2.set i (z.1.2, if P.opened z.1.1 then upd e.2 j z.2.1 else e.2))))))

/-- **Success of a forger against the functionality** with n blocks: a valid signature on a
message on which Open never answered.
proofs/moulin-majority.md, section 1: unforgeability is the statement that no valid signature appears on a message that
was never signed. -/
def realWin (KR : Sys KQ B) (Bk : Block J I O Y B σ) (n : Nat)
    (A : Prog (AQ Msg X J I O KQ) (Y ⊕ B) F) : Rat :=
  (par KR (vec (P.told Bk) n)).init.E (fun ls =>
    (A.run (P.realStep KR Bk) ((P.tbl0, []), ls)).E (fun r =>
      if P.msg r.1 ∈ r.2.1.2 then 0 else P.verify r.2.1.1 r.1))

/-- **Success of a key-only forger**: it has the public key and the oracle, nothing else. -/
def koWin (Bf : Prog X Y F) : Rat :=
  (Bf.run (lazy P.uY) P.tbl0).E (fun r => P.verify r.2 r.1)

def lazyG (τ : Table X Y) (x : X) : Dist (Y × Table X Y) :=
  match look τ x with
  | some y => Dist.pure (y, τ)
  | none => (unif P.uY).bind (fun y =>
      if y ∈ P.tr :: τ.map Prod.snd then Dist.zero else Dist.pure (y, (x, y) :: τ))

abbrev LQ (J I O KQ : Type) := KQ ⊕ (Nat × DQ J I O)

/-- Open after μ is known: get w with the challenge that was fixed first, program the oracle. -/
def implOpen (τ : Table X Y) (sg : List Msg) (i : Nat) (j : J) (m : Msg) (inp : I) (μ : Y) :
    Prog (LQ J I O KQ) (B × Y) ((Y ⊕ B) × Top Msg X Y) :=
  .ask (.inr (i, .opn j inp)) (fun b =>
    if P.opened b.1 then
      .coin (pickSim P.uY P.pass b.2 (P.pts μ inp b.1) []) (fun u =>
        if u.1 then .ret (.inr b.1, (u.2 ++ τ, m :: sg))
        else .ask (.inr (i, .kill j)) (fun _ => .ret (.inr b.1, (u.2 ++ τ, m :: sg))))
    else .ret (.inr b.1, (τ, sg)))

def impl (t : Top Msg X Y) :
    AQ Msg X J I O KQ → Prog (LQ J I O KQ) (B × Y) ((Y ⊕ B) × Top Msg X Y)
  | .hash x => .coin (P.lazyG t.1 x) (fun r => .ret (.inl r.1, (r.2, t.2)))
  | .kg q => .ask (.inl q) (fun b => .ret (.inr b.1, t))
  | .oth i o => .ask (.inr (i, .oth o)) (fun b => .ret (.inr b.1, t))
  | .opn i j m inp => .coin (P.lazyG t.1 (P.muPt m)) (fun r => P.implOpen r.2 t.2 i j m inp r.1)

/-- Read the programmed entries first, else ask the stock oracle. -/
def askH {γ : Type} (ov : Table X Y) (x : X) (k : Y → Prog X Y γ) : Prog X Y γ :=
  match look ov x with
  | some y => k y
  | none => .ask x k

/-- The key-only forger's wrapper: programmed entries lie in an overlay, the simulated blocks
and key generation `S` run on its own coins. -/
def implKO (S : Sys (LQ J I O KQ) (B × Y)) (t : Top Msg X Y × S.σ) :
    AQ Msg X J I O KQ → Prog X Y ((Y ⊕ B) × (Top Msg X Y × S.σ))
  | .hash x => askH t.1.1 x (fun y => .ret (.inl y, t))
  | .kg q => .coin (S.step t.2 (.inl q)) (fun r => .ret (.inr r.1.1, (t.1, r.2)))
  | .oth i o => .coin (S.step t.2 (.inr (i, .oth o))) (fun r => .ret (.inr r.1.1, (t.1, r.2)))
  | .opn i j m inp => askH t.1.1 (P.muPt m) (fun μ =>
      .coin ((P.implOpen t.1.1 t.1.2 i j m inp μ).run S.step t.2)
        (fun r => .ret (r.1.1, (r.1.2, r.2))))

/-- **The key-only forger** built from the adversary and the key-free simulators. -/
def forgerKO (S : Sys (LQ J I O KQ) (B × Y)) (A : Prog (AQ Msg X J I O KQ) (Y ⊕ B) F) : Prog X Y F :=
  .coin S.init (fun ls => (A.via (P.implKO S) (([], []), ls)).map Prod.fst)

def withMu (A : Prog (AQ Msg X J I O KQ) (Y ⊕ B) F) :
    Prog (AQ Msg X J I O KQ) (Y ⊕ B) (F × (Y ⊕ B)) :=
  A.bind (fun f => .ask (.hash (P.muPt (P.msg f))) (fun a => .ret (f, a)))

def lateWin (r : (F × (Y ⊕ B)) × Top Msg X Y) : Rat :=
  match r.1.2 with
  | .inl μ => if P.msg r.1.1 ∈ r.2.2 then 0 else
      (lazy P.uY r.2.1 (P.chPt μ (P.w1 r.1.1))).E (fun r' => ind (P.ok r.1.1 r'.1))
  | .inr _ => 0

omit [DecidableEq Y] in
theorem lateWin_test : Test (P.lateWin (B := B)) := by
  intro r
  unfold lateWin
  split
  · split
    · exact ⟨Rat.le_refl, zero_le_one'⟩
    · exact ⟨E_test_nonneg _ (test_ind _), E_test_le_one _ (test_ind _)⟩
  · exact ⟨Rat.le_refl, zero_le_one'⟩

omit [DecidableEq Y] [DecidableEq Msg] in
theorem verify_nonneg (τ : Table X Y) (f : F) : 0 ≤ P.verify τ f :=
  E_nonneg _ (fun _ => E_nonneg _ (fun _ => ind_nonneg _))

def outer (A : Prog (AQ Msg X J I O KQ) (Y ⊕ B) F) :
    Prog (LQ J I O KQ) (B × Y) ((F × (Y ⊕ B)) × Top Msg X Y) :=
  (P.withMu A).via P.impl (P.tbl0, [])

end Pubs

end Skel
