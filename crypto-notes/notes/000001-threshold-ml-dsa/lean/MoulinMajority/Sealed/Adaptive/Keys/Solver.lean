import MoulinMajority.Sealed.Adaptive.Keys.Reduction
import MoulinMajority.Adaptive.OnBytes.Model.Reduction
/-! # The code around the adversary in the step for the KEM

The solver against the KEM is that of `Adaptive/OnBytes/Model/Reduction`: it guesses an ordered pair of machines, takes the key of the second and all ciphertexts of the pair from
the challenger, and stops when either machine falls. This file has the code that it runs above the KEM: the outer layer of `Keys/Reduction`, the honest machines over a service, and the
service. There nonces, seeds, draws, secrets, coins and the values under spare keys are private values until a fall. A ciphertext between standing machines comes from the KEM below, which
shows its coins when the sender falls. Each pair key is formed once, at its first use. The solver reports from its log of calls and drops the verdict of the machines. As written this verdict searches all signing
sets and lists of attempts with no bound. It need not be run, by reading, and no claim says so. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Adaptive.OnBytes (RingCall)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin Moulin.Proof
variable {G : Setup} {α : Type}

/-! ## Machines over a service -/
/-- Calls of the adversary (ora, ask, more), calls of H and ExpandA by the verdict, the directory, the fall of a machine, and what honest code asks. -/
inductive Svc (G : Setup)
  | ora (z : Ora) | ask (x : Point G) | more (x : More G) | side (z : Ora) | pk (j : Party G) | fall (i : Party G) | wish (i : Party G) (x : Wish G)
abbrev Svc.Ans : Svc G → Type
  | ora z => z.Ans | ask x => x.Ans | more x => x.Ans | side z => z.Ans | pk _ => Bytes | fall _ => Store G | wish _ x => x.Ans
abbrev Served (G : Setup) := Prog (Svc G) Svc.Ans
structure Seats (W : Gear G) where (log : Log (layered W)) (desk : Party G → Desk G)
variable {W : Gear G}
def moving' : (x : Threshold.Move (layered W)) → Seats W → Served G (x.Reply × Seats W)
  | .oracle (.inl (.inl z)), s => .ask (.ora z) fun y => .ret (y, s)
  | .oracle (.inl (.inr x)), s => .ask (.ask x) fun y => .ret (y, s)
  | .oracle (.inr x), s => .ask (.more x) fun y => .ret (y, s)
  | .step i run x, s => if ¬ s.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ s.log.Started i run t) then
      (fun y => (some (y.1, []), ⟨s.log.add (.step i run x y.1 []), update s.desk i y.2⟩)) <$>
        ((s.desk i).step W i x).via fun w => .ask (.wish i w) .ret
    else pure (none, s)
  | .corrupt i, s => if s.log.Corrupt i then pure (none, s) else
      .ask (.fall i) fun k => .ret (some (k, {}), { s with log := s.log.add (.corrupt i) })
  | .ideal c j, s => if ∀ i ∈ c, s.log.Corrupt i then .ask (.pk j) fun y => .ret (some y, s) else pure (none, s)
/-- The goal of a forger, read on the machines. -/
def judged (f : Claim) (s : Seats W) : X Bool := do
  let ok ← KeyOnly.accepts hash 55 ⟨f.1.rho, ← call (Ora.a f.1.rho), high f.1.t⟩ f.2.1 f.2.2
  pure (decide (ok ∧ Stored s.log f.1 ∧ ¬ Excused s.log f.1 f.2.1 ∧ Budget s.log ∧ Capped s.log))
/-- The goal on keys and shares. -/
def sighted (a : Guess G) (s : Seats W) : X Bool := let keeps (i k) (P : Vals → Prop) := ¬ s.log.Corrupt i ∧ ∃ y ∈ (s.desk i).records, y.1 = k ∧ P y.2.1
  match a with
  | .key k x => .ask (Ora.a k.rho) fun A => .ret (decide ((Stored s.log k ∧ Finds A k.t x) ∧ Budget s.log ∧ Capped s.log))
  | .modP i k x => pure (decide ((keeps i k fun v => x = both fun c => (v c).1) ∧ Budget s.log ∧ Capped s.log))
  | .modQ i k y => pure (decide ((keeps i k fun v => ∀ c, y c = (v c).2) ∧ Budget s.log ∧ Capped s.log))
/-- The machines around the adversary, where fin judges its output. -/
def worldBy (W : Gear G) (fin : α → Seats W → X Bool) :
    Common.Layer (Start W) (Threshold.Move.Reply (S := layered W)) α Unit (Svc.Ans (G := G)) Bool where
  σ := Seats W
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := pure ((([], ()), fun _ => none), ⟨⟨([], ()), []⟩, fun _ => {}⟩)
  host x s := (moving' x s).via fun y => .ask (.inl y) .ret
  last f s := (fin f s).via fun z => .ask (.inl (.side z)) .ret

/-! ## The service over the KEM -/
/-- The answer to a request that is refused. -/
def Wish.junk : (x : Wish G) → x.Ans
  | .old _ (.ora z) => (Ora.law z).support_nonempty.some | .old _ (.pub x) => x.law.support_nonempty.some | .old _ (.close ..) => ([], [], [])
  | .old _ (.check ..) | .old _ (.due ..) | .old _ (.expects ..) => false
  | .old _ (.hash _) | .old _ (.nonce _) | .old _ (.seeds ..) | .old _ (.runKey ..) | .old _ (.tag ..) | .cts _ | .send .. | .flow .. | .wide .. => 0
/-- A fallen party asks nothing, and no party reads its secret on a source on which it has not drawn. -/
def Refused (k : Vault G) (i : Party G) (x : Wish G) : Prop := i ∈ k.fallen ∨ match x with
  | .old _ (.seeds s _) | .send s .. | .wide s _ => (i, s) ∉ k.sources | _ => False
/-- A call of Sealed/Layer by party i, from H, the other oracles, private values and the values under its keys. -/
def answering {m : Type → Type 1} [Monad m] (i : Party G) (ora : (z : Ora) → m z.Ans) (pub : (x : Point G) → m x.Ans) (rd : (c : Cell G) → m c.Ans)
    (key : Party G → (u : Keyed G) → m u.Ans) : (x : Want G) → m x.Ans
  | .ora z => ora z | .hash x => pub (.hash x) | .pub x => pub x | .nonce s => rd (.nonce i s) | .seeds s th => rd (.seeds i s th)
  | .runKey j rid => key j (.run rid (pairOf i j)) | .tag j th e => key j (.echo i j th e)
  | .check j th e y => (fun v => decide (y = v)) <$> key j (.echo j i th e)
  | .close l v s last x => do
    let give ← (others s i).mapM fun j => key j (.mark l i j v)
    let due ← (others s i).mapM fun j => key j (.mark l j i v)
    let hashes ← if last then ((others s i).zip due).mapM fun y => pub (.markHash v y.1 i y.2) else pure []
    pure (give, hashes, under (← pub (.cover l (total due) v i)) (List.replicate 48 0 ++ x))
  | .due v s sum => (fun l => decide (sum = total l)) <$> (others s i).mapM fun j => key j (.mark .view j i v)
  | .expects v j y => (fun w => decide (y = w)) <$> key j (.mark .view j i v)
/-- The private oracles, and H, ExpandA and the tie weights. -/
abbrev Below (G : Setup) : (Cell G ⊕ Extra G) ⊕ Ora → Type := Two (Two Cell.Ans Extra.Ans) Ora.Ans
def belowLaw (G : Setup) : (z : (Cell G ⊕ Extra G) ⊕ Ora) → PMF (Below G z) := laws (laws Cell.law Extra.law) Ora.law
abbrev Rings (G : Setup) := Prog (RingCall G ⊕ (Cell G ⊕ Extra G) ⊕ Ora) (Two RingCall.Reply (Below G))
/-- The spare keys, hedges, falls and draws; the public keys; the ciphertext of each draw, and the number or the secret that its sender keeps; the pair keys
that were formed; and the seeds and coins that falls have shown. -/
structure Rung (G : Setup) where
  (vault : Vault G) (pk : Party G → Bytes) (sends : List ((Party G × Source × Task G × Party G) × Ct × Option ℕ) := [])
  (kept : List ((Party G × Party G × Ct) × (ℕ ⊕ Bytes)) := []) (keys : List ((Party G × Party G × Handle G) × Dig) := [])
  (seeds : List (Party G × Dig) := []) (coins : List ((Party G × Source × Task G × Party G) × Short) := [])
namespace Rung
def ringed (x : RingCall G) : Rings G x.Reply := .ask (.inl x) .ret
def rd (c : Cell G) : Rings G c.Ans := .ask (.inr (.inl (.inl c))) .ret
def rx (c : Extra G) : Rings G c.Ans := .ask (.inr (.inl (.inr c))) .ret
def ora (z : Ora) : Rings G z.Ans := .ask (.inr (.inr z)) .ret
/-- The private value under a spare key. -/
def spare : (u : Keyed G) → Rings G u.Ans
  | .run rid p => rx (.run none rid p) | .echo a b v e => rx (.echo none a b v e) | .mark l a b v => rx (.mark none l a b v)
variable (W) (s : Rung G)
def ask : (x : Point G) → Rings G x.Ans := s.vault.ask
  (fun | .key rid p => spare (.run rid p) | .echo a b v e => spare (.echo a b v e) | .mark l a b v => spare (.mark l a b v) | c => rd c) fun x => rd (.base x)
def more : (x : More G) → Rings G x.Ans
  | .half k y => ringed (.ask k y)
  | .coins y t i j => (s.vault.draws.find? (·.secret = y)).elim (rx (.base (.coins y t i j))) fun z =>
      if i = z.i then (s.coins.lookup (z.i, z.s, t, j)).elim (rx (.coins z.i z.s t j)) pure else rx (.beside z.i z.s (.coins y t i j))
  | x => rx (.base x)
/-- Party i forms the key behind the name o, unless it has done so. -/
def form (i : Party G) (s : Rung G) (x : Party G × Option (Handle G)) : Rings G (Rung G) := x.2.elim (pure s) fun h => let j := x.1
  if (s.keys.lookup (i, j, h)).isSome then pure s else do
    let y := W.input i j h
    let u ← ((s.kept.lookup (i, j, h.from i j)).getD (.inr (List.ofFn (0 : Short)))).elim (fun n => ringed (.mine n y)) fun k => ringed (.ask k y)
    let v ← ringed (.theirs i (List.ofFn (h.from j i)) (W.input j i h))
    pure { s with keys := s.keys ++ [((i, j, h), joined u v)] }
def under (i j : Party G) (o : Option (Handle G)) (u : Keyed G) : Rings G u.Ans :=
  o.elim (spare u) fun h => s.ask (.keyed ((s.keys.lookup (i, j, h)).getD 0) u)
def wish (i : Party G) : (x : Wish G) → Rings G (x.Ans × Rung G)
  | .old κ x => do
    let s ← ((peers i x).map fun j => (j, κ j)).foldlM (form W i) s
    pure (← answering i ora s.ask rd (fun j => s.under i j (κ j)) x,
      match x with | .nonce u => { s with vault := { s.vault with sources := (i, u) :: s.vault.sources } } | _ => s)
  | .cts c => (·, s) <$> rx (.base (.cts c))
  | .send u t j => (s.sends.lookup (i, u, t, j)).elim (if j ∈ s.vault.fallen then (fun c => let y := encaps W (s.pk j) c
        (y.1, { s with sends := ((i, u, t, j), y.1, none) :: s.sends, kept := s.kept ++ [((i, j, y.1), .inr (List.ofFn y.2))] })) <$> rx (.coins i u t j)
      else (·.elim (0, s) fun y => (asCt y.1, { s with
        sends := ((i, u, t, j), asCt y.1, some y.2) :: s.sends, kept := s.kept ++ [((i, j, asCt y.1), .inl y.2)] })) <$> ringed (.enc i j none))
    fun c => pure (c.1, s)
  | .flow j h rid out => do
    let s ← form W i s (j, h); let y ← s.under i j h (.run rid (pairOf i j))
    (·, s) <$> if out then s.ask (.streams y i j) else s.ask (.streams y j i)
  | .wide u th => do (wideOf ·, s) <$> rx (.base (.wide ((← rd (.seeds i u th)) 0)))
def store (i : Party G) : Store G := (s.vault.ring i, { seed := (s.seeds.lookup i).getD 0, pk := s.pk })
def answer : (x : Svc G) → Rung G → Rings G (x.Ans × Rung G)
  | .ora z, s | .side z, s => (·, s) <$> ora z
  | .ask x, s => (·, s) <$> s.ask x
  | .more x, s => (·, s) <$> s.more x
  | .pk j, s => pure (s.pk j, s)
  | .fall i, s => if i ∈ s.vault.fallen then pure (s.store i, s) else do
    let y ← ringed (.fall i)
    let coins := s.sends.filterMap fun z => (z.2.2.filter fun _ => z.1.1 = i).map fun n => (z.1, fun k : Fin 32 => (y.2 n).getD k 0)
    let s := { s with vault := ← s.vault.fell rd i, seeds := (i, y.1) :: s.seeds, coins := s.coins ++ coins }
    pure (s.store i, s)
  | .wish i x, s => if Refused s.vault i x then pure (x.junk, s) else s.wish W i x
end Rung
/-- The service. -/
def ringing (W : Gear G) : Common.Layer Unit (Svc.Ans (G := G)) Bool (Party G → Bytes) (RingCall.Reply (G := G)) Bool where
  σ := Rung G
  Z := (Cell G ⊕ Extra G) ⊕ Ora
  V := Below G
  ν := belowLaw G
  first pk := (fun k => ((), { vault := { keys := k }, pk := pk })) <$> sample (unif (Keys G))
  host := Rung.answer W
  last b _ := pure b
/-- All code between the adversary and the KEM. -/
def upper (W : Gear G) (fin : α → Seats W → X Bool) := (replayer W α).comp ((worldBy W fin).comp (ringing W))
/-- Each machine is its own host. The ordered pairs P may make keys, with at most r ciphertexts each. -/
def kit (W : Gear G) (P : Finset (Party G × Party G)) (r : ℕ) : OnBytes.Kit G := ⟨W.K, id, P, r⟩
end MoulinMajority.Adaptive.Sealed.Keys
