import Gyre.Band.Engine.Statement
import Refine.Gyre.Statement.Circuit
import Refine.Gyre.Statement.Records
import Rust.Gyre.Funs.Work
/-! # Where the check and the circuits of a batch stand in its program

These relations are the interfaces between the proofs on check.rs and work.rs and the proof on a member. -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine

def ClaimsAre (c : check.Claims) (cs : List (Claim Fq)) : Prop :=
  Holds c.x.val (cs.map (·.1)) ∧ Holds c.y.val (cs.map (·.2.1)) ∧ Holds c.z.val (cs.map (·.2.2))
/-- The check stands before its last fold, and `K` follows the lock. -/
def LastAt (fresh : Slice U32) (K : Plan Fq) (c : check.Check) (P : Plan Fq) : Prop :=
  check.Check.is_short c = .ok true ∧ ∃ v, ∃ f : List Fq → Engine.Ext Fq → Plan Fq, P = .sum v (fun o => .coin (f o)) ∧ v.length = 32 ∧
    check.Check.ask_last c fresh ⦃ r => Holds r.val v ⦄ ∧
    ∀ (o : Slice U32) w r ρ, Holds o.val w → w.length = 32 → ExtIs r ρ → check.Check.ends c o fresh r ⦃ e =>
      match e with
      | none => f w ρ = .stop
      | some e => ∃ u, ∃ g : List Fq → Plan Fq, f w ρ = .echo (.show u [] g) ∧ Holds e.val u ∧ u.length = 48 ∧
        ∀ (o' : Slice U32) w', Holds o'.val w' → w'.length = 48 → check.ends_meet o' ⦃ b => g w' = if b then .lock K else .stop ⦄ ⦄
/-- The check stands before a fold by 16, after `n` folds and with at most `i` to come. -/
def FoldAt (fresh : Slice U32) (K : Plan Fq) : ℕ → ℕ → check.Check → Plan Fq → Prop
  | 0, _, _, _ => False
  | i + 1, n, c, P => check.Check.is_short c = .ok false ∧ n < 6 ∧ ∃ v, ∃ f : List Fq → Engine.Ext Fq → Plan Fq, P = .sum v (fun o => .coin (f o)) ∧ v.length = 480 ∧
    ∀ a : Usize, a.val = 480 * n → check.Check.ask c fresh a ⦃ r => Holds r.val v ⦄ ∧
      ∀ (o : Slice U32) w r ρ, Holds o.val w → w.length = 480 → ExtIs r ρ →
        check.Check.fold c o fresh a r ⦃ c' => LastAt fresh K c' (f w ρ) ∨ FoldAt fresh K i (n + 1) c' (f w ρ) ⦄

/-- The suite of a form, and how a prepared attempt reads. -/
def suite : circuit.Form → Suite | .Short => _root_.Gyre.Engine.gyre | .Wide => _root_.Gyre.Band.Engine.band
def Prepared : (form : circuit.Form) → circuit.Ready → (suite form).Ready Fq → Prop | .Short => ReadyIs | .Wide => WideIs
/-- The circuits have ended: the check on their claims comes next, and `After` holds of what follows the lock. -/
def WorkDone (τ : ℕ → Fq) (After : work.Work → Plan Fq → Prop) (w : work.Work) (P : Plan Fq) : Prop :=
  ∃ cs K, P = check τ cs K ∧ ClaimsAre w.claims cs ∧ 2 ≤ cs.length ∧ cs.length ≤ 16 ^ 6 ∧ After w K
/-- The circuits have a round to ask, with at most `n` to come. -/
def WorkAt (task : task.Task) (τ : ℕ → Fq) (After : work.Work → Plan Fq → Prop) : ℕ → work.Work → Plan Fq → Prop
  | 0, _, _ => False
  | n + 1, w, P => ∃ v k, P = .sum v k ∧ v.length ≤ 2 ^ 23 ∧ work.Work.ask w ⦃ l w' => Holds l.val v ∧
    ∀ (o : Slice U32) u, Holds o.val u → u.length = v.length → work.Work.take w' task o ⦃ w'' =>
      work.Work.impl.taken w'' ⦃ a => work.rounds task.kind ⦃ b => work.Work.impl.live w'' ⦃ c =>
        if a.val < b.val ∧ 0 < c.val then WorkAt task τ After n w'' (k u) else WorkDone τ After w'' (k u) ⦄ ⦄ ⦄ ⦄ ⦄
/-- After the circuits of signing: the attempts that are not void. -/
def AfterSign (form : circuit.Form) (rho : Rho) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (n B : ℕ) (w : work.Work) (K : Plan Fq) : Prop :=
  work.Work.ready w ⦃ rs => ∃ ms, List.Forall₂ (Prepared form) rs.val ms ∧ ms.length ≤ B ∧
    K = spend (suite form) H (.of (rho, E rho) t) t s1 n (2 * B) none ms ⦄ ∧ work.Work.fresh_key w ⦃ r => r = none ⦄
/-- After the circuit of key generation: the shares of `ρ`, `s₁` and `s₂` in a row, unless it is void. -/
def AfterKeygen (w : work.Work) (K : Plan Fq) : Prop :=
  work.Work.ready w ⦃ rs => rs.val = [] ⦄ ∧ work.Work.fresh_key w ⦃ r => match r with
    | none => K = .stop
    | some key => ∃ k : Material Fq, Holds key.val (List.ofFn k.rho ++ List.ofFn k.s1 ++ List.ofFn k.s2) ∧
      K = .echo (byShows (fun x => .store x.1 x.2 k.s1) (keyFinish E k)) ⦄

/-- What every batch that a member accepts meets: rising parties up to 128, more than `2f` of them, and a bounded length. -/
structure Sane (B : Party.Batch) : Prop where
  (rising : B.listed.Pairwise (· < ·)) (range : ∀ i ∈ B.listed, 1 ≤ i ∧ i ≤ 128) (f : 1 ≤ B.f) (many : 2 * B.f + 1 ≤ B.listed.length)
  (len : 16 ≤ B.len ∧ B.len ≤ 2 ^ 24)
def RequestIs (r : links.Request) (m : Party.Request) : Prop := Rust.nats r.active.val = m.active ∧ Rust.nats r.blocks.val = m.blocks
/-- The links hold the keys of the member `x` toward the members of `r`. The keys for pads are there if `pads` is set. -/
structure LinksIs (O : Party.Oracles) (l : links.Links) (x : Party.Member) (r : Party.Run) (pads : Bool) : Prop where
  (me : l.me.val = x.me) (members : Rust.nats l.members.val = r.members) (session : Rust.bytes l.session.val = x.batch.sid)
  (rising : r.members.Pairwise (· < ·)) (listed : ∀ i ∈ r.members, i ∈ x.batch.listed) (mine : x.me ∈ r.members)
  (got : r.members.length ≤ r.got.length)
  (sending : l.sending.val.map (Rust.bytes ·.val) = (r.members.zip r.got).map fun a => O.tagKey a.2 x.batch.sid a.1 x.me)
  (checking : l.checking.val.map (Rust.bytes ·.val) = r.members.map fun i => O.tagKey (x.made O i) x.batch.sid x.me i)
  (pad : pads = true → l.pad.val.map (Rust.bytes ·.val) = (r.members.zip r.got).map fun a =>
    Party.xor (O.padHalf (x.made O a.1) x.batch.sid x.me a.1) (O.padHalf a.2 x.batch.sid a.1 x.me))
end Refine.Gyre
