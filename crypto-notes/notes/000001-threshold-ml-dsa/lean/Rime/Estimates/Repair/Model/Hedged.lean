import Rime.Estimates.Repair.Proof.ExpandA.Game
/-! # Keys from seeds and repair: adversaries that leave rnd to the signer

The inner game lets the adversary name rnd for the signatures that an honest identity key gives under another
description, and hand in the random input of a run there. An honest party draws both itself. An adversary is Hedged if
it runs alike when these signatures get a new rnd and such a call for a run value is dropped. -/
noncomputable section
namespace Rime.Estimates.Repair.Identity
open Shared.Games Common
variable {G : Setting} {T : Signer G}
/-- Other work of an honest seed: a signature gets a new rnd, and a call for a run value is dropped. -/
def hedge : (x : Call T) → Prog (Call T) Call.Reply x.Reply
  | .away i (.ack gid _) => do call (Call.away i (.ack gid (← sample (unif Key))))
  | .away i (.round V k j e _) => do call (Call.away i (.round V k j e (← sample (unif Key))))
  | .away i (.certify z V pub j secret tail _) => do call (Call.away i (.certify z V pub j secret tail (← sample (unif Key))))
  | .away _ (.run ..) => pure none
  | x => call x
/-- The adversary runs alike with and without hedge. -/
def Hedged (A : Attacker T) : Prop := ∀ vk, Alike (A vk) ((A vk).via hedge)
/-- hedge, for an adversary that calls SHAKE256 on bytes and SHAKE128. -/
def hedgeBoth (C : Whole.Coding T) : (x : Wide.Ask (Wide.Bare C)) →
    Prog (Wide.Ask (Wide.Bare C)) (Wide.Ask.Reply Whole.Ask.Reply) (x.Reply Whole.Ask.Reply)
  | .send (.send (.away i (.ack gid _)) ok) _ =>
      .draw (unif Key) fun r => call (Wide.Ask.send (Whole.Ask.send (.away i (.ack gid r)) ok) nofun)
  | .send (.send (.away i (.round V k j e _)) ok) _ =>
      .draw (unif Key) fun r => call (Wide.Ask.send (Whole.Ask.send (.away i (.round V k j e r)) ok) nofun)
  | .send (.send (.away i (.certify z V pub j secret tail _)) ok) _ =>
      .draw (unif Key) fun r => call (Wide.Ask.send (Whole.Ask.send (.away i (.certify z V pub j secret tail r)) ok) nofun)
  | .send (.send (.away _ (.run ..)) _) _ => pure none
  | x => call x
/-- The adversary on both hashes runs alike with and without hedgeBoth. -/
def HedgedBoth {C : Whole.Coding T} (A : Wide.Both C) : Prop := ∀ vk, Alike (A vk) ((A vk).via (hedgeBoth C))
end Rime.Estimates.Repair.Identity
