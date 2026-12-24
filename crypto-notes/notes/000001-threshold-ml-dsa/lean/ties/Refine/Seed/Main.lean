import Refine.Seed.Statement
import Refine.Seed.Proof.Vectors
import Refine.Seed.Proof.Pack
import Refine.Seed.Proof.Keys
import Refine.Seed.Proof.Ntt
import Refine.Seed.Proof.TableModel
import Refine.Seed.Proof.Conv
import Refine.Seed.Proof.Top
import Refine.Seed.Proof.OpenCode
import Refine.Seed.Proof.OpenMath
import Refine.Seed.Proof.Tree
import Refine.Seed.Proof.Votes
import Refine.Seed.Proof.Log
import Refine.Seed.Proof.Hash
import Refine.Seed.Proof.Parse
import Refine.Seed.Proof.Lock
import Refine.Seed.Proof.Session
import Refine.Seed.Proof.Session.Names
import Refine.Seed.Proof.Links
import Refine.Seed.Proof.After
import Refine.Seed.Proof.Setup
import Refine.Seed.Proof.Batch
import Refine.Seed.Proof.Bridge
import Refine.Seed.Proof.LockTop
import Refine.Seed.Proof.SessionTop
import Refine.Seed.Proof.KeyForms
import Refine.Seed.Proof.BatchTop
import Refine.Seed.Proof.KeyEpoch

/-! # The top theorem -/

namespace Refine.Seed

theorem refines : Claim :=
  ⟨Proof.arithmetic, Proof.vectors, Proof.equal_spec, Proof.packing, Proof.named_spec,
    fun {_} => ⟨Proof.checks_any, Proof.unbound, Proof.hashed, Proof.reads, Proof.opens, Proof.seeds, Proof.open_seeds, Proof.votes, Proof.reading, Proof.voting, Proof.trees, Proof.rows, Proof.tables⟩,
    Proof.heads, Proof.row_places, Proof.plans, Proof.layout, Proof.sets, Proof.sets_match, Proof.paths, Proof.rows_mean, Proof.oracles_of, Proof.code_other_is,
    Proof.seed_is, Proof.code_unique, Proof.code_hidden, Proof.bounds_small, Proof.ok_at,
    Proof.hidden_small, Proof.tables_exist,
    fun {_} => ⟨Proof.secrets, Proof.packs, Proof.transforms, Proof.seals, Proof.unseals, Proof.key_opens, Proof.key_tree, Proof.key_new⟩,
    Proof.releases, Proof.convolution,
    Proof.decoder, Proof.decoder_steps, Proof.gathering, Proof.opening, Proof.spreading, Proof.interpolates, Proof.agreed_sound,
    Proof.agreed_complete, Proof.true_values, Proof.list_returns, Proof.slice_returns, Proof.gathered_sent,
    Log.Proof.claim, Hash.claim, Session.Proof.claim,
    Proof.named_signed, fun {_} => Proof.voter_meets, fun {_} => Proof.verdicts, Session.Proof.after, Batch.Proof.claim,
    Setup.Proof.claim, Bridge.Proof.claim, LockTop.Proof.claim, SessionTop.Proof.claim,
    KeyForms.Proof.claim, BatchTop.Proof.claim, KeyEpoch.Proof.claim, fun {_} => Session.Proof.names⟩

end Refine.Seed
