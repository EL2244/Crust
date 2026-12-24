import Meta.Instrument
import Sylvanite.TCB.Traces.Core
import Sylvanite.Gen.Reduce.Cache
import Sylvanite.Gen.Reduce.Forger
import Sylvanite.Gen.Reduce.Guess
import Sylvanite.Gen.Reduce.Omu
import Sylvanite.Gen.Reduce.Table
import Sylvanite.Gen.Reduce.Victim
/-! The traces of the machines and layers of code/reduce. -/
open sylvanite_reduce
set_option maxHeartbeats 0
set_option maxRecDepth 100000
instrument table.empty table.hash table.private table.put table.mark table.undo
  keys.words_b keys.key_b keys.words_uv keys.key_uv keys.words_prf keys.key_prf keys.symbol
  publish.try_key publish.is_public publish.words publish.publish
  serve.begin serve.hashed serve.open serve.close serve.probe serve.judge serve.tally serve.enter serve.full omu.step
  cache.step cache.shared
  guess.step forger.step layer.not_coins
  victim.step victim.shared
