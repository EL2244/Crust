-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::coin::THRESHOLDS]
    Source: 'glaze/shared/src/coin.rs' -/
@[global_simps, irreducible]
def _root_.pingo.coin.THRESHOLDS : Array (Array Std.U64 16#usize) 2#usize :=
  Array.make 2#usize [
    Array.make 16#usize [
      0#u64, 8725282603966#u64, 8760645623088#u64, 8760065296290#u64,
      8652929639381#u64, 8723992997159#u64, 8664939907974#u64,
      8629830637229#u64, 8783508709238#u64, 8759758594315#u64,
      8736072698372#u64, 8712450847762#u64, 8688892869311#u64,
      8665398590313#u64, 8641967838528#u64, 8618600442182#u64
      ],
    Array.make 16#usize [
      0#u64, 7789934132297#u64, 8244846628439#u64, 8098926041922#u64,
      8705042983176#u64, 7466201444847#u64, 6652808210289#u64,
      6246825667190#u64, 8438340499261#u64, 8080582545744#u64,
      7737992355760#u64, 7409926865896#u64, 7095770276519#u64,
      6794932895878#u64, 6506850033219#u64, 6230980938824#u64
      ]
    ]

/-- [pingo::coin::ALIASES]
    Source: 'glaze/shared/src/coin.rs' -/
@[global_simps, irreducible]
def _root_.pingo.coin.ALIASES : Array (Array Std.U64 16#usize) 2#usize :=
  Array.make 2#usize [
    Array.make 16#usize [
      0#u64, 0#u64, 1#u64, 2#u64, 3#u64, 4#u64, 5#u64, 6#u64, 0#u64, 0#u64,
      0#u64, 1#u64, 1#u64, 2#u64, 4#u64, 7#u64
      ],
    Array.make 16#usize [
      0#u64, 0#u64, 1#u64, 2#u64, 3#u64, 4#u64, 5#u64, 6#u64, 0#u64, 0#u64,
      0#u64, 1#u64, 1#u64, 2#u64, 3#u64, 7#u64
      ]
    ]

end pingo
