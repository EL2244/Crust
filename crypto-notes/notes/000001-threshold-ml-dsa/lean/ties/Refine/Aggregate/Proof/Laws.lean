import Refine.Aggregate.Proof.Abs
import Rust.AggregateVerify.Funs.OraclePlain
open Refine.Aggregate

namespace Aggregate.Reader
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter aggregate_verify
open aggregate_verify.oracle.plain (Chain)

def _root_.Refine.Aggregate.placedCell (tree height : U8) (words : ℕ) (rows : List Word) (j : ℕ) (index : U64) : Cell Srt :=
  let row := (rows.drop (j * words)).take words
  if height = 0#u8 then .leaf (byte tree) (leaf index.val) (cut row)
  else .node ⟨byte tree, byte height, leaf index.val⟩ (fun i => row.getD i 0) fun i => row.getD (4 + i) 0

def Link.Fresh (l : Link) : Prop := l.past = none ∨ l.msg ≠ []
instance (l : Link) : Decidable l.Fresh := decidable_of_iff (l.past.isNone ∨ l.msg ≠ []) (by simp [Link.Fresh])

structure _root_.Refine.Aggregate.Implements (X : aggregate_verify.Ext) (g : Cell Srt → Val) where
  Rep : oracle.plain.Chain → Link → Prop
  key : Fin 8 → Word
  named : Cls → List Word → Prop
  root κ b : fn κ = key → Chain.keyed κ b ⦃ c => Rep c ⟨byte b, none, 0, 0, []⟩ ⦄
  absorb {c l} w : Rep c l → l.msg.length + 1 ≤ Nw → Chain.absorb c w ⦃ c' => Rep c' { l with msg := l.msg ++ [wd w] } ⦄
  absorb_words {c l} (ws : Slice U64) : Rep c l → l.msg.length + ws.length ≤ Nw →
    Chain.absorb_words c ws ⦃ c' => Rep c' { l with msg := l.msg ++ wds ws.val } ⦄
  squeeze_fresh {c l} : Rep c l → l.Fresh → l.msg.length ≤ Nw → l.next.num.val + 1 < 2 ^ 16 →
    @Chain.squeeze X c ⦃ w c' => wd w = g l.next.last 8 ∧ Rep c' (l.closed (g l.next.last) 9) ⦄
  squeeze_next {c l} : Rep c l → ¬ l.Fresh → (h : l.read < 110) →
    @Chain.squeeze X c ⦃ w c' => wd w = l.val ⟨l.read, h⟩ ∧ Rep c' { l with read := l.read + 1 } ⦄
  root_id (ws : Slice U64) : ws.val.length ≤ Nw →
    @oracle.plain.list_id X ws ⦃ d => fn d = cv (g (.keys (cut (wds ws.val)))) ⦄
  statement_key b (ws : Slice U64) : named (byte b) (wds ws.val) → ws.val.length ≤ Nw →
    @oracle.plain.statement_key X b ws ⦃ d => fn d = key ⦄
  placed {c l} tree height (words : Usize) (index rows : Slice U64) : Rep c l →
    index.val.length * words.val ≤ rows.val.length → (if height = 0#u8 then words.val < 2 ^ 16 else words.val = 8) →
    @Chain.placed X c (tree, height) words index rows
    ⦃ out => out.val.map fn = index.val.mapIdx fun j x => dig (g (placedCell tree height words (wds rows.val) j x)) ⦄

end Aggregate.Reader
