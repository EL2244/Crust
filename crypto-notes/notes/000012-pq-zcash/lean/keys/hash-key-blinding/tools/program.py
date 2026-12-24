# Writes WordProgramProof/KeyProofProgram.lean from the constraints that code/keys/hash-key-blinding/row/rowfile.py writes for the test ledger.
import json,os,struct
here=os.path.dirname(os.path.abspath(__file__))
prog=here+'/../../../../code/keys/hash-key-blinding/row/prog/'
j=json.load(open(prog+'chain-ledger.json')); t=iter(j['terms'])
chain=struct.unpack('<4Q',open(prog+'ledger.row','rb').read()[-40:-8])
lst=lambda xs,sep=', ':'['+sep.join(xs)+']'
kinds=lst((lst('⟨%d, %d, 0x%x, 0x%x, 0x%x⟩'%tuple(p) for p in k) for k in j['kinds']),',\n    ')
rows=[lst('(%d, %d)'%tuple(next(t)) for _ in range(h)) for h in j['hd']]
rows=lst((', '.join(rows[i:i+4]) for i in range(0,len(rows),4)),',\n    ')
open(here+'/../WordProgramProof/KeyProofProgram.lean','w').write(f'''import WordProgramProof.WordPrograms
import LedgerRules.ByteHash
/-! The constraints of the key proof, as tools/program.py copies them from row/prog/chain-ledger.json in the page's code, its shape, and the chain identifier in row/prog/ledger.row. -/
namespace TowerProofs.SlotPrograms
def chainProg : Prog where
  NW := {j['NW']}
  NP := {j['NPI']}
  cst := {lst('0x%x'%c for c in j['consts'])}
  kinds := {kinds}
  rows := {rows}
/-- 34 strata of 32 columns, five polynomials of 41 symbols, multipliers of degree 4, 9 grinding bits, threshold 89, error 2^-132 -/
def chainShape : Sh := ⟨5, 34, 5, 41, 4, 9, 89, 4, 4⟩
/-- the chain identifier of the test ledger, on which the measurements run -/
def chainId : LedgerRules.ChainCircuits.W4 := ⟨{', '.join('0x%x'%c for c in chain)}⟩
end TowerProofs.SlotPrograms
''')
