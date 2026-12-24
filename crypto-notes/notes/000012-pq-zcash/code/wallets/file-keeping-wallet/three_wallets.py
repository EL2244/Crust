# The three wallets on the recursive design, side by side: bodies with ML-KEM-1024, and reads a day at ten payments a second.
import os,re,sys
sys.dont_write_bytecode=True
from chain_bytes import SCAN,bare,OPENING
from light_wallet_reads import day,short
seed=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','seed-chain-payment-recovery')
size={int(m[1]):int(m[2]) for m in re.finditer(r'^1 ([01]) (\d+) ',open(seed+'/writer/accept.out').read(),re.M)}   # one group, thin (0) or fat (1)
light=float(re.search(r'rate 10\.0 .*?DAY MB:.*?= ([\d.]+)',open(seed+'/reader/day.out').read(),re.S)[1])
print('wallet | first payment, B | later payment, B | reads a day, MB')
print('scanning | %d | %d | %.0f'%(SCAN,SCAN,864000*SCAN/1e6))
print('stateful | %d | %d | %.1f, with a send %.1f'%(bare(4)+96+OPENING,bare(4)+96,day('recursive',10)/1e6,(day('recursive',10)+short('recursive',10))/1e6))
print('light | %d | %d | %.1f'%(size[1],size[0],light))
