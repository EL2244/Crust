# room_halt.py ROOM STAGE: a chain whose room for new notes is ROOM lists eight mints in one block.
# Mints join the note tree some blocks later, whatever that block holds. If they do not fit its room,
# no block of that height is valid and the chain cannot go on.
import os, sys

HERE_ = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(1, HERE_ + '/../logged-design/chain')
room, stage = int(sys.argv[1]), sys.argv[2]
os.environ.update(ROOM=str(room), BR='0:%s:64' % stage, REAL='')
from parties import *

MINTS = 8
chain = Twin()
host = Host(Device(b'a' * 32), 4)
mint = lambda first, n: [host.addr(G('handle', i), 12) + (10**7,) for i in range(first, first + n)]
chain.mine(mint=mint(0, 2))
chain.mine(n=MD + BACK)
notes = host.notes(chain.F)
# accepted: the rule on room counts mints only when they are appended
chain.mine(mint=mint(2, MINTS))
chain.mine(n=MD - 1)
payment = host.pay(chain.F, [], G('fresh', 0), ins=notes[:1])[0]

OFF.add('vcap.room')  # let the miner build the candidates that the rule may refuse
candidates = {
    'empty': mine(chain.F),
    'coinbase only': mine(chain.F, to=host.devs[0].tkey(4)),
    'one more mint': mine(chain.F, mint=mint(20, 1)),
    'one payment': mine(chain.F, [join([payment])]),
}
OFF.clear()
verdicts = {}
for label, block in candidates.items():
    verdicts[label] = chain.add(block) or 'taken'
    if verdicts[label] == 'taken':
        chain.back(1)
print('stage', stage, 'room', room, 'mints due', MINTS, verdicts)
