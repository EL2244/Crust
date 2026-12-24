# The executor of core.h for Python programs. The library is compiled into ./build.
#   u = Core(divide=7)                         changes to the cycle model
#   u.map(base, size, 'rx', data); u.write(a, data); u.read(a, n); u.r[SP] = ...
#   u.hook(pc, f)                              f(pc) runs before the instruction, and skips it by returning SKIP
#   u.port(base, size, f)                      f(address, value) takes each write, and reads give 0
#   u.run(entry, until, steps) -> why it ended; u.cycles, u.steps, u.trace; after u.count(base), u.counts(base) and u.lowest_sp
import ctypes as ct,os
import emulator as em
SP,LR,SKIP=13,14,'skip'
u8,u32,u64,P=ct.c_uint8,ct.c_uint32,ct.c_uint64,ct.c_void_p
BEFORE,PORT=ct.CFUNCTYPE(ct.c_int,P,u32),ct.CFUNCTYPE(u32,P,u32,ct.c_int,u32)
class Model(ct.Structure): _fields_=[(n,u8) for n in 'load load_paired store store_paired dual fp_memory fp_pair divide taken branch'.split()]
class Region(ct.Structure): _fields_=[('data',P),('base',u32),('size',u32),('flags',u8*3),('port',P),('decoded',P),('counts',ct.POINTER(u64))]
class State(ct.Structure):
  _fields_=([('r',u32*18),('pc',u32),('s',u32*32)]+[(n,u32) for n in 'fpscr n z c v q ge it control other_sp primask basepri faultmask fpu lenient stop delay block lowest_sp fault'.split()]
    +[(n,u64) for n in 'cycles steps trace block_cycles exclusive'.split()]+[('model',Model),('before',BEFORE),('access',P),('after_block',P),('map',Region*256)])
lib=ct.CDLL(os.path.abspath(em.host(em.HERE+'/core.c','build/core.so','-shared -fPIC')))
lib.m4_new.restype=ct.POINTER(State); lib.m4_why.restype=ct.c_char_p; lib.m4_run.argtypes=[P,u32,u32,u64]
def guarded(c,failed,f):
  """An exception in a callback stops the run, and run raises it."""
  def g(*a):
    try: return f(*a)
    except Exception as e: failed.append(e); c.stop=1; return 0
  return g
class Core:
  def __init__(u,**model):
    u.p=lib.m4_new(); u.c=u.p.contents; u.r=u.c.r; u.memory={}; u.hooks={}; u.kept=[]
    for k,x in model.items(): getattr(u.c.model,k); setattr(u.c.model,k,x)
    u.failed=[]; u.before=u.c.before=BEFORE(guarded(u.c,u.failed,lambda _,pc,hooks=u.hooks:SKIP in [f(pc) for f in hooks[pc]]))
  def __del__(u): lib.m4_free(u.p)
  def __getattr__(u,name): return getattr(u.c,name)
  def map(u,base,size,allowed,data=b''):
    m=u.memory[base>>24]=(base,ct.create_string_buffer(bytes(data),size)); lib.m4_map(u.p,u32(base),size,sum(1<<'rwx'.index(x) for x in allowed),m[1])
  def read(u,a,n): base,m=u.memory[a>>24]; assert 0<=a-base<=len(m)-n; return m[a-base:a-base+n]
  def write(u,a,data): base,m=u.memory[a>>24]; m[a-base:a-base+len(data)]=bytes(data); lib.m4_recode(u.p,u32(a),len(data))
  def port(u,base,size,f): u.kept.append(PORT(guarded(u.c,u.failed,lambda _,a,write,x:(write and f(a,x),0)[1]))); lib.m4_port(u.p,u32(base),size,u.kept[-1])
  def hook(u,pc,f): u.hooks.setdefault(pc,[]).append(f); lib.m4_hook(u.p,u32(pc),1)
  def watch(u,base): lib.m4_watch(u.p,u32(base))
  def count(u,base): lib.m4_count(u.p,u32(base))
  def counts(u,base):
    """Address -> (runs, cycles)."""
    g=u.c.map[base>>24]; n=g.counts[:g.size]; return {g.base+i:(n[i],n[i+1]) for i in range(0,g.size,2) if n[i]}
  def stop(u): u.c.stop=1
  def run(u,entry,until=1,steps=2**63):
    end=lib.m4_run(u.p,entry,until,steps)
    if u.failed: raise u.failed.pop()
    return lib.m4_why(end).decode()
