# row_hooks.py : adds test hooks to a copy of the prover's and verifier's sources.
#
# Usage: python3 tests/row_hooks.py dir
#
# Each hook is a textual patch that replaces the first occurrence of a string in a file of dir.
# The built programs then read these environment variables, in both P and V unless noted:
#   NU  mask of glue constraints that get weight 0 (0x700 = the ones that read the outputs)
#   ZB  bit position z; the constraint at 64 j + z gets weight 0 in every word j
#   RV  number of the rotation in a call's constraints that is made wrong in the table (layout.h)
#   CX  block,word,bit: that bit is XORed into the constant of that word of that call (layout.h)
#   GX  j + 16 n: a constant is added to the n-th glue row of slot j (layout.h)
#   CELLS  file to which P writes its first table, column by column
# Cheat 18 of the prover: proof i has a false carry at adder row P0 + i PS (env P0, PS).
import sys, patching

d = sys.argv[1]


def sub(f, a, b):
    """Replace the first occurrence of a by b in file f of the copy."""
    s = patching.replace(patching.read(d + '/' + f), a, b, 1)
    with open(d + '/' + f, 'w') as out:
        out.write(s)


def add_env_readers():
    # ev_(name): an environment variable as an integer, or -1 when it is unset.
    # zp(p): the constraint at position p has bit position ZB within its word.
    sub('layout.h', 'static int OT,',
        'static int ev_(const char*s){return getenv(s)?strtol(getenv(s),0,0):-1;}'
        'static int NU_=std::max(0,ev_("NU")),ZB_=ev_("ZB"),RV_=ev_("RV"),rn_;'
        'static int zp(int p){return p%64==ZB_;}'
        'static int OT,')


def add_rotation_and_constant_mutants():
    # RV: the rotations of a call's constraints are counted from 0, and rotation RV turns one bit further.
    sub('layout.h', 'auto xr=[&](S a,S b,int n){',
        'rn_=0;auto xr=[&](S a,S b,int n){n+=rn_++==RV_;')
    # CX: flip one bit of the constant in a word of a call; the word gets a constant if it had none.
    sub('layout.h', 'S7=2;',
        'S7=2;if(u64 b,u,z;getenv("CX")){sscanf(getenv("CX"),"%lu,%lu,%lu",&b,&u,&z);'
        'u=vwd(u);z=1ull<<z;for(auto&c:CN)if(c[0]==b&&c[1]==u)c[2]^=z,z=0;'
        'if(z)CN.push_back({b,u,z});}')


def add_weight_hooks():
    # NU, verifier: glue constraint j gets weight 0 when bit j of NU is set.
    sub('verifier.cpp', 'nu.push_back(H(kap[j]*c[NI+8]))',
        'nu.push_back(NU_>>j&1?E():H(kap[j]*c[NI+8]))')
    # ZB, verifier: weight 0 at bit ZB of each word of the constraint list, except the output bits
    # (words 168 to 171 and 176 to 179).
    sub('verifier.cpp', 'ph=3;pull_dag(',
        'for(int p=0;p<64*181;p++)if(zp(p)&&p/256!=42&&p/256!=44)U[p]=wb[p]=E();ph=3;pull_dag(')
    # NU and ZB, prover: the same weights 0.
    sub('prover_rounds.h', 'nu[j]=fm(kap[j],c[NI+8]);',
        'nu[j]=NU_>>j&1?F0:fm(kap[j],c[NI+8]);')
    sub('prover_rounds.h', 'U[p]=p<64*GLC?',
        'U[p]=p<64*GLC?zp(p)?F0:')


def add_false_carry_cheat():
    # CM_: the calls whose carry is made false.
    sub('prover.cpp', 'static int trace(',
        'static u8 CM_[8192];static int trace(')
    # cm: lane mask of the calls marked in CM_, under cheat 18.
    sub('prover.cpp', 'V ix=VL(of),',
        'V cm;for(int e=0;e<8;e++)cm[e]=-(long)(cheat==18&&CM_[64*(8*eo+e)+i]);V ix=VL(of),')
    # At adder row ch1, change the addition's result in the marked calls, so that a carry is false.
    sub('prover.cpp', 'V q=vx3(o,p,r);',
        'if(ch1/64==12*hr+k+2*j){V y=S64(2ull<<ch1%64)&cm,z=vx3(o,p,r)&y;'
        'o=_mm512_sub_epi32(_mm512_add_epi32(o,y^z),z);}V q=vx3(o,p,r);')
    # The cells keep the true outputs: the witness's output words stand in during its check ...
    sub('prover_rounds.h', 'if(!nof&&file_bad(wit))',
        'static vector<u64>o_(4*NB);if(cheat==18)for(int b=0;b<4*NB;b++)'
        'o_[b]=MS[b/4*256+JOUT+b%4],MS[b/4*256+JOUT+b%4]=wit[(long)b/4*nw0+JOUT+b%4-IO0];'
        'if(!nof&&file_bad(wit))')
    # ... and the computed output words are put back after it.
    sub('prover_rounds.h', 'bad|=CK_[256*b+j]!=MS[256*b+j];}',
        'bad|=CK_[256*b+j]!=MS[256*b+j];}'
        'if(cheat==18)for(int b=0;b<4*NB;b++)MS[b/4*256+JOUT+b%4]=o_[b];')
    # Proof i: adder row P0 + i PS, in one random call whose 161 carry words all have cells.
    sub('prover_main.h', 'cheat=md;if(md==1)',
        'cheat=md;if(md==18){static vector<int>nc(NB);'
        'if(!i)for(auto&q:RF)nc[q.I]+=q.vw<44||q.vw>127&&q.vw<245;'
        'ch1=ev_("P0")+i*ev_("PS");memset(CM_,0,8192);'
        'vector<u32>z;for(auto&q:RF)if(q.vw==200&&nc[q.I]==161)z.push_back(q.I);'
        'CM_[z.at(rand()%z.size())]=1; // a call whose carry words all have cells\n'
        ' if(prove(wi,o))fwrite(o,L,1,f);continue;}if(md==1)')


def add_glue_constant_mutant():
    # GX = j + 16 n: the constant 5 is added to the c form of the n-th glue row of slot j.
    # This patches the first 'S7=2;' again, so its code lands before that of CX.
    sub('layout.h', 'S7=2;',
        'S7=2;if(int j=ev_("GX"),n=j/16;j>=0){j%=16;'
        'for(auto&r:RW)if(r.kind==2&&r.slot==(j<4?8*j:28+j)&&!n--)'
        'r.e.push_back({Cn}),r.e.back().f[j>10?r.lo:rand()%3]=5;'
        'if(n>=0)puts("no row"),exit(1);}')


def add_table_dump():
    sub('prover_rounds.h', 'memset(IN_+kd*MW,0,8*MW);',
        'if(char*s=getenv("CELLS")){FILE*f=fopen(s,"wb");'
        'for(int a=0;a<Cn;a++)fwrite(WI+a*NP_,8,RD,f);fclose(f);}memset(IN_+kd*MW,0,8*MW);')


# The order of the patches matters where two of them replace the same string.
add_env_readers()
add_rotation_and_constant_mutants()
add_weight_hooks()
add_false_carry_cheat()
add_glue_constant_mutant()
add_table_dump()
