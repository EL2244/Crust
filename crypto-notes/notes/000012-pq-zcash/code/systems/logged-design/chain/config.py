# config.py: the harness's net record, made from the environment
import os
ev=lambda k,d=0:int(os.environ.get(k) or d)
# UG to NZ: the times that the rules charge (us; NC, NZ: ns a name): fitted constants, not bounds
R=dict(E=16,LAG=2,LA=8,MD=3,RIPE=ev('MD',3),PRC=ev('PR',1),RS=2,ROOM=1<<14,SUB=1<<40,BCAP=4000000,GROUPS=ev('ROOM',1<<14)//2,NSEAL=64,SLOW=128,XN=256,TCAP=8000000,NIT=8192,SCAP=1<<14,HCAP=16,RCAP=8,BURN=831,ROUTES=7,UG=350,UA=150,UB=300,US=8500,DS=17,UL=5000,UT=8000,UE=500,DE=32,DT=40,UN=400,UK=300,DN=110,USIG=1600,UID=5,NC=400,NZ=250)
R.update((k,ev(k,R[k])) for k in'E LAG LA MD ROOM SUB BCAP'.split())
AP=ev('AP',30)      # the approval proof, by its size in kB: 30, or 22 (signing/logged-device-reply; first stage only)
# BR = t0:stage:K+K[:RULE=value..],..
NET=dict(T0=ev('T0'),DL=ev('DL',6),LIVE=ev('LIVE',1),BR=[dict(t0=int(a),stage=b,K=list(map(int,c.split('+'))),rules=dict(R,**{y.split('=')[0]:int(y.split('=')[1]) for y in x})) for a,b,c,*x in(x.split(':') for x in os.environ.get('BR','0:M:64').split(','))])
TABLES={}      # key of (pid, stage, steps) -> f0, n0: table digests in the branch record; none is listed, so branches without real seals take zeros
