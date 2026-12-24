# Memos spliced from two plans of one account, under a false anchor, on the byte model.
from memo_model import *
def splice(N):
    "false head word and root; the liar is the borrower of P (knows k_chg, w, D, outputs' k) and sees Q's form; Q names P (same name tag)"
    c=dict(P_entries_Q_D=0,Q_entries_P_key_right_guess=0,Q_entries_P_key_wrong_guess=0,one_Q_entry_in_P=0,own_as_spend=0,spend_as_own=0,payee_value=0,Q_own_beside_P_fee=0,tail_flip_reads_x=0)
    for t in range(N):
        A,Y=Acct(rb(4)),Acct(rb(4)); a=R.randrange(2**30); i=R.randrange(V); st=Y.addr(a)[0]
        b0=mine(A,plan(A,1,[(st,i,0)],0)); tb=table(opens(Y,b0))
        qp=plan(A,1,[(st,i,1)],1,tailw=2,texts=False,shuffle=False); qq=plan(A,1,[(st,i,1)],1,tailw=2,texts=False,shuffle=False)
        qq['acts'][2]['v']=7; ep,eq=press(A,qp),press(A,qq); bp,bq=form(A,qp,ep,6,10000),form(A,qq,eq,6,10000)
        leaf=lambda D,w:H('cm',ep['kch'],D,w-10000)
        ff=lambda b:bool(feefit(A,b,parse(b)))
        c['P_entries_Q_D']+=ff(dict(bp,D=bq['D'],cmchg=leaf(bq['D'][-1],qp['w'])))
        for key,g in(('Q_entries_P_key_right_guess',qq['w']),('Q_entries_P_key_wrong_guess',qq['w']^1)):
            d=(g^qp['w']).to_bytes(7,'little'); c[key]+=ff(dict(setm(bq,11,xor(bq['memo'][11:18],d)),cmchg=leaf(bq['D'][-1],qp['w'])))
        d=(qq['w']^qp['w']).to_bytes(7,'little'); c['one_Q_entry_in_P']+=ff(dict(setm(bp,2,bq['memo'][2:11]+xor(bq['memo'][11:18],d)),D=bq['D'],cmchg=leaf(bq['D'][-1],qp['w'])))
        ps=bq['pairs'][2][1]; d=(7^qp['w']).to_bytes(7,'little'); c['own_as_spend']+=ff(dict(setm(bp,2,bq['memo'][34:43]+xor(bq['memo'][43:50],d)),D=[ps],cmchg=leaf(ps,qp['w'])))
        x=dict(bp,pairs=[(bp['cmchg'],bp['D'][-1])]+bp['pairs'][1:]); c['spend_as_own']+=bool(fits(A,x,parse(x),0,A.chg,None,0))
        K=chan(A.ovk,st,i)[2]; r=fits(Y,bp,parse(bp),1,K,a,0); kk=H('k',r[3],st[1:33]); psi=bp['pairs'][1][1]
        x=dict(setm(bp,27,bytes([bp['memo'][27]^1])),pairs=[bp['pairs'][0],(H('cm',kk,psi,r[1]^1),psi),bp['pairs'][2]]); c['payee_value']+=len(credits(Y,x,tb,False))
        x=dict(setm(bp,34,bq['memo'][34:50]),pairs=bp['pairs'][:2]+[bq['pairs'][2]]); c['Q_own_beside_P_fee']+=bq['pairs'][2][0] in credits(A,x,{},True)
        out=[]
        for xx in(0,1):
            q=plan(A,1,[(st,i,2)],0,tailw=2,texts=False,shuffle=False); q['acts'][1].update(x=xx,text=b'hi'*xx); b=mine(A,q); out.append(len(credits(Y,setm(b,40,bytes([b['memo'][40]^1])),tb,False)))
        c['tail_flip_reads_x']+=out==[1,0]; NC.clear()
    return c
print('all on, of 200:',splice(200))
for d_ in('notags','now'): DEL.clear(); DEL.add(d_); print('off',d_,'of 50:',{k:v for k,v in splice(50).items() if v})
DEL.clear(); DEL.update(['notags','nochk']); print('off tags, chk of 50:',{k:v for k,v in splice(50).items() if v})
