# The table of Section 13, summed from joint_runs.out.
import ast,collections
R={l.split(' ',1)[0]:ast.literal_eval(l.split(' ',1)[1]) for l in open('joint_runs.out') if '{' in l}
for name,ms,cl in (('intact','intact sleep net netlie deep lender',['intact']),('wiped','loss netloss clock',['known']),('wiped, false posts','post',['known']),
                   ('rolled back or copied','unnoticed',['unnoticed']),('all, with lies','all',['known','unnoticed'])):
    c=collections.Counter()
    for m in ms.split(): c.update(R[m])
    print(name,'| notes missed',c['MISS'],'| paid twice',sum(c['TWICE_'+k] for k in cl),'of',sum(c['debts_'+k] for k in cl),'| asked and shown',c['ASKSHOWN_intact']+c['ASKSHOWN_acc'],'(unmined %d)'%c['AS_unmined'],'| unpaid',c['UNPAID'],'(seen as final by the user %d)'%c['said_paid_not'])
