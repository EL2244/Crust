# Bytes of the block proof on lists: job((reg, seeded, word bytes, fixed folds, places, slots, bits, node bytes, allowed multiple of the coding cost)).
import importlib,os,sys
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../ledger-readings'))
import list_proof
def job(a):
    reg,sd,wd,noz,pl,n,lam,nb,ab=a
    os.environ.update(NOZ=str(noz),RU='(2,3)' if noz else '(2,3,4,5)',R0='(7,)' if noz else '(5,6,7,8)');importlib.reload(list_proof)
    x=list_proof.price(reg,sd,pl,n,lam,nb,wd,ab);return a,x and round(x[0])
