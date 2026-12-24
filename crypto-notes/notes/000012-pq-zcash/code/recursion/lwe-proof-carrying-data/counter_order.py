# Two controls for the key-order check of counter.py, which raises Order if a circuit reads a key that is not earlier than its own.
# 'no guard' drops the condition that the input's arc is below the arc of the key that packs it.
# 'th early' moves the register keys K^3 to the positions of the keys K^2 in the order of Section 7.
import os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'counter.py')).read().split("if __name__")[0]
for name,a,b in [('no guard',"if ap<a:","if True:"),('th early',"return 1+5*lam+3*j+(a-1)","return 2+5*j+a")]:
    assert a in src,name; g={'__name__':'x'}; exec(src.replace(a,b),g)
    try: g['job']((2,frozenset({1}),[1],0,0)); print(name,'no exception')
    except Exception as e: print(name,'->',type(e).__name__)
