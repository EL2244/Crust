# one layer on k cells at k different places, one target each: exact sup of sum_Z |[M_Z,O']v|^2, and its two parts
import numpy as np, itertools
def cell(N):
    # invariant span{y,bot,+,e}; y has phase -1
    a=N**-.5; G=np.array([[1,0,a,-a],[0,1,0,0],[a,0,1,0],[-a,0,0,1.]])
    # images in coordinates (y,bot,+,e): O'bot=e, O'+=+, O'e=bot, O'y = K O K y
    K=np.array([[1,0,0,0],[a,0,1,0],[-a,1,0,0],[0,0,0,1.]]); O=np.array([[-1,0,0,0],[0,1,0,0],[0,0,0,1],[0,0,1,0.]])
    L=np.linalg.cholesky(G).T; U=L@(K@O@K)@np.linalg.inv(L); assert np.allclose(U@U.T,np.eye(4)); return U   # basis vector 0 = |y>
for N in (2**10,2**20):
  U1=cell(N)
  for k in range(1,6):
    U=U1
    for _ in range(k-1): U=np.kron(U,U1)
    idx=np.array(list(itertools.product(range(4),repeat=k))); act=(idx==0)
    for name,lab in (('k places',act@(1<<np.arange(k))),('one place, least',np.where(act.any(1),act.argmax(1)+1,0)),('all or bot',act.all(1)*1)):
        off=U*(lab[:,None]!=lab[None,:]); t1=off.T@off; t2=t1*(lab[:,None]==lab[None,:])
        ev=lambda X: np.linalg.eigvalsh(X)[-1]*N
        print(N,k,name,'total %.1f  in %.1f  out %.1f'%(ev(t1+t2),ev(t1),ev(t2)))
