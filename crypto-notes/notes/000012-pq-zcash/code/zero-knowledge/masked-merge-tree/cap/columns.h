// columns.h: the weights on the opened columns of a content, call by call. group(q, p) and approval(q, i) give them. The prover's gradients sum the same weights over columns.
#pragma once
#include "content_terms.h"
template<class G,class A> static void column_terms(Push&e,G group,A approval){QT&T=*CONTENT; const short*m=e.L->m; K cv=e.x[0][S_(sLA+12)],w[68]; auto block=[&](int call,bool mid){KV v; aos2kv(w,&v); e.S->vec(m[call],0,&v,mid?w+64:0);};
 for(int q=0;q<COLS;q++)for(int k=0;k<T.cb;k++){for(int i=0,p=68*k;i<68;i++,p++)w[i]=p>=8&&p<72+T.s.ndg?sm(e.x[2][X_LQ+q],group(q,p)):K0; block(q*T.cb+k,k<T.cb-1);}
 for(int q=0;q<ACOLS;q++)for(int k=0;k<T.ab;k++){K c=sm(cv,e.x[2][X_LQ+q]); for(int i=0,p=68*k-16;i<68;i++,p++)w[i]=p>=0&&p<AROWS?sm(c,approval(q,p)):K0; block(T.n0+q*T.ab+k,1);}}
