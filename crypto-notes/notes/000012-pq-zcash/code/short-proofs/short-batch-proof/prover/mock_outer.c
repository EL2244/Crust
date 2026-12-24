#include "params.h"
// mock of ob_hide/term/close: message in clear, claims checked at once by V; hs = digest of all terms (P and V must agree)
static F ms[8][512],ac; F mock_hs; long mock_calls,mock_n; static int n; static Tr*T;
int ob_hide(Tr*t,const void*m,int nl){T=t; n=(n+1)&7; mock_calls+=nl/17+1; mock_n+=8*nl-64; if(!t->ver)memcpy(ms[n],m,8*nl); tr_sendb(t,ms[n],8*nl); return n;}
void ob_term(int id,int o,const F*w,int k){for(int i=0;i<k;i++)ac=fx(ac,fm(w[i],ms[id][o+i]));} void ob_close(F y){if(T->ver&&!fe(ac,y))T->bad=1; mock_hs=fx(fm(mock_hs,uf(12345)),ac); ac=F0;}
void mock_reset(){ac=mock_hs=F0;mock_calls=mock_n=0;}
