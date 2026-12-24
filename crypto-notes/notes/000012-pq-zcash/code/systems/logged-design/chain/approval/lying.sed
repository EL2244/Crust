# lying.sed: for tests, on copies of approval.h and node/approval_lib.cpp. The prover fails the test that APPROVAL_LIE names (1 to 3: T1, 4: T3, 5: T2, 6 and 7: T4),
# and writes the strings that it hashed to the file STRINGS. A merger takes them from there in place of those that the wire form determines.
s/static int BAD=0;/\n#define BAD atoi(getenv("APPROVAL_LIE")?:"0")\nstatic FILE*strings(const char*m){return getenv("STRINGS")?fopen(getenv("STRINGS"),m):0;}/
s/^ put(&m\[0\],wR);/ m[0]^=BAD==6;&/
s/^ tail(P,ee,ff,&m\[mR+16\*34\*P.s\]);round(/ tail(P,ee,ff,\&m[mR+16*34*P.s]);m[m.size()-16]^=BAD==5;Bytes m2=m;round(/
s/ifft(V,7,0,1,BL{});m.resize/ifft(V,7,0,1,BL{});if(BAD==7)V[0]+=L1;m.resize/
s/^ auto J=posn(P,rc);for(int p:J){put(&salt/ if(FILE*f=strings("w")){fwrite(in.m,1,32,f);fwrite(\&m2[0],1,m2.size(),f);fwrite(\&m[0],1,m.size(),f);for(int p:posn(P,rc))fwrite(\&col[(p+OFF)*nr],2,nr,f);fclose(f);}&/
s/ hint(b,w); return ok;/ if(FILE*f=strings("r")){u8 x[32];fread(x,1,32,f);if(!memcmp(x,r->x,32)){fread(b->s[1]+64,1,(mR+15\&~15)+2416,f);fread(b->s[2]+64,16,P.A,f);F(q,P.l)fread(b->col[q]+32,2,P.nr,f);}fclose(f);}&/
