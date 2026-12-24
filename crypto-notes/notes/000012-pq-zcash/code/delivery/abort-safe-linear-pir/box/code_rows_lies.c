// lies on the lattice box.  usage: code_rows_lies a b0 s nc workers sessions [1: false roots]; NCK: no circular key
#include "code_rows.h"
static Par*p;static Tb t,u;static View*B0,*B1;static int th,NS,AT=5,id;static long tot,fal;
static void go(const char*nm,int J,int c,int lie,int other,int one,int joint,int skip,int ns,int mut){View*sv=sub(other?B1:B0,mkv(p,other?&u:&t,1,1,1)),*cv=mkv(p,&t,1,1,0);int ps[2]={0},fl[2]={0},pr=!!getenv("PAIR"),df=0,id0=id;char vv[ns]; // PAIR: the same coins for both needs, verdicts compared one by one
 for(int h=0;h<2;h++)for(int r=0;r<ns;r++){Ses z={&t,other?&u:0,sv,cv,1,J,c,lie,skip,th};z.one=one;z.joint=joint;int i=h?AT+1+rnd()%(t.a-AT-1):AT,ok;if(pr)id=id0+r,rs=0x9E3779B97F4A7C15ULL*(id+1);ok=run(&z,++id,&i);if(h)df+=vv[r]!=ok;else vv[r]=ok;ps[h]+=ok;fl[h]+=ok&&!z.right;}
 if(pr)printf("differ %3d  ",df);if(!mut)tot+=2*ns,fal+=fl[0]+fl[1];printf("%-46s J %d c %2d  pass asked %3d not %3d of %d; false %d %d%s\n",nm,J,c,ps[0],ps[1],ns,fl[0],fl[1],mut?"  (control)":"");fflush(stdout);unsub(sv);vfree(cv);}
int main(int n,char**v){if(n<7)return fputs("usage: code_rows_lies a b0 s nc workers sessions [1]\n",stderr),2;u32 s[8]={1};NCK=!!getenv("NCK");ATX=AT;p=par(s);th=atoi(v[5]);NS=atoi(v[6]);shp(&t,atoi(v[1]),atoi(v[2]),atoi(v[3]),atoi(v[4]));fill(&t,3,th);flip(&t,th);commit(&t,th);shp(&u,t.a,t.b0,t.s,t.nc);fill(&u,3,th);u.D[32*AT]=cen(mp(u.D[32*AT]+1));
 B0=mkv(p,&t,1,1,1);prep(B0,th);B1=mkv(p,&u,1,1,1);prep(B1,th);double r=(double)t.b0/t.nc;int c=ceil(40/-log2(r)),C=ceil(40/-log2((1+r)/2));printf("a %d b %d s %d nc %d NCK %d\n",t.a,t.b,t.s,t.nc,NCK);
 if(n>7){t.at=AT;t.bad=4;for(int i=0;i<3;i++){t.fr=i==0?1:i==1?.4:.05;commit(&t,th);printf("one record is no codeword, on a share %.2f\n",t.fr);go("true replies",4,C,0,0,0,0,0,NS,0);go("3 rows",4,3,0,0,0,0,0,4*NS,0);go("3 rows, J = 1",1,3,0,0,0,0,0,4*NS,0);go("no extra mask",0,C,0,0,0,0,0,NS,1);}
  t.bad=3;t.fr=.5;commit(&t,th);u.D[32*AT]=t.D[32*AT];for(int x=0;x<t.b;x++){i16*q=u.D+u.L.co[x/32]+32*AT+x%32;*q=cen(mp(*q+1));}vfree(B1);B1=mkv(p,&u,1,1,1);prep(B1,th);printf("root midway between two tables, bound %.3f at 3 rows\n",pow((1+r)/2,3));
  go("reply on one, 3 rows",4,3,0,0,0,0,0,8*NS,1);go("reply on the other, 3 rows",4,3,8,1,0,0,0,8*NS,1);go("reply on one",4,C,0,0,0,0,0,NS,0);go("reply on the other",4,C,8,1,0,0,0,NS,0);go("query on the other, extra on one, 3 rows",4,3,12,1,0,0,0,8*NS,1);printf("sessions %ld false %ld\n",tot,fal);return 0;}
 go("honest",3,c,0,0,0,0,0,NS,0);const char*L[]={0,"spoilt row","mask bit","low bits","top of the query","top of an extra mask","wrong root","false path",0,0,"false cap","least-weight codeword"};
 for(int l=1;l<12;l++)if(L[l])go(L[l],3,c,l,0,0,0,0,NS,0);go("low bits, more",3,c,3,0,0,0,0,8*NS,0);go("least-weight codeword, one row",3,1,11,0,0,0,0,4*NS,1);
 go("other table on all masks",3,c,8,1,0,0,0,NS,0);go("other table in the first reply only",3,c,9,1,0,0,0,NS,0);go("other table, J = 1",1,c,8,1,0,0,0,NS,0);
 go("other table on the query, extra replies true",3,c,12,1,0,0,0,NS,0),go("same, J = 1",1,c,12,1,0,0,0,NS,0),go("same, server told mu",3,c,13,1,0,0,0,NS,1);
 go("other table, one message",0,c,8,1,1,0,0,NS,1);go("other table, no extra mask",0,c,8,1,0,0,0,NS,1);go("other table, joint test",3,c,8,1,0,1,0,NS,1);go("extra replies untested",3,c,5,0,0,0,1,NS,1);
 t.at=AT;t.bad=1;t.fr=.2;commit(&t,th);go("near root (+1 at the record on .2)",4,3,0,0,0,0,0,4*NS,0);go("same",4,C,0,0,0,0,0,NS,0);go("same, no extra mask",0,3,0,0,0,0,0,4*NS,1);go("same, joint test",4,3,0,0,0,1,0,4*NS,1);
 t.fr=.02;commit(&t,th);go("near root (.02)",4,C,0,0,0,0,0,4*NS,0);
 t.fr=.5;commit(&t,th);go("root of two tables, half each; reply on one",4,C,0,0,0,0,0,NS,0);go("reply on the other",4,C,8,1,0,0,0,NS,0);go("reply on the other, 3 rows",4,3,8,1,0,0,0,4*NS,1);
 t.bad=2;t.fr=.6;commit(&t,th);go("far root (random rows on .6)",4,3,0,0,0,0,0,4*NS,0);go("same",4,C,0,0,0,0,0,NS,0);printf("sessions %ld false %ld\n",tot,fal);}
