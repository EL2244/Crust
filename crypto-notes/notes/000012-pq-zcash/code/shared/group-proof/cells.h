// cells.h: the cell block: two boxes a strip, then, if C6, strips of two wide calls (the stream under ke)
namespace rows{
constexpr int GK=0,aX=0,BP=NI_,NWK=C6*(CEL+24)/17,NWI_=NWK,aA=62+2*C6,aE=aA-3*!C6,aW=aE-(NWI_+BP-1)/BP,SIGROWS=0; static_assert(RT==1&&LK==2&&!ZF&&!SALT,"ns"); // the only layout written out here
static Cell Wi(int j){return{HB,aW+j/BP,2*(j%BP),0};} static Cell Wo(int j){return{HB,aW+j/BP,2*(j%BP),3};} static Cell St(int,int k){return k?Wo(k-1):Wi(0);}
static Cell SK_;
static void sig_classes(){for(int a=0;a<64;a++)CI.cls[HB][a]=C6&&a<30?cF:a<aW?cX:a<aE?cW:a<aA?cF:cC;}
}
