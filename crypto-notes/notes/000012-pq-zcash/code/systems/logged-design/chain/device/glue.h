// glue: prover.c under approve.c (Approve): the Ap record, the known answer, the port and macros
#ifndef PORTW
#define PORTW 144
#endif
typedef struct{u32 k[8],m[8],bid[8],rq[8],nm[8],g,y[8],re,sl,ok;}Ap;static Ap AP[2];extern const u32 etx[];static const u32 KAT_[4]={KATV+0};u32 port_[PORTW]__attribute__((section(".tx"),used));
#define RQ_ ((const u32*)0x50030000) /* seed page 32 B, unlock, press, length; the request from byte 64 */
#define SRC(l) {RQ_,AP[l].k,AP[l].m,bid,AP[l].rq,AP[l].nm,&AP[l].g}
#define OK_(l) same(&AP[l].ok,KAT_,1) /* set by a text that passed all tests */
#define TEST() OK_(0),OK_(1),same(IN+24,AP,41),same(IN+40,KAT?kt:bid,8),same(Q->y,AP[1].y,8),same(Q->x,AP[1].m,8)
#define KATP KAT_
#define IMG0 ((const u32*)0x08000000)
#define LIVE() (((vu*)RQ_)[9]^0x3c96a55a)
#define PORT ((vu*)port_)
#define MK(x) (kat?0:(*(vu*)0x40000000=(x)))
#define STROBE(e) ((e)|LIVE()?0:(*(vu*)0x40000008=0))
#define _slo ((u32*)0x2003f900)
