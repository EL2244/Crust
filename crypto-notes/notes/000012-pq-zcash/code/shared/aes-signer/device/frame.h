// memory map and ports of a signer inside frame.c, or with -DWALLET under the interface of the wallet shell
#ifdef WALLET
#include "wallet.h"
#else
extern u32 LN[2][37],DR[8],_slo[],_bend[];extern const u32 etx[];
#define SEEDP(l) ((const u32*)LN[l]+9)
#define MSGP(l) ((const u32*)LN[l]+17)
#define KEYP(l) ((const u32*)LN[l]+28)
#define NOISEP ((const u32*)DR)
#define IMG0 ((const u32*)0x08000000)
#define IMG1 etx  /* multiple of 64 B */
extern const u32 _se[];
#define IMGS _se /* signer code and tables come first */
#define DIGP etx  /* 16 B: chain d = cmp(d, block, counter 0, len 64, flags 27) from the BLAKE3 IV */
#define MK(x) (kat?0:(*(volatile u32*)0x40000000=(x)>1?30+(x):1))
static const u32 NET_[8]={NETW},KAT_[4]={KATV+0};
#define NETP NET_  /* the network id */
#define IDX 0      /* the seed cell is already a branch of (account, label) */
#define REQP(l) ZW /* the message digest covers the request */
#define KATP KAT_
#define LIVE() (*(volatile u32*)0x40000010^0x3c96a55a)
#define PORT ((volatile u32*)0x50000000)
#define STROBE(e) (*(volatile u32*)0x40000008=0x5a3c96e1^LIVE()^(e))
#define XB __attribute__((section(".xb")))
#define XU
#define MPU_(a) (((volatile u32*)0xE000ED9C)[0]=0x2003C212,((volatile u32*)0xE000ED9C)[1]=1<<28|(a)|192<<8|8<<1|1);__asm__ volatile("dsb\n isb":::"memory");
/* before the gate: both seed cells and the noise are zeroed, the block is locked again */
#define SEEDWIPE() do{MPU_(1<<24)for(int i_=0;i_<8;i_++)((volatile u32*)LN[0])[9+i_]=((volatile u32*)LN[1])[9+i_]=((volatile u32*)DR)[i_]=0;MPU_(5<<24)}while(0)
#endif
