// The least frame around a signer: two input cells and the noise in a kept block, one call, then all RAM is wiped.
typedef unsigned u32;typedef volatile u32 vu;
u32 LN[2][37]__attribute__((section(".keep"),used)),DR[8]__attribute__((section(".keep2"),used));
const u32 DIG[4]__attribute__((section(".dig"),used))={1}; // image digest, stored after linking
extern u32 _x0[],_x1[];void sign(const u32*,unsigned char*);
void __aeabi_memcpy8(void*d,const void*s,u32 n){for(u32 i=0;i<n/4;i++)((vu*)d)[i]=((u32*)s)[i];}
void __aeabi_memclr8(void*d,u32 n){for(u32 i=0;i<n/4;i++)((vu*)d)[i]=0;}
__attribute__((naked))void _start(void){__asm__("bl sign\n ldr r0,=0x20038000\n ldr r1,=0x20040000\n movs r2,#0\n1:str r2,[r0],#4\n cmp r0,r1\n bne 1b\n ldr r0,=0x40000000\n movs r1,#99\n str r1,[r0]\n2:b 2b\n .ltorg");}
