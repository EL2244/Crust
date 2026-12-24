// Memory map and ports of a signer under the interface of ../../device-kit/signer.h (build with -DFRAME -DWALLET, link wallet.c).
extern u32 wallet_in[2][32],wallet_noise[8],wallet_port[];extern const u32 etx[];
const u32*wallet_image(void);                    /* the digest that the firmware passes in, for builds without self-tests */
void wallet_forget(void),port_send(const void*,u32);
#define SEEDP(l) ((const u32*)wallet_in[l])      /* one cell of inputs for each lane */
#define MSGP(l) ((const u32*)wallet_in[l]+8)
#define KEYP(l) ((const u32*)wallet_in[l]+16)
#define REQP(l) ((const u32*)wallet_in[l]+24)    /* a digest of the request for a shown key, the host's blinding word for a hidden one */
#define NOISEP ((const u32*)wallet_noise)
#define IMG0 ((const u32*)0x08000000)
#define IMG1 etx                                 /* end of the image, a multiple of 64 B; its digest follows */
extern const u32 _se[];
#define IMGS _se                                 /* end of the signer's code and tables, which come first */
#define DIGP etx
#define MK(x) (kat?0:(*(volatile u32*)0x40000000=(x)>1?30+(x):1))
static const u32 NET_[8]={NETW},KAT_[4]={KATV+0};
#define NETP NET_
#define IDX 0                                    /* the seed is already that of one account */
#ifdef KATSHOW /* a first build shows the known answer, which uses a fixed test key */
#define KATP (cpw((u32*)0x50011000,h,4),KAT_)
#else
#define KATP KAT_
#endif
#define LIVE() 0
#define PORT ((volatile u32*)wallet_port)
#define STROBE(e) ((e)?(void)0:port_send(wallet_port,LEN-i<CK?LEN-i:CK))
#define SEEDWIPE() wallet_forget()
extern u32 _slo[];const u32 wallet_len=LEN;
// The large buffers lie in one section, which the shell may use before it calls the signer.
__asm__(".section .bss.work,\"aw\",%nobits\n.p2align 3\n.global signer_work\nsigner_work:\n.subsection 1\nwork_end:\n"
        ".section .rodata.work,\"a\"\n.p2align 2\n.global signer_work_len\nsigner_work_len:.word work_end-signer_work\n.text");
#define XB __attribute__((section(".bss.work")))
#define XU XB
