// counters.h: reads the counters that opcount.py adds
#include <stdint.h>
#include <stdio.h>
typedef struct{uint64_t v[3];} Count;
static inline Count counters(void){Count c; __asm__ volatile("movq %%mm3,%0; movq %%mm4,%1; movq %%mm5,%2":"=r"(c.v[0]),"=r"(c.v[1]),"=r"(c.v[2])::"memory"); return c;}
static inline Count since(Count a){Count b=counters(); for(int i=0;i<3;i++)b.v[i]-=a.v[i]; return b;}
static inline void show(const char*name,Count c,double per){printf("%s instructions %.0f words %.0f gates %.0f\n",name,c.v[0]/per,c.v[1]/per,c.v[2]/per);}
