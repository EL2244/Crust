// The reader: rd_ keel levels (reader.c), ro_ outer table (read_outer.c)
typedef struct{u32 y; u64 s[17];}Tq;
void rd_reset(void),rd_log(int level,u32 y,const u64*s),rd_kernel(int level,int r0,u64*s),rd_symbol(int level,long y,u64*s);
int rd_read(const V*T,const int*emax,u64*rate); long rd_column(long slot,int call);
extern long rd_stat[9][4]; // per level: filtered out, positions with one survivor, with several, errors corrected
void ro_watch(void),ro_log(void); long ro_read(V*T); extern int(*ro_skip)(u32); extern void(*ro_edit)(u32,u8*);
