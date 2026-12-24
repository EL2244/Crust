// Fuzzing in place: see hook.c.
#ifndef __ASSEMBLER__
#ifdef __cplusplus
extern "C" {
#endif
int fuzz_start(const char *target, const void *honest, __SIZE_TYPE__ length, int fixed);
int fuzz_next(unsigned char **data, __SIZE_TYPE__ *length);
#ifdef __cplusplus
}
#endif
#endif
