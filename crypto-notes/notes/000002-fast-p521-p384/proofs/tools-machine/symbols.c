/* Linked into Interpret.lean's program: tells each symbol of machine code that the interpreter finds. */
extern void *__real_dlsym(void *, const char *);
extern int dprintf(int, const char *, ...);
void *__wrap_dlsym(void *h, const char *s) { void *p = __real_dlsym(h, s); if (p) dprintf(2, "NATIVE %s\n", s); return p; }
