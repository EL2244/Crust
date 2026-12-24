/* For make small ADD=N: the answer of fastp_cpu, with the bits of N set. */
unsigned __real_fastp_cpu(void);
unsigned __wrap_fastp_cpu(void) { return __real_fastp_cpu() | ADD; }
