/* ssbd COMMAND...: runs a command with speculative store bypass disabled for its threads. */
#include <stdio.h>
#include <sys/prctl.h>
#include <unistd.h>

int main(int argc, char **argv)
{
    if (argc < 2 || prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, PR_SPEC_DISABLE, 0, 0))
        return perror("ssbd"), 1;
    execvp(argv[1], argv + 1);
    return perror(argv[1]), 1;
}
