// small_pages PROGRAM [ARGUMENTS]: runs a program without transparent huge pages
#include <sys/prctl.h>
#include <unistd.h>
int main(int argc, char **argv) {
    prctl(PR_SET_THP_DISABLE, 1, 0, 0, 0);
    return execv(argv[1], argv + 1);
}
