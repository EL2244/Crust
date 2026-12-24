// Reads requests for the adapters written in C and C++: one a line, a name, a parameter set and fields in hexadecimal.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static struct {
    char *text;
    unsigned char *bytes;
    long len;
} field[10];

// Reads a line into field[]. Returns 0 at the end of the input, and stops on a line that does not fit.
static int request(void) {
    static char *line;
    static size_t room;
    static unsigned char store[1 << 18];
    if (getline(&line, &room, stdin) < 0) return 0;
    unsigned char *at = store;
    int n = 0;
    for (char *w = strtok(line, " \n"); w; w = strtok(0, " \n"), n++) {
        if (n == 10 || strlen(w) / 2 > (size_t)(store + sizeof store - at)) abort();
        field[n].text = w, field[n].bytes = at, field[n].len = strlen(w) / 2;
        for (long i = 0; i < field[n].len; i++) sscanf(w + 2 * i, "%2hhx", at++);
    }
    return 1;
}
static int named(int i, const char *name) { return !strcmp(field[i].text, name); }
static void reply(const void *a, long n, const char *end) {
    for (long i = 0; i < n; i++) printf("%02x", ((const unsigned char *)a)[i]);
    fputs(end, stdout);
}
