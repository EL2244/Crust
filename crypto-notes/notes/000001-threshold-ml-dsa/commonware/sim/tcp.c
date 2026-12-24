// The link of tcp.py: it carries packets between two tunnels, delays them and loses some.
// Arguments: the two descriptors, losses in a million, a seed, the delay in ns and the rate in Mbit/s.
#define _GNU_SOURCE
#include <poll.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>

enum { ROOM = 1 << 16 };
static struct {
    uint64_t due;
    ssize_t size;
    char bytes[1600];
} queue[2][ROOM];

static uint64_t now(void) {
    struct timespec time;
    clock_gettime(CLOCK_MONOTONIC, &time);
    return time.tv_sec * 1000000000ull + time.tv_nsec;
}

int main(int count, char **words) {
    if (count != 7) return 2;
    struct pollfd ends[2] = {{atoi(words[1]), POLLIN, 0}, {atoi(words[2]), POLLIN, 0}};
    uint64_t loss = atoll(words[3]), delay = atoll(words[5]), rate = atoll(words[6]);
    uint64_t head[2] = {0, 0}, tail[2] = {0, 0}, free_at[2] = {0, 0};
    srand48(atol(words[4]));
    for (;;) {
        uint64_t time = now(), wait = 1000000000;
        for (int way = 0; way < 2; way++) {
            for (; head[way] < tail[way] && queue[way][head[way] % ROOM].due <= time; head[way]++)
                if (write(ends[1 - way].fd, queue[way][head[way] % ROOM].bytes, queue[way][head[way] % ROOM].size) < 0) return 1;
            if (head[way] < tail[way] && queue[way][head[way] % ROOM].due - time < wait) wait = queue[way][head[way] % ROOM].due - time;
        }
        struct timespec limit = {wait / 1000000000, wait % 1000000000};
        ppoll(ends, 2, &limit, 0);
        for (int way = 0; way < 2; way++)
            for (int turn = 0; turn < 64; turn++) {
                if (tail[way] - head[way] == ROOM) return 1;
                ssize_t size = read(ends[way].fd, queue[way][tail[way] % ROOM].bytes, 1600);
                if (size <= 0) break;
                // A packet holds the link with 14 bytes more than its IP form.
                time = now();
                free_at[way] = (free_at[way] > time ? free_at[way] : time) + (size + 14) * 8000 / rate;
                queue[way][tail[way] % ROOM].due = free_at[way] + delay;
                queue[way][tail[way] % ROOM].size = size;
                tail[way] += drand48() * 1e6 >= loss;
            }
    }
}
