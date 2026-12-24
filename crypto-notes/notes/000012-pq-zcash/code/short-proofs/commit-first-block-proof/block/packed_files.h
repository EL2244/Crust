// packed_files.h: makes the check read its program and its decoder data from the packed circuit files.
#include <cstdio> // first, since it undefines fopen
#include <stdio.h>
FILE *open_packed(const char *, const char *);
#define fopen open_packed
