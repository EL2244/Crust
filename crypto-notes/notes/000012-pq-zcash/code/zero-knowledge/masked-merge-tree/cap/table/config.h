// config.h: the group proof engine's parameters for the cap. The build gives GROUPS, the number of committed groups.
#pragma once
#define LIST 1
#define QPD GROUPS
#define QPB ((GROUPS+127)/128)
#define QPS 544
#define KS 64
#define FL_ 19
#include "../../../../shared/group-proof/config.h"
#undef GBP
#define GBP "pq logged G "
#undef TQ
#define TQ 44  // opened columns
#undef TH_
#define TH_ 11 // masked entries: 4 phases x 11 >= 44 columns
