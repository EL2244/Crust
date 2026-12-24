# Results of the timing test

Written by [summary.py](summary.py) from [results/](results/). The tables give detection limits in cycles.

## Short calls and routines

| operation | cycles | Cascade Lake | Ice Lake | Sapphire Rapids | Emerald Rapids | Granite Rapids | Zen 2 | Zen 3 | Zen 4 | Zen 5 | N1 | V1 | V2 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 640 sample | 136 | 0.051 | 0.029 | 0.047 | 0.077 | 0.036 | 0.4 | 0.39 | 0.38 | 0.48 | 0.2 | 0.026 | 0.043 |
| 640 decode | 298 | 0.053 | 0.094 | 0.12 | 0.14 | 0.099 | 0.33 | 0.31 | 0.35 | 0.44 | 0.24 | 0.08 | 0.12 |
| 640 add_message | 186 | 0.036 | 0.035 | 0.082 | 0.062 | 0.055 | 0.36 | 0.47 | 0.36 | 0.34 | 0.12 | 0.056 | 0.12 |
| 976 decode | 312 | 0.059 | 0.13 | 0.12 | 0.15 | 0.13 | 0.32 | 0.59 | 0.35 | 0.31 | 0.24 | 0.11 | 0.12 |
| 976 add_message | 201 | 0.04 | 0.038 | 0.059 | 0.053 | 0.25 | 0.29 | 0.24 | 0.33 | 0.49 | 0.21 | 0.056 | 0.12 |
| 1344 decode | 318 | 0.057 | 0.1 | 0.12 | 0.16 | 0.13 | 0.26 | 0.26 | 0.34 | 0.4 | 0.23 | 0.096 | 0.12 |
| 1344 add_message | 209 | 0.041 | 0.048 | 0.071 | 0.054 | 0.058 | 0.27 | 0.31 | 0.3 | 0.45 | 0.18 | 0.054 | 0.13 |
| 640 difference | 92 | 0.036 | 0.032 | 0.04 | 0.036 | 0.039 | 0.34 | 0.28 | 0.41 | 0.43 | 0.21 | 0.026 | 0.039 |
| 1344 difference | 84 | 0.033 | 0.03 | 0.049 | 0.043 | 0.035 | 0.3 | 0.4 | 0.35 | 0.46 | 0.22 | 0.027 | 0.038 |
| 640 difference_long | 402 | 0.34 | 0.06 | 0.16 | 0.13 | 0.11 ● | 0.54 | 0.46 | 0.38 | 0.47 | 1.3 | 0.9 | 0.28 |
| 640 select | 76 | 0.034 | 0.031 | 0.045 | 0.036 | 0.04 | 0.35 | 0.26 | 0.33 | 0.34 | 0.16 | 0.024 | 0.042 |
| 640 pack | 140 | 0.044 | 0.032 | 0.075 | 0.039 | 0.041 | 0.41 | 0.27 | 0.31 | 0.35 | 0.21 | 0.029 | 0.056 |
| 1344 select | 82 | 0.044 | 0.027 | 0.047 | 0.041 | 0.039 | 0.32 | 0.24 | 0.35 | 0.35 | 0.25 | 0.028 | 0.046 |
| 1344 pack | 82 | 0.035 | 0.03 | 0.051 | 0.039 | 0.041 | 0.35 | 0.34 | 0.3 | 0.47 | 0.2 | 0.023 | 0.054 |
| 1344 bytes_eq | 103 | 0.032 | 0.028 | 0.046 | 0.04 | 0.038 | 0.23 | 0.39 | 0.28 | 0.31 | 0.19 | 0.027 | 0.044 |
| 640 derive | 944 | 0.097 | 0.16 | 0.17 | 0.17 | 0.22 | 0.32 | 0.26 | 0.38 | 0.45 | 0.21 | 0.082 | 0.12 |
| 1344 derive | 949 | 0.12 | 0.089 | 0.19 | 0.22 | 0.2 | 0.3 | 0.31 | 0.28 | 0.34 | 0.2 | 0.083 | 0.14 |
| 640 excess | 799 | 0.71 | 0.047 | 0.054 | 0.051 | 0.087 | 0.43 | 0.38 | 0.43 | 0.46 ● | 0.31 | 0.42 | 0.48 |
| 640 unread | 802 | 0.55 | 0.061 | 0.059 | 0.064 | 0.1 | 0.49 | 0.36 | 0.45 | 0.42 | 0.26 | 0.33 | 0.42 |
| 640 add_noise | 770 | 0.58 | 0.076 | 0.49 | 0.47 | 0.12 ● | 0.41 | 0.42 | 0.45 | 0.5 | 0.31 | 0.6 | 1.4 |
| 640 draw | 278 | 0.077 | 0.092 | 0.052 | 0.054 | 0.066 | 0.39 | 0.35 | 0.3 | 0.36 | 0.2 | 0.065 | 0.14 |
| 640 keccak | 866 | 0.055 | 0.055 | 0.16 | 0.16 | 0.19 | 0.56 | 0.41 | 0.39 | 0.46 | 0.19 | 0.068 | 0.12 |
| 640 absorb_and_squeeze | 1,734 | 0.16 | 0.13 | 0.17 | 0.19 | 0.28 | 0.62 | 0.35 | 0.4 | 0.48 | 0.26 | 0.16 | 0.22 |
| 640 sponge2 | 801 | 0.093 | 0.087 | 0.12 | 0.12 | 0.15 |  |  | 0.4 | 0.48 |  |  |  |
| 640 rows_as | 1,406 | 0.8 | 0.13 | 0.094 | 0.11 | 0.87 | 0.45 | 0.48 | 0.36 | 0.39 ● |  |  |  |
| 640 rows_as_without_mxcsr | 1,384 | 0.87 | 0.16 ● | 0.088 | 0.086 | 0.74 | 0.36 | 0.48 | 0.42 | 0.41 ● |  |  |  |
| 640 rows_sa | 1,439 | 0.65 | 0.28 | 0.19 | 0.22 | 0.54 | 0.47 | 0.38 | 0.41 | 0.36 ● |  |  |  |
| 640 aes_as | 165,600 | 212† | 20 | 23 | 22 | 5.8 | 20 | 23 | 8 | 11 ● |  |  |  |
| 640 aes_sa | 165,500 | 106† | 27 | 16 | 20 | 15 | 43† | 25 | 13 | 9.1 ● |  |  |  |
| 640 keccak_pair | 2,000 |  |  |  |  |  | 0.37 | 0.37 |  |  |  |  |  |
| 640 prepare | 1,727 |  |  |  |  |  |  |  |  |  | 0.28 | 0.15 | 0.55 |
| 640 prepare_by_column | 1,738 |  |  |  |  |  |  |  |  |  | 0.28 | 0.16 | 0.51 |
| 640 add_words | 1,351 |  |  |  |  |  |  |  |  |  | 0.61 | 0.39 | 0.4 |
| 640 sa_tile | 3,242 |  |  |  |  |  |  |  |  |  | 1.6 | 0.94 | 1.5 |
| 640 as_tile | 3,215 |  |  |  |  |  |  |  |  |  | 0.67 | 1.3 | 0.2 |
| 640 table_rows_as | 1,288 |  |  |  |  |  |  |  |  |  | 0.36 | 0.33 | 0.14 |
| 640 table_rows_sa | 3,023 |  |  |  |  |  |  |  |  |  | 1.3 | 1.4 | 0.082 |
| 640 keccak_sha3 | 1,543 |  |  |  |  |  |  |  |  |  |  | 0.023 | 0.034 |

● a difference that recurs in fresh processes; ○ flagged, not settled; \* single inputs not compared; † no limit for late calls; s measured beside an active sibling thread; – nothing claimed.

## Whole operations

| operation | cycles | Cascade Lake | Ice Lake | Sapphire Rapids | Emerald Rapids | Granite Rapids | Zen 2 | Zen 3 | Zen 4 | Zen 5 | N1 | V1 | V2 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 640-AES load | 50,250 | 2.1 | 2.7 | 2.9 | 2.9 | 6.4 | 3.6 | 14 | 2 | 2.7 | 6.2 | 4.4 | 2.5 |
| 640-AES keygen | 330,400 | 72 | 7.9 | 14 | 14 | 16 | 19 | 129† | 29 | 15 | 16 | 170† | 143† |
| 640-AES encaps | 343,700 | 38 | 8.7 | 13 | 13 | 17 | 50† | 102† | 46 | 15 | 29 | 102† | 104† |
| 640-AES decaps | 322,200 | 50 | 16 | 54 | 39 | 51† | 34† | 138† | 37 | 18 | 43† | 167† | 80† |
| 640-AES expand | 330,000 | 55 | 12 | 13 | 16 | 18 | 17 | 169† | 37 | 16 | 16 | 112† | 96 |
| 640-AES repeat | 320,700 | 60 | 31 | 70† | 77† | 43† | 37† | 207† | 49 | 22 | 39† | 80† | 143† |
| 976-AES load | 90,220 | 5.5 | 4.4 | 4.3 | 4.6 | 6.7 | 9.2 | 36† | 4.4 | 5 | 14 | 9.3 | 17 |
| 976-AES keygen | 691,300 | 576† | 23 | 165† | 163† | 18 | 3352† | 1429† | 112 | 45 | 286† | 186† | 562† |
| 976-AES encaps | 735,100 | 606† | 20 | 57† | 111† | 62 | 2095† | 1364† | 168 | 49 | 451† | 281† | 884† |
| 976-AES decaps | 684,100 | 1019† | 31 | 110† | 214† | 190† | 2828† | 976† | 105† | 33 | 380† | 556† | 500† |
| 1344-AES load | 125,300 | 17 | 4.8 | 8.3 | 6.1 | 5.6 | 23 | 25 | 6.5 | 8.2 | 19 | 15 | 8.4 |
| 1344-AES keygen | 1,196,000 | 3953† | 1588† | 300† | 409† | 35 | 3097† | 1055† | 404† | 95 | 360† | 716† | 470† |
| 1344-AES encaps | 1,267,000 | 1810† | 278† | 317† | 336† | 55 | 4156† | 1457† | 574† | 140† | 179† | 410† | 671† |
| 1344-AES decaps | 1,202,000 | 1636† | 50† | 478† | 515† | 85 | 5338† | 566† | 457† | 141† | 264† | 2124† | 308† |
| 640-SHAKE load | 50,660 | 4.5 | 2.5 | 5.8 | 4.4 | 4.2 | 5.3 | 5.9 | 2.3 | 2.9 | 6.3 | 4.5 | 2.2 |
| 640-SHAKE keygen | 1,419,000 | 1237† | 590† | 1084† | 748† | 27 | 3767† | 1396† | 578† | 124 | 774† | 599† | 989† |
| 640-SHAKE encaps | 1,395,000 | 1241† | 1660† | 971† | 388† | 46† | 3890† | 1405† | 1066† | 98 | 485† | 582† | 1034† |
| 640-SHAKE decaps | 1,392,000 | 2137† | 1886† | 433† | 294† | 66 | 2925† | 1960† | 1453† | 89 | 907† | 642† | 1079† |
| 976-SHAKE load | 89,730 | 7.3 | 8.5 | 7.1 | 4.3 | 8.6 | 10 | 19 | 2.9 | 4.6 | 14 | 11 | 17 |
| 976-SHAKE keygen | 3,131,000 | 1306† | 1178† | 1395† | 1483† | 1646† | 12530† | 5184† | 946† | 213 | 1168\* | 1217† | 2233† |
| 976-SHAKE encaps | 3,096,000 | 1398† | 3546† | 2145† | 1851† | 1081† | 12040† | 1537† | 1253† | 233 | 2165\* | 1534† | 1939† |
| 976-SHAKE decaps | 3,101,000 | 1923† | 2917† | 1643† | 2110† | 1306† | 20750\* | 2018† | 1396† | 214† | 1989\* | 1718† | 2028† |
| 1344-SHAKE load | 125,000 | 4.8 | 9.4 | 9.6 | 5.3 | 8.1 | 19 | 18 | 4.6 | 7.8 | 28 | 21 | 10 |
| 1344-SHAKE keygen | 5,674,000 | 3183† | 21330† | 13900† | 13940† | 956† | 9036\* | 2544† | 3687† | 1829† | 2312\* | 1561† | 2915† |
| 1344-SHAKE encaps | 5,619,000 | 3131† | 17080† | 7276† | 11690† | 1645† | 6398\* | 2010† | 3274† | 2015† | 1180\* | 2161\* | 3232† |
| 1344-SHAKE decaps | 5,618,000 | 3528\* | 11720† | 11680† | 11860† | 1675† | 5894\* | 4140\* | 4190† | 1478† | 1556\* | 2373\* | 3231\* |

● a difference that recurs in fresh processes; ○ flagged, not settled; \* single inputs not compared; † no limit for late calls; s measured beside an active sibling thread; – nothing claimed.

## Repeated decapsulations, longer run

| operation | cycles | Ice Lake | Granite Rapids | Zen 4 |
|---|--:|--:|--:|--:|
| 640-AES repeat | 235,900 | 7.6 | 9.2 | 7.8 |
| 976-AES repeat | 476,900 | 15 | 151† | 21 |
| 640-SHAKE repeat | 1,130,000 | 19 | 23 | 58 |

● a difference that recurs in fresh processes; ○ flagged, not settled; \* single inputs not compared; † no limit for late calls; s measured beside an active sibling thread; – nothing claimed.

## Granite Rapids, long inputs

| operation | cycles | Granite Rapids | Granite Rapids +SSBD |
|---|--:|--:|--:|
| 640 difference_long | 344 | 0.075 ● | 0.07 ● |
| 640 excess | 906 | 0.04 ● | 0.3 ● |
| 640 unread | 809 | 0.041 ● | 0.038 ● |
| 640 add_noise | 674 | 0.062 ● | 0.064 ● |

● a difference that recurs in fresh processes; ○ flagged, not settled; \* single inputs not compared; † no limit for late calls; s measured beside an active sibling thread; – nothing claimed.

## Zen 5, in core cycles

| operation | cycles | Zen 5 |
|---|--:|--:|
| 640 derive | 973 | 0.11 |
| 1344 derive | 957 | 0.17 |
| 640 excess | 752 | 0.053 |
| 640 unread | 769 | 0.056 |
| 640 add_noise | 684 | 0.31 |
| 640 draw | 1,874 | 0.029 |
| 640 keccak | 884 | 0.12 |
| 640 absorb_and_squeeze | 1,652 | 0.16 |
| 640 sponge2 | 888 | 0.13 |
| 640 rows_as | 935 | 0.34 |
| 640 rows_as_without_mxcsr | 936 | 0.29 |
| 640 rows_sa | 925 | 0.38 |
| 640 aes_as | 89,280 | 5.2 |
| 640 aes_sa | 89,770 | 4.2 |

● a difference that recurs in fresh processes; ○ flagged, not settled; \* single inputs not compared; † no limit for late calls; s measured beside an active sibling thread; – nothing claimed.

## Zen 3, Keccak, by the constant-rate counter / in core cycles

| operation | cycles | Zen 3 |
|---|--:|--:|
| 640 keccak | 894 | 0.2 / 0.0033 |
| 640 keccak_pair | 1,268 | 0.17 / 0.014 |

● a difference that recurs in fresh processes; ○ flagged, not settled; \* single inputs not compared; † no limit for late calls; s measured beside an active sibling thread; – nothing claimed.

## Beside the allocator

| operation | cycles | Cascade Lake | Ice Lake | Sapphire Rapids | Emerald Rapids | Granite Rapids | Zen 2 | Zen 3 | Zen 4 | Zen 5 | N1 | V1 | V2 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 640 before_key | 596 | 0.6 | 0.73 | 0.66 | 0.95 | 0.48 | 0.88 | 3.2 | 0.66 | 0.75 | 0.52 | 0.4 | 0.26 |
| 976 before_secret | 386 | 0.14 | 0.14 | 0.099 | 0.095 | 0.17 | 0.15 | 0.34 | 0.19 | 0.23 | 0.1 | 0.11 | 0.073 |
| 976 after_secret | 397 | 0.27 | 0.15 | 0.13 | 0.12 | 0.14 | 0.2 | 0.34 | 0.21 | 0.24 | 0.12 | 0.052 | 0.09 |
| 640 before_buffer | 419 | 0.15 | 0.11 | 0.11 | 0.11 | 0.17 | 0.16 | 0.44 | 0.22 | 0.25 | 0.099 | 0.073 | 0.078 |

● a difference that recurs in fresh processes; ○ flagged, not settled; \* single inputs not compared; † no limit for late calls; s measured beside an active sibling thread; – nothing claimed.

## Ranges

| processor | short calls | x86-64 AES products | loads | other operations, AES | other operations, SHAKE | largest share of a whole operation |
|---|--:|--:|--:|--:|--:|--:|
| Cascade Lake | 0.032 to 0.8 | 106 to 212 | 2.1 to 17 | 38 to 3,953 | 1,237 to 3,528 | 0.15% |
| Ice Lake | 0.027 to 0.28 | 20 to 27 | 2.5 to 9.4 | 7.9 to 1,588 | 590 to 21,330 | 0.39% |
| Sapphire Rapids | 0.04 to 0.49 | 16 to 23 | 2.9 to 9.6 | 13 to 478 | 433 to 13,900 | 0.37% |
| Emerald Rapids | 0.036 to 0.47 | 20 to 22 | 2.9 to 6.1 | 13 to 515 | 294 to 13,940 | 0.37% |
| Granite Rapids | 0.035 to 0.87 | 5.8 to 15 | 4.2 to 8.6 | 16 to 190 | 27 to 1,675 | 0.075% |
| Zen 2 | 0.23 to 0.62 | 20 to 43 | 3.6 to 23 | 17 to 5,338 | 2,925 to 20,750 | 0.35% |
| Zen 3 | 0.24 to 0.59 | 23 to 25 | 5.9 to 36 | 102 to 1,457 | 1,396 to 5,184 | 0.17% |
| Zen 4 | 0.28 to 0.45 | 8 to 13 | 2 to 6.5 | 29 to 574 | 578 to 4,190 | 0.13% |
| Zen 5 | 0.31 to 0.5 | 9.1 to 11 | 2.7 to 8.2 | 15 to 141 | 89 to 2,015 | 0.075% |
| N1 | 0.12 to 1.6 |  | 6.2 to 28 | 16 to 451 | 485 to 2,312 | 0.03% |
| V1 | 0.023 to 1.4 |  | 4.4 to 21 | 80 to 2,124 | 582 to 2,373 | 0.17% |
| V2 | 0.034 to 1.5 |  | 2.2 to 17 | 80 to 884 | 989 to 3,232 | 0.12% |
| all | 0.023 to 1.6 | 5.8 to 212 | 2 to 36 | 7.9 to 5,338 | 27 to 21,330 | 0.39% |

Operations by processor: 644, of which 637 pass. Figures compared: 382,196. Flags cleared in new processes: 0.

## Differences

The largest figure whose flag stands.

| run | processor | operation | class | history | figure | cycles | in new processes |
|---|---|---|---|---|---|--:|--:|
| routines | Ice Lake | 640 rows_as_without_mxcsr | St:high | other | mean90 | -0.23 | -0.21 |
| codec | Granite Rapids | 640 difference_long | Y:half-zero | other | mean90 | +0.1 | +0.14 |
| routines | Granite Rapids | 640 add_noise | E:positive | same | mean90 | +0.13 | +0.093 |
| copy | Granite Rapids | 640 difference_long | Y:half-zero | other | mean90 | +0.19 | +0.19 |
| copy | Granite Rapids | 640 excess | St:half-zero | other | mean90 | +0.16 | +0.17 |
| copy | Granite Rapids | 640 unread | St:0 | other | mean90 | +0.18 | +0.16 |
| copy | Granite Rapids | 640 add_noise | P:half-zero | other | mean90 | +0.13 | +0.12 |
| copy | Granite Rapids | 640 difference_long | Y:half-zero | other | mean90 | +0.18 | +0.16 |
| copy | Granite Rapids | 640 excess | St:1 | other | median | +0.13 | +0.14 |
| copy | Granite Rapids | 640 unread | St:-1 | other | mean90 | -0.15 | -0.16 |
| copy | Granite Rapids | 640 add_noise | P:half-zero | other | mean90 | +0.15 | +0.13 |
| routines | Zen 5 | 640 excess | all classes | same | mean90 rms | +0.12 | +0.12 |
| routines | Zen 5 | 640 rows_as | St:0 | same | mean90 | -0.93 | -0.88 |
| routines | Zen 5 | 640 rows_as_without_mxcsr | St:0 | other | mean90 | -0.79 | -0.8 |
| routines | Zen 5 | 640 rows_sa | St:1 | other | mean90 | -0.4 | -0.34 |
| routines | Zen 5 | 640 aes_as | St:0 | other | mean90 | -32 | -32 |
| routines | Zen 5 | 640 aes_sa | St:0 | other | mean90 | -28 | -29 |

## The planted early exit

The largest figure whose flag stands.

| run | processor | operation | class | history | figure | cycles | in new processes |
|---|---|---|---|---|---|--:|--:|
| planted | Cascade Lake | 640-AES decaps | Case:salt-bit | same | mean90 | -2,334 | -2,235 |
| planted | Cascade Lake | 1344-SHAKE decaps | Case:first-bit | other | median | -8,875 | -7,129 |
| planted | Ice Lake | 640-AES decaps | Case:salt-bit | same | mean90 | -2,659 | -2,650 |
| planted | Ice Lake | 1344-SHAKE decaps | Case:ones | same | mean90 | -6,278 | -5,221 |
| planted | Sapphire Rapids | 640-AES decaps | Case:salt-bit | same | mean90 | -1,625 | -1,640 |
| planted | Emerald Rapids | 640-AES decaps | Case:other-key | same | mean90 | -1,555 | -1,555 |
| planted | Granite Rapids | 640-AES decaps | Case:ones | other | mean90 | -1,535 | -1,487 |
| planted | Granite Rapids | 1344-SHAKE decaps | Case:salt-bit | other | mean90 | -3,876 | -2,757 |
| planted | Zen 2 | 640-AES decaps | Case:salt-bit | other | mean90 | -2,386 | -2,303 |
| planted | Zen 3 | 640-AES decaps | Case:first-bit | same | mean90 | -2,632 | -2,552 |
| planted | Zen 3 | 1344-SHAKE decaps | Case:s-high | same | mean90 | -7,131 | -4,945 |
| planted | Zen 4 | 640-AES decaps | Case:s-zero | same | mean90 | -2,203 | -2,198 |
| planted | Zen 4 | 1344-SHAKE decaps | Case:zero | other | mean90 | -5,916 | -5,218 |
| planted | Zen 5 | 640-AES decaps | Case:first-bit | same | mean90 | -2,166 | -2,122 |
| planted | Zen 5 | 1344-SHAKE decaps | Case:s-high | other | mean90 | -4,536 | -4,441 |
| planted | N1 | 640-AES decaps | Case:s-low | other | mean90 | -3,362 | -3,341 |
| planted | N1 | 1344-SHAKE decaps | Case:s-zero | same | mean90 | -9,115 | -8,668 |
| planted | V1 | 640-AES decaps | Case:other-key | same | mean90 | -4,636 | -4,458 |
| planted | V1 | 1344-SHAKE decaps | Case:s-low | other | mean90 | -7,570 | -7,107 |
| planted | V2 | 640-AES decaps | Case:zero | other | mean90 | -2,438 | -2,390 |

## Blocks without unused ends

The largest figure whose flag stands.

| run | processor | operation | class | history | figure | cycles | in new processes |
|---|---|---|---|---|---|--:|--:|
| bare | Sapphire Rapids | 976 before_secret | Words:0 | same | mean90 | -0.13 | -0.11 |
| bare | Sapphire Rapids | 640 before_buffer | Words:0 | other | mean90 | -0.28 | -0.22 |
| bare | Emerald Rapids | 640 before_buffer | Words:0 | other | mean90 | -0.27 | -0.23 |
| bare | Granite Rapids | 976 before_secret | Words:0 | other | mean90 | +0.15 | +0.17 |
| bare | Granite Rapids | 640 before_buffer | Words:0 | same | mean90 | -0.39 | -0.39 |
| bare | Zen 2 | 976 before_secret | Words:mapped-48 | same | mean90 | +0.21 | +0.15 |
| bare | Zen 2 | 976 after_secret | Words:mapped-48 | other | mean90 rms | +0.73 | +0.54 |
| bare | Zen 2 | 640 before_buffer | Words:mapped-48 | same | mean90 | +0.66 | +0.62 |
| bare | Zen 3 | 640 before_buffer | single input | other | outlier | +5.8 | +9.4 |
| bare | Zen 4 | 640 before_key | Words:low | same | mean90 | +0.52 | +0.44 |
| bare | Zen 4 | 640 before_buffer | Words:low | other | mean90 | +0.74 | +0.29 |
| bare | N1 | 976 before_secret | Words:mapped | same | mean90 | +0.08 | +0.071 |
| bare | V1 | 640 before_key | single input | other | outlier | +3 | +12 |
| bare | V1 | 976 before_secret | Words:0 | same | mean90 | -1.7 | -1.4 |
| bare | V1 | 976 after_secret | Words:mapped | next | mean90 | -0.09 | -0.047 |
| bare | V1 | 640 before_buffer | Words:0 | same | mean90 | -8.1 | -8.3 |
| bare | V2 | 640 before_key | Words:tagged | other | mean90 | +0.66 | +0.79 |
| bare | V2 | 640 before_buffer | Words:0 | same | mean90 | -0.53 | -0.55 |
