Median (minimum-maximum) over runs, at the party where each cost is highest. Rounds are one-way flights.

All rows: security malicious-128, protocol two-round.

## Presigning, per session

| backend | t-of-n | set           | network | batch | round price | wall                | CPU                 | sent    | rounds | runs | memory  | cold wall | stored per presignature | wall per presignature |
| ------- | ------ | ------------- | ------- | ----- | ----------- | ------------------- | ------------------- | ------- | ------ | ---- | ------- | --------- | ----------------------- | --------------------- |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 1     | 0           | 71.7 ms (70.9-73.5) | 36.4 ms (35.9-36.9) | 8.78 MB | 345    | 50   | 23.4 MB | 76.8 ms   | 6.31 kB                 | 71.7 ms               |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 1     | low         | 58.3 ms (57.5-58.9) | 42.3 ms (42.1-42.7) | 10.5 MB | 137    | 50   | 30.2 MB | 65.1 ms   | 6.31 kB                 | 58.3 ms               |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 1     | high        | 125 ms (123-128)    | 112 ms (110-114)    | 19.7 MB | 98     | 50   | 97.3 MB | 149 ms    | 6.31 kB                 | 125 ms                |
| shamir  | 3-of-5 | gf16-fast-ct  | lan     | 1     | 0           | 145 ms (144-152)    | 106 ms (106-112)    | 12.6 MB | 401    | 50   | 81.9 MB | 165 ms    | 9.00 kB                 | 145 ms                |
| shamir  | 3-of-5 | gf16-fast-ct  | lan     | 1     | low         | 151 ms (149-156)    | 132 ms (131-138)    | 14.3 MB | 185    | 50   | 102 MB  | 174 ms    | 9.00 kB                 | 151 ms                |
| shamir  | 3-of-5 | gf16-fast-ct  | lan     | 1     | high        | 358 ms (356-362)    | 344 ms (340-346)    | 31.0 MB | 122    | 50   | 245 MB  | 414 ms    | 9.00 kB                 | 358 ms                |
| rep3    | 2-of-3 | gf16-short-ct | lan     | 1     | 0           | 211 ms (209-216)    | 160 ms (159-166)    | 49.0 MB | 467    | 50   | 109 MB  | 237 ms    | 5.86 kB                 | 211 ms                |
| rep3    | 2-of-3 | gf16-short-ct | lan     | 1     | low         | 194 ms (192-201)    | 165 ms (163-172)    | 50.2 MB | 259    | 50   | 114 MB  | 222 ms    | 5.86 kB                 | 194 ms                |
| rep3    | 2-of-3 | gf16-short-ct | lan     | 1     | high        | 253 ms (251-256)    | 233 ms (230-236)    | 59.8 MB | 160    | 50   | 147 MB  | 289 ms    | 5.86 kB                 | 253 ms                |
| shamir  | 3-of-5 | gf16-short-ct | lan     | 1     | 0           | 638 ms (635-655)    | 579 ms (575-599)    | 63.7 MB | 620    | 50   | 177 MB  | 683 ms    | 8.48 kB                 | 638 ms                |
| shamir  | 3-of-5 | gf16-short-ct | lan     | 1     | low         | 632 ms (629-740)    | 594 ms (590-703)    | 64.7 MB | 424    | 50   | 176 MB  | 678 ms    | 8.48 kB                 | 632 ms                |
| shamir  | 3-of-5 | gf16-short-ct | lan     | 1     | high        | 839 ms (835-870)    | 814 ms (807-847)    | 81.3 MB | 250    | 50   | 251 MB  | 896 ms    | 8.48 kB                 | 839 ms                |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 16    | low         | 548 ms (548-550)    | 518 ms (514-520)    | 141 MB  | 259    | 3    | 305 MB  | 619 ms    | 6.31 kB                 | 34.3 ms               |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 1     | 0           | 8.73 s              | 49.1 ms (48.0-49.2) | 8.78 MB | 345    | 3    | 23.4 MB | 8.74 s    | 6.31 kB                 | 8.73 s                |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 1     | low         | 3.55 s              | 50.3 ms (50.1-50.4) | 10.5 MB | 137    | 3    | 29.9 MB | 3.55 s    | 6.31 kB                 | 3.55 s                |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 1     | high        | 2.70 s              | 116 ms (115-116)    | 19.7 MB | 98     | 3    | 97.1 MB | 2.71 s    | 6.31 kB                 | 2.70 s                |
| shamir  | 3-of-5 | gf16-fast-ct  | wan     | 1     | 0           | 10.2 s              | 117 ms (117-118)    | 12.6 MB | 401    | 3    | 81.7 MB | 10.2 s    | 9.00 kB                 | 10.2 s                |
| shamir  | 3-of-5 | gf16-fast-ct  | wan     | 1     | low         | 4.85 s              | 131 ms (131-132)    | 14.3 MB | 185    | 3    | 102 MB  | 4.88 s    | 9.00 kB                 | 4.85 s                |
| shamir  | 3-of-5 | gf16-fast-ct  | wan     | 1     | high        | 3.57 s (3.56-3.57)  | 302 ms (301-302)    | 31.0 MB | 122    | 3    | 245 MB  | 3.63 s    | 9.00 kB                 | 3.57 s                |
| rep3    | 2-of-3 | gf16-short-ct | wan     | 1     | 0           | 12.2 s              | 178 ms              | 49.0 MB | 467    | 3    | 109 MB  | 12.2 s    | 5.86 kB                 | 12.2 s                |
| rep3    | 2-of-3 | gf16-short-ct | wan     | 1     | low         | 7.01 s              | 176 ms (175-178)    | 50.2 MB | 259    | 3    | 113 MB  | 7.03 s    | 5.86 kB                 | 7.01 s                |
| rep3    | 2-of-3 | gf16-short-ct | wan     | 1     | high        | 4.65 s (4.65-4.66)  | 239 ms (238-244)    | 59.8 MB | 160    | 3    | 147 MB  | 4.68 s    | 5.86 kB                 | 4.65 s                |
| shamir  | 3-of-5 | gf16-short-ct | wan     | 1     | 0           | 16.5 s              | 536 ms (536-543)    | 63.7 MB | 620    | 3    | 176 MB  | 16.5 s    | 8.48 kB                 | 16.5 s                |
| shamir  | 3-of-5 | gf16-short-ct | wan     | 1     | low         | 11.6 s              | 547 ms (545-551)    | 64.7 MB | 424    | 3    | 176 MB  | 11.6 s    | 8.48 kB                 | 11.6 s                |
| shamir  | 3-of-5 | gf16-short-ct | wan     | 1     | high        | 7.52 s              | 724 ms (724-727)    | 81.3 MB | 250    | 3    | 250 MB  | 7.58 s    | 8.48 kB                 | 7.52 s                |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 16    | low         | 7.99 s (7.98-8.00)  | 520 ms (514-525)    | 141 MB  | 259    | 3    | 305 MB  | 8.06 s    | 6.31 kB                 | 499 ms                |

## Online signing

| backend | t-of-n | set           | network | batch | round price | wall                | CPU                 | sent    | rounds | runs | mean wall | disk wall | whole command | signature bytes |
| ------- | ------ | ------------- | ------- | ----- | ----------- | ------------------- | ------------------- | ------- | ------ | ---- | --------- | --------- | ------------- | --------------- |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 1     | 0           | 3.31 ms (3.16-3.48) | 1.18 ms (1.15-1.26) | 2.34 kB | 2      | 55   | 3.30 ms   | 2.03 ms   | 11.9 ms       | 3316            |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 1     | low         | 3.31 ms (3.12-5.12) | 1.18 ms (1.15-1.25) | 2.34 kB | 2      | 55   | 3.37 ms   | 2.03 ms   | 11.8 ms       | 3316            |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 1     | high        | 3.32 ms (3.19-5.80) | 1.18 ms (1.14-1.24) | 2.34 kB | 2      | 55   | 3.41 ms   | 2.05 ms   | 11.9 ms       | 3316            |
| shamir  | 3-of-5 | gf16-fast-ct  | lan     | 1     | 0           | 3.71 ms (3.38-4.76) | 1.22 ms (1.18-1.27) | 4.74 kB | 2      | 55   | 3.81 ms   | 2.45 ms   | 15.3 ms       | 3316            |
| shamir  | 3-of-5 | gf16-fast-ct  | lan     | 1     | low         | 3.60 ms (3.30-4.75) | 1.21 ms (1.18-1.27) | 4.74 kB | 2      | 55   | 3.60 ms   | 2.33 ms   | 15.2 ms       | 3316            |
| shamir  | 3-of-5 | gf16-fast-ct  | lan     | 1     | high        | 3.44 ms (3.04-4.63) | 1.22 ms (1.17-1.38) | 4.74 kB | 2      | 55   | 3.49 ms   | 2.18 ms   | 15.2 ms       | 3316            |
| rep3    | 2-of-3 | gf16-short-ct | lan     | 1     | 0           | 4.71 ms (4.58-4.86) | 2.59 ms (2.55-2.65) | 2.27 kB | 2      | 55   | 4.72 ms   | 2.03 ms   | 13.4 ms       | 2932            |
| rep3    | 2-of-3 | gf16-short-ct | lan     | 1     | low         | 4.71 ms (4.62-5.32) | 2.59 ms (2.55-2.67) | 2.27 kB | 2      | 55   | 4.72 ms   | 2.03 ms   | 13.3 ms       | 2932            |
| rep3    | 2-of-3 | gf16-short-ct | lan     | 1     | high        | 4.69 ms (4.57-4.89) | 2.57 ms (2.55-2.70) | 2.27 kB | 2      | 55   | 4.70 ms   | 2.02 ms   | 13.4 ms       | 2932            |
| shamir  | 3-of-5 | gf16-short-ct | lan     | 1     | 0           | 5.12 ms (4.78-5.80) | 2.63 ms (2.60-2.71) | 4.61 kB | 2      | 55   | 5.16 ms   | 2.46 ms   | 17.2 ms       | 2932            |
| shamir  | 3-of-5 | gf16-short-ct | lan     | 1     | low         | 5.02 ms (4.70-6.11) | 2.63 ms (2.59-2.75) | 4.61 kB | 2      | 55   | 5.01 ms   | 2.34 ms   | 16.8 ms       | 2932            |
| shamir  | 3-of-5 | gf16-short-ct | lan     | 1     | high        | 4.84 ms (4.34-6.44) | 2.62 ms (2.58-2.81) | 4.61 kB | 2      | 55   | 4.90 ms   | 2.16 ms   | 16.4 ms       | 2932            |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 16    | low         | 3.41 ms (2.25-4.46) | 1.19 ms (1.15-1.26) | 2.34 kB | 2      | 64   | 3.42 ms   | 2.15 ms   | 11.0 ms       | 3316            |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 1     | 0           | 53.4 ms (53.3-53.5) | 1.36 ms (1.35-1.40) | 2.34 kB | 2      | 4    | 53.4 ms   | 2.21 ms   | 87.3 ms       | 3316            |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 1     | low         | 53.3 ms (53.3-53.4) | 1.34 ms (1.32-1.36) | 2.34 kB | 2      | 4    | 53.3 ms   | 2.13 ms   | 87.3 ms       | 3316            |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 1     | high        | 53.3 ms (53.2-53.3) | 1.36 ms (1.34-1.39) | 2.34 kB | 2      | 4    | 53.3 ms   | 2.10 ms   | 85.8 ms       | 3316            |
| shamir  | 3-of-5 | gf16-fast-ct  | wan     | 1     | 0           | 53.6 ms (53.5-54.3) | 1.34 ms (1.33-1.38) | 4.74 kB | 2      | 4    | 53.7 ms   | 2.42 ms   | 91.3 ms       | 3316            |
| shamir  | 3-of-5 | gf16-fast-ct  | wan     | 1     | low         | 53.5 ms (53.4-53.5) | 1.35 ms (1.33-1.37) | 4.74 kB | 2      | 4    | 53.5 ms   | 2.32 ms   | 88.9 ms       | 3316            |
| shamir  | 3-of-5 | gf16-fast-ct  | wan     | 1     | high        | 53.6 ms (53.3-54.4) | 1.34 ms (1.32-1.36) | 4.74 kB | 2      | 4    | 53.7 ms   | 2.40 ms   | 91.0 ms       | 3316            |
| rep3    | 2-of-3 | gf16-short-ct | wan     | 1     | 0           | 54.8 ms (53.7-54.9) | 2.86 ms (2.81-2.88) | 2.27 kB | 2      | 4    | 54.6 ms   | 2.14 ms   | 87.7 ms       | 2932            |
| rep3    | 2-of-3 | gf16-short-ct | wan     | 1     | low         | 54.8 ms (54.6-55.5) | 2.86 ms (2.84-2.87) | 2.27 kB | 2      | 4    | 54.9 ms   | 2.11 ms   | 88.9 ms       | 2932            |
| rep3    | 2-of-3 | gf16-short-ct | wan     | 1     | high        | 54.7 ms (53.7-54.9) | 2.83 ms (2.81-2.83) | 2.27 kB | 2      | 4    | 54.5 ms   | 2.03 ms   | 87.6 ms       | 2932            |
| shamir  | 3-of-5 | gf16-short-ct | wan     | 1     | 0           | 55.1 ms (55.0-56.0) | 2.86 ms (2.85-2.87) | 4.61 kB | 2      | 4    | 55.3 ms   | 2.43 ms   | 93.0 ms       | 2932            |
| shamir  | 3-of-5 | gf16-short-ct | wan     | 1     | low         | 55.4 ms (54.9-56.0) | 2.83 ms (2.81-2.86) | 4.61 kB | 2      | 4    | 55.4 ms   | 2.76 ms   | 91.3 ms       | 2932            |
| shamir  | 3-of-5 | gf16-short-ct | wan     | 1     | high        | 54.9 ms (54.8-55.0) | 2.84 ms (2.83-2.86) | 4.61 kB | 2      | 4    | 54.9 ms   | 2.20 ms   | 92.0 ms       | 2932            |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 16    | low         | 53.4 ms (52.2-54.5) | 1.35 ms (1.31-1.44) | 2.34 kB | 2      | 64   | 53.4 ms   | 2.18 ms   | 87.5 ms       | 3316            |

## Key generation

| backend | t-of-n | set           | network | batch | round price | wall                | CPU                 | sent    | rounds | runs |
| ------- | ------ | ------------- | ------- | ----- | ----------- | ------------------- | ------------------- | ------- | ------ | ---- |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 1     | 0           | 7.56 ms (7.04-7.62) | 2.07 ms (2.04-2.11) | 17.7 kB | 19     | 5    |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 1     | low         | 7.57 ms (6.97-8.50) | 2.07 ms (2.04-2.09) | 17.7 kB | 19     | 5    |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 1     | high        | 7.73 ms (7.52-7.84) | 2.09 ms (2.04-2.14) | 17.7 kB | 19     | 5    |
| shamir  | 3-of-5 | gf16-fast-ct  | lan     | 1     | 0           | 10.6 ms (10.4-11.6) | 4.25 ms (4.22-4.28) | 67.4 kB | 30     | 5    |
| shamir  | 3-of-5 | gf16-fast-ct  | lan     | 1     | low         | 10.5 ms (10.3-10.6) | 4.23 ms (4.20-4.27) | 67.4 kB | 30     | 5    |
| shamir  | 3-of-5 | gf16-fast-ct  | lan     | 1     | high        | 10.5 ms (10.4-10.6) | 4.23 ms (4.21-4.27) | 67.4 kB | 30     | 5    |
| rep3    | 2-of-3 | gf16-short-ct | lan     | 1     | 0           | 7.47 ms (6.73-7.53) | 1.91 ms (1.86-1.92) | 17.7 kB | 19     | 5    |
| rep3    | 2-of-3 | gf16-short-ct | lan     | 1     | low         | 7.54 ms (6.81-7.60) | 1.91 ms (1.87-1.97) | 17.7 kB | 19     | 5    |
| rep3    | 2-of-3 | gf16-short-ct | lan     | 1     | high        | 7.38 ms (6.79-7.61) | 1.91 ms (1.89-1.93) | 17.7 kB | 19     | 5    |
| shamir  | 3-of-5 | gf16-short-ct | lan     | 1     | 0           | 10.2 ms (10.0-10.3) | 4.07 ms (4.03-4.11) | 67.4 kB | 30     | 5    |
| shamir  | 3-of-5 | gf16-short-ct | lan     | 1     | low         | 10.4 ms (9.27-10.6) | 4.07 ms (4.02-4.13) | 67.4 kB | 30     | 5    |
| shamir  | 3-of-5 | gf16-short-ct | lan     | 1     | high        | 10.2 ms (10.0-10.4) | 4.06 ms (4.01-4.08) | 67.4 kB | 30     | 5    |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 16    | low         | 7.78 ms             | 2.10 ms             | 17.7 kB | 19     | 1    |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 1     | 0           | 480 ms              | 2.72 ms             | 17.7 kB | 19     | 1    |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 1     | low         | 480 ms              | 2.82 ms             | 17.7 kB | 19     | 1    |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 1     | high        | 480 ms              | 2.76 ms             | 17.7 kB | 19     | 1    |
| shamir  | 3-of-5 | gf16-fast-ct  | wan     | 1     | 0           | 757 ms              | 5.41 ms             | 67.4 kB | 30     | 1    |
| shamir  | 3-of-5 | gf16-fast-ct  | wan     | 1     | low         | 757 ms              | 5.46 ms             | 67.4 kB | 30     | 1    |
| shamir  | 3-of-5 | gf16-fast-ct  | wan     | 1     | high        | 757 ms              | 5.38 ms             | 67.4 kB | 30     | 1    |
| rep3    | 2-of-3 | gf16-short-ct | wan     | 1     | 0           | 480 ms              | 2.67 ms             | 17.7 kB | 19     | 1    |
| rep3    | 2-of-3 | gf16-short-ct | wan     | 1     | low         | 480 ms              | 2.63 ms             | 17.7 kB | 19     | 1    |
| rep3    | 2-of-3 | gf16-short-ct | wan     | 1     | high        | 479 ms              | 2.60 ms             | 17.7 kB | 19     | 1    |
| shamir  | 3-of-5 | gf16-short-ct | wan     | 1     | 0           | 757 ms              | 5.16 ms             | 67.4 kB | 30     | 1    |
| shamir  | 3-of-5 | gf16-short-ct | wan     | 1     | low         | 757 ms              | 5.17 ms             | 67.4 kB | 30     | 1    |
| shamir  | 3-of-5 | gf16-short-ct | wan     | 1     | high        | 757 ms              | 5.14 ms             | 67.4 kB | 30     | 1    |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 16    | low         | 480 ms              | 2.76 ms             | 17.7 kB | 19     | 1    |

## Setup of a presigning session

| backend | t-of-n | set           | network | batch | round price | channels (not in its total) | backend (in its total) |
| ------- | ------ | ------------- | ------- | ----- | ----------- | --------------------------- | ---------------------- |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 1     | 0           | not emulated                | 0.22 ms                |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 1     | low         | not emulated                | 0.22 ms                |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 1     | high        | not emulated                | 0.22 ms                |
| shamir  | 3-of-5 | gf16-fast-ct  | lan     | 1     | 0           | not emulated                | 0.38 ms                |
| shamir  | 3-of-5 | gf16-fast-ct  | lan     | 1     | low         | not emulated                | 0.38 ms                |
| shamir  | 3-of-5 | gf16-fast-ct  | lan     | 1     | high        | not emulated                | 0.38 ms                |
| rep3    | 2-of-3 | gf16-short-ct | lan     | 1     | 0           | not emulated                | 0.22 ms                |
| rep3    | 2-of-3 | gf16-short-ct | lan     | 1     | low         | not emulated                | 0.22 ms                |
| rep3    | 2-of-3 | gf16-short-ct | lan     | 1     | high        | not emulated                | 0.22 ms                |
| shamir  | 3-of-5 | gf16-short-ct | lan     | 1     | 0           | not emulated                | 0.38 ms                |
| shamir  | 3-of-5 | gf16-short-ct | lan     | 1     | low         | not emulated                | 0.39 ms                |
| shamir  | 3-of-5 | gf16-short-ct | lan     | 1     | high        | not emulated                | 0.38 ms                |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 16    | low         | not emulated                | 0.22 ms                |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 1     | 0           | not emulated                | 25.4 ms                |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 1     | low         | not emulated                | 25.3 ms                |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 1     | high        | not emulated                | 25.5 ms                |
| shamir  | 3-of-5 | gf16-fast-ct  | wan     | 1     | 0           | not emulated                | 25.7 ms                |
| shamir  | 3-of-5 | gf16-fast-ct  | wan     | 1     | low         | not emulated                | 25.5 ms                |
| shamir  | 3-of-5 | gf16-fast-ct  | wan     | 1     | high        | not emulated                | 25.5 ms                |
| rep3    | 2-of-3 | gf16-short-ct | wan     | 1     | 0           | not emulated                | 25.4 ms                |
| rep3    | 2-of-3 | gf16-short-ct | wan     | 1     | low         | not emulated                | 25.4 ms                |
| rep3    | 2-of-3 | gf16-short-ct | wan     | 1     | high        | not emulated                | 25.5 ms                |
| shamir  | 3-of-5 | gf16-short-ct | wan     | 1     | 0           | not emulated                | 25.7 ms                |
| shamir  | 3-of-5 | gf16-short-ct | wan     | 1     | low         | not emulated                | 25.5 ms                |
| shamir  | 3-of-5 | gf16-short-ct | wan     | 1     | high        | not emulated                | 25.5 ms                |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 16    | low         | not emulated                | 25.4 ms                |

## Checks on the measurements

| backend | t-of-n | set           | network | batch | round price | binary   | cores per party | verified (by Python) | kernel/metered bytes | kernel/metered CPU | other busy cores | stolen cores |
| ------- | ------ | ------------- | ------- | ----- | ----------- | -------- | --------------- | -------------------- | -------------------- | ------------------ | ---------------- | ------------ |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 1     | 0           | 366f5d3f | 1               | 55 (0)               | unknown              | 1.03               | 0.1              | 0.00         |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 1     | low         | 366f5d3f | 1               | 55 (0)               | unknown              | 1.03               | 0.5              | 0.00         |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 1     | high        | 366f5d3f | 1               | 55 (0)               | unknown              | 1.02               | 0.1              | 0.00         |
| shamir  | 3-of-5 | gf16-fast-ct  | lan     | 1     | 0           | 366f5d3f | 1               | 55 (0)               | unknown              | 1.03               | 0.1              | 0.00         |
| shamir  | 3-of-5 | gf16-fast-ct  | lan     | 1     | low         | 366f5d3f | 1               | 55 (0)               | unknown              | 1.02               | 0.1              | 0.00         |
| shamir  | 3-of-5 | gf16-fast-ct  | lan     | 1     | high        | 366f5d3f | 1               | 55 (0)               | unknown              | 1.02               | 0.2              | 0.00         |
| rep3    | 2-of-3 | gf16-short-ct | lan     | 1     | 0           | 366f5d3f | 1               | 55 (0)               | unknown              | 1.02               | 0.1              | 0.00         |
| rep3    | 2-of-3 | gf16-short-ct | lan     | 1     | low         | 366f5d3f | 1               | 55 (0)               | unknown              | 1.02               | 0.1              | 0.00         |
| rep3    | 2-of-3 | gf16-short-ct | lan     | 1     | high        | 366f5d3f | 1               | 55 (0)               | unknown              | 1.02               | 0.1              | 0.00         |
| shamir  | 3-of-5 | gf16-short-ct | lan     | 1     | 0           | 366f5d3f | 1               | 55 (0)               | unknown              | 1.01               | 0.2              | 0.00         |
| shamir  | 3-of-5 | gf16-short-ct | lan     | 1     | low         | 366f5d3f | 1               | 55 (0)               | unknown              | 1.01               | 0.1              | 0.00         |
| shamir  | 3-of-5 | gf16-short-ct | lan     | 1     | high        | 366f5d3f | 1               | 55 (0)               | unknown              | 1.01               | 0.2              | 0.00         |
| rep3    | 2-of-3 | gf16-fast-ct  | lan     | 16    | low         | 366f5d3f | 1               | 64 (0)               | unknown              | 1.03               | 0.1              | 0.00         |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 1     | 0           | 366f5d3f | 1               | 4 (0)                | unknown              | 1.05               | 0.1              | 0.00         |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 1     | low         | 366f5d3f | 1               | 4 (0)                | unknown              | 1.05               | 0.1              | 0.00         |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 1     | high        | 366f5d3f | 1               | 4 (0)                | unknown              | 1.06               | 0.4              | 0.00         |
| shamir  | 3-of-5 | gf16-fast-ct  | wan     | 1     | 0           | 366f5d3f | 1               | 4 (0)                | unknown              | 1.05               | 0.1              | 0.00         |
| shamir  | 3-of-5 | gf16-fast-ct  | wan     | 1     | low         | 366f5d3f | 1               | 4 (0)                | unknown              | 1.06               | 0.1              | 0.00         |
| shamir  | 3-of-5 | gf16-fast-ct  | wan     | 1     | high        | 366f5d3f | 1               | 4 (0)                | unknown              | 1.05               | 0.1              | 0.00         |
| rep3    | 2-of-3 | gf16-short-ct | wan     | 1     | 0           | 366f5d3f | 1               | 4 (0)                | unknown              | 1.04               | 0.1              | 0.00         |
| rep3    | 2-of-3 | gf16-short-ct | wan     | 1     | low         | 366f5d3f | 1               | 4 (0)                | unknown              | 1.04               | 0.1              | 0.00         |
| rep3    | 2-of-3 | gf16-short-ct | wan     | 1     | high        | 366f5d3f | 1               | 4 (0)                | unknown              | 1.04               | 0.1              | 0.00         |
| shamir  | 3-of-5 | gf16-short-ct | wan     | 1     | 0           | 366f5d3f | 1               | 4 (0)                | unknown              | 1.02               | 0.1              | 0.00         |
| shamir  | 3-of-5 | gf16-short-ct | wan     | 1     | low         | 366f5d3f | 1               | 4 (0)                | unknown              | 1.02               | 0.1              | 0.00         |
| shamir  | 3-of-5 | gf16-short-ct | wan     | 1     | high        | 366f5d3f | 1               | 4 (0)                | unknown              | 1.02               | 0.2              | 0.00         |
| rep3    | 2-of-3 | gf16-fast-ct  | wan     | 16    | low         | 366f5d3f | 1               | 64 (0)               | unknown              | 1.03               | 0.1              | 0.00         |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, gf16-fast-ct, two-round, lan, 1, 0

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 0.16 ms | 0.04 ms | 0.11 kB | 1      |
| agree     | evaluate | 0.25 ms | 0.07 ms | 0.22 kB | 2      |
| inputs    | evaluate | 0.26 ms | 0.08 ms | 2.69 kB | 2      |
| inputs    | check    | 0.12 ms | 0.03 ms | 0.05 kB | 1      |
| key-check | evaluate | 0.23 ms | 0.05 ms | 0.29 kB | 2      |
| tree      | evaluate | 34.2 ms | 8.08 ms | 1.56 MB | 280    |
| leaves    | evaluate | 14.3 ms | 9.79 ms | 6.94 MB | 40     |
| equations | evaluate | 3.80 ms | 3.72 ms | 105 kB  | 1      |
| open      | evaluate | 0.47 ms | 0.31 ms | 140 kB  | 2      |
| open      | check    | 14.3 ms | 13.3 ms | 31.1 kB | 10     |
| respond   | evaluate | 0.51 ms | 0.25 ms | 0.85 kB | 3      |
| outputs   | evaluate | 0.15 ms | 0.07 ms | 4.88 kB | 1      |
| store     | evaluate | 2.48 ms | 0.29 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, gf16-fast-ct, two-round, lan, 1, low

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 0.16 ms | 0.04 ms | 0.11 kB | 1      |
| agree     | evaluate | 0.25 ms | 0.07 ms | 0.22 kB | 2      |
| inputs    | evaluate | 0.26 ms | 0.08 ms | 2.69 kB | 2      |
| inputs    | check    | 0.12 ms | 0.03 ms | 0.05 kB | 1      |
| key-check | evaluate | 0.23 ms | 0.05 ms | 0.29 kB | 2      |
| tree      | evaluate | 18.0 ms | 11.1 ms | 3.29 MB | 72     |
| leaves    | evaluate | 14.2 ms | 9.70 ms | 6.94 MB | 40     |
| equations | evaluate | 3.80 ms | 3.72 ms | 105 kB  | 1      |
| open      | evaluate | 0.45 ms | 0.28 ms | 140 kB  | 2      |
| open      | check    | 17.4 ms | 16.4 ms | 36.5 kB | 10     |
| respond   | evaluate | 0.52 ms | 0.26 ms | 0.85 kB | 3      |
| outputs   | evaluate | 0.15 ms | 0.07 ms | 4.88 kB | 1      |
| store     | evaluate | 2.49 ms | 0.29 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, gf16-fast-ct, two-round, lan, 1, high

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 0.16 ms | 0.04 ms | 0.11 kB | 1      |
| agree     | evaluate | 0.25 ms | 0.07 ms | 0.22 kB | 2      |
| inputs    | evaluate | 0.26 ms | 0.08 ms | 2.69 kB | 2      |
| inputs    | check    | 0.12 ms | 0.03 ms | 0.05 kB | 1      |
| key-check | evaluate | 0.23 ms | 0.05 ms | 0.29 kB | 2      |
| tree      | evaluate | 17.1 ms | 10.8 ms | 2.21 MB | 60     |
| leaves    | evaluate | 64.1 ms | 62.1 ms | 17.2 MB | 13     |
| equations | evaluate | 3.95 ms | 3.77 ms | 105 kB  | 1      |
| open      | evaluate | 0.45 ms | 0.29 ms | 140 kB  | 2      |
| open      | check    | 34.5 ms | 33.2 ms | 64.1 kB | 10     |
| respond   | evaluate | 0.53 ms | 0.26 ms | 0.85 kB | 3      |
| outputs   | evaluate | 0.16 ms | 0.07 ms | 4.88 kB | 1      |
| store     | evaluate | 2.52 ms | 0.30 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, gf16-fast-ct, two-round, lan, 1, 0

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 0.30 ms | 0.22 ms | 1.12 kB | 1      |
| agree     | evaluate | 0.28 ms | 0.12 ms | 0.45 kB | 2      |
| inputs    | evaluate | 0.31 ms | 0.15 ms | 16.2 kB | 2      |
| inputs    | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs    | check    | 0.41 ms | 0.18 ms | 1.38 kB | 3      |
| key-check | evaluate | 0.21 ms | 0.08 ms | 1.19 kB | 1      |
| tree      | evaluate | 41.9 ms | 15.2 ms | 3.41 MB | 290    |
| tree      | masks    | 1.98 ms | 1.97 ms | 0.00 kB | 0      |
| leaves    | evaluate | 28.8 ms | 22.1 ms | 8.35 MB | 79     |
| leaves    | masks    | 7.97 ms | 7.97 ms | 0.00 kB | 0      |
| equations | evaluate | 5.88 ms | 5.65 ms | 125 kB  | 2      |
| equations | masks    | 0.12 ms | 0.12 ms | 0.00 kB | 0      |
| open      | evaluate | 0.84 ms | 0.70 ms | 559 kB  | 2      |
| open      | check    | 52.0 ms | 50.0 ms | 94.9 kB | 14     |
| open      | masks    | 0.07 ms | 0.07 ms | 0.00 kB | 0      |
| respond   | evaluate | 0.73 ms | 0.36 ms | 2.75 kB | 3      |
| respond   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs   | evaluate | 0.23 ms | 0.15 ms | 30.0 kB | 1      |
| outputs   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store     | evaluate | 2.69 ms | 0.30 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, gf16-fast-ct, two-round, lan, 1, low

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 0.31 ms | 0.22 ms | 1.12 kB | 1      |
| agree     | evaluate | 0.28 ms | 0.12 ms | 0.45 kB | 2      |
| inputs    | evaluate | 0.31 ms | 0.15 ms | 16.2 kB | 2      |
| inputs    | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs    | check    | 0.42 ms | 0.18 ms | 1.38 kB | 3      |
| key-check | evaluate | 0.21 ms | 0.08 ms | 1.19 kB | 1      |
| tree      | evaluate | 35.8 ms | 29.2 ms | 5.05 MB | 75     |
| tree      | masks    | 3.54 ms | 3.53 ms | 0.00 kB | 0      |
| leaves    | evaluate | 28.8 ms | 22.1 ms | 8.35 MB | 79     |
| leaves    | masks    | 7.99 ms | 7.98 ms | 0.00 kB | 0      |
| equations | evaluate | 5.97 ms | 5.69 ms | 125 kB  | 2      |
| equations | masks    | 0.12 ms | 0.12 ms | 0.00 kB | 0      |
| open      | evaluate | 0.86 ms | 0.72 ms | 559 kB  | 2      |
| open      | check    | 61.8 ms | 59.8 ms | 111 kB  | 14     |
| open      | masks    | 0.07 ms | 0.07 ms | 0.00 kB | 0      |
| respond   | evaluate | 0.73 ms | 0.36 ms | 2.75 kB | 3      |
| respond   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs   | evaluate | 0.22 ms | 0.15 ms | 30.0 kB | 1      |
| outputs   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store     | evaluate | 2.72 ms | 0.30 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, gf16-fast-ct, two-round, lan, 1, high

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 0.31 ms | 0.22 ms | 1.12 kB | 1      |
| agree     | evaluate | 0.28 ms | 0.12 ms | 0.45 kB | 2      |
| inputs    | evaluate | 0.31 ms | 0.16 ms | 16.2 kB | 2      |
| inputs    | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs    | check    | 0.42 ms | 0.18 ms | 1.38 kB | 3      |
| key-check | evaluate | 0.21 ms | 0.08 ms | 1.19 kB | 1      |
| tree      | evaluate | 24.5 ms | 18.8 ms | 4.42 MB | 60     |
| tree      | masks    | 2.40 ms | 2.40 ms | 0.00 kB | 0      |
| leaves    | evaluate | 176 ms  | 172 ms  | 25.6 MB | 17     |
| leaves    | masks    | 19.1 ms | 19.1 ms | 0.00 kB | 0      |
| leaves    | check    | 92.4 ms | 87.8 ms | 153 kB  | 14     |
| equations | evaluate | 6.38 ms | 5.85 ms | 125 kB  | 2      |
| equations | masks    | 0.12 ms | 0.12 ms | 0.00 kB | 0      |
| open      | evaluate | 0.85 ms | 0.71 ms | 559 kB  | 2      |
| open      | check    | 30.6 ms | 29.0 ms | 92.2 kB | 14     |
| open      | masks    | 0.04 ms | 0.04 ms | 0.00 kB | 0      |
| respond   | evaluate | 0.76 ms | 0.37 ms | 2.75 kB | 3      |
| respond   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs   | evaluate | 0.23 ms | 0.15 ms | 30.0 kB | 1      |
| outputs   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store     | evaluate | 2.67 ms | 0.32 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, gf16-short-ct, two-round, lan, 1, 0

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 0.16 ms | 0.04 ms | 0.11 kB | 1      |
| agree     | evaluate | 0.25 ms | 0.07 ms | 0.22 kB | 2      |
| inputs    | evaluate | 0.26 ms | 0.08 ms | 2.63 kB | 2      |
| inputs    | check    | 0.12 ms | 0.03 ms | 0.05 kB | 1      |
| key-check | evaluate | 0.23 ms | 0.05 ms | 0.29 kB | 2      |
| tree      | evaluate | 58.1 ms | 19.2 ms | 8.85 MB | 400    |
| leaves    | evaluate | 68.5 ms | 61.1 ms | 39.2 MB | 40     |
| equations | evaluate | 3.77 ms | 3.74 ms | 123 kB  | 1      |
| open      | evaluate | 1.53 ms | 1.44 ms | 787 kB  | 2      |
| open      | check    | 73.9 ms | 72.4 ms | 32.9 kB | 12     |
| respond   | evaluate | 0.94 ms | 0.64 ms | 0.69 kB | 3      |
| outputs   | evaluate | 0.16 ms | 0.07 ms | 4.75 kB | 1      |
| store     | evaluate | 2.68 ms | 0.37 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, gf16-short-ct, two-round, lan, 1, low

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 0.16 ms | 0.04 ms | 0.11 kB | 1      |
| agree     | evaluate | 0.25 ms | 0.07 ms | 0.22 kB | 2      |
| inputs    | evaluate | 0.26 ms | 0.08 ms | 2.63 kB | 2      |
| inputs    | check    | 0.12 ms | 0.03 ms | 0.05 kB | 1      |
| key-check | evaluate | 0.23 ms | 0.05 ms | 0.29 kB | 2      |
| tree      | evaluate | 40.0 ms | 20.0 ms | 10.1 MB | 192    |
| leaves    | evaluate | 66.9 ms | 61.3 ms | 39.2 MB | 40     |
| equations | evaluate | 3.59 ms | 3.56 ms | 123 kB  | 1      |
| open      | evaluate | 1.55 ms | 1.44 ms | 787 kB  | 2      |
| open      | check    | 76.6 ms | 74.8 ms | 34.6 kB | 12     |
| respond   | evaluate | 0.94 ms | 0.65 ms | 0.69 kB | 3      |
| outputs   | evaluate | 0.16 ms | 0.07 ms | 4.75 kB | 1      |
| store     | evaluate | 2.64 ms | 0.38 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, gf16-short-ct, two-round, lan, 1, high

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 0.16 ms | 0.04 ms | 0.11 kB | 1      |
| agree     | evaluate | 0.25 ms | 0.07 ms | 0.22 kB | 2      |
| inputs    | evaluate | 0.26 ms | 0.08 ms | 2.63 kB | 2      |
| inputs    | check    | 0.12 ms | 0.03 ms | 0.05 kB | 1      |
| key-check | evaluate | 0.23 ms | 0.05 ms | 0.29 kB | 2      |
| tree      | evaluate | 82.1 ms | 71.2 ms | 19.7 MB | 93     |
| leaves    | evaluate | 66.9 ms | 61.0 ms | 39.2 MB | 40     |
| equations | evaluate | 3.64 ms | 3.59 ms | 123 kB  | 1      |
| open      | evaluate | 1.56 ms | 1.43 ms | 787 kB  | 2      |
| open      | check    | 93.4 ms | 91.5 ms | 48.6 kB | 12     |
| respond   | evaluate | 0.94 ms | 0.65 ms | 0.69 kB | 3      |
| outputs   | evaluate | 0.16 ms | 0.07 ms | 4.75 kB | 1      |
| store     | evaluate | 2.59 ms | 0.39 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, gf16-short-ct, two-round, lan, 1, 0

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 0.31 ms | 0.22 ms | 1.12 kB | 1      |
| agree     | evaluate | 0.28 ms | 0.12 ms | 0.45 kB | 2      |
| inputs    | evaluate | 0.31 ms | 0.15 ms | 15.9 kB | 2      |
| inputs    | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs    | check    | 0.41 ms | 0.18 ms | 1.38 kB | 3      |
| key-check | evaluate | 0.21 ms | 0.08 ms | 1.19 kB | 1      |
| tree      | evaluate | 82.6 ms | 38.1 ms | 13.0 MB | 481    |
| tree      | masks    | 9.85 ms | 9.82 ms | 0.00 kB | 0      |
| leaves    | evaluate | 197 ms  | 189 ms  | 47.0 MB | 80     |
| leaves    | masks    | 51.0 ms | 51.0 ms | 0.00 kB | 0      |
| leaves    | check    | 201 ms  | 195 ms  | 263 kB  | 28     |
| equations | evaluate | 6.16 ms | 5.59 ms | 148 kB  | 2      |
| equations | masks    | 0.14 ms | 0.14 ms | 0.00 kB | 0      |
| open      | evaluate | 6.28 ms | 5.98 ms | 3.15 MB | 2      |
| open      | check    | 78.2 ms | 75.7 ms | 115 kB  | 14     |
| open      | masks    | 0.03 ms | 0.03 ms | 0.00 kB | 0      |
| respond   | evaluate | 1.57 ms | 0.90 ms | 2.08 kB | 3      |
| respond   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs   | evaluate | 0.23 ms | 0.15 ms | 29.3 kB | 1      |
| outputs   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store     | evaluate | 2.94 ms | 0.56 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, gf16-short-ct, two-round, lan, 1, low

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 0.31 ms | 0.22 ms | 1.12 kB | 1      |
| agree     | evaluate | 0.28 ms | 0.12 ms | 0.45 kB | 2      |
| inputs    | evaluate | 0.31 ms | 0.16 ms | 15.9 kB | 2      |
| inputs    | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs    | check    | 0.41 ms | 0.17 ms | 1.38 kB | 3      |
| key-check | evaluate | 0.21 ms | 0.08 ms | 1.19 kB | 1      |
| tree      | evaluate | 69.7 ms | 44.7 ms | 13.9 MB | 275    |
| tree      | masks    | 10.8 ms | 10.7 ms | 0.00 kB | 0      |
| leaves    | evaluate | 196 ms  | 189 ms  | 47.0 MB | 80     |
| leaves    | masks    | 50.9 ms | 50.9 ms | 0.00 kB | 0      |
| leaves    | check    | 282 ms  | 274 ms  | 389 kB  | 42     |
| equations | evaluate | 6.04 ms | 5.60 ms | 148 kB  | 2      |
| equations | masks    | 0.13 ms | 0.13 ms | 0.00 kB | 0      |
| open      | evaluate | 6.15 ms | 5.85 ms | 3.15 MB | 2      |
| open      | check    | 3.09 ms | 2.27 ms | 72.5 kB | 10     |
| open      | masks    | 0.03 ms | 0.03 ms | 0.00 kB | 0      |
| respond   | evaluate | 1.60 ms | 0.93 ms | 2.08 kB | 3      |
| respond   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs   | evaluate | 0.23 ms | 0.15 ms | 29.3 kB | 1      |
| outputs   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store     | evaluate | 2.89 ms | 0.55 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, gf16-short-ct, two-round, lan, 1, high

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 0.31 ms | 0.22 ms | 1.12 kB | 1      |
| agree     | evaluate | 0.28 ms | 0.12 ms | 0.45 kB | 2      |
| inputs    | evaluate | 0.31 ms | 0.16 ms | 15.9 kB | 2      |
| inputs    | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs    | check    | 0.42 ms | 0.18 ms | 1.38 kB | 3      |
| key-check | evaluate | 0.21 ms | 0.08 ms | 1.19 kB | 1      |
| tree      | evaluate | 202 ms  | 190 ms  | 30.4 MB | 97     |
| tree      | masks    | 22.1 ms | 22.1 ms | 0.00 kB | 0      |
| tree      | check    | 94.0 ms | 89.3 ms | 154 kB  | 14     |
| leaves    | evaluate | 197 ms  | 190 ms  | 47.0 MB | 80     |
| leaves    | masks    | 51.0 ms | 50.9 ms | 0.00 kB | 0      |
| leaves    | check    | 201 ms  | 196 ms  | 279 kB  | 28     |
| equations | evaluate | 6.09 ms | 5.61 ms | 148 kB  | 2      |
| equations | masks    | 0.14 ms | 0.14 ms | 0.00 kB | 0      |
| open      | evaluate | 6.34 ms | 6.05 ms | 3.15 MB | 2      |
| open      | check    | 53.3 ms | 51.4 ms | 97.0 kB | 14     |
| open      | masks    | 0.04 ms | 0.04 ms | 0.00 kB | 0      |
| respond   | evaluate | 1.52 ms | 0.89 ms | 2.08 kB | 3      |
| respond   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs   | evaluate | 0.23 ms | 0.16 ms | 29.3 kB | 1      |
| outputs   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store     | evaluate | 2.94 ms | 0.55 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, gf16-fast-ct, two-round, lan, 16, low

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 0.16 ms | 0.04 ms | 0.11 kB | 1      |
| agree     | evaluate | 0.26 ms | 0.07 ms | 0.22 kB | 2      |
| inputs    | evaluate | 0.55 ms | 0.44 ms | 41.0 kB | 2      |
| inputs    | check    | 0.12 ms | 0.04 ms | 0.05 kB | 1      |
| key-check | evaluate | 0.25 ms | 0.07 ms | 3.17 kB | 2      |
| tree      | evaluate | 74.6 ms | 53.2 ms | 26.4 MB | 192    |
| leaves    | evaluate | 218 ms  | 208 ms  | 111 MB  | 40     |
| equations | evaluate | 30.6 ms | 30.0 ms | 1.67 MB | 1      |
| open      | evaluate | 4.68 ms | 4.59 ms | 2.23 MB | 2      |
| open      | check    | 210 ms  | 207 ms  | 64.8 kB | 12     |
| respond   | evaluate | 2.77 ms | 2.45 ms | 9.01 kB | 3      |
| outputs   | evaluate | 0.64 ms | 0.55 ms | 76.9 kB | 1      |
| store     | evaluate | 5.26 ms | 1.75 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, gf16-fast-ct, two-round, wan, 1, 0

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 25.1 ms | 0.07 ms | 0.11 kB | 1      |
| agree     | evaluate | 50.1 ms | 0.11 ms | 0.22 kB | 2      |
| inputs    | evaluate | 50.1 ms | 0.15 ms | 2.69 kB | 2      |
| inputs    | check    | 25.0 ms | 0.05 ms | 0.05 kB | 1      |
| key-check | evaluate | 50.1 ms | 0.10 ms | 0.29 kB | 2      |
| tree      | evaluate | 7.02 s  | 17.1 ms | 1.56 MB | 280    |
| leaves    | evaluate | 1.06 s  | 12.3 ms | 6.94 MB | 40     |
| equations | evaluate | 29.5 ms | 3.82 ms | 105 kB  | 1      |
| open      | evaluate | 51.3 ms | 0.44 ms | 140 kB  | 2      |
| open      | check    | 264 ms  | 13.7 ms | 31.1 kB | 10     |
| respond   | evaluate | 75.3 ms | 0.34 ms | 0.85 kB | 3      |
| outputs   | evaluate | 25.1 ms | 0.10 ms | 4.88 kB | 1      |
| store     | evaluate | 2.80 ms | 0.34 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, gf16-fast-ct, two-round, wan, 1, low

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 25.1 ms | 0.07 ms | 0.11 kB | 1      |
| agree     | evaluate | 50.1 ms | 0.12 ms | 0.22 kB | 2      |
| inputs    | evaluate | 50.1 ms | 0.14 ms | 2.69 kB | 2      |
| inputs    | check    | 25.0 ms | 0.06 ms | 0.05 kB | 1      |
| key-check | evaluate | 50.1 ms | 0.11 ms | 0.29 kB | 2      |
| tree      | evaluate | 1.84 s  | 14.7 ms | 3.29 MB | 72     |
| leaves    | evaluate | 1.06 s  | 11.8 ms | 6.94 MB | 40     |
| equations | evaluate | 29.4 ms | 3.72 ms | 105 kB  | 1      |
| open      | evaluate | 51.3 ms | 0.43 ms | 140 kB  | 2      |
| open      | check    | 267 ms  | 16.8 ms | 36.5 kB | 10     |
| respond   | evaluate | 75.3 ms | 0.32 ms | 0.85 kB | 3      |
| outputs   | evaluate | 25.1 ms | 0.11 ms | 4.88 kB | 1      |
| store     | evaluate | 2.58 ms | 0.35 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, gf16-fast-ct, two-round, wan, 1, high

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 25.2 ms | 0.07 ms | 0.11 kB | 1      |
| agree     | evaluate | 50.1 ms | 0.11 ms | 0.22 kB | 2      |
| inputs    | evaluate | 50.1 ms | 0.15 ms | 2.69 kB | 2      |
| inputs    | check    | 25.0 ms | 0.05 ms | 0.05 kB | 1      |
| key-check | evaluate | 50.1 ms | 0.10 ms | 0.29 kB | 2      |
| tree      | evaluate | 1.53 s  | 13.5 ms | 2.21 MB | 60     |
| leaves    | evaluate | 499 ms  | 62.9 ms | 17.2 MB | 13     |
| equations | evaluate | 29.4 ms | 3.79 ms | 105 kB  | 1      |
| open      | evaluate | 51.3 ms | 0.37 ms | 140 kB  | 2      |
| open      | check    | 285 ms  | 33.2 ms | 64.1 kB | 10     |
| respond   | evaluate | 75.3 ms | 0.35 ms | 0.85 kB | 3      |
| outputs   | evaluate | 25.1 ms | 0.12 ms | 4.88 kB | 1      |
| store     | evaluate | 2.41 ms | 0.35 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, gf16-fast-ct, two-round, wan, 1, 0

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 25.3 ms | 0.24 ms | 1.12 kB | 1      |
| agree     | evaluate | 50.1 ms | 0.16 ms | 0.45 kB | 2      |
| inputs    | evaluate | 50.2 ms | 0.22 ms | 16.2 kB | 2      |
| inputs    | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs    | check    | 75.2 ms | 0.25 ms | 1.38 kB | 3      |
| key-check | evaluate | 35.1 ms | 0.12 ms | 1.19 kB | 1      |
| tree      | evaluate | 7.30 s  | 23.0 ms | 3.41 MB | 290    |
| tree      | masks    | 2.43 ms | 2.37 ms | 0.00 kB | 0      |
| leaves    | evaluate | 2.06 s  | 21.9 ms | 8.35 MB | 79     |
| leaves    | masks    | 8.77 ms | 8.76 ms | 0.00 kB | 0      |
| equations | evaluate | 57.1 ms | 5.76 ms | 125 kB  | 2      |
| equations | masks    | 0.13 ms | 0.13 ms | 0.00 kB | 0      |
| open      | evaluate | 53.6 ms | 0.89 ms | 559 kB  | 2      |
| open      | check    | 401 ms  | 49.7 ms | 94.9 kB | 14     |
| open      | masks    | 0.07 ms | 0.07 ms | 0.00 kB | 0      |
| respond   | evaluate | 76.7 ms | 0.42 ms | 2.75 kB | 3      |
| respond   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs   | evaluate | 25.3 ms | 0.20 ms | 30.0 kB | 1      |
| outputs   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store     | evaluate | 3.12 ms | 0.35 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, gf16-fast-ct, two-round, wan, 1, low

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 25.3 ms | 0.24 ms | 1.12 kB | 1      |
| agree     | evaluate | 50.1 ms | 0.15 ms | 0.45 kB | 2      |
| inputs    | evaluate | 50.2 ms | 0.22 ms | 16.2 kB | 2      |
| inputs    | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs    | check    | 75.2 ms | 0.25 ms | 1.38 kB | 3      |
| key-check | evaluate | 35.1 ms | 0.13 ms | 1.19 kB | 1      |
| tree      | evaluate | 1.92 s  | 26.4 ms | 5.05 MB | 75     |
| tree      | masks    | 3.49 ms | 3.49 ms | 0.00 kB | 0      |
| leaves    | evaluate | 2.05 s  | 22.2 ms | 8.35 MB | 79     |
| leaves    | masks    | 8.79 ms | 8.78 ms | 0.00 kB | 0      |
| equations | evaluate | 57.1 ms | 5.75 ms | 125 kB  | 2      |
| equations | masks    | 0.12 ms | 0.12 ms | 0.00 kB | 0      |
| open      | evaluate | 53.6 ms | 0.91 ms | 559 kB  | 2      |
| open      | check    | 411 ms  | 60.0 ms | 111 kB  | 14     |
| open      | masks    | 0.08 ms | 0.08 ms | 0.00 kB | 0      |
| respond   | evaluate | 76.7 ms | 0.44 ms | 2.75 kB | 3      |
| respond   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs   | evaluate | 25.3 ms | 0.21 ms | 30.0 kB | 1      |
| outputs   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store     | evaluate | 2.97 ms | 0.33 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, gf16-fast-ct, two-round, wan, 1, high

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 25.3 ms | 0.23 ms | 1.12 kB | 1      |
| agree     | evaluate | 50.1 ms | 0.15 ms | 0.45 kB | 2      |
| inputs    | evaluate | 50.2 ms | 0.21 ms | 16.2 kB | 2      |
| inputs    | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs    | check    | 75.2 ms | 0.26 ms | 1.38 kB | 3      |
| key-check | evaluate | 35.1 ms | 0.13 ms | 1.19 kB | 1      |
| tree      | evaluate | 1.55 s  | 21.3 ms | 4.42 MB | 60     |
| tree      | masks    | 2.42 ms | 2.42 ms | 0.00 kB | 0      |
| leaves    | evaluate | 708 ms  | 131 ms  | 25.6 MB | 17     |
| leaves    | masks    | 18.9 ms | 18.9 ms | 0.00 kB | 0      |
| leaves    | check    | 451 ms  | 87.1 ms | 153 kB  | 14     |
| equations | evaluate | 60.1 ms | 5.87 ms | 125 kB  | 2      |
| equations | masks    | 0.14 ms | 0.14 ms | 0.00 kB | 0      |
| open      | evaluate | 53.5 ms | 0.85 ms | 559 kB  | 2      |
| open      | check    | 380 ms  | 29.4 ms | 92.2 kB | 14     |
| open      | masks    | 0.04 ms | 0.04 ms | 0.00 kB | 0      |
| respond   | evaluate | 76.7 ms | 0.45 ms | 2.75 kB | 3      |
| respond   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs   | evaluate | 25.3 ms | 0.19 ms | 30.0 kB | 1      |
| outputs   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store     | evaluate | 3.09 ms | 0.35 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, gf16-short-ct, two-round, wan, 1, 0

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 25.2 ms | 0.07 ms | 0.11 kB | 1      |
| agree     | evaluate | 50.1 ms | 0.11 ms | 0.22 kB | 2      |
| inputs    | evaluate | 50.1 ms | 0.13 ms | 2.63 kB | 2      |
| inputs    | check    | 25.0 ms | 0.05 ms | 0.05 kB | 1      |
| key-check | evaluate | 50.1 ms | 0.11 ms | 0.29 kB | 2      |
| tree      | evaluate | 10.1 s  | 32.6 ms | 8.85 MB | 400    |
| leaves    | evaluate | 1.34 s  | 62.9 ms | 39.2 MB | 40     |
| equations | evaluate | 29.2 ms | 3.55 ms | 123 kB  | 1      |
| open      | evaluate | 57.1 ms | 1.69 ms | 787 kB  | 2      |
| open      | check    | 373 ms  | 72.2 ms | 32.9 kB | 12     |
| respond   | evaluate | 75.7 ms | 0.72 ms | 0.69 kB | 3      |
| outputs   | evaluate | 25.1 ms | 0.11 ms | 4.75 kB | 1      |
| store     | evaluate | 2.52 ms | 0.55 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, gf16-short-ct, two-round, wan, 1, low

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 25.1 ms | 0.06 ms | 0.11 kB | 1      |
| agree     | evaluate | 50.1 ms | 0.11 ms | 0.22 kB | 2      |
| inputs    | evaluate | 50.1 ms | 0.14 ms | 2.63 kB | 2      |
| inputs    | check    | 25.0 ms | 0.05 ms | 0.05 kB | 1      |
| key-check | evaluate | 50.1 ms | 0.11 ms | 0.29 kB | 2      |
| tree      | evaluate | 4.90 s  | 28.0 ms | 10.1 MB | 192    |
| leaves    | evaluate | 1.34 s  | 62.8 ms | 39.2 MB | 40     |
| equations | evaluate | 29.2 ms | 3.56 ms | 123 kB  | 1      |
| open      | evaluate | 57.1 ms | 1.68 ms | 787 kB  | 2      |
| open      | check    | 377 ms  | 75.3 ms | 34.6 kB | 12     |
| respond   | evaluate | 75.7 ms | 0.74 ms | 0.69 kB | 3      |
| outputs   | evaluate | 25.1 ms | 0.10 ms | 4.75 kB | 1      |
| store     | evaluate | 2.66 ms | 0.46 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, gf16-short-ct, two-round, wan, 1, high

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 25.2 ms | 0.07 ms | 0.11 kB | 1      |
| agree     | evaluate | 50.1 ms | 0.11 ms | 0.22 kB | 2      |
| inputs    | evaluate | 50.1 ms | 0.13 ms | 2.63 kB | 2      |
| inputs    | check    | 25.0 ms | 0.05 ms | 0.05 kB | 1      |
| key-check | evaluate | 50.1 ms | 0.10 ms | 0.29 kB | 2      |
| tree      | evaluate | 2.53 s  | 76.4 ms | 19.7 MB | 93     |
| leaves    | evaluate | 1.34 s  | 60.5 ms | 39.2 MB | 40     |
| equations | evaluate | 29.2 ms | 3.55 ms | 123 kB  | 1      |
| open      | evaluate | 57.1 ms | 1.64 ms | 787 kB  | 2      |
| open      | check    | 394 ms  | 92.4 ms | 48.6 kB | 12     |
| respond   | evaluate | 75.7 ms | 0.74 ms | 0.69 kB | 3      |
| outputs   | evaluate | 25.1 ms | 0.11 ms | 4.75 kB | 1      |
| store     | evaluate | 2.80 ms | 0.51 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, gf16-short-ct, two-round, wan, 1, 0

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 25.3 ms | 0.24 ms | 1.12 kB | 1      |
| agree     | evaluate | 50.1 ms | 0.15 ms | 0.45 kB | 2      |
| inputs    | evaluate | 50.2 ms | 0.22 ms | 15.9 kB | 2      |
| inputs    | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs    | check    | 75.2 ms | 0.24 ms | 1.38 kB | 3      |
| key-check | evaluate | 35.1 ms | 0.12 ms | 1.19 kB | 1      |
| tree      | evaluate | 12.1 s  | 50.9 ms | 13.0 MB | 481    |
| tree      | masks    | 11.5 ms | 11.4 ms | 0.00 kB | 0      |
| leaves    | evaluate | 2.42 s  | 131 ms  | 47.0 MB | 80     |
| leaves    | masks    | 52.6 ms | 52.6 ms | 0.00 kB | 0      |
| leaves    | check    | 909 ms  | 195 ms  | 263 kB  | 28     |
| equations | evaluate | 60.1 ms | 5.48 ms | 148 kB  | 2      |
| equations | masks    | 0.15 ms | 0.15 ms | 0.00 kB | 0      |
| open      | evaluate | 70.0 ms | 4.63 ms | 3.15 MB | 2      |
| open      | check    | 427 ms  | 75.4 ms | 115 kB  | 14     |
| open      | masks    | 0.03 ms | 0.03 ms | 0.00 kB | 0      |
| respond   | evaluate | 83.7 ms | 0.97 ms | 2.08 kB | 3      |
| respond   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs   | evaluate | 25.3 ms | 0.20 ms | 29.3 kB | 1      |
| outputs   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store     | evaluate | 3.21 ms | 0.57 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, gf16-short-ct, two-round, wan, 1, low

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 25.3 ms | 0.24 ms | 1.12 kB | 1      |
| agree     | evaluate | 50.1 ms | 0.17 ms | 0.45 kB | 2      |
| inputs    | evaluate | 50.2 ms | 0.22 ms | 15.9 kB | 2      |
| inputs    | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs    | check    | 75.2 ms | 0.25 ms | 1.38 kB | 3      |
| key-check | evaluate | 35.1 ms | 0.13 ms | 1.19 kB | 1      |
| tree      | evaluate | 7.01 s  | 49.8 ms | 13.9 MB | 275    |
| tree      | masks    | 12.0 ms | 12.0 ms | 0.00 kB | 0      |
| leaves    | evaluate | 2.43 s  | 133 ms  | 47.0 MB | 80     |
| leaves    | masks    | 52.2 ms | 52.2 ms | 0.00 kB | 0      |
| leaves    | check    | 1.34 s  | 276 ms  | 389 kB  | 42     |
| equations | evaluate | 56.9 ms | 5.77 ms | 148 kB  | 2      |
| equations | masks    | 0.13 ms | 0.13 ms | 0.00 kB | 0      |
| open      | evaluate | 70.1 ms | 4.75 ms | 3.15 MB | 2      |
| open      | check    | 253 ms  | 2.84 ms | 72.5 kB | 10     |
| open      | masks    | 0.04 ms | 0.04 ms | 0.00 kB | 0      |
| respond   | evaluate | 83.9 ms | 0.99 ms | 2.08 kB | 3      |
| respond   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs   | evaluate | 25.3 ms | 0.19 ms | 29.3 kB | 1      |
| outputs   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store     | evaluate | 4.27 ms | 0.60 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, gf16-short-ct, two-round, wan, 1, high

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 25.3 ms | 0.24 ms | 1.12 kB | 1      |
| agree     | evaluate | 50.1 ms | 0.16 ms | 0.45 kB | 2      |
| inputs    | evaluate | 50.2 ms | 0.21 ms | 15.9 kB | 2      |
| inputs    | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs    | check    | 75.2 ms | 0.25 ms | 1.38 kB | 3      |
| key-check | evaluate | 35.1 ms | 0.13 ms | 1.19 kB | 1      |
| tree      | evaluate | 2.76 s  | 154 ms  | 30.4 MB | 97     |
| tree      | masks    | 22.0 ms | 22.0 ms | 0.00 kB | 0      |
| tree      | check    | 454 ms  | 89.5 ms | 154 kB  | 14     |
| leaves    | evaluate | 2.43 s  | 133 ms  | 47.0 MB | 80     |
| leaves    | masks    | 52.8 ms | 52.8 ms | 0.00 kB | 0      |
| leaves    | check    | 909 ms  | 196 ms  | 279 kB  | 28     |
| equations | evaluate | 60.2 ms | 5.54 ms | 148 kB  | 2      |
| equations | masks    | 0.16 ms | 0.16 ms | 0.00 kB | 0      |
| open      | evaluate | 70.2 ms | 4.88 ms | 3.15 MB | 2      |
| open      | check    | 402 ms  | 51.3 ms | 97.0 kB | 14     |
| open      | masks    | 0.04 ms | 0.04 ms | 0.00 kB | 0      |
| respond   | evaluate | 83.9 ms | 0.97 ms | 2.08 kB | 3      |
| respond   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs   | evaluate | 25.3 ms | 0.20 ms | 29.3 kB | 1      |
| outputs   | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store     | evaluate | 3.34 ms | 0.61 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, gf16-fast-ct, two-round, wan, 16, low

| stage     | activity | wall    | CPU     | sent    | rounds |
| --------- | -------- | ------- | ------- | ------- | ------ |
| setup     | evaluate | 25.1 ms | 0.07 ms | 0.11 kB | 1      |
| agree     | evaluate | 50.1 ms | 0.13 ms | 0.22 kB | 2      |
| inputs    | evaluate | 50.6 ms | 0.58 ms | 41.0 kB | 2      |
| inputs    | check    | 25.0 ms | 0.05 ms | 0.05 kB | 1      |
| key-check | evaluate | 50.1 ms | 0.13 ms | 3.17 kB | 2      |
| tree      | evaluate | 5.05 s  | 63.0 ms | 26.4 MB | 192    |
| leaves    | evaluate | 1.98 s  | 194 ms  | 111 MB  | 40     |
| equations | evaluate | 65.8 ms | 29.7 ms | 1.67 MB | 1      |
| open      | evaluate | 70.3 ms | 4.83 ms | 2.23 MB | 2      |
| open      | check    | 511 ms  | 206 ms  | 64.8 kB | 12     |
| respond   | evaluate | 77.7 ms | 2.62 ms | 9.01 kB | 3      |
| outputs   | evaluate | 26.1 ms | 0.63 ms | 76.9 kB | 1      |
| store     | evaluate | 4.60 ms | 1.85 ms | 0.00 kB | 0      |

