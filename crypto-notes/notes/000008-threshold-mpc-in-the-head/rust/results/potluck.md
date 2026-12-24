Median (minimum-maximum) over runs, at the party where each cost is highest. Rounds are one-way flights.

All rows: security malicious-128, set EM-128f.

## Presigning, per session

| backend | t-of-n | protocol         | network | batch | round price | wall                | CPU                 | sent    | rounds | runs | memory  | cold wall | stored per presignature | wall per presignature |
| ------- | ------ | ---------------- | ------- | ----- | ----------- | ------------------- | ------------------- | ------- | ------ | ---- | ------- | --------- | ----------------------- | --------------------- |
| rep3    | 2-of-3 | two-round        | lan     | 1     | 0           | 106 ms (105-107)    | 49.6 ms (48.9-50.3) | 10.8 MB | 573    | 50   | 32.7 MB | 114 ms    | 150 kB                  | 106 ms                |
| rep3    | 2-of-3 | two-round        | lan     | 1     | low         | 80.5 ms (79.7-82.8) | 57.8 ms (57.6-58.6) | 13.0 MB | 200    | 50   | 40.8 MB | 90.7 ms   | 150 kB                  | 80.5 ms               |
| rep3    | 2-of-3 | two-round        | lan     | 1     | high        | 150 ms (149-151)    | 132 ms (131-133)    | 23.0 MB | 144    | 50   | 92.9 MB | 173 ms    | 150 kB                  | 150 ms                |
| shamir  | 3-of-5 | two-round        | lan     | 1     | 0           | 208 ms (207-214)    | 146 ms (145-152)    | 16.3 MB | 650    | 50   | 115 MB  | 234 ms    | 225 kB                  | 208 ms                |
| shamir  | 3-of-5 | two-round        | lan     | 1     | low         | 207 ms (206-210)    | 180 ms (179-182)    | 18.5 MB | 283    | 50   | 134 MB  | 237 ms    | 225 kB                  | 207 ms                |
| shamir  | 3-of-5 | two-round        | lan     | 1     | high        | 430 ms (427-450)    | 411 ms (408-429)    | 37.7 MB | 170    | 50   | 233 MB  | 485 ms    | 225 kB                  | 430 ms                |
| rep3    | 2-of-3 | two-round        | lan     | 16    | low         | 735 ms (735-736)    | 686 ms (685-695)    | 174 MB  | 379    | 3    | 320 MB  | 804 ms    | 150 kB                  | 46.0 ms               |
| rep3    | 2-of-3 | two-round        | wan     | 1     | 0           | 14.5 s              | 69.7 ms (68.9-70.3) | 10.8 MB | 573    | 3    | 32.5 MB | 14.5 s    | 150 kB                  | 14.5 s                |
| rep3    | 2-of-3 | two-round        | wan     | 1     | low         | 5.16 s              | 68.6 ms (68.3-68.8) | 13.0 MB | 200    | 3    | 40.7 MB | 5.17 s    | 150 kB                  | 5.16 s                |
| rep3    | 2-of-3 | two-round        | wan     | 1     | high        | 3.90 s (3.89-3.90)  | 141 ms (140-142)    | 23.0 MB | 144    | 3    | 92.8 MB | 3.91 s    | 150 kB                  | 3.90 s                |
| shamir  | 3-of-5 | two-round        | wan     | 1     | 0           | 16.5 s              | 166 ms              | 16.3 MB | 650    | 3    | 114 MB  | 16.5 s    | 225 kB                  | 16.5 s                |
| shamir  | 3-of-5 | two-round        | wan     | 1     | low         | 7.38 s              | 186 ms              | 18.5 MB | 283    | 3    | 134 MB  | 7.41 s    | 225 kB                  | 7.38 s                |
| shamir  | 3-of-5 | two-round        | wan     | 1     | high        | 4.88 s              | 374 ms (372-375)    | 37.7 MB | 170    | 3    | 233 MB  | 4.94 s    | 225 kB                  | 4.88 s                |
| rep3    | 2-of-3 | two-round        | wan     | 16    | low         | 11.4 s              | 699 ms (694-700)    | 173 MB  | 379    | 3    | 320 MB  | 11.5 s    | 150 kB                  | 713 ms                |
| rep3    | 2-of-3 | two-round+sketch | lan     | 1     | low         | 80.5 ms (79.5-82.2) | 57.8 ms (57.3-58.9) | 12.8 MB | 200    | 50   | 40.3 MB | 90.7 ms   | 11.7 kB                 | 80.5 ms               |
| shamir  | 3-of-5 | two-round+sketch | lan     | 1     | low         | 205 ms (204-207)    | 178 ms (177-179)    | 17.3 MB | 283    | 50   | 133 MB  | 236 ms    | 16.6 kB                 | 205 ms                |

## Online signing

| backend | t-of-n | protocol         | network | batch | round price | wall                | CPU                 | sent    | rounds | runs | mean wall | disk wall | whole command | signature bytes |
| ------- | ------ | ---------------- | ------- | ----- | ----------- | ------------------- | ------------------- | ------- | ------ | ---- | --------- | --------- | ------------- | --------------- |
| rep3    | 2-of-3 | two-round        | lan     | 1     | 0           | 2.81 ms (2.68-4.83) | 0.67 ms (0.62-0.95) | 1.86 kB | 2      | 55   | 2.85 ms   | 2.03 ms   | 10.4 ms       | 4170            |
| rep3    | 2-of-3 | two-round        | lan     | 1     | low         | 2.81 ms (2.37-3.79) | 0.66 ms (0.61-0.87) | 1.84 kB | 2      | 55   | 2.83 ms   | 2.05 ms   | 11.5 ms       | 4170            |
| rep3    | 2-of-3 | two-round        | lan     | 1     | high        | 2.80 ms (2.06-5.82) | 0.66 ms (0.60-0.83) | 1.86 kB | 2      | 55   | 2.84 ms   | 2.04 ms   | 10.3 ms       | 4170            |
| shamir  | 3-of-5 | two-round        | lan     | 1     | 0           | 3.12 ms (2.51-3.94) | 0.69 ms (0.64-0.89) | 3.71 kB | 2      | 55   | 3.17 ms   | 2.34 ms   | 14.9 ms       | 4170            |
| shamir  | 3-of-5 | two-round        | lan     | 1     | low         | 3.03 ms (1.78-4.31) | 0.69 ms (0.64-0.90) | 3.74 kB | 2      | 55   | 3.24 ms   | 2.30 ms   | 14.9 ms       | 4170            |
| shamir  | 3-of-5 | two-round        | lan     | 1     | high        | 2.92 ms (2.77-3.86) | 0.69 ms (0.63-0.96) | 3.74 kB | 2      | 55   | 2.97 ms   | 2.17 ms   | 13.3 ms       | 4170            |
| rep3    | 2-of-3 | two-round        | lan     | 16    | low         | 2.90 ms (1.72-4.11) | 0.67 ms (0.61-0.81) | 1.84 kB | 2      | 64   | 2.91 ms   | 2.14 ms   | 11.6 ms       | 4170            |
| rep3    | 2-of-3 | two-round        | wan     | 1     | 0           | 52.7 ms (51.6-52.9) | 0.76 ms (0.72-0.83) | 1.84 kB | 2      | 4    | 52.5 ms   | 2.09 ms   | 85.5 ms       | 4170            |
| rep3    | 2-of-3 | two-round        | wan     | 1     | low         | 52.8 ms (52.7-52.8) | 0.79 ms (0.74-0.80) | 1.82 kB | 2      | 4    | 52.8 ms   | 2.14 ms   | 87.1 ms       | 4170            |
| rep3    | 2-of-3 | two-round        | wan     | 1     | high        | 52.5 ms (52.3-52.7) | 0.80 ms (0.78-0.83) | 1.86 kB | 2      | 4    | 52.5 ms   | 1.87 ms   | 86.8 ms       | 4170            |
| shamir  | 3-of-5 | two-round        | wan     | 1     | 0           | 53.9 ms (52.9-54.2) | 0.77 ms (0.76-0.78) | 3.68 kB | 2      | 4    | 53.7 ms   | 3.30 ms   | 91.6 ms       | 4170            |
| shamir  | 3-of-5 | two-round        | wan     | 1     | low         | 53.2 ms (52.7-54.0) | 0.79 ms (0.76-0.90) | 3.66 kB | 2      | 4    | 53.3 ms   | 2.58 ms   | 89.2 ms       | 4170            |
| shamir  | 3-of-5 | two-round        | wan     | 1     | high        | 52.9 ms (52.8-53.4) | 0.81 ms (0.78-0.83) | 3.73 kB | 2      | 4    | 53.0 ms   | 2.25 ms   | 88.7 ms       | 4170            |
| rep3    | 2-of-3 | two-round        | wan     | 16    | low         | 52.9 ms (52.7-55.4) | 0.80 ms (0.74-0.97) | 1.86 kB | 2      | 64   | 53.1 ms   | 2.20 ms   | 86.0 ms       | 4170            |
| rep3    | 2-of-3 | two-round+sketch | lan     | 1     | low         | 3.35 ms (3.19-3.67) | 1.18 ms (1.09-1.31) | 1.84 kB | 2      | 55   | 3.35 ms   | 2.07 ms   | 11.8 ms       | 4170            |
| shamir  | 3-of-5 | two-round+sketch | lan     | 1     | low         | 3.75 ms (3.35-4.79) | 1.20 ms (1.15-1.44) | 3.78 kB | 2      | 55   | 3.87 ms   | 2.48 ms   | 15.0 ms       | 4170            |

## Key generation

| backend | t-of-n | protocol         | network | batch | round price | wall                | CPU                 | sent    | rounds | runs |
| ------- | ------ | ---------------- | ------- | ----- | ----------- | ------------------- | ------------------- | ------- | ------ | ---- |
| rep3    | 2-of-3 | two-round        | lan     | 1     | 0           | 13.0 ms (11.9-15.3) | 2.86 ms (2.81-3.62) | 46.3 kB | 71     | 5    |
| rep3    | 2-of-3 | two-round        | lan     | 1     | low         | 13.2 ms (13.1-14.3) | 2.92 ms (2.89-3.40) | 46.3 kB | 71     | 5    |
| rep3    | 2-of-3 | two-round        | lan     | 1     | high        | 13.3 ms (13.0-14.3) | 2.89 ms (2.83-3.36) | 46.3 kB | 71     | 5    |
| shamir  | 3-of-5 | two-round        | lan     | 1     | 0           | 18.1 ms (17.9-18.2) | 6.88 ms (6.77-6.91) | 201 kB  | 88     | 5    |
| shamir  | 3-of-5 | two-round        | lan     | 1     | low         | 18.2 ms (18.0-20.3) | 6.85 ms (6.84-7.86) | 201 kB  | 88     | 5    |
| shamir  | 3-of-5 | two-round        | lan     | 1     | high        | 18.1 ms (16.8-19.9) | 6.89 ms (6.82-7.86) | 201 kB  | 88     | 5    |
| rep3    | 2-of-3 | two-round        | lan     | 16    | low         | 13.2 ms             | 2.92 ms             | 46.3 kB | 71     | 1    |
| rep3    | 2-of-3 | two-round        | wan     | 1     | 0           | 2.18 s              | 6.78 ms             | 73.7 kB | 87     | 1    |
| rep3    | 2-of-3 | two-round        | wan     | 1     | low         | 1.78 s              | 5.35 ms             | 46.3 kB | 71     | 1    |
| rep3    | 2-of-3 | two-round        | wan     | 1     | high        | 1.78 s              | 5.33 ms             | 46.3 kB | 71     | 1    |
| shamir  | 3-of-5 | two-round        | wan     | 1     | 0           | 2.21 s              | 9.95 ms             | 201 kB  | 88     | 1    |
| shamir  | 3-of-5 | two-round        | wan     | 1     | low         | 2.51 s              | 11.1 ms             | 255 kB  | 100    | 1    |
| shamir  | 3-of-5 | two-round        | wan     | 1     | high        | 2.21 s              | 9.88 ms             | 201 kB  | 88     | 1    |
| rep3    | 2-of-3 | two-round        | wan     | 16    | low         | 1.78 s              | 5.42 ms             | 46.3 kB | 71     | 1    |
| rep3    | 2-of-3 | two-round+sketch | lan     | 1     | low         | 13.2 ms (13.0-15.4) | 2.90 ms (2.82-3.66) | 46.3 kB | 71     | 5    |
| shamir  | 3-of-5 | two-round+sketch | lan     | 1     | low         | 18.0 ms (17.8-18.1) | 6.74 ms (6.67-6.81) | 201 kB  | 88     | 5    |

## Setup of a presigning session

| backend | t-of-n | protocol         | network | batch | round price | channels (not in its total) | backend (in its total) |
| ------- | ------ | ---------------- | ------- | ----- | ----------- | --------------------------- | ---------------------- |
| rep3    | 2-of-3 | two-round        | lan     | 1     | 0           | not emulated                | 0.22 ms                |
| rep3    | 2-of-3 | two-round        | lan     | 1     | low         | not emulated                | 0.22 ms                |
| rep3    | 2-of-3 | two-round        | lan     | 1     | high        | not emulated                | 0.22 ms                |
| shamir  | 3-of-5 | two-round        | lan     | 1     | 0           | not emulated                | 0.38 ms                |
| shamir  | 3-of-5 | two-round        | lan     | 1     | low         | not emulated                | 0.38 ms                |
| shamir  | 3-of-5 | two-round        | lan     | 1     | high        | not emulated                | 0.39 ms                |
| rep3    | 2-of-3 | two-round        | lan     | 16    | low         | not emulated                | 0.22 ms                |
| rep3    | 2-of-3 | two-round        | wan     | 1     | 0           | not emulated                | 25.5 ms                |
| rep3    | 2-of-3 | two-round        | wan     | 1     | low         | not emulated                | 25.5 ms                |
| rep3    | 2-of-3 | two-round        | wan     | 1     | high        | not emulated                | 25.5 ms                |
| shamir  | 3-of-5 | two-round        | wan     | 1     | 0           | not emulated                | 25.5 ms                |
| shamir  | 3-of-5 | two-round        | wan     | 1     | low         | not emulated                | 25.5 ms                |
| shamir  | 3-of-5 | two-round        | wan     | 1     | high        | not emulated                | 25.5 ms                |
| rep3    | 2-of-3 | two-round        | wan     | 16    | low         | not emulated                | 25.4 ms                |
| rep3    | 2-of-3 | two-round+sketch | lan     | 1     | low         | not emulated                | 0.22 ms                |
| shamir  | 3-of-5 | two-round+sketch | lan     | 1     | low         | not emulated                | 0.38 ms                |

## Checks on the measurements

| backend | t-of-n | protocol         | network | batch | round price | binary   | cores per party | verified (by Python) | kernel/metered bytes | kernel/metered CPU | other busy cores | stolen cores |
| ------- | ------ | ---------------- | ------- | ----- | ----------- | -------- | --------------- | -------------------- | -------------------- | ------------------ | ---------------- | ------------ |
| rep3    | 2-of-3 | two-round        | lan     | 1     | 0           | 2cf10638 | 1               | 55 (1)               | unknown              | 1.02               | 0.2              | 0.00         |
| rep3    | 2-of-3 | two-round        | lan     | 1     | low         | 2cf10638 | 1               | 55 (1)               | unknown              | 1.02               | 0.2              | 0.00         |
| rep3    | 2-of-3 | two-round        | lan     | 1     | high        | 2cf10638 | 1               | 55 (1)               | unknown              | 1.02               | 0.1              | 0.01         |
| shamir  | 3-of-5 | two-round        | lan     | 1     | 0           | 2cf10638 | 1               | 55 (1)               | unknown              | 1.02               | 0.2              | 0.00         |
| shamir  | 3-of-5 | two-round        | lan     | 1     | low         | 2cf10638 | 1               | 55 (1)               | unknown              | 1.02               | 0.2              | 0.00         |
| shamir  | 3-of-5 | two-round        | lan     | 1     | high        | 2cf10638 | 1               | 55 (1)               | unknown              | 1.02               | 0.1              | 0.00         |
| rep3    | 2-of-3 | two-round        | lan     | 16    | low         | 2cf10638 | 1               | 64 (1)               | unknown              | 1.02               | 0.1              | 0.00         |
| rep3    | 2-of-3 | two-round        | wan     | 1     | 0           | 2cf10638 | 1               | 4 (1)                | unknown              | 1.04               | 0.1              | 0.00         |
| rep3    | 2-of-3 | two-round        | wan     | 1     | low         | 2cf10638 | 1               | 4 (1)                | unknown              | 1.05               | 0.1              | 0.00         |
| rep3    | 2-of-3 | two-round        | wan     | 1     | high        | 2cf10638 | 1               | 4 (1)                | unknown              | 1.04               | 0.1              | 0.00         |
| shamir  | 3-of-5 | two-round        | wan     | 1     | 0           | 2cf10638 | 1               | 4 (1)                | unknown              | 1.05               | 0.1              | 0.00         |
| shamir  | 3-of-5 | two-round        | wan     | 1     | low         | 2cf10638 | 1               | 4 (1)                | unknown              | 1.05               | 0.1              | 0.00         |
| shamir  | 3-of-5 | two-round        | wan     | 1     | high        | 2cf10638 | 1               | 4 (1)                | unknown              | 1.04               | 0.1              | 0.00         |
| rep3    | 2-of-3 | two-round        | wan     | 16    | low         | 2cf10638 | 1               | 64 (1)               | unknown              | 1.03               | 0.2              | 0.00         |
| rep3    | 2-of-3 | two-round+sketch | lan     | 1     | low         | 2cf10638 | 1               | 55 (1)               | unknown              | 1.02               | 0.2              | 0.01         |
| shamir  | 3-of-5 | two-round+sketch | lan     | 1     | low         | 2cf10638 | 1               | 55 (1)               | unknown              | 1.02               | 0.1              | 0.00         |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, EM-128f, two-round, lan, 1, 0

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 0.16 ms | 0.04 ms | 0.11 kB | 1      |
| agree       | evaluate | 0.25 ms | 0.07 ms | 0.22 kB | 2      |
| inputs      | evaluate | 0.54 ms | 0.34 ms | 74.3 kB | 2      |
| inputs      | check    | 0.13 ms | 0.03 ms | 0.05 kB | 1      |
| outputs     | evaluate | 0.81 ms | 0.58 ms | 149 kB  | 3      |
| tree        | evaluate | 56.3 ms | 12.1 ms | 1.74 MB | 480    |
| leaves      | evaluate | 12.8 ms | 8.20 ms | 5.88 MB | 40     |
| gates       | evaluate | 7.18 ms | 4.30 ms | 2.73 MB | 24     |
| quicksilver | evaluate | 1.72 ms | 1.41 ms | 82.4 kB | 3      |
| key-check   | evaluate | 0.23 ms | 0.05 ms | 0.08 kB | 2      |
| open        | evaluate | 0.37 ms | 0.20 ms | 75.7 kB | 2      |
| open        | check    | 22.3 ms | 21.2 ms | 45.7 kB | 10     |
| respond     | evaluate | 0.59 ms | 0.32 ms | 0.43 kB | 3      |
| store       | evaluate | 2.46 ms | 0.32 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, EM-128f, two-round, lan, 1, low

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 0.16 ms | 0.04 ms | 0.11 kB | 1      |
| agree       | evaluate | 0.25 ms | 0.07 ms | 0.22 kB | 2      |
| inputs      | evaluate | 0.54 ms | 0.34 ms | 74.3 kB | 2      |
| inputs      | check    | 0.13 ms | 0.03 ms | 0.05 kB | 1      |
| outputs     | evaluate | 0.78 ms | 0.53 ms | 149 kB  | 3      |
| tree        | evaluate | 26.8 ms | 16.8 ms | 3.93 MB | 107    |
| leaves      | evaluate | 12.4 ms | 7.95 ms | 5.88 MB | 40     |
| gates       | evaluate | 7.13 ms | 4.25 ms | 2.73 MB | 24     |
| quicksilver | evaluate | 1.73 ms | 1.42 ms | 82.4 kB | 3      |
| key-check   | evaluate | 0.23 ms | 0.05 ms | 0.08 kB | 2      |
| open        | evaluate | 0.36 ms | 0.18 ms | 75.7 kB | 2      |
| open        | check    | 26.4 ms | 25.3 ms | 51.7 kB | 10     |
| respond     | evaluate | 0.59 ms | 0.32 ms | 0.43 kB | 3      |
| store       | evaluate | 2.52 ms | 0.31 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, EM-128f, two-round, lan, 1, high

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 0.16 ms | 0.04 ms | 0.11 kB | 1      |
| agree       | evaluate | 0.25 ms | 0.07 ms | 0.22 kB | 2      |
| inputs      | evaluate | 0.54 ms | 0.34 ms | 74.3 kB | 2      |
| inputs      | check    | 0.13 ms | 0.03 ms | 0.05 kB | 1      |
| outputs     | evaluate | 0.78 ms | 0.52 ms | 149 kB  | 3      |
| tree        | evaluate | 64.7 ms | 55.5 ms | 13.0 MB | 92     |
| leaves      | evaluate | 17.4 ms | 15.6 ms | 5.23 MB | 10     |
| gates       | evaluate | 12.4 ms | 10.4 ms | 4.25 MB | 13     |
| quicksilver | evaluate | 1.75 ms | 1.44 ms | 82.4 kB | 3      |
| key-check   | evaluate | 0.23 ms | 0.05 ms | 0.08 kB | 2      |
| open        | evaluate | 0.37 ms | 0.18 ms | 75.7 kB | 2      |
| open        | check    | 47.8 ms | 46.7 ms | 86.4 kB | 10     |
| respond     | evaluate | 0.59 ms | 0.32 ms | 0.43 kB | 3      |
| store       | evaluate | 2.50 ms | 0.32 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, EM-128f, two-round, lan, 1, 0

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 0.31 ms | 0.22 ms | 1.12 kB | 1      |
| agree       | evaluate | 0.28 ms | 0.12 ms | 0.45 kB | 2      |
| inputs      | evaluate | 1.09 ms | 0.93 ms | 446 kB  | 2      |
| inputs      | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs      | check    | 0.70 ms | 0.36 ms | 1.57 kB | 3      |
| outputs     | evaluate | 2.09 ms | 1.88 ms | 891 kB  | 3      |
| tree        | evaluate | 67.1 ms | 22.5 ms | 3.96 MB | 488    |
| tree        | masks    | 2.26 ms | 2.24 ms | 0.00 kB | 0      |
| leaves      | evaluate | 24.8 ms | 17.8 ms | 7.08 MB | 80     |
| leaves      | masks    | 6.75 ms | 6.74 ms | 0.00 kB | 0      |
| gates       | evaluate | 13.1 ms | 9.23 ms | 3.31 MB | 45     |
| gates       | masks    | 2.93 ms | 2.92 ms | 0.00 kB | 0      |
| quicksilver | evaluate | 2.86 ms | 2.38 ms | 122 kB  | 5      |
| quicksilver | masks    | 0.09 ms | 0.09 ms | 0.00 kB | 0      |
| key-check   | evaluate | 0.32 ms | 0.10 ms | 0.42 kB | 2      |
| open        | evaluate | 0.58 ms | 0.44 ms | 302 kB  | 2      |
| open        | check    | 78.5 ms | 75.9 ms | 129 kB  | 15     |
| open        | masks    | 0.07 ms | 0.07 ms | 0.00 kB | 0      |
| respond     | evaluate | 0.81 ms | 0.50 ms | 1.12 kB | 3      |
| respond     | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs     | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store       | evaluate | 2.81 ms | 0.43 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, EM-128f, two-round, lan, 1, low

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 0.31 ms | 0.22 ms | 1.12 kB | 1      |
| agree       | evaluate | 0.28 ms | 0.12 ms | 0.45 kB | 2      |
| inputs      | evaluate | 1.09 ms | 0.93 ms | 446 kB  | 2      |
| inputs      | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs      | check    | 0.70 ms | 0.37 ms | 1.57 kB | 3      |
| outputs     | evaluate | 2.00 ms | 1.79 ms | 891 kB  | 3      |
| tree        | evaluate | 49.1 ms | 39.8 ms | 6.08 MB | 109    |
| tree        | masks    | 4.26 ms | 4.25 ms | 0.00 kB | 0      |
| leaves      | evaluate | 25.0 ms | 17.9 ms | 7.08 MB | 79     |
| leaves      | masks    | 6.77 ms | 6.76 ms | 0.00 kB | 0      |
| gates       | evaluate | 12.8 ms | 8.87 ms | 3.31 MB | 45     |
| gates       | masks    | 3.09 ms | 3.08 ms | 0.00 kB | 0      |
| gates       | check    | 84.9 ms | 82.3 ms | 138 kB  | 14     |
| quicksilver | evaluate | 2.64 ms | 2.14 ms | 122 kB  | 5      |
| quicksilver | masks    | 0.09 ms | 0.09 ms | 0.00 kB | 0      |
| key-check   | evaluate | 0.28 ms | 0.09 ms | 0.42 kB | 2      |
| open        | evaluate | 0.57 ms | 0.42 ms | 302 kB  | 2      |
| open        | check    | 9.23 ms | 8.22 ms | 105 kB  | 13     |
| open        | masks    | 0.04 ms | 0.04 ms | 0.00 kB | 0      |
| respond     | evaluate | 0.81 ms | 0.50 ms | 1.12 kB | 3      |
| respond     | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs     | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store       | evaluate | 2.92 ms | 0.43 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, EM-128f, two-round, lan, 1, high

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 0.31 ms | 0.22 ms | 1.12 kB | 1      |
| agree       | evaluate | 0.28 ms | 0.12 ms | 0.45 kB | 2      |
| inputs      | evaluate | 1.09 ms | 0.93 ms | 446 kB  | 2      |
| inputs      | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs      | check    | 0.70 ms | 0.36 ms | 1.57 kB | 3      |
| outputs     | evaluate | 2.06 ms | 1.85 ms | 891 kB  | 3      |
| tree        | evaluate | 157 ms  | 147 ms  | 17.9 MB | 95     |
| tree        | masks    | 17.6 ms | 17.5 ms | 0.00 kB | 0      |
| leaves      | evaluate | 36.3 ms | 35.3 ms | 10.5 MB | 10     |
| leaves      | masks    | 3.00 ms | 2.98 ms | 0.00 kB | 0      |
| tree        | check    | 86.8 ms | 82.9 ms | 148 kB  | 14     |
| gates       | evaluate | 31.1 ms | 28.7 ms | 7.29 MB | 14     |
| gates       | masks    | 3.91 ms | 3.91 ms | 0.00 kB | 0      |
| quicksilver | evaluate | 2.83 ms | 2.26 ms | 122 kB  | 5      |
| quicksilver | masks    | 0.10 ms | 0.10 ms | 0.00 kB | 0      |
| key-check   | evaluate | 0.32 ms | 0.09 ms | 0.42 kB | 2      |
| open        | evaluate | 0.58 ms | 0.44 ms | 302 kB  | 2      |
| open        | check    | 81.5 ms | 78.7 ms | 156 kB  | 15     |
| open        | masks    | 0.04 ms | 0.04 ms | 0.00 kB | 0      |
| respond     | evaluate | 0.81 ms | 0.49 ms | 1.12 kB | 3      |
| respond     | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs     | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store       | evaluate | 2.90 ms | 0.46 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, EM-128f, two-round, lan, 16, low

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 0.16 ms | 0.05 ms | 0.11 kB | 1      |
| agree       | evaluate | 0.26 ms | 0.07 ms | 0.22 kB | 2      |
| inputs      | evaluate | 4.81 ms | 4.71 ms | 1.19 MB | 2      |
| inputs      | check    | 0.16 ms | 0.04 ms | 0.05 kB | 1      |
| outputs     | evaluate | 9.18 ms | 8.95 ms | 2.37 MB | 3      |
| tree        | evaluate | 80.6 ms | 51.2 ms | 29.3 MB | 272    |
| leaves      | evaluate | 181 ms  | 174 ms  | 94.5 MB | 40     |
| gates       | evaluate | 92.3 ms | 86.4 ms | 43.7 MB | 24     |
| gates       | check    | 225 ms  | 223 ms  | 75.5 kB | 12     |
| quicksilver | evaluate | 17.3 ms | 17.1 ms | 1.32 MB | 3      |
| key-check   | evaluate | 0.26 ms | 0.15 ms | 0.08 kB | 2      |
| open        | evaluate | 2.40 ms | 2.30 ms | 1.21 MB | 2      |
| open        | check    | 110 ms  | 109 ms  | 55.5 kB | 12     |
| respond     | evaluate | 4.18 ms | 3.86 ms | 2.35 kB | 3      |
| store       | evaluate | 6.60 ms | 3.09 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, EM-128f, two-round, wan, 1, 0

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 25.2 ms | 0.07 ms | 0.11 kB | 1      |
| agree       | evaluate | 50.1 ms | 0.11 ms | 0.22 kB | 2      |
| inputs      | evaluate | 50.9 ms | 0.42 ms | 74.3 kB | 2      |
| inputs      | check    | 25.0 ms | 0.06 ms | 0.05 kB | 1      |
| outputs     | evaluate | 76.7 ms | 0.75 ms | 149 kB  | 3      |
| tree        | evaluate | 12.0 s  | 27.9 ms | 1.74 MB | 480    |
| leaves      | evaluate | 1.05 s  | 10.4 ms | 5.88 MB | 40     |
| gates       | evaluate | 625 ms  | 5.29 ms | 2.73 MB | 24     |
| quicksilver | evaluate | 77.2 ms | 1.61 ms | 82.4 kB | 3      |
| key-check   | evaluate | 50.1 ms | 0.12 ms | 0.08 kB | 2      |
| open        | evaluate | 50.8 ms | 0.28 ms | 75.7 kB | 2      |
| open        | check    | 272 ms  | 21.8 ms | 45.7 kB | 10     |
| respond     | evaluate | 75.4 ms | 0.42 ms | 0.43 kB | 3      |
| store       | evaluate | 2.69 ms | 0.31 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, EM-128f, two-round, wan, 1, low

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 25.2 ms | 0.07 ms | 0.11 kB | 1      |
| agree       | evaluate | 50.1 ms | 0.12 ms | 0.22 kB | 2      |
| inputs      | evaluate | 50.9 ms | 0.43 ms | 74.3 kB | 2      |
| inputs      | check    | 25.0 ms | 0.05 ms | 0.05 kB | 1      |
| outputs     | evaluate | 76.7 ms | 0.73 ms | 149 kB  | 3      |
| tree        | evaluate | 2.72 s  | 22.2 ms | 3.93 MB | 107    |
| leaves      | evaluate | 1.05 s  | 10.1 ms | 5.88 MB | 40     |
| gates       | evaluate | 625 ms  | 5.17 ms | 2.73 MB | 24     |
| quicksilver | evaluate | 77.2 ms | 1.62 ms | 82.4 kB | 3      |
| key-check   | evaluate | 50.1 ms | 0.11 ms | 0.08 kB | 2      |
| open        | evaluate | 50.7 ms | 0.27 ms | 75.7 kB | 2      |
| open        | check    | 276 ms  | 25.6 ms | 51.7 kB | 10     |
| respond     | evaluate | 75.3 ms | 0.41 ms | 0.43 kB | 3      |
| store       | evaluate | 2.77 ms | 0.31 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, EM-128f, two-round, wan, 1, high

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 25.2 ms | 0.07 ms | 0.11 kB | 1      |
| agree       | evaluate | 50.1 ms | 0.11 ms | 0.22 kB | 2      |
| inputs      | evaluate | 50.9 ms | 0.45 ms | 74.3 kB | 2      |
| inputs      | check    | 25.0 ms | 0.06 ms | 0.05 kB | 1      |
| outputs     | evaluate | 76.7 ms | 0.71 ms | 149 kB  | 3      |
| tree        | evaluate | 2.44 s  | 60.7 ms | 13.0 MB | 92     |
| leaves      | evaluate | 304 ms  | 16.6 ms | 5.23 MB | 10     |
| gates       | evaluate | 367 ms  | 10.7 ms | 4.25 MB | 13     |
| quicksilver | evaluate | 77.2 ms | 1.62 ms | 82.4 kB | 3      |
| key-check   | evaluate | 50.1 ms | 0.10 ms | 0.08 kB | 2      |
| open        | evaluate | 50.7 ms | 0.27 ms | 75.7 kB | 2      |
| open        | check    | 299 ms  | 47.8 ms | 86.4 kB | 10     |
| respond     | evaluate | 75.4 ms | 0.45 ms | 0.43 kB | 3      |
| store       | evaluate | 2.34 ms | 0.38 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, EM-128f, two-round, wan, 1, 0

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 25.3 ms | 0.23 ms | 1.12 kB | 1      |
| agree       | evaluate | 50.1 ms | 0.15 ms | 0.45 kB | 2      |
| inputs      | evaluate | 53.9 ms | 1.08 ms | 446 kB  | 2      |
| inputs      | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs      | check    | 75.8 ms | 0.44 ms | 1.57 kB | 3      |
| outputs     | evaluate | 71.4 ms | 2.09 ms | 891 kB  | 3      |
| tree        | evaluate | 12.2 s  | 35.5 ms | 3.96 MB | 488    |
| tree        | masks    | 2.87 ms | 2.80 ms | 0.00 kB | 0      |
| leaves      | evaluate | 2.06 s  | 18.3 ms | 7.08 MB | 80     |
| leaves      | masks    | 7.50 ms | 7.49 ms | 0.00 kB | 0      |
| gates       | evaluate | 1.17 s  | 10.1 ms | 3.31 MB | 45     |
| gates       | masks    | 3.38 ms | 3.37 ms | 0.00 kB | 0      |
| quicksilver | evaluate | 129 ms  | 2.59 ms | 122 kB  | 5      |
| quicksilver | masks    | 0.10 ms | 0.10 ms | 0.00 kB | 0      |
| key-check   | evaluate | 50.3 ms | 0.15 ms | 0.42 kB | 2      |
| open        | evaluate | 52.1 ms | 0.53 ms | 302 kB  | 2      |
| open        | check    | 443 ms  | 76.5 ms | 129 kB  | 15     |
| open        | masks    | 0.08 ms | 0.08 ms | 0.00 kB | 0      |
| respond     | evaluate | 76.2 ms | 0.60 ms | 1.12 kB | 3      |
| respond     | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs     | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store       | evaluate | 2.50 ms | 0.39 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, EM-128f, two-round, wan, 1, low

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 25.3 ms | 0.23 ms | 1.12 kB | 1      |
| agree       | evaluate | 50.1 ms | 0.15 ms | 0.45 kB | 2      |
| inputs      | evaluate | 53.9 ms | 1.10 ms | 446 kB  | 2      |
| inputs      | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs      | check    | 75.8 ms | 0.44 ms | 1.57 kB | 3      |
| outputs     | evaluate | 71.4 ms | 2.08 ms | 891 kB  | 3      |
| tree        | evaluate | 2.81 s  | 38.3 ms | 6.08 MB | 109    |
| tree        | masks    | 4.15 ms | 4.15 ms | 0.00 kB | 0      |
| leaves      | evaluate | 2.04 s  | 18.2 ms | 7.08 MB | 79     |
| leaves      | masks    | 7.54 ms | 7.53 ms | 0.00 kB | 0      |
| gates       | evaluate | 1.17 s  | 9.91 ms | 3.31 MB | 45     |
| gates       | masks    | 3.51 ms | 3.50 ms | 0.00 kB | 0      |
| gates       | check    | 435 ms  | 82.6 ms | 138 kB  | 14     |
| quicksilver | evaluate | 128 ms  | 2.37 ms | 122 kB  | 5      |
| quicksilver | masks    | 0.10 ms | 0.10 ms | 0.00 kB | 0      |
| key-check   | evaluate | 50.3 ms | 0.12 ms | 0.42 kB | 2      |
| open        | evaluate | 52.0 ms | 0.54 ms | 302 kB  | 2      |
| open        | check    | 324 ms  | 8.75 ms | 105 kB  | 13     |
| open        | masks    | 0.04 ms | 0.04 ms | 0.00 kB | 0      |
| respond     | evaluate | 76.2 ms | 0.60 ms | 1.12 kB | 3      |
| respond     | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs     | check    | 0.01 ms | 0.00 ms | 0.00 kB | 0      |
| store       | evaluate | 2.57 ms | 0.38 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, EM-128f, two-round, wan, 1, high

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 25.3 ms | 0.24 ms | 1.12 kB | 1      |
| agree       | evaluate | 50.1 ms | 0.15 ms | 0.45 kB | 2      |
| inputs      | evaluate | 53.9 ms | 1.09 ms | 446 kB  | 2      |
| inputs      | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs      | check    | 75.8 ms | 0.44 ms | 1.57 kB | 3      |
| outputs     | evaluate | 71.4 ms | 2.07 ms | 891 kB  | 3      |
| tree        | evaluate | 2.61 s  | 113 ms  | 17.9 MB | 95     |
| tree        | masks    | 17.5 ms | 17.5 ms | 0.00 kB | 0      |
| leaves      | evaluate | 356 ms  | 34.3 ms | 10.5 MB | 10     |
| leaves      | masks    | 2.94 ms | 2.94 ms | 0.00 kB | 0      |
| tree        | check    | 444 ms  | 82.6 ms | 148 kB  | 14     |
| gates       | evaluate | 417 ms  | 23.8 ms | 7.29 MB | 14     |
| gates       | masks    | 4.00 ms | 4.00 ms | 0.00 kB | 0      |
| quicksilver | evaluate | 124 ms  | 2.46 ms | 122 kB  | 5      |
| quicksilver | masks    | 0.10 ms | 0.10 ms | 0.00 kB | 0      |
| key-check   | evaluate | 50.2 ms | 0.14 ms | 0.42 kB | 2      |
| open        | evaluate | 52.1 ms | 0.54 ms | 302 kB  | 2      |
| open        | check    | 446 ms  | 78.9 ms | 156 kB  | 15     |
| open        | masks    | 0.05 ms | 0.05 ms | 0.00 kB | 0      |
| respond     | evaluate | 76.2 ms | 0.58 ms | 1.12 kB | 3      |
| respond     | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs     | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store       | evaluate | 2.41 ms | 0.40 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, EM-128f, two-round, wan, 16, low

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 25.2 ms | 0.07 ms | 0.11 kB | 1      |
| agree       | evaluate | 50.1 ms | 0.12 ms | 0.22 kB | 2      |
| inputs      | evaluate | 62.7 ms | 5.02 ms | 1.19 MB | 2      |
| inputs      | check    | 25.1 ms | 0.05 ms | 0.05 kB | 1      |
| outputs     | evaluate | 101 ms  | 9.39 ms | 2.37 MB | 3      |
| tree        | evaluate | 7.07 s  | 64.8 ms | 29.3 MB | 272    |
| leaves      | evaluate | 1.83 s  | 166 ms  | 94.1 MB | 40     |
| gates       | evaluate | 996 ms  | 86.2 ms | 43.7 MB | 24     |
| gates       | check    | 529 ms  | 224 ms  | 75.4 kB | 12     |
| quicksilver | evaluate | 101 ms  | 16.8 ms | 1.32 MB | 3      |
| key-check   | evaluate | 50.1 ms | 0.16 ms | 0.08 kB | 2      |
| open        | evaluate | 60.9 ms | 2.58 ms | 1.21 MB | 2      |
| open        | check    | 411 ms  | 109 ms  | 55.5 kB | 12     |
| respond     | evaluate | 78.9 ms | 3.98 ms | 2.35 kB | 3      |
| store       | evaluate | 5.50 ms | 3.19 ms | 0.00 kB | 0      |

## Stages, averaged over parties: rep3, 2-of-3, malicious-128, EM-128f, two-round+sketch, lan, 1, low

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 0.16 ms | 0.04 ms | 0.11 kB | 1      |
| agree       | evaluate | 0.25 ms | 0.07 ms | 0.22 kB | 2      |
| inputs      | evaluate | 0.27 ms | 0.09 ms | 4.94 kB | 2      |
| inputs      | check    | 0.12 ms | 0.03 ms | 0.05 kB | 1      |
| outputs     | evaluate | 0.93 ms | 0.67 ms | 9.85 kB | 3      |
| tree        | evaluate | 26.8 ms | 16.8 ms | 3.93 MB | 107    |
| leaves      | evaluate | 12.5 ms | 8.00 ms | 5.88 MB | 40     |
| gates       | evaluate | 7.14 ms | 4.25 ms | 2.73 MB | 24     |
| quicksilver | evaluate | 1.73 ms | 1.41 ms | 82.4 kB | 3      |
| key-check   | evaluate | 0.23 ms | 0.05 ms | 0.08 kB | 2      |
| open        | evaluate | 0.37 ms | 0.18 ms | 75.7 kB | 2      |
| open        | check    | 26.4 ms | 25.4 ms | 51.7 kB | 10     |
| respond     | evaluate | 0.59 ms | 0.33 ms | 0.43 kB | 3      |
| store       | evaluate | 2.51 ms | 0.26 ms | 0.00 kB | 0      |

## Stages, averaged over parties: shamir, 3-of-5, malicious-128, EM-128f, two-round+sketch, lan, 1, low

| stage       | activity | wall    | CPU     | sent    | rounds |
| ----------- | -------- | ------- | ------- | ------- | ------ |
| setup       | evaluate | 0.30 ms | 0.21 ms | 1.12 kB | 1      |
| agree       | evaluate | 0.28 ms | 0.12 ms | 0.45 kB | 2      |
| inputs      | evaluate | 0.33 ms | 0.17 ms | 29.7 kB | 2      |
| inputs      | masks    | 0.01 ms | 0.01 ms | 0.00 kB | 0      |
| inputs      | check    | 0.42 ms | 0.18 ms | 1.38 kB | 3      |
| outputs     | evaluate | 1.29 ms | 1.08 ms | 58.6 kB | 3      |
| tree        | evaluate | 49.0 ms | 39.5 ms | 6.08 MB | 109    |
| tree        | masks    | 4.29 ms | 4.28 ms | 0.00 kB | 0      |
| leaves      | evaluate | 25.0 ms | 17.9 ms | 7.08 MB | 79     |
| leaves      | masks    | 6.75 ms | 6.75 ms | 0.00 kB | 0      |
| gates       | evaluate | 12.7 ms | 8.80 ms | 3.31 MB | 45     |
| gates       | masks    | 3.09 ms | 3.08 ms | 0.00 kB | 0      |
| gates       | check    | 84.9 ms | 82.7 ms | 138 kB  | 14     |
| quicksilver | evaluate | 2.64 ms | 2.15 ms | 122 kB  | 5      |
| quicksilver | masks    | 0.09 ms | 0.09 ms | 0.00 kB | 0      |
| key-check   | evaluate | 0.28 ms | 0.09 ms | 0.42 kB | 2      |
| open        | evaluate | 0.57 ms | 0.42 ms | 302 kB  | 2      |
| open        | check    | 9.23 ms | 8.20 ms | 105 kB  | 13     |
| open        | masks    | 0.04 ms | 0.04 ms | 0.00 kB | 0      |
| respond     | evaluate | 0.81 ms | 0.49 ms | 1.12 kB | 3      |
| respond     | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| outputs     | check    | 0.00 ms | 0.00 ms | 0.00 kB | 0      |
| store       | evaluate | 2.74 ms | 0.25 ms | 0.00 kB | 0      |

