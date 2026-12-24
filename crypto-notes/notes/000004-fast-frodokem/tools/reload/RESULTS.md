# Results

Written by [summary.py](summary.py) from [raw/](raw/). [README.md](README.md) explains the tests.

## Single loads

|  | mode | pointer loaded by | cases | ticks added by a word at which an access crosses a line | t |
| --- | --- | --- | --- | --- | --- |
| Zen 3 | alias | MOV | 4 | 0.05 to 1.46 | 23.2 to 29.2 |
| Zen 3 | alias | all forms, used by a jump, return or call | 13 | -0.23 to 0.30 | -3.3 to 0.9 |
| Zen 3 | alias | ADD | 4 | 0.34 to 9.30 | 24.2 to 35.7 |
| Zen 3 | alias | vector register | 28 | -0.30 to 0.46 | -1.3 to 1.4 |
| Zen 3 | alias | fence | 8 | -0.53 to 0.43 | -1.7 to 1.4 |
| Zen 3 | apart | all forms | 57 | -0.12 to 0.12 | -2.4 to 3.1 |
| Zen 3 | queue | MOV | 4 | -0.17 to 0.25 | 0.0 to 3.0 |
| Zen 3 | queue | all forms, used by a jump, return or call | 11 | -0.21 to 0.10 | -2.2 to 1.0 |
| Zen 3 | queue | ADD | 4 | 0.66 to 2.22 | 12.0 to 27.7 |
| Zen 3 | queue | vector register | 28 | -0.04 to 0.02 | -1.5 to 1.9 |
| Zen 3 | queue | fence | 8 | -0.27 to 0.30 | -0.4 to 1.0 |
| Zen 4 | alias | MOV | 4 | 0.00 to 1.15 | 4.4 to 37.2 |
| Zen 4 | alias | all forms, used by a jump, return or call | 17 | -0.01 to 0.02 | -1.6 to 2.0 |
| Zen 4 | alias | ADD | 4 | 0.26 to 0.85 | 25.1 to 37.4 |
| Zen 4 | alias | vector register | 44 | -0.09 to 0.09 | -2.8 to 2.4 |
| Zen 4 | alias | fence | 8 | -0.05 to 0.04 | -1.6 to 0.2 |
| Zen 4 | apart | all forms | 77 | -0.12 to 0.09 | -2.3 to 2.2 |
| Zen 4 | queue | MOV | 4 | -0.06 to 0.17 | -0.2 to 1.8 |
| Zen 4 | queue | all forms, used by a jump, return or call | 15 | -0.04 to 0.02 | -1.7 to 1.0 |
| Zen 4 | queue | ADD | 4 | 0.00 to 0.70 | -0.6 to 33.9 |
| Zen 4 | queue | vector register | 44 | -0.06 to 0.03 | -3.3 to 2.2 |
| Zen 4 | queue | fence | 8 | -0.05 to 0.04 | -1.3 to 0.9 |

## Whole operations at chosen placements

Hits of placements tested (placements tried).

| file | keygen | encaps | decaps | median error of a mean, ticks |
| --- | --- | --- | --- | --- |
| [zen3-plain-640-AES](raw/zen3-plain-640-AES.txt) | 7 of 23 (129) | 0 of 42 (170) | 1 of 36 (152) | 3 to 10 |
| [zen3-stamped-640-SHAKE](raw/zen3-stamped-640-SHAKE.txt) | 0 of 29 (95) | 0 of 50 (136) | 0 of 51 (118) | 15 to 26 |
| [zen3-tree-640-AES-heap](raw/zen3-tree-640-AES-heap.txt) | 0 of 20 (70) | 0 of 25 (70) | 0 of 23 (70) | 4 to 6 |
| [zen3-tree-640-AES-image](raw/zen3-tree-640-AES-image.txt) | 0 of 59 (200) | 0 of 50 (299) | 0 of 62 (280) | 3 to 8 |
| [zen3-tree-640-AES](raw/zen3-tree-640-AES.txt) | 0 of 39 (129) | 0 of 51 (170) | 0 of 40 (152) | 3 to 6 |
| [zen4-plain-640-AES](raw/zen4-plain-640-AES.txt) | 1 of 29 (129) | 3 of 41 (170) | 7 of 14 (152) | 2 to 7 |
| [zen4-stamped-640-SHAKE](raw/zen4-stamped-640-SHAKE.txt) | 0 of 9 (101) | 0 of 0 (142) | 0 of 12 (123) | 13 |
| [zen4-tree-640-AES-heap](raw/zen4-tree-640-AES-heap.txt) | 0 of 6 (70) | 0 of 24 (70) | 0 of 11 (70) | 2 to 7 |
| [zen4-tree-640-AES-image](raw/zen4-tree-640-AES-image.txt) | 0 of 23 (200) | 0 of 118 (299) | 0 of 67 (280) | 2 to 7 |
| [zen4-tree-640-AES-ranges](raw/zen4-tree-640-AES-ranges.txt) | 0 of 12 (12) | 0 of 18 (18) | 0 of 39 (39) | 2 to 6 |
| [zen4-tree-640-AES](raw/zen4-tree-640-AES.txt) | 0 of 19 (129) | 0 of 38 (170) | 0 of 13 (152) | 2 to 5 |

| build, mode | hits, both cores |
| --- | --- |
| plain, stack | 19 of 185 |
| stamped, stack | 0 of 151 |
| tree, heap | 0 of 109 |
| tree, image | 0 of 379 |
| tree, stack | 0 of 200 |
| tree, ranges | 0 of 69 |

Widest spread of the means at a hit, in the longer run: 82 ticks in 292772 (Zen 3, keygen).

## Executions of listed loads in the compiled Rust

|  | build | keygen, encaps, decaps | loading a key | most for one load |
| --- | --- | --- | --- | --- |
| Zen 3 | release | 215 to 258 | 77 to 87 | 8 |
| Zen 3 | `-Cforce-frame-pointers=yes` | 239 to 295 | 89 to 99 | 8 |
| Zen 3 | `-Ctarget-feature=+lvi-load-hardening,+lvi-cfi` | 4 to 6 | 2 to 4 | 2 |
| Zen 4 | release | 243 to 833 | 77 to 87 | 21 |
| Zen 4, AVX-512 hidden | release | 215 to 258 | 77 to 87 | 8 |
| Zen 4 | `-Cforce-frame-pointers=yes` | 282 to 895 | 89 to 99 | 21 |
| Zen 4, AVX-512 hidden | `-Cforce-frame-pointers=yes` | 239 to 295 | 89 to 99 | 8 |
| Zen 4 | `-Ctarget-feature=+lvi-load-hardening,+lvi-cfi` | 4 to 26 | 2 to 4 | 20 |
| Zen 4, AVX-512 hidden | `-Ctarget-feature=+lvi-load-hardening,+lvi-cfi` | 4 to 6 | 2 to 4 | 2 |

## Cost

Difference from `plain` in percent, least and greatest over the 18 operations.

|  | Zen 3 | Zen 4 | Zen 5 | Zen 5, second run | Intel, five cores |
| --- | --- | --- | --- | --- | --- |
| rule | -0.5 to 1.4 | -0.1 to 0.4 | -0.0 to 0.6 | -0.0 to 3.4 | -2.0 to 1.3 |
| fenced | 0.5 to 15.6 | -0.1 to 4.4 | -0.0 to 5.3 | -0.1 to 5.3 | -2.2 to 5.5 |
| lvi | -0.2 to 1.9 | 0.3 to 4.4 | 0.5 to 6.4 | 0.5 to 5.9 | -0.6 to 4.5 |
| fenced, scalar permutation alone | 31 | 34 | 30 | 30 | 29 to 43 |

Decapsulation at 976-AES on Zen 5, `rule`: 0.4% over `plain` in the first run and 3.4% in the second, or 314.4 and 323.8 thousand cycles, 3.0% apart. Over 150 copies of each file: `plain` 312 to 316, `rule` 314 to 320.
