# Results

Written by `summary.py --write` from [raw/](raw/). Spreads are in cycles for one unit.

## Multiplications on Ice Lake

| Form | Default: median, largest | repeat | Product patterns: median, largest | repeat | Guard: median, largest | repeat |
|---|---|---|---|---|---|---|
| vpdpwssd-sum.256 | 0.506, 1.526 | 21: 0.000 to 1.526 | 0.052, 0.321 | 15: 0.050 to 0.159 | 0.000, 0.006 | 0 |
| vpdpwssd-sum.512 | 0.505, 1.515 | 22: 0.000 to 1.515 | 0.021, 0.272 | 15: 0.018 to 0.069 | 0.001, 0.017 | 0 |
| vpdpwssd-x8.256 | 2.806, 4.375 | 24: 1.870 to 4.375 | 0.111, 0.930 | 0 | 0.005, 0.029 | 0 |
| vpdpwssd-x8.512 | 2.740, 4.356 | 24: 1.820 to 4.356 | 0.084, 0.901 | 0 | 0.004, 0.026 | 0 |
| vpdpwssd.256 | 0.507, 1.705 | 21: 0.000 to 1.705 | 0.014, 0.399 | 0 | 0.001, 0.010 | 0 |
| vpdpwssd.512 | 0.502, 1.690 | 18: 0.500 to 1.690 | 0.005, 0.415 | 0 | 0.001, 0.015 | 0 |
| vpmaddwd-x8.256 | 1.982, 3.094 | 24: 1.012 to 3.094 | 1.976, 3.079 | 24: 1.012 to 3.079 | 0.009, 0.049 | 0 |
| vpmaddwd-x8.512 | 2.501, 3.761 | 25: 0.000 to 3.761 | 2.486, 3.761 | 24: 1.405 to 3.761 | 0.020, 0.236 | 0 |
| vpmaddwd.256 | 0.506, 1.533 | 25: 0.000 to 1.533 | 0.505, 1.527 | 25: 0.000 to 1.527 | 0.001, 0.008 | 0 |
| vpmaddwd.512 | 0.504, 1.518 | 22: 0.000 to 1.518 | 0.504, 1.518 | 22: 0.000 to 1.518 | 0.001, 0.017 | 0 |
| vpmullw-mem.256 | 0.506, 1.530 | 21: 0.000 to 1.530 | 0.506, 1.530 | 21: 0.000 to 1.530 | 0.001, 0.007 | 0 |
| vpmullw-x8.256 | 1.973, 3.079 | 24: 1.025 to 3.079 | 1.954, 3.079 | 24: 1.025 to 3.079 | 0.010, 0.082 | 0 |
| vpmullw.256 | 0.507, 1.523 | 26: 0.000 to 1.523 | 0.506, 1.516 | 26: 0.000 to 1.516 | 0.001, 0.006 | 0 |

## Spreads under the guard

| Loops | Cells | At most 0.01 | At most 0.03 | Largest |
|---|---|---|---|---|
| one multiplication, x86-64 | 1888 | 84% | 98% | 0.282 |
| eight multiplications, Intel | 800 | 51% | 66% | 0.362 |
| eight multiplications, Zen 3 and 4 | 224 | 67% | 81% | 0.221 |
| eight multiplications, Zen 5 | 160 | 6% | 16% | 1.446 |
| RORX, VPBROADCASTD, VPBROADCASTQ | 1216 | 87% | 97% | 0.325 |
| MLA and SDOT, one and eight | 576 | 83% | 90% | 0.265 |

## Other loops that repeat

All settings, without the controls and the multiplications on Ice Lake in the default mode.

| Processor | Loop | Setting | Patterns | Spread | Correlation |
|---|---|---|---|---|---|
| graviton2 | mla-sum latency 9 | same operands | product | 0.000 | 0.64 |
| zen3 | vpmullw.256 latency 9 | guard | product | 0.001 | 0.79 |
| zen4 | vpbroadcastd.512 fenced 10 | guard | product | 0.000 | 0.85 |
| zen4 | vpbroadcastd.512 fenced 17 | default | all | 0.004 | 0.59 |
| zen4 | vpbroadcastd.512 fenced 17 | default | product | 0.004 | 0.88 |

## All processors

| Processor | Forms | Cells | Default: median, largest | repeat | Guard: median, largest | repeat | Same operands: median, largest | repeat |
|---|---|---|---|---|---|---|---|---|
| cascade-lake | one multiplication | 256 | 0.001, 0.011 | 0 | 0.001, 0.010 | 0 | 0.000, 0.013 | 0 |
| cascade-lake | eight multiplications | 160 | 0.001, 0.048 | 0 | 0.001, 0.049 | 0 | 0.001, 0.045 | 0 |
| cascade-lake | load or rotation | 256 | 0.001, 0.003 | 0 | 0.001, 0.002 | 0 | 0.000, 0.001 | 0 |
| cascade-lake | div | 32 | 2.000, 2.016 | 32: 0.017 to 2.016 | 2.000, 2.024 | 32: 0.017 to 2.024 | 0.001, 0.085 | 0 |
| cascade-lake | vdivpd | 32 | 1.998, 2.999 | 31: 0.000 to 2.999 | 0.999, 1.001 | 32: 0.000 to 1.001 | 0.000, 0.001 | 0 |
| cascade-lake | planted | 32 | 0.038, 0.041 | 32: 0.028 to 0.041 | 0.030, 0.033 | 32: 0.007 to 0.033 | 0.001, 0.017 | 11: 0.000 to 0.017 |
| emerald-rapids | one multiplication | 256 | 0.001, 0.149 | 0 | 0.001, 0.143 | 0 | 0.001, 0.143 | 0 |
| emerald-rapids | eight multiplications | 160 | 0.060, 0.353 | 0 | 0.050, 0.355 | 0 | 0.057, 0.336 | 0 |
| emerald-rapids | load or rotation | 256 | 0.001, 0.309 | 0 | 0.001, 0.325 | 0 | 0.001, 0.320 | 0 |
| emerald-rapids | div | 32 | 0.001, 0.002 | 0 | 0.001, 0.002 | 0 | 0.001, 0.002 | 0 |
| emerald-rapids | vdivpd | 32 | 0.998, 1.996 | 20: 0.997 to 1.996 | 1.000, 1.004 | 28: 0.996 to 1.004 | 0.002, 0.008 | 0 |
| emerald-rapids | planted | 32 | 0.027, 0.035 | 32: 0.026 to 0.035 | 0.029, 0.034 | 32: 0.023 to 0.034 | 0.001, 0.009 | 5: 0.001 to 0.006 |
| granite-rapids | one multiplication | 256 | 0.001, 0.122 | 0 | 0.001, 0.108 | 0 | 0.001, 0.096 | 0 |
| granite-rapids | eight multiplications | 160 | 0.024, 0.221 | 0 | 0.022, 0.207 | 0 | 0.024, 0.199 | 0 |
| granite-rapids | load or rotation | 256 | 0.001, 0.113 | 0 | 0.001, 0.119 | 0 | 0.001, 0.117 | 0 |
| granite-rapids | div | 32 | 0.001, 0.001 | 0 | 0.001, 0.002 | 0 | 0.001, 0.002 | 0 |
| granite-rapids | vdivpd | 32 | 0.998, 1.998 | 20: 0.862 to 1.998 | 1.000, 1.007 | 28: 0.998 to 1.007 | 0.001, 0.006 | 0 |
| granite-rapids | planted | 32 | 0.026, 0.036 | 32: 0.026 to 0.036 | 0.030, 0.036 | 32: 0.027 to 0.036 | 0.001, 0.010 | 3: 0.000 to 0.002 |
| graviton2 | one multiplication | 128 | 0.002, 0.005 | 0 | 0.002, 0.005 | 0 | 0.002, 0.006 | 0 |
| graviton2 | eight multiplications | 64 | 0.002, 0.036 | 0 | 0.003, 0.023 | 0 | 0.002, 0.023 | 0 |
| graviton2 | fdiv | 32 | 3.002, 3.006 | 32: 1.982 to 3.006 | 3.002, 3.006 | 32: 1.982 to 3.006 | 0.000, 0.003 | 0 |
| graviton2 | planted | 32 | 0.029, 0.043 | 32: 0.023 to 0.043 | 0.028, 0.040 | 32: 0.016 to 0.040 | 0.002, 0.010 | 2: 0.006 to 0.010 |
| graviton3 | one multiplication | 128 | 0.001, 0.015 | 0 | 0.001, 0.015 | 0 | 0.001, 0.014 | 0 |
| graviton3 | eight multiplications | 64 | 0.001, 0.087 | 0 | 0.005, 0.165 | 0 | 0.001, 0.103 | 0 |
| graviton3 | fdiv | 32 | 2.998, 3.000 | 32: 1.000 to 3.000 | 2.998, 3.000 | 32: 1.000 to 3.000 | 0.000, 0.001 | 0 |
| graviton3 | planted | 32 | 0.027, 0.036 | 32: 0.025 to 0.036 | 0.026, 0.033 | 32: 0.022 to 0.033 | 0.002, 0.011 | 1: 0.000 to 0.000 |
| graviton4 | one multiplication | 128 | 0.003, 0.024 | 0 | 0.003, 0.022 | 0 | 0.004, 0.026 | 0 |
| graviton4 | eight multiplications | 64 | 0.053, 0.177 | 0 | 0.053, 0.265 | 0 | 0.048, 0.177 | 0 |
| graviton4 | fdiv | 32 | 3.000, 3.001 | 32: 0.999 to 3.001 | 3.000, 3.001 | 32: 0.999 to 3.001 | 0.001, 0.001 | 0 |
| graviton4 | planted | 32 | 0.031, 0.059 | 32: 0.026 to 0.059 | 0.031, 0.045 | 32: 0.025 to 0.045 | 0.008, 0.026 | 1: 0.000 to 0.000 |
| ice-lake | one multiplication | 256 | 0.506, 1.705 | 176: 0.000 to 1.705 | 0.001, 0.017 | 0 | 0.001, 0.015 | 0 |
| ice-lake | eight multiplications | 160 | 2.458, 4.375 | 121: 0.000 to 4.375 | 0.005, 0.236 | 0 | 0.003, 0.248 | 0 |
| ice-lake | load or rotation | 256 | 0.000, 0.009 | 0 | 0.001, 0.008 | 0 | 0.000, 0.007 | 0 |
| ice-lake | div | 32 | 0.000, 0.001 | 0 | 0.001, 0.001 | 0 | 0.001, 0.001 | 0 |
| ice-lake | vdivpd | 32 | 0.997, 1.995 | 30: 0.000 to 1.995 | 0.999, 1.006 | 32: 0.000 to 1.006 | 0.001, 0.003 | 0 |
| ice-lake | planted | 32 | 0.026, 0.042 | 32: 0.025 to 0.042 | 0.029, 0.036 | 32: 0.023 to 0.036 | 0.001, 0.036 | 6: 0.001 to 0.036 |
| sapphire-rapids | one multiplication | 256 | 0.001, 0.296 | 0 | 0.002, 0.282 | 0 | 0.001, 0.243 | 0 |
| sapphire-rapids | eight multiplications | 160 | 0.021, 0.363 | 0 | 0.024, 0.362 | 0 | 0.022, 0.393 | 0 |
| sapphire-rapids | load or rotation | 256 | 0.001, 0.219 | 0 | 0.001, 0.241 | 0 | 0.001, 0.223 | 0 |
| sapphire-rapids | div | 32 | 0.001, 0.002 | 0 | 0.001, 0.002 | 0 | 0.001, 0.002 | 0 |
| sapphire-rapids | vdivpd | 32 | 0.998, 1.996 | 20: 0.998 to 1.996 | 1.000, 1.004 | 28: 0.999 to 1.004 | 0.002, 0.007 | 0 |
| sapphire-rapids | planted | 32 | 0.027, 0.036 | 32: 0.026 to 0.036 | 0.029, 0.035 | 32: 0.023 to 0.035 | 0.001, 0.010 | 4: 0.001 to 0.002 |
| zen3 | one multiplication | 96 | 0.011, 0.022 | 0 | 0.011, 0.024 | 0 | 0.010, 0.026 | 0 |
| zen3 | eight multiplications | 64 | 0.029, 0.050 | 0 | 0.029, 0.045 | 0 | 0.031, 0.046 | 0 |
| zen3 | load or rotation | 128 | 0.003, 0.012 | 0 | 0.003, 0.012 | 0 | 0.003, 0.011 | 0 |
| zen3 | div | 32 | 6.997, 7.005 | 32: 2.998 to 7.005 | 6.998, 7.005 | 32: 2.998 to 7.005 | 0.001, 0.011 | 0 |
| zen3 | vdivpd | 32 | 0.028, 0.041 | 0 | 0.027, 0.045 | 0 | 0.035, 0.046 | 0 |
| zen3 | planted | 32 | 0.036, 0.049 | 32: 0.027 to 0.049 | 0.030, 0.056 | 32: 0.027 to 0.056 | 0.005, 0.025 | 3: 0.001 to 0.020 |
| zen4 | one multiplication | 256 | 0.003, 0.013 | 0 | 0.003, 0.012 | 0 | 0.003, 0.010 | 0 |
| zen4 | eight multiplications | 160 | 0.007, 0.234 | 0 | 0.008, 0.221 | 0 | 0.007, 0.161 | 0 |
| zen4 | load or rotation | 256 | 0.001, 0.010 | 1: 0.004 to 0.004 | 0.001, 0.009 | 0 | 0.001, 0.010 | 0 |
| zen4 | div | 32 | 7.001, 7.007 | 32: 2.998 to 7.007 | 7.001, 7.008 | 32: 2.998 to 7.008 | 0.005, 0.008 | 0 |
| zen4 | vdivpd | 32 | 0.007, 0.010 | 0 | 0.007, 0.010 | 0 | 0.008, 0.011 | 0 |
| zen4 | planted | 32 | 0.031, 0.033 | 32: 0.026 to 0.033 | 0.028, 0.029 | 32: 0.025 to 0.029 | 0.006, 0.008 | 3: 0.001 to 0.002 |
| zen5 | one multiplication | 256 | 0.016, 0.025 | 0 | 0.016, 0.026 | 0 | 0.016, 0.030 | 0 |
| zen5 | eight multiplications | 160 | 0.435, 1.405 | 0 | 0.417, 1.446 | 0 | 0.439, 1.453 | 0 |
| zen5 | load or rotation | 256 | 0.014, 0.026 | 0 | 0.014, 0.025 | 0 | 0.014, 0.028 | 0 |
| zen5 | div | 32 | 6.999, 7.018 | 32: 3.633 to 7.018 | 7.000, 7.016 | 32: 3.628 to 7.016 | 0.018, 0.024 | 1: 0.024 to 0.024 |
| zen5 | vdivpd | 32 | 0.025, 0.034 | 0 | 0.024, 0.034 | 0 | 0.025, 0.038 | 0 |
| zen5 | planted | 32 | 0.041, 0.045 | 32: 0.027 to 0.045 | 0.039, 0.043 | 32: 0.027 to 0.043 | 0.016, 0.022 | 0 |
