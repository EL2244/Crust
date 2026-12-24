"""Graupel constants. TUNED lists the tuned constants (Table 2). Some stand again as numbers in block, refdealer and vec_run.
Structural constants (Table 1, sections 4, 9-12) follow."""
from fractions import Fraction

# ---------------- Table 2: tuned constants ----------------
TUNED = dict(
    rho=6,                                   # ratio of widths varrho
    key_test_bound=5280,                     # 49 a0 + 2 sqrt(1250 sum a_k^2) <= bound^2
    key_test_filter=1250,
    filters=(1250, 12, 392),                 # filters on c
    step0_widths=(36, 28, 26, 27, 38, 17, 35, 26, 26, 21, 19, 17, 19, 17, 16),
    step0_values=(14, 7, 4, 7, 10, 16, 22, 24, 26, 31, 27, 32, 32, 40, 137),
    step1_widths=(40, 36, 32, 32, 28, 28, 24, 24, 20, 20, 20, 16, 16, 16, 16),
    step1_values=(27, 21, 25, 41, 49, 68, 77, 63, 75, 99, 112, 134, 137, 202, 140),
    K1=197256, K2=32876,                     # nonce scales, K1 = rho*K2
    u_weight=40,
    squares=((223, 17365), (123, 31483)),    # (count, weight): U1 then U2
    smoothing=((40, 1), (40, 300), (40, 90000), (99, 385727)),
    E0=7661000000,
    E0p=349665143377,                        # E0' : half the sum of the mask's weights mod P^4
    E1=7618311056,                           # E0 + E0' mod P^4, derived in code/calc/graupel/spec_numbers.py; no line of the vector files depends on it
    gamma0_approx=4.2309657,
    window=(5, 25),                          # accept iff (range - cell) mod 32 in window
    pick_margin=122,
    noise_thr_bits=(0x3969FDF8BCCE533D, 0x3866A09E667F3BCC, 0x3840000000000000),
    x_sumsq_bound_log2=-243, x_sumsq_round_log2=-170,
    accept_rate=0.5048, key_pass_rate=0.9925,
    dev_kx=(86354.6, 14392.4), L_log2=35.877,
)

# ---------------- Table 1 and structure ----------------
P = 769
P4 = P**4
q = 8380417                                  # ML-DSA modulus
QS = [232798721, 234572801, 232207361, 231024641, 236346881, 236938241, 230039041, 378470401,
      378273281, 1001566721, 268477441, 269660161, 1002355201, 95208961, 94026241, 1000975361,
      536166401, 537349121, 266506241, 19909121, 20697601, 21091841, 16360961, 21880321,
      14784001, 24640001, 24837121, 13009921, 47308801,
      935925761, 931392001, 939079681, 939671041, 929420801]
Q = 1
for _p in QS[:6]: Q *= _p
QP = QS[29] * QS[30]                         # Q'
ATTEMPTS = 7
MAX_BLOCKS = 8
LOCK_MOD = 2**11
W_MOD = 2**14
V_MOD = 2**8 * P4
Z_MOD = 2**8 * q
OFFSETS = 2**13
TRIED = 16
GAUSS_SIGMA_NUM = 25; GAUSS_SIGMA_DEN = 8712; GAUSS_N = 155
# Table 8: use -> (last weight, k, deviation, M)
NOISY = {
    'y': (587 * 2**43, 43, 7887.62, q),
    'y-prime': (765 * 2**42, 45, 1315.04, q),
    'v': (611 * 2**43, 55, 2.00172, V_MOD),
    'z': (611 * 2**43, 55, 2.00172, Z_MOD),
    'lock': (650 * 2**43, 54, 4.250945, LOCK_MOD),
}
# Appendix A constants (stated; derived in code/calc/graupel/spec_numbers.py)
APPX = dict(PI4=(-529061, -806786, -529061, -806786), BAR4=(-806786, -529061, -806786, -529061),
            D=340837298064, C=1335847, F=117630092161)
TABLE_BYTES = 268738592
SEED_BYTES = 32                              # the table's seed (section 7, Bytes)
DROP_CAP = 256                               # dropped reads in a row (section 2)
# Appendix B: (last weight, k) of the dealer's three chains
CHAIN = {'seed': (5982116710048146, 48), 'error': (6103532831424678, 54), 'gamma': (5369639298353418, 55)}
BOUND = {'error': 42200, 'seed': 9380 * 284.2}   # Table 4, norms
