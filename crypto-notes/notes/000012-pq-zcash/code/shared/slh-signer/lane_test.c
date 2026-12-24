// Image for the calls of lane.h. Input: the three seeds, context, message and opt_rand. Output: the public key, then the signature.
#include "lane.h"
void _start(void) { u8 sk[64]; copy(sk, HOST, 48); lane_key(sk + 32, sk, HOST + 32); port_send(sk + 32, 32); MARK(1); COUNT(lane_sign(sk, HOST + 48, HOST + 56, HOST + 88)); MARK(99); }
