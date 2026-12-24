// config.h: the payment proof as a configuration of the group proof engine; config.sh gives the parameters
#pragma once
#define LIST 0
#define QPB 0
#define QPD 0
#define QPS 544
#define SW1 0
#define XPUB 0
#define GB_TYPES
#define GBP "pq logged G "
#ifndef KS
#define KS 64
#endif
#if FA!=1||FL_>28||SALT||WR_||!RING||TN_>447||NW_!=32
#error files
#endif
#if TNB<8||TNT<8||TNB>64||TNT>64||TNR%8||TSB%8||TNR>64||TSB>32||CAPB/2!=6-CAPB%2||TNK>2||TNI>1||X32||TNZ/2!=2
#error widths
#endif
#define WGATE(d,o,k,l) (DIAL||PN&&TNK==1&&TNB==64&&TNT==64&&TNR==64&&!TWD&&TNZ==4&&!X32&&(o)==62&&(d)==60&&(l)==2&&CAPB==11&&(k)==C6&&SD_==3&&MS_&&RING&&NI_==2)
// admitted parameter sets of the proof; s = degree of the random modulus, w = groups, eps_i = error of round i
// mu 4 k0 1624 t 40 SWD 1024 s 640 w 256: A 9493 rho 2393 i0 93 | bits eps_1 229.89 eps_6 116.00 eps_7 111.500
// mu 8 k0 1620 t 59 SWD 1024 s 860 w 256: A 17685 rho 3218 i0 484 | bits eps_1 226.92 eps_6 116.00 eps_7 111.501
#define NCNT(m,k,t,sw,st,s,w) (((m)==4&&(k)==1624&&(t)==40&&(sw)==1024&&(st)==1&&(s)==640&&(w)<=256||(m)==8&&(k)==1620&&(t)==59&&(sw)==1024&&(st)==1&&(s)==860&&(w)<=256))
