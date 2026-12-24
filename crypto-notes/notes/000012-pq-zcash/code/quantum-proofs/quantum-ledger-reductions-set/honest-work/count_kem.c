// count_kem.c: operations of ML-KEM-768 in plain code, with the key's matrix expanded once
#include "mlkem768.c"
#include "counters.h"
int main(){u8 seed[64]={1,2,3},other[64]={9},ek[EK],m[32]={7},ct[CT+32],k[32]; Count a,g,e,d;
 kem(0,other,64,0,0,ek); kem(1,ek,EK,m,32,ct); a=counters(); kem(0,seed,64,0,0,ek); g=since(a);
 kem(2,seed,64,ct,CT,k); a=counters(); kem(2,seed,64,ct,CT,k); d=since(a);      // a ciphertext for another key, as in almost every trial
 ek[EK-1]^=1; a=counters(); kem(1,ek,EK,m,32,ct); e=since(a);                   // a key not seen before
 printf("ML-KEM-768 ek %d ct %d\n",EK,CT); show(" key generation",g,1); show(" encapsulation",e,1); show(" decapsulation",d,1);}
