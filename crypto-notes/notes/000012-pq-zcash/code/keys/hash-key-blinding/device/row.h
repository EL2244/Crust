// The signer's part of a request (aux in signer.h). The reply is the blinded key, 32 bytes, and then the key proof.
struct row_request { u32 alpha[8], omega[8];
#if SHAKE
  u32 v[8], psi[8];
#endif
};
#ifdef KEY_PROOF
enum { AUX = 64 * SHAKE };   // inside the wallet shell, only v and psi
#else
enum { AUX = sizeof(struct row_request) };
#endif
extern const u8 *row_id;   // the key's name, 80 bytes: chain identifier, kind, algorithm, label; none means zeros
u32 row_kat(u32 *digest);
