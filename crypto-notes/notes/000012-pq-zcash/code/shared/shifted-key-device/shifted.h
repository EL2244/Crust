// Results of signer_sign, and the call that signer.h does not have.
#pragma once
enum { REFUSE_FORM = 1, REFUSE_BUILD, REFUSE_KEY, REFUSE_FINAL, REFUSE_TRIALS, HALT };   // HALT: a recheck failed, and no signature is sent
u32 signer_export(const u32 *seed);
#ifdef REPORT
#define OUTCOME(x) COUNT(x)   // for measurements: the outcome of each trial
#else
#define OUTCOME(x)
#endif
