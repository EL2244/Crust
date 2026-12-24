void rs_fft(F *a, int m, u32 base); // values at omega_base.. of 2^m coefficients, in place
// w[i][y], i<R: words of length N, known where ok[y]. Replaces each by its k coefficients. Returns the number of
// errors, at most emax, or -1
long rs_decode(long N, long k, u8 *ok, int R, F **w, int emax);
