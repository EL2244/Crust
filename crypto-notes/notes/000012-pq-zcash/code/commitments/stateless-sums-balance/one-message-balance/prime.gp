\\ Proves that the norm of g in Z[X]/(X^256+1) is prime, for both value maps. Needs PARI/GP.
\\ isprime(N, 2) is the APR-CL test, which is a proof; primecert makes a certificate, which is then verified.
default(parisizemax, 2^29);
default(nbthreads, 1);
{
foreach([11 - x + x^15, 17 - x + x^2], g,
  N = abs(polresultant(x^256 + 1, g));
  printf("g = %s: norm of %.1f bits, proved prime %d, certificate valid %d\n",
         g, log(N) / log(2), isprime(N, 2), primecertisvalid(primecert(N))));
}
quit
