# Layout

The page fixes the protocol and leaves the places of things open. These are the places that the code uses. A *global lane* $g<32$ is field lane $g$ of $M_a$ or field lane $g-16$ of $M_b$.

## Tables

| Tables | Rows | Content |
|-|-|-|
| 0–10 | $4i+n$ | the rows of $A''$ at the leaf's data and mask indices $i<324$, and 0 at 316 to 322 |
| 11–21 | $984+78n+26s+b$ | the rows of $A''$ at blinder $b$, for leaf $n$ and plane $s$ |
| 11–13 | below 384 | $A'$ |
| 22–24 | $984+78n+26s+b$ | the nine rows of $B_U$, which reads the same blinder rows, three to a table with the weights $1,\mathsf{t},\mathsf{t}^2$ |
| 25 | 0–431; four blocks of 144 from 432; four blocks of 16 from 1008 | $\mathbf{a}_0,\ldots,\mathbf{a}_{431}$; $\mathbf{a}_0,\ldots,\mathbf{a}_{143}$; $\mathbf{a}_{432},\ldots,\mathbf{a}_{447}$ |
| 26 | four blocks of 16 from 1008 | $\mathbf{a}'$ |
| 27 | $4(9t+l)+n$, $l<8$ | $B^{(t)}$ for $t<26$, and $-251\cdot 2^b$ for $t=26+b$ |

$U_{2k}=\mathrm{Tr}(T_{22+k}y)$ and $U_{2k+1}=\mathrm{Tr}(X^{64}T_{22+k}y)$. Digit $k$ of $\gamma_e$ is trace $s=3e+k$, which is $\mathrm{Tr}(X^{64(s\bmod 2)}y)$ for mask row $\lfloor s/2\rfloor$.

## The leaf's page

A row holds 16 values, which are 16 consecutive coefficients of a message.

| Rows | Message |
|-|-|
| $88(j-1)+8\rho$, 8 rows | row $\rho$ of $t_j$, $j\ge 1$ |
| $352+3(j-1)+c$, lane 0 | coordinate $c$ of $G_j$; $G'$ in rows 364 to 366 |
| 383, lane 0 | nonce of round 1 |
| $384+8\rho$, 8 rows | row $\rho$ of $t_0$ |
| $472+96j+4e$, 4 rows | $u_{j,e}$ |
| $952+12p+4c$, 4 rows | coordinate $c$ of the $p$th $\mathsf{h}_{ij}$, in the order 00, 01, …, 04, 11, …, 44 |
| 1295, lane 0 | nonce of round 2 |

The vector $\mathsf{X}$ of a leaf's entry lists $\tau,\kappa,\kappa^{36},\xi,\xi^{115},\xi^{128},\sigma$; $\nu_0^j$, $\nu_0^{-j}$ and $\nu_0^{-j}s_j$ for $j=1,\ldots,4$; the right side of (L4); $\nu_0^{-j}\tau^{8(j-1)}$ for $j=2,3,4$; $u$; and nine 40-bit words. In the 16 lanes of $M_c$, lanes 0 to 13 hold the coefficients of $\mathsf{x}_I$ at $X^0,\ldots,X^{13}$ and lane 14 holds $b'$.

## The node's pages

- $t_j$ is in global lane $j$, coefficients 0 to 1023. The autocorrelation number $\gamma=12\ell+k$ is in lane $\lfloor\gamma/2\rfloor$ at $1024+128(\gamma\bmod 2)$.
- The leaf at position $4\ell+n$ has five blocks of 128 in lane $28+2\ell+\lfloor n/2\rfloor$, from $640(n\bmod 2)$: $\mathsf{X}$ and $c_1,\ldots,c_4$. A node slot has its 27 bases in lane $28+2\ell$, from 0.
- The nonces of $M_a$ and $M_b$ are coefficient 1024 of lanes 12 and 16.
- In the 64 lanes of $M_c$ for a node slot, a ring element takes two rows. $\psi^{(2)}_u$ starts at row $16u$, $\psi^{(1)}_a$ at $16a+2$ and $c_j$ at $16j+4$.
- $M_2$ has $f$ in lanes 0 to 8 and a nonce in lane 9. $M_3$ has $y_j$ and $v_j$ in lane $\lfloor j/2\rfloor$ from $512(j\bmod 2)$, and a nonce in lane 14. $\mathsf{T}$ has $y_n^T$ in lane $\lfloor n/3\rfloor$ from $384(n\bmod 3)$.

## Columns

Slot $\ell$ owns columns $12\ell$ to $12\ell+11$, and columns 24 to 27 hold the hash calls. A node slot has $Z_0,Z_1,M_a,M_b,M_c,M_2,M_3,\mathsf{T}$, two bit columns and two wire columns. A leaf slot has $Z_0,Z_1,Z_2,Z_x$, four pages, two bit columns and two quotient columns. In $Z_x$, error row $\rho$ of leaf $n$ and plane $s$ is row $852+33n+11s+\rho$.

Both wire columns have $\mathsf{a},\mathsf{b},\mathsf{c}$ in field lanes 0 to 8. The first also has $\mathsf{I}$ in lanes 9 to 11 and quotients in lanes 12 to 14. Its rows $4u$ carry the tests on hash lanes, the even rows of the second carry the tests on the 512 bit lanes, and the other 1,620 rows are gate rows.

The 16 bit rows of $o_n$ hold bit $2r$ of word $w$ in row $r$, lane $2w$, and bit $2r+1$ in lane $2w+1$. Multiplying by $2+X$ puts the words at the odd coefficients.
