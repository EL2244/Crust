# One cell of the compressed oracle, in Lean

[CellLeak.lean](CellLeak.lean) proves Lemma 7 of [One proof for many blocks, without recursion](../../../notes/recursion/flat-block-seal.md), which gives the constants in that page's quantum extraction bound. It builds on [OperatorBounds.lean](../../quantum-proofs/quantum-layer-ledger-bounds/OperatorBounds.lean).

The statement to read is `Kit.one_cell`. The cell is spanned by the values of one oracle input and by $\perp$, the query multiplies the values by a balanced sign, and $P$ projects on a set of values of density at most $\delta$. The environment has a finite orthonormal basis, so a state is a family of vectors of the cell, and squared norms add. `balanced` gives such a sign, and `leak_from_empty` shows that a query takes the empty cell into $P$ with squared norm exactly the density.

The parts are proved for any `Cell`: an inner-product space with orthonormal vectors $\varphi$ and $\perp$, a unitary `O` that fixes $\perp$ and takes $\varphi$ to an orthogonal vector, and a projector `L` that commutes with `O` and kills $\perp$. There $\delta$ is $\Vert L\varphi\Vert^2$.

| Theorem | What it says | On the page |
|-|-|-|
| `cell_leak_reflect` (OperatorBounds.lean), `reflect_leave` | $\Vert P\mathsf{S}(1-P)\Vert^2$ and $\Vert(1-P)\mathsf{S}P\Vert^2$ are at most $2\delta$ | Lemma 7(a) |
| `hat_enter`, `hat_leave` | $\Vert P\hat{\mathsf{V}}(1-P)\Vert^2$ and $\Vert(1-P)\hat{\mathsf{V}}P\Vert^2$ are at most $3\delta$ | Lemma 7(b) |
| `physical_enter` | $\Vert P\mathsf{V}(1-P)\psi\Vert^2\le(2\delta+4\delta^2)\Vert\psi\Vert^2$ if $\psi$ is orthogonal to $\varphi$ | Lemma 7(c) |
| `physical_record` | $P\mathsf{S}\psi=P\psi+\langle\perp,\psi\rangle P\varphi$ for such $\psi$ | Lemma 7(d) |

There is no model of a run, and Theorem 2 is proved on the page.
