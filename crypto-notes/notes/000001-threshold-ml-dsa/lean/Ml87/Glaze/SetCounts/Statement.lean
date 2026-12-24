import Ml87.Glaze.SetCounts.Statement.KeyControls
/-! # Glaze with a count for each signer set, on ML-DSA-87

Lemmas 4 and 5 of proofs/glaze-set-counts.md and their join, at the constants of ML-DSA-87 and on rows 5 to 8 and 12 of its Table 2, where row 12 lies outside
the conditions of its Theorem 6. **No claim bounds forgery.**
The files are copies of those in `Glaze/SetCounts`, whose `Statement.lean` lists the further premises and all that is outside. `Embed`, `Joined` and
`KeyControls` hold the claims that are new at this
format: 15 polynomials with 7 in the first part, even cosets from the widths `√32 · 941` and 941 on, the peak 682, and keys of the widths 1.0 and 0.663. `Key`, `Counts` and `Slots` read no constant of a format, `Rows` holds
both formats, and their claims serve as steps. MLWE with continuous errors at these widths is an assumption of its own, below the widths of the standard's key, so category 5 is not reached. -/
