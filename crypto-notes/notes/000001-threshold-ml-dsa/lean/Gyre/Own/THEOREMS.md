# Theorems of this folder

Design or topic: Majority Gyre, Gyre on a log.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`terms`](Main.lean#L9) | [`Terms`](Statement.lean#L41) | In every world, each term of ML-DSA-65's MLWE in the bounds for short masks equals the advantage of a written solver against decision MLWE at the masks' own width (uniform on 576 and on 18 values), also for the second solver of the strong form. | 499 |
| [`reads`](Main.lean#L8) | [`Reads`](Statement.lean#L39) | A sample at the masks' width has the distribution of A m - m', the one value through which a rejected attempt reads its masks. | 29 |
| [`static`](Main.lean#L10) | [`Static`](Statement.lean#L50) | The bound of Gyre.Engine.Main.unforgeable (static f < T/2, ideal links, classical queries), with MLWE at the masks' own width in place of ML-DSA-65's instance. | 1045 |
| [`strong`](Main.lean#L12) | [`Strong`](Statement.lean#L54) | The bound of Gyre.Engine.Main.strongUnforgeable, with both terms an attempt at the masks' own width. | 1118 |
| [`resharing`](Main.lean#L14) | [`Resharing`](Statement.lean#L62) | The bound of Gyre.Reshare.Main.unforgeable, with MLWE at the masks' own width. | 1093 |
| [`falls`](Main.lean#L16) | [`Falls`](Statement.lean#L66) | The bound of Gyre.Adaptive.Main.unforgeable (adaptive corruption of one committee, ideal links), with MLWE at the masks' own width. | 1177 |
| [`toStandard`](Main.lean#L18) | [`ToStandard`](Statement.lean#L70) | The bound of Gyre.Standard.Main.short (bytes, FIPS 204's internal functions), with MLWE at the masks' own width. | 1866 |
| [`onLog`](Log.lean#L29) | [`OnLog`](Log.lean#L16) | In the bounds on Gyre on a log where the adversary calls the hash on omega, with ideal or partly hashed digests, each term of ML-DSA-65's MLWE equals a term at the masks' own width, whose solver meets the same count of calls and reads; work and draws are not counted. | 6649 |
| [`circuits`](Quantum.lean#L48) | [`Circuits`](Quantum.lean#L33) | Around a quantum adversary, each named circuit for ML-DSA-65's MLWE in the ordinary bounds on ideal links has a twin for the masks' own width with the same advantage, queries, layers and classical calls. | 653 |
| [`oneTyped`](Links.lean#L80) | [`OneTyped`](Links.lean#L34) | Around a quantum adversary of the typed party with one record on real links, each named circuit for ML-DSA-65's MLWE has a twin for the masks' own width with the same advantage, both with private oracles (the same queries of five values, layers and classical calls) and with any keyed family in their place (the same queries and layers, and no oracle). | 1829 |
| [`manyTyped`](Links.lean#L82) | [`ManyTyped`](Links.lean#L39) | Around a quantum adversary of the typed party with many records and resharing on real links, each named circuit for ML-DSA-65's MLWE has a twin for the masks' own width with the same advantage, both with private oracles (the same queries of five values, layers and classical calls) and with any keyed family in their place (the same queries and layers, and no oracle). | 2171 |
| [`oneOnBytes`](Links.lean#L86) | [`OneOnBytes`](Links.lean#L44) | Around a quantum adversary of the party on bytes with one record, on each table of the translator, each named circuit for ML-DSA-65's MLWE has a twin for the masks' own width with the same advantage, both with private oracles (the same queries of five values, layers and classical calls) and with any keyed family in their place (the same queries and layers, and no oracle). | 2669 |
| [`manyOnBytes`](Links.lean#L89) | [`ManyOnBytes`](Links.lean#L49) | Around a quantum adversary of the party on bytes with many records and resharing, on each table of the translator, each named circuit for ML-DSA-65's MLWE has a twin for the masks' own width with the same advantage, both with private oracles (the same queries of five values, layers and classical calls) and with any keyed family in their place (the same queries and layers, and no oracle). | 3085 |
| [`inTotal`](Links.lean#L92) | [`InTotal`](Links.lean#L55) | Under each key of the translator's table, the term for ML-DSA-65's MLWE in Gyre.Prf.Records.Main.totalOnBytes equals the advantage against decision MLWE at the masks' own width of a named circuit that keeps the adversary's queries and layers and holds no oracle. | 3366 |
