# Theorems of this folder

Design or topic: Graupel.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Count

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`skew_pairs`](Count/Main.lean#L8) | [`SkewPairs`](Count/Statement.lean#L24) | Sets of one or two points, each disjoint from its own partner set of at most b points and meeting every later partner set, number at most (b + 2) choose 2. | 8 |
| [`count`](Count/Main.lean#L11) | [`Count`](Count/Statement.lean#L106) | With f <= m = N - T corrupt parties, sound verdicts and all honest parties reachable, one coordinator that never clears or loses a verdict and leaves out the parties that a verdict names or strikes, unreachable parties, the held marks that fit and a cover of all marks sees at most a + (f - a + 2) choose 2 - 1 signer sets end in verdicts, where a = min (m - f) f; failures with no verdict are not counted. | 62 |
| [`lower`](Count/Main.lean#L13) | [`Lower`](Count/Statement.lean#L122) | Against any deterministic rule that leaves out at most m = N - T parties with T >= 2, a corrupt set of m parties, fixed after the run, gives a sound mark in each of the first (m + 2) choose 2 - 1 sessions. | 37 |
