// The words that all runs of a circuit share: four challenges; for B and O the PRF keys and the height at which the epoch
// changes; for a table the coordinates of each slice's point that lie inside a run
static int inside(const Table &t) { return lgc(slicew(t)) + t.a; }
static int common(int table) { return table < 0 ? 9 : 4 + SH.t[table].slices * inside(SH.t[table]); }
// words that a run exports
static int exports(int table) { return table < 0 ? 3 : 4 + SH.t[table].slices + (table != WORDS) * 3 + (table == TAGS) * 2; }
