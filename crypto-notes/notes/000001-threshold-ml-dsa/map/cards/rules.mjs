// What cards.mjs cannot read from a row alone. Rules name rows by their printed names, and most hold words of the pages.
// cards.mjs reports a rule that finds nothing, a card that a rule serves less often than before, and a figure that no page prints.

// A row takes the whole note of another row.
export const ALSO = {
  "Gyre, band opening": "Gyre, short masks on MLWE-65",
};

// A row takes one sentence from the note of another row: rows, note, sentence. A fourth member is shown in place of the sentence.
// A card that shows the other row too says the sentence once, unless it fits AGAIN.
export const AGAIN = /^(The count at the release|In this reading)/;
export const FAMILY = [
  [/^Helped Moulin$/, "Majority Moulin, plain or packed", /^The rows of majority/],
  [/^Helped Moulin$/, "Majority Moulin, plain or packed", /^With no repeated draw/],
  [/^Nilas, own widths/, "Nilas, at its own widths", /^In this reading/],
  [/^Helped Gyre, masks on/, "Helped Gyre, masks at their own width", /^The theorems? ha(s|ve) one committee/],
  [/^Nunatak, masks on/, "Nunatak, masks at their own width", /^The rows of Nunatak/],
  [/^Nunatak on cores/, "Nunatak on cores, masks on MLWE-65", /^The rows with short masks on cores/],
  [/^Nunatak on cores/, "Nunatak on cores, masks at their own width", /^These two rows and the two with the hash left alone/, "The row is for all seeds, one set-up and streams from KMAC."],
  [/^Nunatak on cores/, "Nunatak on cores, masks at their own width", /^Streams from AES/],
  [/^Stateless signer, masks/, "Stateless signer, masks at their own width", /^(The rows on four stateless parties|Both rows) take \d+ attempts in reach/],
  [/^(Pingo|Dealt Pingo)/, "Pingo, on a ramp", /^All rows of Pingo/],
  [/^Graupel, no dealer/, "Graupel, dealt key", /^The count at the release/],
];

// A row takes the premises of another row.
export const TAKES = [
  [/^Yedoma with eight corrupt$/, "Yedoma, 13 of 25, 12; all online"],
];

// Rows of the tables on the reductions' own work that belong to a row under another name.
export const OWN_WORK = {
  "Pingo, on a ramp": ["Pingo on a ramp, without the honest parties' work"],
  "Pingo, on stock pieces": ["Pingo on stock pieces, without the honest parties' work"],
  "Majority Moulin, plain or packed": ["Majority Moulin, plain, packed or helped", "Majority Moulin, with identification", "Majority and helped Moulin, adaptive, on ideal channels, behind finite codes"],
  "Helped Moulin": ["Majority Moulin, plain, packed or helped", "Majority and helped Moulin, adaptive, on ideal channels, behind finite codes"],
  "Gyre, short masks on MLWE-65": ["the same, masks on MLWE-65"],
  "Gyre, short masks at their own width": [String.raw`Gyre's online game, short masks, $\mathbf{t}$ shown`, "the same, masks at their own width"],
};

// The kind of a premise: a count or duty that no step enforces (open), the cipher of long streams, an instance on rung 3,
// another choice of the specification or setting, Lean's coarser count, or a reading of the proof. The first match counts,
// and the last rule lists the premises that a card shows with no kind.
export const KINDS = [
  ["streams", /^long streams/],
  ["choice", /^contributions to the key travel under a pad/],
  ["lean", /Lean's pays|with Lean's cubic terms/],
  ["open", /^[^(]*which no party counts|^hosts encapsulate only|^static corruption, and no resharing toward|few seeds give any one fresh string/],
  ["reading", /database|memory with quantum addresses|^a query on an opening costs|^the printed level of the test|^key generation as specified|database is free|free record|^advice priced|^the MAC is a random oracle|one guess tests one|^reruns of the attacker|^extraction errs|^one term on a 256-bit key|few long places of MSIS|^level and damping|^21 attempts in reach|list of holder sets is good/],
  ["choice", /^links? (keys|by|of key generation|secrets)|^keys (of the parties|for messages|and bonds)|^identity keys in|^posts signed|^kept encapsulations|^proofs that err|^a check field|^full packing|^static corruption|^the key comes from one run|^the root makes up to|^each run of the resharing|^each input under a pool key/],
  ["reading", /^the record of oracle calls|^an inner call at|^memory that is read in superposition/],
  ["choice", /^the three parties generate the key|^keys from an honest dealer/],
  ["open", /^one (set-up|set of|term of|run|exchange|attempt at|key generation|open statement)|^caps on the runs|callers compute|^no restart|^all honest parties approve|is named before it opens|named ahead|does not break later|^a cap of|^at most |sessions \(here|^a true chain|views can be named/],
  ["none", /^(\$2\^\{10\}\$ set-ups with|\$2\^\{15\}\$ committees|\$T - 1\$ parties are corrupt|a dealt key|a long-term seed|a message (counts once|may get)|all (errors get|parties keep)|corruption is static|each (call that opens|committee names|key stands|request that opens)|flag and response|marks are born|new vote keys|no (disk is restored|process is copied|row is|state is copied)|one (list of holders|live process|start of)|pools run on|sessions toss|the (engine's long streams|key is dealt|key serves|layout fits|lengths are|line is|same premise|standard's key))/],
];

// The setting of a plateau, from the name of its row and that of the card's row.
export const WHERE = [
  [/with identification \|/, " with identification"],
  [/, adaptive, on ideal channels.* \|/, " under adaptive corruption, on ideal channels"],
  [/\| Gyre, short masks/, " for the online game alone (the engine has no count)"],
];

// Margins under adaptive corruption that only the notes give: rows, sentence with the margin (to) or the loss in bits (less), and words.
// With no figure in the sentence the margin is that of the row.
export const SAID_ADAPTIVE = [
  [/^Rime on a ramp$/, /which gives (?<to>−[\d.]+) in gates/, "; a guess of the corrupt set; proof"],
  [/^Robust Frazil$/, /a proof that also sets KMAC,?.{0,120}? gives (?<to>−[\d.]+), while a guess of/],
  [/^Frazil( in two rounds)?$/, /also sets KMAC,.{0,160}? adaptive corruption lowers both rows to (?<to>−[\d.]+),/],
  [/^Serac$/, /a proof that also sets KMAC loses 0\.02 bit more and keeps the classical figures/],
  [/^Yedoma( with eight corrupt)?$/, /Under \[adaptive corruption\]\S+ both rows keep their margins if the proof sets KMAC/],
  [/^Nunatak on cores, masks on MLWE-65$/, /the margin stays at (?<to>−7[\d.]+) if KMAC is an oracle that the proof sets/],
  [/^Nunatak on cores, masks at their own width$/, /this row stays at (?<to>−?[\d.]+) if the proof sets KMAC/],
];

// Words of a note that speak of two rows, and the words for a card that shows one of them.
export const ALONE = [
  [/This row and the next take/, "The row takes"],
  [/this row and the next/g, "this row"],
  [/multiplies this error too/, "multiplies the online error"],
];

// Cards that show the block of another card with some of its margins: card, other card, rows, and whether the rows leave that card.
export const TWINS = [
  ["frazil-two", "frazil", /two rounds/, true],
  ["ogive-gauss", "ogive", /three signers, Gaussian/, false],
];

// The aggregates whose proofs hold a record of oracle calls.
export const LAYERS = /^(Two-layer|Two layers)/;

// Single phrases that cards.mjs looks for in names, cells, notes and the text between the tables. The two marks of instances may have no use.
export const READS = {
  next: /this row and the next/i,
  rises: /(?:online error rises|raise the online error) to (?:about |at most )?(\$2\^\{-\d+\}\$)/,
  runs: /a cap on runs alone allows .*? keys, which gives ([\d.]+)(?:, ([\d.]+) and ([\d.]+))?/,
  apart: /with the reductions' replay of them.* add \[a fixed part\]/,
  uncounted: /counts? of attempts (and of links )?that no party keeps/,
  kemRows: /^(Majority Moulin, plain|Helped Moulin$|Unaided Moulin$|Graupel, no dealer|Gyre, short masks at|Gyre, band opening)/,
  kem: /^At \$2\^\{26\}\$ ciphertexts this term binds/,
  kemBits: /margins by 3 to 4 bits/,
  resharings: /\$2\^\{26\}\$ times (at|for) \$2\^\{15\}\$ resharings/,
  purpose: /this duty,? the adaptive margin/,
  range: /beyond the range of the estimator's fits/,
  error: /ended with an error/,
  root: /the last column of Table \d+/,
};

// Sentences of the cards themselves.
export const WORDS = {
  calls: "Calls of honest provers and verifiers count as the attacker's.",
  cap: "a cap of $2^{38}$ on encapsulations, which no step enforces (here the $2^{64}$ for each key that a cap on runs alone allows)",
  error: " is one on which an attack of the estimator ended with an error.",
  kem: "Under adaptive corruption with quantum queries the term on ML-KEM binds at depth $2^{64}$, by 3 to 4 bits at 17 of 25 with $2^{15}$ resharings.",
  kmac: "; KMAC as an oracle that the proof sets; proof",
  purpose: " This needs callers that compute the purpose of each link key, which the code does not enforce, and without them that margin is −16.7.",
  range: " has a block size beyond the range of the estimator's fits.",
  root: "the margin under the square-root rule",
};
