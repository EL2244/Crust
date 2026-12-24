// The need: a sentence that the reader fills in, and the answer to it.
const Need = (() => {
  // Four needs are read off the key generation, the margin rows and the priced rows.
  for (const [id, name, os] of [["dealer", "Who makes the key", [["g-none", "no dealer"], ["g-dealer", "a dealer"]]], ["quantum", "Quantum queries", [["q-yes", "a theorem"], ["q-no", "no theorem"]]], ["gap", "Margin", [["g-five", "within 5 bits"], ["g-more", "more than 5 bits"]]], ["work", "Work", [["w-100", "under 100 ms"], ["w-more", "more"]]]]) A.set(id, axis(id, name, false, os));
  // Each limit runs from the strictest choice to the loosest. A choice allows its option and all better ones, but robust does not count as identifying the cheater.
  const LIMITS = [
    { id: "rounds", add: "rounds", any: "rounds", say: { "t-one": "one round", "t-two": "at most 2 rounds", "t-few": "under 10 rounds" }, loose: "any number of rounds" },
    { id: "failure", add: "lies", any: "after a lie", say: { "b-robust": "robust: a signer's lie cannot stop signing", "b-public": "public identifiable abort", "b-local": "identifiable abort" }, loose: "a plain abort" },
    { id: "rung", add: "assumptions", any: "assumptions", say: { "a-1": "standard primitives alone (rung 1)", "a-2": "the standards' assumptions alone (to rung 2)", "a-2*": "with ML-DSA-87's and ML-KEM-1024's problems (to rung 2*)", "a-3": "the same lattice problems (to rung 3)", "a-4a": "well-studied problems (to rung 4a)" }, loose: "any post-quantum assumption" },
    { id: "gap", add: "a margin", any: "margin to a stock key", say: { "g-five": "a margin within 5 bits" }, loose: "any margin" },
    { id: "quantum", add: "a quantum theorem", any: "quantum attackers", say: { "q-yes": "a theorem for quantum queries" }, loose: "a classical theorem" },
    { id: "hash", any: "hash in the proof", say: { "h-plain": "a proof that leaves the hash alone" }, loose: "a proof that programs the hash" },
    { id: "adapt", add: "adaptive corruption", any: "time of corruption", say: { "d-mobile": "mobile corruption", "d-adaptive": "adaptive corruption" }, loose: "static corruption" },
    { id: "dealer", add: "no dealer", any: "making the key", say: { "g-none": "no dealer makes the key" }, loose: "a dealer at set-up" },
    { id: "keygen", add: "resharing", any: "moving the key", say: { "k-reshare": "the key can move to new holders" }, loose: "a key that stays" },
    { id: "work", add: "work", any: "a signer's work", say: { "w-100": "under 100 ms of work" }, loose: "more work" },
    { id: "evidence", add: "evidence", any: "evidence", say: { lean: "proved in Lean", cited: "proved or published, with no ideas" }, loose: "ideas too" },
  ].filter((l) => A.has(l.id) && (l.id !== "dealer" || A.has("keygen")) && (l.id !== "work" || D.schemes.some((s) => list(s.costs).some((c) => c.work != null))));
  const ONE = ["v-one-key"], SHORT = [...ONE, "v-certified-key", "v-member-list"];
  // What the verifier checks, with the life of the key: [key in the address, what is checked, the verifiers that fit, whether the key lasts].
  const EACH = ["v-list", "v-proof"], CHECKS = [["one", "single", ONE, true], ["short", "single", SHORT, false], ["lasting", "stock", [...ONE, ...EACH], true], ["stock", "stock", [...SHORT, ...EACH], false], ["", "", null, false], ["any", "", [...ONE, ...EACH, "v-own"], true]];
  const SEES = [["single", "one stock signature"], ["stock", "stock signatures, or a proof of them"], ["", "anything, stock or not"]], checks = (sees, lasts) => (CHECKS.find((c) => c[1] === sees && c[3] === lasts) ?? CHECKS[4])[0];
  const STOPS = [
    ["Whole map", {}, ""],
    ["FROST's promise", { rely: "nobody", ck: "one", f: "rounds:t-two" }, "FROST gives this for 96 bytes, in one round after the message. Under ML-DSA the rejection test stands in the way, and one round meets a lower bound of its own, so this stop allows two."],
    ["Keys that end", { rely: "nobody", ck: "short", f: "rounds:t-two" }, "A key that ends before it leaks can skip the test, and the verifier must learn each new key. The published TALUS caps its key, with other holders’ help."],
    ["More rounds", { rely: "nobody", ck: "one" }, "A long-term key keeps the rejection test. With more rounds the test can be hidden or opened, and in MPC most bytes then go to preparing the nonce."],
    ["Standards alone", { rely: "nobody", ck: "one", f: "rung:a-2" }, "Assume no more than the standards do. For many unaided signers only ideas on oblivious transfer reach this far."],
    ["A majority", { rely: "majority", ck: "one", f: "rung:a-2" }, "Under the same assumptions, an honest majority prepares the nonce for tens of kilobytes."],
    ["The open corner", { only: "open" }, "We know of no design that reaches it and no bound that bars it."],
  ];
  const KEYS = ["n", "rely", "ck", "who", "f", "only"], rank = (a, o) => A.get(a).options.findIndex((x) => x.id === o);
  const read = (p) => { const [t, n] = SIZES.find((z) => z.join("-") === p.n) ?? [17, 25];
    const rely = RELY.find((r) => r.id === p.rely) ?? RELY.at(-1);
    return { t, n, rely, k: rely.k(t, n), ck: CHECKS.find((c) => c[0] === (p.ck || "")) ?? CHECKS[4], out: rely.id === "outsider" || !rely.id, who: p.who || "", lim: Object.fromEntries((p.f || "").split(",").filter(Boolean).map((x) => x.split(":")).filter(([a, o]) => A.has(a) && rank(a, o) >= 0)) }; };
  const now = () => read(st), pack = (lim) => Object.entries(lim).map((x) => x.join(":")).join(",");
  const half = (x) => Math.floor((x - 1) / 2), third = (n) => Math.floor((n - 1) / 3);
  // Whom a design may rely on besides one honest signer. A design that relies on less serves too.
  const RELY = [{ id: "outsider", say: "an outsider", k: (t) => t - 1, has: ["c-all-but-one"] }, { id: "majority", say: "a majority of the signers", k: (t, n) => Math.min(half(t), third(n)), has: ["c-all-but-one", "c-helpers", "c-half", "c-third"] },
    { id: "helped", say: "other key holders", k: (t, n) => Math.min(t - 1, half(n)), has: ["c-all-but-one", "c-helpers"] }, { id: "nobody", say: "nobody", k: (t) => t - 1, has: ["c-all-but-one"] }, { id: "own", say: "anyone but an outsider", k: () => 0 }, { id: "", say: "anyone", k: () => 0 }];
  const BY = { "c-all-but-one": (t) => t - 1, "c-helpers": (t, n) => Math.min(t - 1, half(n)), "c-half": (t) => half(t), "c-third": (t, n) => Math.min(t - 1, third(n)), "c-passive": () => 0 };

  const firstShort = new Map();
  for (const s of [...D.schemes].sort((a, b) => (b.lead ?? 3) - (a.lead ?? 3))) firstShort.set(s.short, s.id);
  const name = (s) => (s.kind === "published" && s.name.length <= 18 ? s.name : s.short && !/( \+|…| under| with| on)$/.test(s.short) && firstShort.get(s.short) === s.id ? s.short : s.name);
  const renews = (s) => list(s.attrs.verifier).some((v) => v === "v-certified-key" || v === "v-member-list");
  const alone = (s) => list(s.attrs.verifier).some((v) => v === "v-list" || v === "v-proof");
  const theirs = (s) => s.kind === "published", late = (N) => !!N.lim.adapt && N.lim.adapt !== "d-static", robust = (N) => N.lim.failure === "b-robust";
  // Where other key holders help, 13 of the 25 sign, so that all signers but one can be corrupt.
  const helpedAt = (N) => (!/nobody|outsider/.test(N.rely.id) ? D.cells.find((c) => c.bears === "helpers" && c.column?.[1] === N.n && c.column[0] !== N.t)?.column : undefined);
  // With no reliance stated, a price counts from the majority's number of corrupt signers, as on the tiles.
  const least = (N) => N.k || RELY[1].k(N.t, N.n);
  const cost = (s, what, N, k) => { const at = (z, f) => price(s, what, z, false, f, N.out), h = own(s) && helpedAt(N);
    const zs = N.rely.id === "helped" ? [h, [N.t, N.n]] : [[N.t, N.n], h];
    return hard(zs.reduce((r, z) => r || (z && at(z, k ?? least(N))), undefined) || (N.k ? undefined : at([N.t, N.n], 0)), N, s); };
  /** A need may call up another row of costs: the price with parties left out, or that of the form for adaptive corruption. A price for calm alone stands apart under a robust need. */
  function hard(r, N, s) {
    if (!r || !s) return r;
    const when = robust(N) ? "b-robust" : late(N) ? "late" : "", row = (what) => list(s.costs).find((c) => c.when === when && c.what === what && c.t === r.t && c.n === r.n), b = when && row("bytes-later");
    if (b) return r.what === "bytes-later" ? { ...b, calm: robust(N) ? r.value : undefined } : r.what === "bytes-online" ? (b.online != null ? { ...r, value: b.online, whole: b.value, tag: b.tag } : { ...r, apart: true, still: true }) : r.what === "rounds-online" ? row(r.what) ?? r : r;
    return robust(N) && optionsOf(s).calm && r.what !== "verify-bytes" ? { ...r, apart: true, still: true } : r;
  }
  // data.options says where Lean reaches an option, with the limit that security/coverage.md gives.
  const OPTION = { adapt: "adaptive corruption", keygen: "resharing", failure: "progress or blame", quantum: "quantum queries", dealer: "key generation" }, inLean = (s, a) => optionsOf(s).lean?.[a];
  const unshown = (s, N) => (N.lim.evidence !== "lean" ? [] : Object.keys(OPTION).filter((a) => N.lim[a] && !(a === "dealer" && list(s.attrs.keygen).join() === "k-own") &&
    (inLean(s, a) == null || N.lim[a] === "d-mobile" || (a !== "dealer" && N.lim.dealer && /\bdeal/.test(inLean(s, a))) || (a === "adapt" && (N.lim.quantum ? inLean(s, "both") == null : N.lim.keygen && /one committee/.test(inLean(s, a)))))));
  const reach = (s, N) => (N.lim.evidence === "lean" ? Object.keys(OPTION).filter((a) => N.lim[a] && inLean(s, a)).map((a) => OPTION[a] + " in Lean " + inLean(s, a)) : []);
  const by = () => st.y ?? "", row = (s, N = now()) => { const what = by() || (alone(s) ? "verify-bytes" : "bytes-later"), p = N.tile?.get(s), e = enclave(s, N), r = e && /later|online/.test(what) ? { ...e, what, value: /^bytes/.test(what) ? e.value : e.rounds, least: /^bytes/.test(what) } : p?.what === what && !p.near ? p : cost(s, what, N); return r && alone(s) && r.t !== N.t ? undefined : r; }; // a certificate counts at its quorum alone
  const ENTRIES = new Map();
  for (const c of D.cells) for (const e of list(c.entries)) ENTRIES.set(e.scheme, [...(ENTRIES.get(e.scheme) ?? []), { ...e, cell: c }]);
  /** The clauses of some texts, each once. A clause that only spells out an earlier one goes last. */
  const words = (x) => plain(x).toLowerCase().split(/[ ,]+/).filter((w) => w.length > 2 || /\d/.test(w)).map((w) => w.replace(/s$/, "")), within = (a, b) => { const u = words(a), v = words(b); return u.every((w) => v.includes(w)); };
  const clauses = (xs) => { const all = xs.filter(Boolean).flatMap((x) => x.split(/; (?![^(]*\))/)).map((x) => x.trim()).filter(Boolean); const once = all.filter((x, i) => !all.slice(0, i).some((y) => within(x, y))), more = (x, i) => once.slice(0, i).some((y) => within(y, x));
    return [...once.filter((x, i) => !more(x, i)), ...once.filter(more)]; };
  /** Conditions are worded for 25 holders where a design is priced there. At another size the clauses with figures stay on the card. */
  const forSize = (s, x, r) => (x && r?.n && r.n !== 25 && list(s.costs).some((c) => c.n === 25) ? x.replace(/,? (here )?all 25\b/g, (g, h) => (h ? "" : g.replace("25", "N"))).replace(/^all 25\b/, "all N").split("; ").filter((y) => !/\d ?[kM]B|\b(13|17|25)\b|\b(eight|nine) (sign|left|helpers)/.test(y)).join("; ") : x);
  for (const s of D.schemes) if (!own(s)) for (const c of [...list(s.costs), ...list(s.stated)]) c.paper = true;   // only a paper's figure may name another size in its tag
  const elsewhere = (r) => !!r && (r.near || (/\d of \d|[TN] = \d/.test(r.tag ?? "") && r.paper && !bareSize(r.tag).includes(r.t + " of " + r.n)));
  const everyone = (s) => !!s.all_sign || (theirs(s) && list(s.attrs.verifier).join() === "v-own" && [...list(s.costs), ...list(ENTRIES.get(s.id))].some((c) => /multisignature|all sign/.test(c.tag ?? "")));
  const dealt = (s, N) => (N.lim.dealer && optionsOf(s).dealt) || "";   // with no dealer asked, a price that was run on a dealt key stands under a condition
  /** An asked option that the design has only as a sketch or in part. */
  const soft = (s, N) => { const o = optionsOf(s).soft ?? {}; return (N.lim.keygen && o.keygen) || (robust(N) ? o.robust : N.lim.failure && o.blame) || ""; };
  const lent = (s, x, N) => N.out && own(s) && leans(s) && x.needs === "outside";   // an outsider's price counts where an outsider is allowed
  const level87 = (s, r) => (own(s) ? /87/.test(r?.level ?? "") : !!offLevel(s, r) || /Falcon/.test(r?.tag ?? ""));
  /** Why a price takes no first place, or nothing. */
  function bar(s, N, r = row(s, N)) {
    const b = cost(s, alone(s) ? "verify-bytes" : "bytes-later", N);
    if (!r || !b || (both(N) && !cost(s, "bytes-later", N))) return "no full price";
    for (const x of [b, r]) { const why = x.short ? "short of the goal" : x.still ? "priced when nobody is left out" : own(s) && x === b && x.how === "estimated" ? "estimated, with no run at this size" : x.least ? "a part of the price" : elsewhere(x) ? "another size" : (x.f ?? N.t) < least(N) ? "fewer corrupt" : level87(s, x) || offLevel(s, x) ? "another level" : x.apart && !lent(s, x, N) ? optionsOf(s).bar ?? "a narrower task" : ""; if (why) return why; }
    return optionsOf(s).bar || soft(s, N) || (dealt(s, N) && "run on " + dealt(s, N)) || (under(s, true)?.lent && N.lim.gap ? "no margin row" : "") || (theirs(s) && (/holds the key/.test(r.tag ?? "") || (s.trusts && (briefCard(s) || !N.out))) ? "an outsider holds the key" : "") || (firm(s) ? "" : "a sketch");
  }
  const whole = (s, N) => (bar(s, N) ? null : row(s, N));
  // Where lists and proofs are allowed, bytes sent and bytes read count together.
  const both = (N) => !by() && N.ck[1] !== "single", worth = (s, N) => { const r = row(s, N); return r && both(N) ? (cost(s, "bytes-later", N)?.value ?? (r.what === "bytes-later" ? r.value : 3309)) + (cost(s, "verify-bytes", N)?.value ?? (r.what === "verify-bytes" ? r.value : 3309)) : r?.value; };   // a missing figure counts as one signature
  function bears(s, N) {
    const c = list(s.attrs.corrupt), r = cost(s, "bytes-later", N), fs = list(s.costs).filter((x) => !x.when && (N.out || x.needs !== "outside") && x.what === "bytes-later" && x.t === N.t && x.n === N.n && x.f != null && !elsewhere(x)).map((x) => x.f);
    return c.join() === "c-passive" ? 0 : r?.f ?? (fs.length ? Math.max(...fs) : Math.max(0, ...c.map((o) => BY[o]?.(N.t, N.n) ?? 0)));
  }
  // A design of ours counts at a size for which the map prints its price. A published scheme counts up to the group that it serves.
  const entered = (s, N) => list(ENTRIES.get(s.id)).filter((e) => e.on_size && e.cell.column?.[1] === N.n && (N.out || leans(s) || list(e.cell.region?.outside).join() !== "yes")), tried = (r) => /^one (attempt|run)/.test(r?.form ?? "");   // a form with an outsider counts where one is allowed
  const fits = (s, N) => idea(s) || (!everyone(s) && !(half2(s) && !N.out && N.n < 2 * N.t - 1) && (!!cost(s, "bytes-later", N, 0) || (own(s) ? !!cost(s, "verify-bytes", N, 0) && alone(s) : !(s.upto < N.n))));
  /** The enclave form of TALUS, where it alone meets a need on rounds or the need names an outsider alone. */
  const enclave = (s, N) => { const e = s.id === "talus" && N.out && ((rank("rounds", N.lim.rounds) >= 0 && rank("rounds", N.lim.rounds) < rank("rounds", "t-two")) || N.rely.id === "outsider") && list(ENTRIES.get(s.id)).find((x) => /^enclave/.test(x.tag ?? "") && !outside(x.cell, N)); return e ? { what: "bytes-later", value: e.bytes, online: e.bytes, least: true, how: e.how, tag: e.tag.replace(" signers not", " corrupt signers not") + "; about $2^{14}$ attempts a key", rounds: e.rounds } : undefined; };
  /** The rounds that the map prints for a design: those of its priced row, else those of its cell's entry, else as its paper states them. */
  const turns = (s, N) => { const b = own(s) && cost(s, "bytes-later", N), e = entered(s, N).find((x) => x.rounds != null && (!own(s) || x.f == null || x.f >= N.k));
    if (s.id === "talus") return enclave(s, N) ? { what: "rounds-online", value: enclave(s, N).rounds } : cost(s, "rounds-online", N) ?? price(s, "rounds-online", [13, 25]);
    if (b) return formRounds(s, b, N);
    return cost(s, "rounds-online", N) ?? (e && { what: "rounds-online", value: e.rounds }) ?? (own(s) ? undefined : price(s, "rounds-online", [N.t, N.n], true, 0, N.out) ?? quoted(s, "rounds-online", N.t)); };
  const formRounds = (s, r, N) => { const same = (c) => c.t === r.t && c.n === r.n, rs = list(s.costs).filter((c) => c.what === "rounds-online" && same(c) && !c.when), e = list(ENTRIES.get(s.id)).find((x) => same(x) && x.rounds != null && Math.abs(x.bytes / (r.calm ?? r.value) - 1) < 0.02);
    return hard(rs.find((c) => c.tag && c.tag === r.tag) ?? (e && { what: "rounds-online", t: r.t, n: r.n, value: e.rounds }) ?? rs.find((c) => !!c.other === !!r.other && String(c.level) === String(r.level)) ?? rs[0], N, s); };
  const steps = (s, N) => { const r = cost(s, "bytes-later", N); return (typeof r?.rung === "string" ? raise(s, [list(s.rung?.core).at(-1) ?? "–", r.rung]) : rungs(s, r)) ?? []; }, // a row may name a rung of its own for the machinery
    ladder = (s, N) => steps(s, N).filter((x) => x !== "–").sort((a, b) => rank("rung", "a-" + a) - rank("rung", "a-" + b)).at(-1) ?? ""; // the farther of the two rungs
  const denies = (s, a) => optionsOf(s).deny?.[a] ?? "";   // an option that the design's own words take back
  /** A number of bits with its sign, to one decimal. */
  const signed = (x) => (x < 0 ? "−" : "+") + Math.abs(x).toFixed(1);
  // A way round is judged under the need that it leads to.
  const asIf = (change, f) => { const was = st; st = Object.fromEntries(Object.entries({ ...st, ...change }).filter(([, v]) => v)); try { return f(); } finally { st = was; } };

  // ----- margins, read from the columns of the security tables -----
  /** A design's own row, with its distance in bits to one stock key. Lists and aggregates have a level in place of a margin. */
  const ownRow = (s) => { const g = margin(s), lv = !g && list(s.security?.margins).find((x) => x.level && !x.lent && figured(x.gates)); return g ?? (lv ? { bits: num(lv.gates) - STOCK, row: lv, level: true } : undefined); };
  const span2 = (x) => (/ to /.test(x ?? "") ? x.split(" to ").map(num) : []);
  /** The premises of a row, with the level without each. One that no step enforces binds, and so does a step on paper where Lean is asked. */
  const props = (x) => list(x?.premises).map((p) => { const at = span2(p.gates), deep = [p.d40, p.d64].map(span2).filter((y) => y.length);
    return { p, at, fall: at[0] - at[1] || 0, deep: Math.max(0, ...deep.map(([u, v]) => u - v)), binds: !!p.open || (p.kind === "lean" && now().lim.evidence === "lean") }; });
  const loose = (x) => props(x).filter((y) => y.binds && (y.fall >= 5 || y.at[1] - STOCK <= -5)).sort((a, b) => b.fall - a.fall)[0], falls5 = (s) => { const y = loose(ownRow(s)?.row); return y && y.at[1] - STOCK <= -5 ? y : undefined; };
  const without = (y) => Math.round(y.fall) + " bits lower without " + (y.p.open ? "a premise that no step enforces" : "a step that is on paper alone");
  const onAes = (s) => props(ownRow(s)?.row).filter((y) => y.p.kind === "streams").sort((a, b) => b.fall - a.fall)[0];
  /** What the row says on quantum queries. Under adaptive corruption a static row counts only where data.options names a proof for both together. */
  const quantum = (s) => { const m = ownRow(s), x = m?.row ?? {}, q = x.quantum ?? "", xs = figured(q) ? q.split(", ").map(num) : [], [first, own2] = String(x.evidence ?? "").split(/(?:^|; )quantum: /), ev = own2 == null || /^the same/.test(own2) ? first : own2;
    const both2 = m?.turned ? optionsOf(s).both : undefined, apart = !!m?.turned && !both2, sketch = /^sketch/.test(q) || /^sketch/.test(ev);
    const drop = Math.max(0, ...props(x).filter((y) => y.binds || y.p.kind === "reading" || (y.p.kind === "streams" && optionsOf(s).aes)).map((y) => y.deep)), free = /not charged|heuristic on the database/.test(ev);
    const low = xs.length && !m.level ? Math.min(...xs) + Math.min(0, m.turned ? m.bits - num(x.gates) : 0) - (both2?.lower ?? 0) : undefined;
    return { q, xs, sketch, apart, both: both2, drop, low, shown: xs.length > 0 && !sketch && !apart, unpaid: drop >= 5 || free || !!both2?.open || (!!optionsOf(s).aes && !!onAes(s)) }; };
  const sup = (x) => esc(x).replace(/(\d) bits/g, "$1\u00a0bits").replace(/\b2\^([−-]?\d+(?:\.\d+)?)/g, (_, e) => "2<sup>" + e.replace("-", "−") + "</sup>");
  const group0 = (x) => plain(x.setting).replace(/, (\d+)\b/, " with $1 corrupt").replace("; ", ", ");   // the size at which a row is read
  const two = (x) => /2\^\{-(\d+)/.exec(x ?? "")?.[1];
  /** The plateau of a design's row, under adaptive corruption where that is asked. */
  const plateau = (s) => { const m = ownRow(s), parts = String(m?.row?.plateau ?? "").split("; "), x = (m?.turned && parts.find((y) => /under adaptive corruption/.test(y))) || parts[0]; return optionsOf(s).plateau ? "plateau " + optionsOf(s).plateau : two(x) ? "plateau 2^−" + two(x) + (/for the [^,;(]* alone|without the honest parties' work/.exec(x)?.[0].replace(/^/, ", ") ?? "") : ""; };
  /** The margin in clauses: the figure with its setting, the second reading, quantum queries, premises, plateau and online error. The card has the row in full. */
  function bits(s, r) {
    if (!own(s) || idea(s)) return [];
    const m = ownRow(s), kin = list(s.security?.margins).filter((x) => x.lent && figured(x.gates)).sort((p, q) => num(p.gates) - num(q.gates))[0];
    if (!m) return [kin ? sup("no margin row of its own; the row of " + plain(kin.row) + " has " + (kin.level ? "level " + kin.gates + " of " + STOCK : kin.gates) + " bits at " + group0(kin)) : "no margin row"];
    const x = m.row ?? {}, q = quantum(s), core = String(x.rungs ?? "").split("; ")[0], text = (k) => x[k + "_html"] ?? rich(x[k]), late2 = m.turned ? x.adaptive.split("; ").slice(1).join("; ") : "";
    return [sup((m.level ? "level " + x.gates + " of " + STOCK + " bits" : "margin " + (m.gates ?? m.say) + " bits") + (x.setting ? " at " + group0(x) : "") + (m.reading ? ", under " + m.reading + " corruption" : "") + (m.dealt ? ", on a dealt key" : "") + ", classical" + (core ? (core === "1 or 2" ? ", core read on rung 2" : ", core on rung" + (/and/.test(core) ? "s " : " ") + core) : "")) + (x.signatures ? ", for " + text("signatures") + (/[a-z]/.test(plain(x.signatures)) ? "" : " signatures") : ""),
      m.alt && sup("or " + m.alt.gates + " bits" + m.alt.on + (loose(m.alt.row) ? ", " + without(loose(m.alt.row)) : "")),
      q.q && sup(q.xs.length ? "for quantum queries " + (m.level ? "levels " : "") + q.q.replace(", ", " and ") + " at depths 2^40 and 2^64" + (q.sketch ? ", by a sketch" : "") + (m.turned ? ", under static corruption" : "") + (q.both ? "; with adaptive corruption too, " + q.both.say : "") : "quantum queries: " + plain(q.q)),
      ...props(x).map(({ p, at, deep }) => sup("a premise" + (p.open && !/which no/.test(p.premise.split(" (here")[0]) ? " that no step enforces" : "") + ": " + plain(p.premise.split(" (here")[0]) + (at.length ? " (level " + at[1].toFixed(1) + " of " + STOCK + " without it)" : deep >= 1 ? " (up to " + Math.round(deep) + " bits for quantum queries)" : ""))),
      plateau(s) && sup(plateau(s)), two(x.online) && "online error " + text("online").replace("; ", ", for quantum queries "), late2 && "under adaptive corruption: " + rich(late2)].filter((y, i, all) => y && all.indexOf(y) === i);
  }
  /** The margin as one number. Brackets mark a related form's row, and a star marks conditions that the row lists. */
  const figure = (s) => { if (!own(s) || idea(s)) return ""; const m = ownRow(s), show = (b) => (Math.abs(b) >= 5 ? (b < 0 ? "−" : "+") + Math.round(Math.abs(b)) : b ? signed(b) : "0.0");
    if (!m) { const kin = list(s.security?.margins).filter((x) => x.lent && figured(x.gates)).map((x) => num(x.gates) - (x.level ? STOCK : 0)); return kin.length ? "(" + show(Math.min(...kin)) + ")*" : ""; }
    return show(m.bits) + (list(m.row?.premises).length || m.row?.plateau || two(m.row?.online) < 100 || m.dealt || m.reading === "static" ? "*" : ""); };
  /** What a reader must see of the margin without opening the row. */
  const readings = (s, N) => { const m = own(s) && ownRow(s); if (!m) return []; const y = loose(m.row), q = N.lim.quantum && quantum(s), a = optionsOf(s).aes && onAes(s);
    return [m.reading === "static" && "margin for static corruption", y && (y.fall >= 5 || m.bits > -5) && "margin " + without(y), q && q.shown && (q.both?.brief ?? (q.low <= m.bits - 0.5 && "margin " + signed(q.low) + " for quantum queries")), q && q.shown && q.drop >= 5 && "for quantum queries up to " + Math.round(q.drop) + " bits lower without a premise",
      a && a.fall >= 5 && "margin " + Math.round(a.fall) + " bits lower on AES", m.alt && "margin " + m.alt.gates + m.alt.on].filter(Boolean); };

  // ----- who serves the need -----
  const toil = (s, N) => { const r = cost(s, "bytes-later", N); return r && !/preprocessing aside|online part/.test(r.tag ?? "") ? extra(s, r, "work") : undefined; };   // at this size, with the preparation
  const pace = (v) => (v < 0.5 ? "t-zero" : v < 1.5 ? "t-one" : v < 2.5 ? "t-two" : v < 9.88 ? "t-few" : "t-many");
  function level(s, a, N) {
    if (idea(s) && /^(rounds|gap|quantum|work|rung)$/.test(a)) return 99;   // an idea has no figures and no rung
    const r = a === "rounds" && turns(s, N), g = a === "rung" ? steps(s, N).map((x) => rank(a, "a-" + x)).filter((k) => k >= 0) : [];
    if (a === "failure" && (denies(s, a) || (theirs(s) && /\babort\b/.test(cost(s, "bytes-later", N)?.tag ?? "")))) return rank(a, "b-abort");   // the form that is priced counts
    if (a === "keygen" && denies(s, a)) return rank(a, "k-dkg");
    if (a === "adapt" && denies(s, a) && N.lim.adapt === "d-adaptive") return rank(a, "d-static");
    if (a === "dealer") return list(s.attrs.keygen).some((o) => /^k-(dkg|new-key|own)$/.test(o)) ? 0 : 1;
    if (a === "quantum") { const m = ownRow(s); return +!(quantum(s).shown && m.reading !== "static" && !(N.lim.dealer && m.dealt)); }   // the theorem must cover the other needs too
    if (a === "gap") { const m = ownRow(s), q = N.lim.quantum && quantum(s); return +!(m && m.bits > -5 && !falls5(s) && m.reading !== "static" && !(N.lim.dealer && m.dealt) && (!q || !q.shown || (!(q.low <= -5) && !q.unpaid))); }
    if (a === "work") return +!(toil(s, N) < 100);
    if (tried(r) || r?.still) return 99;   // rounds are means over attempts, so the count of one attempt meets no need, nor does a count in calm under a robust need
    if (r) return rank(a, pace(r.value));
    // A signature can still come after a lie only if T honest parties remain, and a robust design need not identify the cheater.
    const ks = g.length ? g : list(s.attrs[a]).filter((o) => o !== "b-robust" || !/public|local/.test(N.lim.failure)).map((o) => rank(a, o === "b-robust" && N.n - N.k < N.t ? "b-abort" : o)).filter((k) => k >= 0);
    return ks.length ? (["rung", "trust"].includes(a) ? Math.max : Math.min)(...ks) : 99;
  }
  const capped = (s) => !!s.capped || (s.kind === "published" && list(s.attrs.life).join() === "l-capped");
  const deep = (s) => { const q = now().lim.quantum && quantum(s); return q && q.shown && q.low <= -5 ? q.low : undefined; };   // where quantum queries are asked, their margin counts too
  const tight = (s, N = now()) => own(s) && !level(s, "gap", N), weak = (s) => own(s) && !!(under(s, true) || falls5(s) || deep(s));
  function half2(s) { return s.kind === "published" && list(s.costs).some((c) => c.what === "bytes-later") && list(s.costs).filter((c) => c.what === "bytes-later").every((c) => /N \\ge 2T - 1/.test(c.tag ?? "")); }
  function fails(s, N = now()) {
    const out = [];
    if (!fits(s, N)) out.push("size");
    { const es = list(ENTRIES.get(s.id)).filter((e) => !outside(e.cell, N)); if (es.length && es.every(unproved)) out.push("proof"); }   // a point of reference meets no need
    if (N.rely.has && ((!idea(s) && bears(s, N) < N.k) || !(leans(s) || !list(s.attrs.corrupt).length || list(s.attrs.corrupt).some((o) => N.rely.has.includes(o)) || cost(s, "bytes-later", N)?.other))) out.push("k");
    if ((N.ck[2] && !list(s.attrs.verifier).some((v) => N.ck[2].includes(v))) || (N.ck[3] && capped(s))) out.push("ck");
    if (!N.out && leans(s)) out.push("out");
    if (N.who && s.kind !== N.who) out.push("who");
    for (const [a, o] of Object.entries(N.lim)) if (level(s, a, N) > rank(a, o)) out.push(a);
    if (!out.includes("evidence") && unshown(s, N).some((a) => !out.includes(a))) out.push("lean");   // evidence and option must hold in one theorem
    return out;
  }
  function why(s, N = now(), skip) {
    const all = fails(s, N).filter((x) => x !== skip), k = all.find((x) => x === "ck" || x === "out") ?? all[0], r = turns(s, N), word = (a) => A.get(a).options[level(s, a, N)]?.name ?? "not stated";
    if (idea(s) && /^(rounds|gap|quantum|work|rung|evidence|lean)$/.test(k)) return "an idea, with no figures";
    return { size: () => (everyone(s) ? "all sign, as written" : half2(s) && !N.out && N.n < 2 * N.t - 1 ? "needs N ≥ 2T − 1" : s.kind === "ours" ? "no price at " + N.t + " of " + N.n : s.upto_say ?? "priced up to " + s.upto + " parties"), k: () => { if (enclave(s, N)) return "T − 1 corrupt signers not covered"; const x = theirs(s) && any(s, N), f = x && x.f && !here(x, N) && bears(s, N) ? Math.min(x.f, bears(s, N)) : bears(s, N); return bears(s, N) >= N.k ? "needs helpers" : own(s) && entered(s, N).some((e) => e.f >= N.k && e.t !== N.t) ? "no price at " + N.t + " of " + N.n + " with " + N.k + " corrupt" : f ? f + " corrupt at most" : "passive only"; }, ck: () => (N.ck[3] && capped(s) ? "a capped key" : list(s.attrs.verifier).some((v) => SHORT.includes(v)) ? "its key ends" : "another verifier"), out: () => "needs an outsider", proof: () => "priced past its proof",
      who: () => (s.kind === "ours" ? "ours" : s.kind === "classical" ? "pre-quantum" : "published"), rounds: () => (r ? MEASURES["rounds-online"].show(r.value) + " rounds" + (tried(r) ? " an attempt" : r.still ? " in calm" : "") : "rounds not entered"), rung: () => "rung " + ladder(s, N), failure: () => denies(s, "failure") || (/public|local/.test(N.lim.failure) && list(s.attrs.failure).includes("b-robust") && level(s, "failure", N) >= rank("failure", "b-abort") && "robust, with no entry on identifying cheaters") || ({ abort: "aborts, and identifies nobody", "not stated": "not stated what follows a lie" }[word("failure")] ?? word("failure")),
      dealer: () => (list(s.attrs.keygen).length ? "needs a dealer" : "key generation not stated"), quantum: () => { const q = quantum(s), m = ownRow(s); return theirs(s) ? "quantum proof not entered" : !m ? "no margin row of its own" : q.sketch ? "quantum sketch only" : q.q === "no theorem" ? "no quantum theorem" : q.apart || m.reading === "static" ? "quantum figures for static corruption" : !q.shown ? "quantum not priced" : "quantum for a dealt key"; },
      gap: () => { const m = ownRow(s), q = quantum(s); return theirs(s) ? "margin not entered" : !m ? "no margin row of its own" : m.bits <= -5 ? "margin −" + Math.round(-m.bits) + " bits" + (m.level ? " at " + group0(m.row) : "") : falls5(s) ? "margin " + without(falls5(s)) : m.reading === "static" ? "margin for static corruption" : N.lim.dealer && m.dealt ? "margin for a dealt key" : q.low <= -5 ? "quantum margin −" + Math.round(-q.low) + " bits" : "quantum margin on premises"; },
      work: () => { const w = toil(s, N), q = theirs(s) && !briefCard(s) && quoted(s, "cpu-party", N.t), z = theirs(s) && !briefCard(s) && lapse(s, N), each = q && q.value / (tried(q) ? quoted(s, "accept", N.t)?.value ?? 1 : 1);   // what a paper states may pass 100 ms already
        return w == null ? (each >= 100 ? "about " + MEASURES["cpu-party"].show(+each.toPrecision(2)) + (/online/.test(q.form ?? "") ? " online alone" : " of work") + (q.t && q.t !== N.t ? " at T = " + q.t : "") + (tried(q) ? " (our sum)" : "") : z ? MEASURES["cpu-party"].show(z.value) + " elapsed" + (/GPU/.test(z.form ?? "") ? " on a GPU" : "") + (/one (attempt|run)/.exec(z.form ?? "")?.[0].replace(/^/, " for ") ?? "") + (at(z) && !here(z, N) ? " at " + at(z) : "") + (z.level && z.level !== "ML-DSA-65" ? " (" + z.level + (/^passive/.test(z.form ?? "") ? ", passive" : "") + (/an estimate[^;]*/.exec(z.form ?? "")?.[0].replace(/^/, ", ") ?? "") + ")" : "") + (/^online|[ ;]online\b/.test(z.form + "; " + z.source) ? ", online alone" : "") : "full work not entered") : MEASURES["cpu-party"].show(w) + " of work"; },
      hash: () => "hash " + word("hash"), keygen: () => denies(s, "keygen") || "no resharing", adapt: () => denies(s, "adapt") || (word("adapt") === "not stated" ? "time of corruption not stated" : "filed as " + word("adapt")), evidence: () => (theirs(s) ? "a paper" : /Lean/.test(s.mark_note ?? "") ? "a paper proof, with Lean for a part" : "a paper proof"), lean: () => "not shown in Lean: " + unshown(s, N).map((a) => OPTION[a]).join(" with ") }[k]?.() ?? (k ? word(k) : "");
  }
  const placed = D.schemes.filter((s) => (own(s) || theirs(s)) && list(s.cells).length), live = placed.filter((s) => !idea(s));
  const order = (N) => (a, b) => (worth(a, N) ?? 1e18) - (worth(b, N) ?? 1e18) || (a.lead ?? 3) - (b.lead ?? 3) || a.name.localeCompare(b.name);
  const lit = (s, N) => s.cells.some((c) => /^held/.test(C.get(c).verdict) && !outside(C.get(c), N));   // a design counts where its tile is lit
  const shownIn = (s, N) => s.cells.some((c) => !outside(C.get(c), N) && [C.get(c).first, C.get(c).second].includes(s.id)) * 2 + list(ENTRIES.get(s.id)).some((e) => e.show && !outside(e.cell, N));   // the ideas that tiles and tables name go first
  const serving = (N) => live.filter((s) => !fails(s, N).length && lit(s, N)).sort(order(N)), ideas = (N) => placed.filter((s) => idea(s) && !fails(s, N).length && lit(s, N)).sort((a, b) => shownIn(b, N) - shownIn(a, N) || (a.lead ?? 3) - (b.lead ?? 3) || a.name.localeCompare(b.name));
  const cheapest = (xs, N = now()) => xs.filter((s) => whole(s, N)).sort(order(N))[0];
  /** The figure of a design at this size, else at the nearest one. */
  const any = (s, N) => row(s, N) ?? N.tile?.get(s) ?? stated(s, by() || (alone(s) ? "verify-bytes" : "bytes-later"), N) ?? (by() ? quoted(s, by(), N.t) : undefined);
  const here = (r, N) => !!r && !elsewhere(r) && (!r.t || r.t === N.t || r.t === helpedAt(N)?.[0]) && (!r.n || r.n === N.n), shared = (s) => !everyone(s) && !/multisignature|all sign/.test(list(s.costs).map((c) => c.tag).join());
  /** Published schemes whose paper has a proof and whose price is whole, at their own level or size. */
  const paper = (s, N, early) => { const r = theirs(s) && !briefCard(s) && s.rung && any(s, N); const b = r && (stated(s, "bytes-later", N) ?? (list(s.attrs.verifier).includes("v-one-key") ? undefined : stated(s, "verify-bytes", N)));
    return b && !r.least && (!b.least || r.what === "bytes-online") && !early === !ahead(s) ? r : undefined; };
  const ahead = (s) => /a preview|thesis|slide/.exec(list(s.costs).filter((c) => c.what === "bytes-later").map((c) => c.tag).join() || list(s.costs).map((c) => c.tag).join())?.[0] ?? /preview|thesis|slide/.exec(list(s.costs).map((c) => c.tag).join())?.[0], passive = (s) => list(s.attrs.corrupt).join() === "c-passive";
  /** The figure that ranks a row, at its own size where none is entered at this one. */
  const total = (s, N) => { const r = any(s, N), part = (what) => (r.what === what ? r : cost(s, what, N) ?? stated(s, what, N))?.value; if (!r || !both(N)) return r?.value ?? 1e18;
    const a = part("bytes-later"), b = part("verify-bytes"); return a == null && b == null ? 1e17 : (a ?? 3309) + (b ?? 3309); };
  const grade = (s, r) => (/\d+-bit|ML-DSA-(44|87)|Falcon-512|\d+ bits (claimed|classical)/.exec([r?.tag, r?.level, ...list(s.costs).map((c) => c.level ?? c.tag)].join())?.[0] ?? "").replace(/bit$/, "bit level");
  // A figure for a larger group goes first only if it saves a fifth, and one for a smaller group goes last.
  const inPrint = (xs, N, early, sent) => { const key = (s) => { const r = any(s, N); return (sent ? r.value : total(s, N)) * (here(r, N) ? 1 : (r.t ?? r.n) >= N.t && (r.n ?? r.t) >= N.n ? 1.25 : 1e9); }; return xs.filter((s) => paper(s, N, early)).sort((p, q) => shared(q) - shared(p) || passive(p) - passive(q) || key(p) - key(q)); };
  /** The published leads: the cheapest paper, and before it a preview that states less. */
  const inFront = (xs, solid, best, N) => { const rest = xs.filter((s) => !solid.includes(s)), papers = inPrint(rest, N), apt = (s) => shared(s) && !alone(s) && !(best && passive(s)) && any(s, N).what === (by() || "bytes-later"), printed = papers.find(apt) ?? (best ? undefined : papers[0]);
    return { papers, printed, early: inPrint(rest, N, true).find((s) => apt(s) && here(any(s, N), N) && !passive(s) && /preview/.test(ahead(s)) && (!printed || total(s, N) < total(printed, N))) }; };
  /** A field that the benchmarks or the paper give for the priced row: online, work, store or reads_new. */
  const extra = (s, r, k) => (r?.[k] ?? (r?.calm && k !== "reads_new" ? [] : [...list(s.costs).filter((c) => c.what === "bytes-later"), ...list(ENTRIES.get(s.id))]).find((c) => !c.when && c[k] != null && c.t === r?.t && c.n === r?.n && (c.f ?? 0) === (r?.f ?? 0) && (k === "reads_new" || (c.value ?? c.bytes) === (r.whole ?? r.value)))?.[k]);
  const ends = (s) => renews(s) && !list(s.attrs.verifier).includes("v-one-key");
  const fresh = (s, r) => { if (!ends(s)) return ""; const x = extra(s, r, "reads_new"); return x ? MEASURES["bytes-later"].show(x).replace(" ", "\u00a0") + " read for each new key" : "the read of a new key is not priced"; };
  const effort = (s, r) => { if (briefCard(s)) return []; const [o, w, z] = ["online", "work", "store"].map((k) => extra(s, r, k)), b = (x) => MEASURES["bytes-later"].show(x).replace(" ", "\u00a0");
    return [w != null && MEASURES["cpu-party"].show(w).replace(" ", "\u00a0") + " of work" + (optionsOf(s).aes ? " on AES" : ""), z != null && b(z) + " stored", o != null && by() !== "bytes-online" && !r.least && !/online/.test(r.tag ?? "") && (o > 0.97 * r.value ? "all after the message" : b(o) + " after the message")].filter(Boolean); };
  const asked = () => ["rely", "ck", "who", "f"].some((k) => st[k]);
  /** The options of each attribute that the need leaves, where it leaves fewer than all. */
  function left(N) {
    const out = { size: N.n > 10 ? ["z-hundred", "z-thousands"] : N.t > 2 ? ["z-handful", "z-hundred", "z-thousands"] : undefined, verifier: N.ck[2] ?? undefined };
    if (N.ck[3]) out.life = ["l-unbounded"];
    if (!N.out) out.trust = ["tr-none"];
    if (N.rely.has) out.corrupt = N.rely.has;
    for (const [a, o] of Object.entries(N.lim)) out[a] = A.get(a).options.slice(0, rank(a, o) + 1).map((x) => x.id);
    out.core = out.machinery = out.rung;
    return out;
  }
  const sized = D.questions.find((q) => q.options.some((o) => o.size)), sizes = sized ? sized.options.filter((o) => o.size) : [];
  for (const s of live) if (s.kind === "published" && sized && s.cells.every((c) => sizes.find((o) => o.id === C.get(c).at[sized.id])?.size[1] <= 10) && s.upto == null) Object.assign(s, { upto: 10, upto_say: s.upto_say ?? "not priced at this size" }); // placed among small groups alone
  function outside(c, N = now()) {
    if (!asked()) return false; // the whole map dims nothing
    const mine = sizes.find((o) => o.id === c.at[sized.id]), gap = (o) => Math.abs(Math.log(o.size[1] / N.n));
    if (mine && sizes.some((o) => gap(o) < gap(mine))) return true; // a cell for another size of group
    const L = left(N), R = c.region ?? {}, lasting = (x) => list(x.schemes).map((i) => S.get(i)).filter((s) => s && s.kind !== "dead").map((s) => !s.capped && list(s.attrs.verifier).some((v) => v === "v-one-key" || v === "v-own"));
    if ((!N.out && list(R.outside).join() === "yes") || ["corrupt", "verifier"].some((a) => L[a] && R[a] && !R[a].some((o) => L[a].includes(o)))) return true;
    if (!N.ck[3] || list(R.verifier).some((o) => EACH.includes(o))) return false;
    const kin = lasting(c).length ? lasting(c) : D.cells.filter((x) => D.grid.rows.every((q) => x.at[q] === c.at[q])).flatMap(lasting);
    return (!!R.life && !R.life.includes("l-unbounded")) || (kin.length > 0 && !kin.includes(true));
  }
  const kindOf = (x) => force({ verdict: "barred", force: x.force ?? B.get(x.id ?? x.bound).force });
  function walls(c, N = now()) {
    const L = left(N), both = (a) => (c.region?.[a] && L[a] ? c.region[a].filter((x) => L[a].includes(x)) : c.region?.[a] ?? L[a]);
    const shut = (o) => { const a = [...TERMS.values()].find((y) => y.options.some((x) => x.id === o)); return !a || a.means || !(both(a.id) ?? [o]).includes(o); };
    return list(c.bounds).filter((x) => B.has(x.id) && !x.condition && (x.whole !== false || (Object.entries(x.needs ?? {}).every(([a, os]) => both(a)?.length && both(a).every((o) => os.includes(o))) && list(x.not).every(shut))))
      .map((x) => ({ b: B.get(x.id), x, as: kindOf(x) })).sort((p, q) => HARD.indexOf(p.as) - HARD.indexOf(q.as) || (p.x.named ?? 9) - (q.x.named ?? 9));
  }
  /** The bounds that the need calls up: all that they ask of the setting follows from it. What they ask of the means names the road that they close. */
  const ROAD = { "r-none": "skipping the test", "r-local": "local tests", "r-mpc": "tests in MPC", "r-fhe": "tests under FHE", "r-public": "opened tests", "n-local": "local nonces", "n-mpc": "nonces from MPC", "n-dealt": "dealt nonces",
    "n-encrypted-seed": "an encrypted seed", "o-whole": "opening all of w", "s-replicated": "replicated shares", "m-share": "no state but the share", "m-counter": "a stored counter", "l-unbounded": "a long-term key", "l-capped": "a capped", "l-short": "short-lived key", "h-plain": "proofs that leave the hash alone", "h-programmed": "proofs that program the hash" };
  function binding(N, best) {
    const L = left(N), seenIds = new Set();
    return list(D.rules).filter((r) => B.has(r.bound)).map((r) => {
      let score = 0; const road = [];
      for (const [a, os] of Object.entries(r.at)) {
        const all = (TERMS.get(a) ?? A.get("rung")).options.length;
        if (L[a]?.every((o) => os.includes(o))) score += (N.lim[a] || (/core|machinery/.test(a) && N.lim.rung) ? 4 : a === "corrupt" || a === "life" ? 1.5 : 0.3) * (os.length < all);
        else if ((TERMS.get(a)?.means && (a !== "verifier" || !L[a] || L[a].some((o) => os.includes(o)))) || ((a === "hash" || (/life|state/.test(a) && list(r.at.test).join() === "r-none")) && (!L[a] || L[a].some((o) => os.includes(o))))) road.push([a, os]);
        else if (os.length < all) return null;
      }
      if (list(r.not).some((o) => { const a = ["corrupt", "trust"].find((y) => rank(y, o) >= 0); return a && (L[a] ?? [o]).includes(o); })) return null; // the setting itself leaves a way out
      const said = ["test", "life", "state", "nonce", "hash", "sharing", "open"].map((a) => road.find((x) => x[0] === a)).filter((x) => x && (/sharing|test/.test(x[0]) ? x[1].length < 4 && x[1].every((o) => x[0] === "sharing" || ROAD[o]) : x[1].length < 3 && x[1].every((o) => ROAD[o]) && !(x[0] === "hash" && x[1].length > 1))).slice(0, 3)
        .map((x) => (x[0] === "test" && x[1].length > 2 ? (x[1].includes("r-public") ? "any joint test" : "secret tests") : x[0] !== "sharing" ? x[1].map((o) => ROAD[o]).join(" or ") : x[1].includes("s-shamir") ? "shares that hide the key fully" : x[1].length > 1 ? "short shares" : ROAD[x[1][0]] ?? "such shares"));
      const by = road.find((x) => x[0] === "verifier");
      if (by && said.length && (!L.verifier || L.verifier.includes("v-own")) && !by[1].includes("v-own")) said[said.length - 1] += ", under the stock verifier";
      if (by && !said.length) said.push(by[1].includes("v-one-key") ? "designs with a shared key" : by[1].includes("v-proof") ? "aggregates" : "lists");
      return { r, b: B.get(r.bound), as: kindOf(r), said, score: score + (2 - HARD.indexOf(kindOf(r))) * 0.6 + ((B.get(r.bound).lead ?? 3) <= 1) - road.length * 0.3 - !!r.condition + (best && road.length && road.every(([a, os]) => list(best.attrs[a]).some((o) => os.includes(o))) ? 2.2 : best && !road.length ? 1.2 : 0) };
    }).filter((w) => w && w.score > 1).sort((p, q) => q.score - p.score).filter((w) => { const road = /local nonces/.test(w.said.join()) ? "local" : w.b; return !seenIds.has(w.b) && !seenIds.has(road) && seenIds.add(w.b).add(road); }); // one bound for each road
  }
  const bytes = (r) => ((r.least ? "≥ " : "") + (r.what === "rounds-online" ? MEASURES[r.what].show(r.value) + (Math.abs(r.value - 1) < 0.05 ? " round" : " rounds") + (r.still ? " in calm" : "") : MEASURES["bytes-later"].show(r.value))).replace(/ /g, "\u00a0");
  /** The size and the count of corrupt parties of a figure, where they differ from the need. */
  const where = (s, r, N) => [!here(r, N) && at(r) && "at " + at(r), !alone(s) && r.f != null && r.t && r.f < (N.k || N.t - 1) && (r.f ? r.f + " corrupt at most" : "passive only")].filter(Boolean);
  /** Each way to ask for one thing less, with the design that it opens. */
  function doors(N) {
    const was = ((s) => s && row(s, N).value)(cheapest(serving(N), N)), tries = [], base = Object.fromEntries(KEYS.map((k) => [k, st[k] ?? ""]));
    for (const r of [RELY[2], RELY[1]]) if (N.k && !N.out && r.has.length > N.rely.has.length && r.k(N.t, N.n)) tries.push([{ rely: r.id }, "Rely on " + r.say.replace(" of the signers", "")]);
    for (const l of LIMITS) if (N.lim[l.id]) {
      const ks = Object.keys(l.say);
      for (const next of [...ks.slice(ks.indexOf(N.lim[l.id]) + 1), ""]) {
        const lim = { ...N.lim, [l.id]: next };
        if (!next) delete lim[l.id];
        tries.push([{ f: pack(lim) }, l.id === "keygen" ? "Drop resharing" : next === "a-3" ? "Accept the same problems at other sizes (rung 3)" : next === "a-2*" ? "Accept the problems of ML-DSA-87 and ML-KEM-1024 (rung 2*)" : "Accept " + (next ? l.say[next] : l.loose).replace(/^(a li|the key can)/, "that $1").replace(/^proved/, "what is proved").replace(/ \(.*/, ""), l.id]);
      }
    }
    if (N.ck[3]) tries.push([{ ck: checks(N.ck[1], false) }, "Let the key end"]);
    if (N.ck[1] === "single") tries.push([{ ck: checks("stock", N.ck[3]) }, "Accept a list or a proof"]);
    if (!N.out) tries.push([{ rely: "outsider" }, "Rely on an outsider"]);
    if (N.who) tries.push([{ who: "" }, "Count ours and published alike"]);
    const less = SIZES.filter(([, n]) => n < N.n).pop();
    if (less) tries.push([{ n: less.join("-") }, "Sign as " + less.join(" of ")]);
    const ds = tries.map(([change, text, of]) => asIf(change, () => { const M = read({ ...base, ...change }), pick = cheapest(serving(M), M);
      return { change, text, of, pick, M, r: pick && row(pick, M), says: pick ? [under(pick, true) && "margin −" + Math.round(-under(pick, true).bits) + " bits", ...conditions(pick, row(pick, M), M).slice(0, 4).map((x) => x.replace(/^margin (\S+ on rung)/, "or $1"))] : [] }; })).filter((d) => d.r && (was == null || d.r.value < was / 1.25)).filter((d, i, all) => all.findIndex((x) => x.pick === d.pick || (d.of && x.of === d.of)) === i).slice(0, 4);
    // The way that most papers took: a verifier of their own. It names the cheapest scheme, the cheapest in one round and the best known.
    if (N.ck[1] && N.who !== "ours") { const change = { ck: checks("", N.ck[3]) }, M = read({ ...base, ...change }), ps = inPrint(serving(M).filter((s) => list(s.attrs.verifier).includes("v-own") && shared(s) && (by() || any(s, M)?.what !== "verify-bytes")), M, false, true), one = ps.filter((s) => turns(s, M)?.value < 1.5 && !tried(turns(s, M)));
      const soon = inPrint(serving(M).filter((s) => list(s.attrs.verifier).includes("v-own") && shared(s)), M, true, true).find((s) => here(any(s, M), M) && /preview/.test(ahead(s)) && ps[0] && any(s, M).value < any(ps[0], M).value);
      const named = [...new Set([ps.find((s) => here(any(s, M), M)), ps[0], [...one].sort((p, q) => any(p, M).value - any(q, M).value)[0], ...[...ps].sort((p, q) => p.lead - q.lead).filter((s) => s.lead <= 1 && (here(any(s, M), M) || /^(raccoon-t|ringtail)$/.test(s.id))).slice(0, 2), one.find((s) => here(any(s, M), M)), ...ps])].filter(Boolean).slice(0, 4).concat(soon ?? []).sort((p, q) => any(p, M).value - any(q, M).value);
      if (named.length) ds.splice(Math.min(ds.length, 3), 0, { change, text: "Accept a verifier of its own", M, named }); }
    return ds;
  }

  const menu = (key, opts, at, label) => '<select data-n="' + key + '" aria-label="' + label + '">' + opts.map(([v, t]) => '<option value="' + v + '"' + (String(v) === String(at) ? " selected" : "") + ">" + esc(t) + "</option>").join("") + "</select>";
  const blank = (key, opts, at, label, free) => '<span class="blank' + (free ? " free" : "") + '">' + esc(opts.find((o) => String(o[0]) === String(at))[1]) + menu(key, opts, at, label) + "</span>";
  const verdict = (v) => { const x = VERDICTS.find((y) => y[0] === v); return x ? x[2] ?? x[1] : v; };
  const stopAt = () => STOPS.findIndex(([, p]) => KEYS.every((k) => (st[k] ?? "") === (p[k] ?? "")));
  const stops = () => '<nav class="stops" aria-label="Stops of a first visit">' + STOPS.map(([t], i) => '<button data-n="stop" data-to="' + i + '"' + (i === stopAt() ? ' aria-current="step"' : "") + ">" + esc(t) + "</button>").join("") + "</nav>";
  function sentence() {
    requestAnimationFrame(() => { const at = $(".stops [aria-current]"); if (at) at.parentNode.scrollLeft = at.offsetLeft - at.parentNode.offsetLeft - 40; });
    const N = now(), said = (a, o) => LIMITS.find((l) => l.id === a)?.say[o] ?? A.get(a).name.toLowerCase() + ": " + A.get(a).options[rank(a, o)].name;
    return '<p class="say">The verifier checks ' + blank("sees", SEES, N.ck[1], "What the verifier checks", !N.ck[1]) + ", under a key that " + blank("life", [["lasts", "lasts"], ["ends", "may end"]], N.ck[3] ? "lasts" : "ends", "The life of the key", !N.ck[3]) +
      ". Besides one honest signer, rely on " + blank("rely", RELY.map((r) => [r.id, r.has ? r.say + " (" + (r.k(N.t, N.n) || "none") + (r.id === "helped" ? " of " + N.n : "") + " corrupt)" : r.say]), N.rely.id, "Whom the design may rely on", !N.rely.id) +
      ". " + blank("n", SIZES.map((z) => [z.join("-"), z.join(" of ")]), N.t + "-" + N.n, "Signers and parties") + " sign" + '.</p><div class="then"><div class="more">' +
      Object.entries(N.lim).map(([a, o]) => '<button class="set" data-n="drop" data-to="' + a + '" title="Drop this need">' + esc(said(a, o)) + " ×</button>").join("") + (N.who ? '<button class="set" data-n="drop" data-to="who">' + esc(N.who) + " alone ×</button>" : "") +
      (st.only ? '<button class="set" data-n="drop" data-to="only">cells: ' + esc(verdict(st.only)) + " ×</button>" : "") +
      '<span class="add">+ add a need<select data-n="add" aria-label="Add a need"><option value="">Add a need</option>' + LIMITS.map((l) => '<optgroup label="' + cap(l.any) + '">' + Object.entries(l.say).map(([o, t]) => '<option value="' + l.id + ":" + o + '">' + esc(t) + "</option>").join("") + "</optgroup>").join("") +
      '<optgroup label="Whose"><option value="who:ours">ours alone</option><option value="who:published">published alone</option></optgroup></select></span></div>' + ($("#walk") ? "" : stops()) + "</div>";
  }
  /** A published figure at the size nearest to the need, where none is entered at this one. */
  const stated = (s, what, N) => { const r = s.kind === "published" && price(s, what, [N.t, N.n], true, 0, N.out); return r ? { ...r, near: true, tag: caveat({ ...r, near: true }) } : undefined; };
  /** An elapsed time stands for work only where the paper states no time of a party, and not for a prover, an aggregator or an upper bound. */
  const lapse = (s, N) => { const z = !alone(s) && !quoted(s, "cpu-party", N.t) && quoted(s, "wall", N.t); return z?.value >= 100 && !/upper bound|\bunder \d/.test(z.form + "; " + z.source) && !/prover|aggregat/.test(z.source ?? "") ? z : undefined; };
  const quoted = (s, what, t) => list(s.stated).filter((r) => r.what === what && typeof r.value === "number").sort((p, q) => +!p.main - +!q.main || +/^one (attempt|run)/.test(p.form ?? "") - +/^one (attempt|run)/.test(q.form ?? "") || Math.abs(Math.log((+p.t || t) / t)) - Math.abs(Math.log((+q.t || t) / t)))[0];
  /** Words of our own explain themselves under the pointer or on a tap. */
  const meaning = (w) => plain(list(D.words).find((x) => x.word === w)?.text), GLOSS = [[/online error/, "An error that grows with the number of runs alone. A margin leaves it out."], [/read on rung\s2/, "Where one proof ends on rung 1 or 2, the margin is that of rung 2."], [/depths?(?=\s2)/, "The depth of a quantum attacker’s circuit, at which the estimate is read."],
    ...list(D.words).filter((x) => x.find).map((x) => [new RegExp(x.find), meaning(x.word)])];
  const gloss = (h, tab) => GLOSS.reduce((x, [re, t]) => { let done = false; return x.split(/(<abbr.*?<\/abbr>|<math.*?<\/math>|<[^>]*>)/).map((p, i) => (i % 2 || done || !re.test(p) ? p : ((done = true), p.replace(re, (g) => '<abbr data-w title="' + esc(t) + '"' + (tab ? ' tabindex="0"' : "") + ">" + g + "</abbr>")))).join(""); }, h);
  const dots = (xs) => xs.map((x) => tagged({ tag: x })).join("; "), frost = S.get("frost");
  const lifeOf = (s, r, N) => { const x = cost(s, "signatures-per-key", r?.t ? { ...N, t: r.t, n: r.n, k: r.f ?? 0 } : N); return x?.value < 1e7 ? x.value.toLocaleString("en-US") + " signatures a key" : capped(s) ? "a capped key" : renews(s) ? "the key ends" : ""; };
  /** The conditions of a design of ours, the heaviest first: what the need touches, whom it trusts, what its margin rests on, and then what the price leaves out. */
  function conditions(s, r, N) {
    const o = optionsOf(s), sent = cost(s, "bytes-later", N) ?? r, says = Object.entries(o.says ?? {}).filter(([a]) => (a === "lean" ? N.lim.evidence === "lean" : a === "adapt" ? late(N) : N.lim[a])).map((x) => x[1]);
    const few = !alone(s) && sent?.f != null && sent.t && sent.f < sent.t - 1 && sent.f !== N.k && sent.f + " corrupt at most";
    return clauses([r?.short && "short of the goal", by() === "bytes-online" && inAll(s, r, sent), sent?.t && sent.n === N.n && sent.t !== N.t && sent.t + " sign", soft(s, N), dealt(s, N) && "run on " + dealt(s, N), ...says, ...reach(s, N), sent?.calm && bytes({ what: "bytes-later", value: sent.calm }) + " if nobody is left out", r?.still && "priced when nobody is left out",
      few, forSize(s, s.must, sent), leans(s) && !s.must && "relies on an outsider", s.trusts && !leans(s) && "needs a drawn string", ...readings(s, N), fresh(s, sent), lifeOf(s, sent, N), sent?.how === "estimated" && "estimated", ...(sent ? effort(s, sent).filter((x) => /\d\s(s|h) of work|[MG]B stored/.test(x)) : []),
      r?.tag, sent !== r && sent?.tag, ...list(s.costs).filter((c) => c.what === "bytes-later" && !c.when && c.tag && c.t === sent?.t && c.n === sent.n && c.f === sent.f && c.value !== (sent.calm ?? sent.value)).map((c) => bytes(c) + " (" + c.tag.split("; ")[0] + ")"), forSize(s, s.cond, sent), N.lim.evidence === "lean" && s.mark_note, ...(sent ? effort(s, sent) : [])]);
  }
  /** The whole price of the form whose bytes after the message are shown. */
  const inAll = (s, o, r) => { const x = (o?.whole != null && list(s.costs).find((c) => c.what === "bytes-later" && c.value === o.whole && c.t === o.t && c.n === o.n)) || r; return x && !x.least ? bytes(x) + " in all" + (x.t && o?.t && (x.t !== o.t || x.n !== o.n) ? " at " + at(x) : "") : ""; };
  const byForm = (s, r) => { const quick = list(s.stated).filter((x) => x.what === "rounds-online" && x.t === r?.t && /with [\d.]+ MB in all/.test(x.source ?? "")).sort((p, q) => p.value - q.value)[0], on = quick && list(s.costs).find((c) => c.what === "bytes-later" && c.other && c.online && c.t === r.t && s.costs.some((k) => k.what === "rounds-online" && k.tag === c.tag && k.value === quick.value));   // the quickest form with its own price, where the paper gives one
    if (quick) return /([\d.]+ MB) in all/.exec(quick.source)[1] + (on ? " (" + +(on.online / 1e6).toFixed(1) + " MB online)" : "") + " in " + quick.value + " rounds by another form";
    const forms = [...new Set(list(s.stated).filter((x) => x.what === "rounds-online" && x.how === "cited" && x.form && !/one (attempt|run)|enclave|^MPC/.test(x.form)).map((x) => x.value))]; return forms.length > 1 && Math.min(...forms) + " to " + Math.max(...forms) + " rounds by form"; };
  /** The same for a published or classical scheme, from the words of its price. */
  function remarks(s, own1, r, k, N, off) {
    const e = list(ENTRIES.get(s.id)).filter((x) => !outside(x.cell, N)).sort((p, q) => (p.n !== N.n) - (q.n !== N.n))[0], tag = (off ? caveat({ ...own1, near: true }) : own1?.tag ?? "").replace(/,? ?by its own count/, "").replace(/^((?:at )?\d+ of \d+|(?:at )?[TN] = [\d,]+|(?:about )?1[0-2]\d-bit level|passive), /, "$1; ");
    const f = off && own1.f != null && own1.t ? own1.f : enclave(s, N) ? N.t - 1 : bears(s, N), top = (off && own1.t ? own1.t : N.t) - 1;
    return clauses([tag, e?.level && String(e.level), !briefCard(s) && list(s.attrs.keygen).join() === "k-dealer" && !/deal/.test(tag + s.cond) && "a dealer", r && r !== own1 && (r.near || r.least || r.t !== N.t) && caveat({ ...r, near: r.near || r.t !== N.t }).replace(/^.+/, "sent: $&"),
      theirs(s) && r && !/our (sum|arithmetic|estimate|count)/.test(tag) && (r.ours ?? (r.how === "cited" ? "" : r.how === "estimated" ? "our estimate" : "our sum")), theirs(s) && list(s.attrs.verifier).join() === "v-own" && "own verifier", theirs(s) && capped(s) && !/attempts a key|slots|leaves|one-time|uses\b/.test(tag) && "a capped key",
      everyone(s) && "all sign as written", theirs(s) && !alone(s) && f < top && !/corrupt|passive/.test(tag) && (f ? f + " corrupt at most" : "passive only"), s.trusts && (leans(s) ? "relies on an outsider" : "needs a drawn string"), s.cond, by() === "bytes-online" && inAll(s, own1, r), ...(r ? effort(s, r) : []),
      /slide|thesis/.test(ahead(s) ?? "") && !/slide|thesis/.test(tag) && "a figure from a " + ahead(s), s === frost && "one round ahead of the message and one after it", /^one attempt/.test(k?.form ?? "") && "rounds for one attempt", byForm(s, r)]);
  }
  const FLAG = /^(sent: )?(at (\d+ of \d+|[TN] = [\d,]+)|\d+ sign|(about )?1[0-2]\d-bit level|ML-DSA-44|ML-DSA-87('s verifier.*)?|passive( only)?|short of the goal)$/;
  function line(s, N, tile, miss, open) {
    const sent = "bytes-later", fromTile = (what) => (tile?.what === what && (!tile.near || !whole(s, N)) ? tile : undefined), main = by() || (alone(s) ? "verify-bytes" : sent);
    const r = enclave(s, N) ?? fromTile(sent) ?? cost(s, sent, N) ?? stated(s, sent, N), v = fromTile("verify-bytes") ?? cost(s, "verify-bytes", N) ?? stated(s, "verify-bytes", N) ?? (own(s) && r && list(s.attrs.verifier).join() === "v-one-key" ? { what: "verify-bytes", value: level87(s, r) ? 4627 : 3309 } : undefined), lead = main === "verify-bytes" ? v : main === sent ? r : row(s, N) ?? (main === "bytes-online" ? stated(s, main, N) : undefined) ?? r;
    const k = own(s) && r ? formRounds(s, r, N) : s.id === "talus" && (N.lim.rounds || enclave(s, N)) ? turns(s, N) : cost(s, "rounds-online", r?.t && r?.n ? { ...N, t: r.t, n: r.n, k: r.f ?? 0 } : N) ?? quoted(s, "rounds-online", r?.t ?? N.t) ?? turns(s, N);
    const off = !!lead && !here({ ...lead, near: false }, now()), all = (own(s) ? [off && at(lead) && "at " + at(lead), ...conditions(s, lead, N)] : remarks(s, lead, r, k, N, off)).filter((x) => x && x !== "ML-DSA-65" && !(miss && within(x, miss)));
    const flags = all.filter((x, i) => (FLAG.test(x) && !all.slice(0, i).some((y) => within(y, x))) || (x === "own verifier" && !asked())), rest = all.filter((x) => !flags.includes(x)), most = open ? 0 : briefCard(s) || s.kind === "classical" ? 9 : 3 - +!!miss, show = rest.slice(0, most), hide = rest.slice(most);
    const full = bits(s, r), g = figure(s), fold = hide.length || full.length, opens = fold ? ' <button class="unfold" data-m aria-expanded="false">more</button>' : "", bare = !miss && !flags.length && !show.length;
    line.key = main === "rounds-online" ? k?.value : both(N) ? (r?.value ?? 3309) + (v?.value ?? 3309) : lead?.value;
    const cell = (what, x) => (main === what || (both(N) && /^(bytes-later|verify-bytes)$/.test(what)) ? "<em>" + (x || "–") + "</em>" : "<u>" + (x || "–") + "</u>");
    return '<div class="' + (own(s) ? tone(s) + " ours" : "t-plain") + (off || flags.some((x) => !/ sign$/.test(x)) || offLevel(s, lead) ? " far" : "") + '" data-c="scheme:' + s.id + '" data-s="' + s.id + '"><span>' + icon(s) + "<button><b>" + esc(cap(name(s))) + "</b></button>" + (bare ? opens : "") + "</span>" +
      (main === "bytes-online" ? cell(main, lead?.what === main && bytes(lead)) : cell(sent, r && bytes(r))) + cell("verify-bytes", v && bytes(v)) + cell("rounds-online", k && MEASURES["rounds-online"].show(k.value)) + "<u>" + (ladder(s, N) || "–") + '</u><u class="gap' + (weak(s) ? " low" : "") + (elsewise(ownRow(s), r) || ownRow(s)?.level ? " off" : "") + '"' + (full.length ? " data-m" : "") + ">" + (g ? g.replace("*", "<s>*</s>") : "–") + "</u>" +
      (bare ? "" : "<small>" + (miss ? '<i class="miss">' + gloss(esc(cap(miss)), true) + ".</i> " : "") + gloss([...flags.map((x) => '<i class="flag">' + esc(x) + "</i>"), show.length && dots(show)].filter(Boolean).join("; ").replace(/^(<i class="flag">)?[a-z](?=[a-z ])/, (x) => (miss ? x.slice(0, -1) + x.at(-1).toUpperCase() : x)), true) + opens + "</small>") +
      (fold ? '<small class="mgn" hidden>' + gloss([hide.length && cap(dots(hide)) + ".", full.length && "<i>" + cap(full.join("; ")) + ". The card has the row in full.</i>"].filter(Boolean).join(" "), true) + "</small>" : "") + "</div>";
  }
  const table = (rows, same) => '<div class="ranks' + (same ? " same" : "") + '"><p><span></span><u>' + (by() === "bytes-online" ? "online" : "sent") + '</u><u>read</u><u title="Rounds after the message">rounds</u><u><button class="link" data-v="ladder" title="The farther rung, of the signature or of the machinery">rung</button></u><u title="Bits from one stock ML-DSA-65 key">margin</u></p>' + rows + "</div>";
  const terms = (N) => '<p class="foot terms">' + (by() === "bytes-online" ? "Online: sent by the busiest signer after the message" : "Sent: by the busiest signer for a later signature, unless the row names a first one, with preparation spread over a full batch and nobody cheating") + (N.ck[0] === "one" && by() !== "verify-bytes" ? ". The verifier reads one signature, 3.3 kB at ML-DSA-65 and 4.6 at ML-DSA-87." : ". Read: by the verifier" + (N.ck[3] ? ". " : ", once it has checked the key. ") + (both(N) ? "Sent and read together set the rank." : "The bold figure sets the rank.")) + " Rounds: after the message, as means over attempts" + ({ "t-one": ", so under 1.5 counts as one", "t-two": ", so under 2.5 counts as two" }[N.lim.rounds] ?? "") + ". Work: one signer’s processor time. A dash: not entered.</p>" +
    '<p class="foot terms"><b>Margin:</b> at −34 the proof promises 34 bits less than one stock ML-DSA-65 key has (' + STOCK + " bits; estimated, classical, " + (late(N) ? "adaptive where the tables give that figure" : "mostly static") + ", for one key generation, ours alone). Grey: another size. Brackets: the row of a related form. <b>*</b> " + gloss("on premises, on a dealt key, or with a plateau or an online error, which “more” names. The card has the row in full, with its caps on attempts.", true) + "</p>";
  const RULE1 = "First place goes to the lowest price among main designs and published schemes with a written proof, priced in full for ML-DSA-65 at the stated size. Ideas carry no price. A design short of the goal, a weaker notion of forgery, passive security, a price that is estimated with no run at this size, and a price for a narrower task or for a form that is not built take no first place. Nor does a design whose progress, identification of cheaters or resharing is a sketch or partial where the need asks for it, or whose price was run on a dealt key where the need asks for no dealer. If the bound of the first design stands 5 bits or more under a stock key, the cheapest design within 5 bits is named beside it. With no full price at this size, first place goes to the cheapest paper at its own level or size, active security first. Figures from a preview, a slide or a thesis take no lead, and a preview that states less is named before it.";
  const OPTIONS = ["adapt", "failure", "keygen", "hash"].filter((a) => A.has(a));
  const scope = () => (D.axes_note ? rich(D.axes_note.text) + ' <a href="' + esc(href(D.axes_note.link)) + '" target="_blank" rel="noopener">What each proof covers</a>' : "");
  /** The bound's own sort and hypotheses. */
  const hyp = (w) => (/^[aeiou]/.test(w.b.sort) ? "an " : "a ") + esc(w.b.sort) + ", under: " + tagged({ tag: String(w.r.under ?? w.b.under ?? "its hypotheses") });
  const many = (n, one, more) => n + " " + (n === 1 ? one : more);
  /** The need, with the figures that its lit tiles print. */
  function seenNow() {
    const N = now(), tile = (N.tile = new Map()), heads = (N.heads = new Set());
    if (asked()) for (const c of D.cells) if (!outside(c, N) && /held|cited|short/.test(seen(c))) kept(c).forEach((x, i) => { const was = tile.get(x.s); if (x.p && theirs(x.s) && !/^enclave/.test(x.p.tag ?? "") && (!was || +!!x.p.near - +!!was.near < 0 || (!!x.p.near === !!was.near && x.p.value < was.value))) tile.set(x.s, x.p); if (!i) heads.add(x.s); });
    return N;
  }
  const INTRO = { frontier: "A frontier holds the designs that no other beats on both axes. Each panel fixes who may be corrupt and how long the key lives.", ladder: "The ladder places each design by what its signature assumes and by what the machinery that computes it assumes.",
    walls: "A bound is a lower bound or an attack. It holds under its hypotheses, and each hypothesis is a way round." };
  const link = (s, text) => '<button class="link" data-c="scheme:' + s.id + '">' + esc(text ?? (/, /.test(name(s)) ? s.name : name(s))) + "</button>", named = (ss) => ss.map((s) => link(s)).join(", ").replace(/, (<button[^>]*>[^<]*<\/button>)$/, " and $1");
  const anchor = (to, text) => '<a href="' + esc(href(to)) + '" target="_blank" rel="noopener">' + text + "</a>";
  /** The cells of one verdict, or FROST's corner. */
  function cellsOf() {
    const open = st.only === "open", cs = D.cells.filter((c) => picked(c) && !c.star && !beyond(c)), corner = open ? list(D.corner?.cells).filter((x) => x.verdict === "open" && C.has("corner." + x.row) && !beyond(C.get("corner." + x.row))) : [];
    const word = (q, o) => { const x = option(q, o); return list(x?.joins).length || o.includes("+") ? o.split("+").map((y) => short(option(q, y))).join(" or ") : short(x); }, rows = new Map();
    for (const c of cs) { const on = (qs) => qs.filter((q) => c.at[q]).map((q) => word(q, c.at[q])), path = on(D.grid.rows).slice(1), id = path.join() + c.say;   // cells of one row with one remark make one entry
      rows.set(id, { c: rows.get(id)?.c ?? c, path, across: [...(rows.get(id)?.across ?? []), ...on(D.grid.cols)] }); }
    const head = open ? (corner.length ? "FROST’s corner is open, in " + many(corner.length, "row", "rows") : "No cell is open at this size") : /^(held|cited)$/.test(st.only) && cs.some(mixed) ? many(cs.length, "cell holds ", "cells hold ") + (st.only === "cited" ? "published work, " : "a main design of ours, ") + cs.filter(mixed).length + " of them beside " + (st.only === "cited" ? "a main design of ours" : "published work") : many(cs.length, "cell is ", "cells are ") + esc(VERDICTS.find((y) => y[0] === st.only)?.[1].split(":")[0]);
    return '<div class="answer"><h2>' + head + "</h2><p>" + (corner.length ? STOPS.at(-1)[2] : "") + '</p><div class="opens">' +
      (corner.length ? '<button data-c="cell:corner.' + corner[0].row + '"><b>FROST’s corner</b><small>' + rich(D.corner.line) + "</small></button>" + corner.map((x) => { const c = C.get("corner." + x.row); return '<button class="sub" data-c="cell:' + c.id + '">' + esc(D.grid.rows.filter((q) => c.at[q]).slice(2).map((q) => word(q, c.at[q])).join(" · ")) + (x.say ? ": <small>" + rich(x.say) + "</small>" : "") + "</button>"; }).join("") : "") +
      [...rows.values()].map(({ c, path, across }) => '<button data-c="cell:' + c.id + '"><b>' + esc(path.join(" · ")) + "</b><u>" + esc(across.length > 3 ? "whoever is relied on" : across.join(", ")) + "</u><small>" + rich(c.note ?? c.say ?? "") + "</small></button>").join("") + "</div></div>";
  }
  /** With no need stated: the main designs and the best known papers, each at this size or at the nearest one that is priced. */
  function overview(N) {
    const known = /^(raccoon-t|krt24-static|ringtail)$/, nearest = (s) => { const x = !row(s, N) && price(s, alone(s) ? "verify-bytes" : "bytes-later", [N.t, N.n], true, 0, true); return x?.t && x.n ? { ...N, t: x.t, n: x.n } : N; };
    const rows = [frost, ...live.filter((s) => s.lead === 0 || optionsOf(s).main || known.test(s.id))].filter(Boolean).map((s) => { const p = theirs(s) && s.id !== "talus" && s.cells.flatMap((c) => kept(C.get(c))).find((x) => x.s === s && x.p)?.p, M = p ? N : nearest(s);
      if (!(p || row(s, M) || stated(s, "bytes-later", M))) return null;
      const html = line(s, M, p || undefined); return { html, key: line.key ?? 1e18, short: !!row(s, M)?.short, away: /^<div class="[^"]* far"/.test(html) && !(known.test(s.id) && here(any(s, N), N)) }; }).filter(Boolean).sort((a, b) => a.key - b.key);
    const part = (title, f) => { const xs = rows.filter(f); return xs.length ? (title && "<h4>" + title + "</h4>") + xs.map((x) => x.html).join("") : ""; };
    return '<div class="answer"><p class="thesis">' + (INTRO[st.v] ?? rich(D.thesis)) + '</p><button class="next first" data-n="stop" data-to="1">Start with FROST’s promise</button><h3>Main designs at ' + N.t + " of " + N.n + ", published ones hollow</h3>" +
      table(part("", (x) => !x.away && !x.short) + part("At another size or level, named first in each row", (x) => x.away && !x.short) + part("Short of the goal", (x) => x.short)) + terms(N) +
      '<p class="hint">Fill in the sentence above, and the map shows who serves the need, which bounds stand in the way and which ways round are nearest.' + (OPTIONS.length ? " " + scope() : "") + "</p></div>";
  }
  let last, before, all = false;
  function answer() {
    const N = seenNow(), { tile, heads } = N;
    const k = stopAt(), key = KEYS.map((x) => st[x] ?? "").join("|"), serve = serving(N), shorts = serve.filter((s) => row(s, N)?.short), xs = serve.filter((s) => !shorts.includes(s)), best = cheapest(xs, N), sum = { key, n: xs.length, best, r: best && row(best, N), asked: asked() };
    if (last && last.key !== key) { before = last; all = false; }
    last = sum;
    if (!asked()) return st.only ? cellsOf() : overview(N);
    const solid = xs.filter((s) => whole(s, N)), fig = (s) => any(s, N), up = (p, q) => total(p, N) - total(q, N), step = (s) => rank("rung", "a-" + ladder(s, N)), rounds = (s) => ((r) => (r && !r.still ? r.value : 1e9))(turns(s, N));
    // The leads: the lowest price, the cheapest bound within 5 bits, the fewest rounds, the nearest rung and the cheapest paper.
    const FIRST = { "rounds-online": "fewest rounds", "verify-bytes": "least to read", "bytes-online": "fewest bytes after the message" }, among = (f) => { const low = Math.min(...solid.map(f)); return cheapest(solid.filter((s) => f(s) === low), N); };
    const { papers, printed, early } = inFront(xs, solid, best, N), leads = new Map();
    for (const [s, say] of [[best, FIRST[by()] ?? (both(N) ? "least sent and read" : "fewest bytes")], [best && weak(best) && cheapest(solid.filter((s) => tight(s, N)), N), "margin within 5 bits"], [!N.lim.rounds && by() !== "rounds-online" && among((s) => Math.round(10 * rounds(s))), "fewest rounds"], [among(step), "nearest rung"],
      [early, "published as a preview"], [printed, printed && "published, at its own " + (grade(printed, fig(printed)) ? "level" : "size")]]) if (s) leads.set(s, [...(leads.get(s) ?? []), say]);
    if (!best && (early ?? printed)) Object.assign(sum, { best: early ?? printed, r: any(early ?? printed, N), apart: true });
    // The list: designs that count, ours under a condition or short of the goal, published work, and near misses.
    const sure = [...solid].sort((p, q) => (q === best) - (p === best) || up(p, q)), mine = xs.filter((s) => own(s) && !solid.includes(s)).sort(up), few = xs.length < 8;
    const aside = (s) => +(!by() && fig(s)?.what === "verify-bytes" && !alone(s));   // aggregates with a signature of their own come after T-of-N signers
    const must = (s) => s === printed || s === early || (N.who === "published" && !briefCard(s) && (heads.has(s) || (s.lead <= 1 && shared(s) && !alone(s))));
    const pool = xs.filter((s) => theirs(s) && !sure.includes(s)), cited = pool.sort((p, q) => must(q) - must(p) || !fig(p) - !fig(q) || shared(q) - shared(p) || aside(p) - aside(q) || papers.includes(q) - papers.includes(p) || here(fig(q), N) - here(fig(p), N) || up(p, q)).slice(0, all || few ? 999 : Math.max(pool.filter(must).length, sure.length + mine.length ? (N.ck[1] ? 3 : 6) : 8)).sort(up);
    const nearly = (s) => { const f = fails(s, N); return !serve.includes(s) && !briefCard(s) && fig(s) && f.length === 1 ? f[0] : ""; }, added = (s) => nearly(s) in N.lim || nearly(s) === "lean", blank1 = (s) => /not (entered|stated)/.test(why(s, N)) && nearly(s) !== "quantum" && !passive(s) && !(N.ck[1] === "single" && grade(s, fig(s)));   // it misses only for an entry that we lack
    const missed = live.filter((s) => theirs(s) && nearly(s) && ((everyone(s) && s.upto !== 2) || s.id === "talus" || ((s.lead ?? 3) <= 1 + added(s) && shared(s) && !alone(s) && (nearly(s) === "k" || added(s))))).sort((p, q) => blank1(q) - blank1(p) || added(q) - added(p) || here(fig(q), N) - here(fig(p), N) || (p.lead ?? 3) - (q.lead ?? 3) || up(p, q)).slice(0, all ? 12 : 4).sort(up), gaps = missed.filter(blank1);
    const close = live.filter((s) => own(s) && nearly(s) && added(s) && row(s, N) && lit(s, N) && !row(s, N).short).sort(up).slice(0, all ? 12 : 4), thoughts = ideas(N);
    const group = (title, ss, miss) => (ss.length ? "<h4>" + title + "</h4>" + ss.map((s) => line(s, N, tile.get(s), miss?.(s))).join("") : "");
    // Two rounds are one more than FROST takes, so the bound on one round stands first.
    const once1 = N.lim.rounds === "t-two" && N.ck[1] === "single" && { ...N, tile: undefined, lim: { ...N.lim, rounds: "t-one" } }, w1 = once1 && binding(once1).find((w) => w.r.at.rounds);
    // The bound on resharing binds where the key moves under one verifier's key, more than N − 2f must sign, and the need bears over a third corrupt or asks for progress.
    const hand = N.lim.keygen && (N.ck[0] === "one" || !sum.best || list(sum.best.attrs.verifier).includes("v-one-key")) && (N.k > third(N.n) || robust(N)) && N.t > N.n - 2 * least(N) && list(D.rules).find((r) => r.bound === "lb-handover" && B.has(r.bound)), paid = hand && xs.map((s) => [s, list(s.escapes).find((x) => x.bound === "lb-handover")?.note]).filter((x) => x[1]).sort((p, q) => leads.has(q[0]) - leads.has(p[0]))[0];
    const ws = [...(w1 ? [w1] : []), ...(hand ? [{ r: hand, b: B.get(hand.bound), as: kindOf(hand), said: ["resharing"], paid }] : []), ...binding(N, best).filter((w) => w.b.id !== hand?.bound && w.b !== w1?.b).filter((w) => !best || !([...list(best.escapes), ...list(S.get(best.parent)?.escapes)].some((x) => (x.bound ?? x.id ?? x) === w.b.id) || (w.b.id === "lb-signer-bytes" && leans(best)))).slice(0, hand ? 2 : 3)];
    const ds = doors(N), proved = solid.length + papers.length, frail = solid.filter(weak), yard = (robust(N) && S.get("bls-threshold")) || frost;

    let h = "<h2>" + (!xs.length ? (shorts.length ? "No design reaches this need at the goal" : thoughts.length ? "Only ideas stand at this need" : "No design serves this need") + (gaps.length ? ", on the entries that we have" : "") : proved && !solid.length ? "None for ML-DSA-65 at this size" : proved ? many(proved, "design has", "designs have") + (papers.length || solid.some(theirs) ? " a written proof or a paper, and a price" : " a written proof and a price")
      : many(xs.length, N.who === "published" ? "scheme serves" : "design serves", N.who === "published" ? "schemes serve" : "designs serve") + " it, " + (!xs.some(fig) ? "with no price entered" : xs.every(theirs) ? "none priced in full at ML-DSA-65’s level and this size" : "under a condition or with no full price")) + "</h2>";
    const rest = [papers.length && solid.length && solid.length + " for ML-DSA-65 at this size", frail.length && cap(frail.length < 3 ? named(frail) : frail.length + " of them") + (frail.length > 1 ? " have" : " has") + " a bound 5 bits or more under a stock key" + (frail.every((s) => !under(s, true)) ? (frail.every(falls5) ? " once a premise fails that no step enforces" : " for quantum queries or once a premise fails") : ""),
      papers.length && papers.length + " published, for another level or size" + (papers.length < 5 ? ": " + named(papers) : ""), proved && xs.length > proved && xs.length - proved + " more under a condition or with no full price",
      gaps.length && "<b>Published, and left out only for an entry that we lack:</b> " + gaps.map((s) => link(s) + " (" + esc(why(s, N)) + ")").join(", ")].filter(Boolean);
    if (rest.length) h += '<p class="rest">' + rest.join(". ") + ".</p>";
    const first = (s) => (s === printed || s === early) && !!best && here(fig(s), N) && total(s, N) < worth(best, N);   // a paper that states less stands before ours
    if (leads.size) h += '<div class="leads">' + [...leads].sort((p, q) => first(q[0]) - first(p[0])).map(([s, says]) => { const t = turns(s, N), r = fig(s), pace1 = by() !== "rounds-online" && t && bytes(t) + (tried(t) ? " an attempt" : ""), mark = (body) => '<button class="' + (own(s) ? tone(s) : "t-plain") + '" data-c="scheme:' + s.id + '" data-s="' + s.id + '"><u>' + cap(says.join(", ")) + "</u><b>" + esc(cap(name(s))) + "</b>" + body + "</button>";
      const figures = both(N) || (theirs(s) && N.ck[0] !== "one" && r.what === "bytes-later") ? [["bytes-later", " sent"], ["verify-bytes", " read"]].map(([x, w]) => { const c = r.what === x ? r : cost(s, x, N) ?? stated(s, x, N); return c && bytes(c) + w; }).filter(Boolean).join(", ") : bytes(r) + (r.what === "verify-bytes" ? " read" : r.what === "bytes-online" ? " after the message" : "");
      if (theirs(s)) return mark("<small>" + esc([figures, pace1, "rung " + ladder(s, N)].filter(Boolean).join(", ")) + '</small><small class="on">' + dots(remarks(s, r, cost(s, "bytes-later", N) ?? stated(s, "bytes-later", N), t, N, !here(r, N)).slice(0, 5)) + "</small>");
      const g = figure(s), m = ownRow(s), z = m?.level ? plain(m.row.setting) : elsewise(m, r).split(",")[0];
      return mark("<small>" + [figures, pace1, "rung\u00a0" + ladder(s, N), g ? '<i class="' + (weak(s) ? "low" : "") + '">margin\u00a0' + g + "</i>" + (z ? " at " + z : "") + (m?.moved ? " on rung " + m.moved[0] : "") : "no margin row"].filter(Boolean).join(", ") + '</small><small class="on">' + gloss(dots(conditions(s, r, N).slice(0, 4))) + "</small>"); }).join("") + "</div>";
    const sooner = once1 && serving(once1).filter((s) => !row(s, once1)?.short);
    if (k > 0 || !(best || printed)) h += "<p>" + (k > 0 ? esc(STOPS[k][2]) + (k === 1 && sooner ? " Two rounds give " + many(xs.length, "design", "designs") + " and one round gives " + sooner.length + (proved ? "" : ", none with both a proof and a full price") + "." : "") : xs.length ? "The rows below give each figure with its setting."
      : ws.some((w) => w.as !== "priced" && !w.said.length && !w.r.condition) ? "A bound below stands in the way, under its hypotheses." : "No known bound forbids one outright" + (ws.length ? ", and the bounds below close some of the roads." : ".")) + "</p>";
    const but = (x) => (x ? '<p class="but">' + x + "</p>" : ""), waits = (w) => [...sure, ...mine].filter((s) => list(optionsOf(s).progress).includes(w));
    if (robust(N)) { const [x, y] = ["an honest coordinator", "timely links"].map((w) => (waits(w).length ? [w, named(waits(w))] : null)); h += but((x && y && x[1] === y[1] ? x[0] + " and " + y[0] + " in " + x[1] : [x, y].filter(Boolean).map((z) => z.join(" in ")).join(", and ")).replace(/^.+/, "<b>Robust is not live.</b> Progress needs $&.")); }
    h += but(helpedAt(N) && xs.some((s) => row(s, N)?.t === helpedAt(N)[0]) && "Designs with helpers are priced with " + helpedAt(N)[0] + " of the " + N.n + " signing, so that all signers but one can be corrupt.");
    h += but(best && !N.lim.dealer && A.has("keygen") && optionsOf(best).dealt && "The price of " + esc(name(best)) + " was run on " + optionsOf(best).dealt + '. <button class="link" data-n="door" data-to=\'' + esc(JSON.stringify({ f: pack({ ...N.lim, dealer: "g-none" }) })) + "'>Ask for no dealer</button>");
    h += but((N.lim.quantum || N.lim.gap) && "Only a design’s own row of the security tables counts" + (N.lim.gap ? ", on the nearest rung that meets the need, and it must hold without the priced premises that no step enforces. Most rows count one key generation" : "") + ". Published schemes have no row there, so they are not counted.");
    h += but(N.lim.rung && xs.some(own) && (N.lim.gap ? "" : "Ours count on the nearest rung that a proof reaches, with the loss in the margin column. ") + (N.lim.rung === "a-1" ? "Where one proof ends on rung 1 or 2, the margin is that of rung 2. " : "") + "Published proofs keep one rung, and no loss is entered for them.");
    h += but(N.lim.evidence === "lean" && Object.keys(OPTION).some((a) => N.lim[a]) && "A design counts only where " + anchor("security/coverage.md", "the table of coverage") + " shows the option in Lean" + (N.lim.failure ? ", and that table speaks of forgery, and not of progress or blame." : "."));
    if (best?.catch) h += '<p class="but catch1"><b>The catch of ' + esc((/, /.test(name(best)) ? best.name : name(best)).replace(/\.$/, "")) + ".</b> " + gloss(rich(best.catch), true) + "</p>";
    const cheaper = best ? [...mine, ...shorts].filter((s) => here(row(s, N), N) && worth(s, N) < worth(best, N)).sort(up) : [], whole1 = ' <button class="link" data-c="guide:map" data-at="rule">The whole rule</button>';
    if (cheaper.length) h += '<p class="rule"><b>Cheaper, not first:</b> ' + cheaper.map((s) => link(s, name(s)) + " " + bytes(row(s, N)) + " (" + esc(bar(s, N)) + ")").join(", ") + ".</p>";
    if (!best && printed) h += '<p class="rule">With no full price for ML-DSA-65 at this size, the cheapest paper at its own level or size goes first, active security before passive.' + whole1 + "</p>";
    if (xs.length && D.axes_note && N.lim.evidence !== "lean" && OPTIONS.some((a) => N.lim[a])) h += '<p class="rule">' + scope() + "</p>";
    if (before?.asked && (before.best !== sum.best || before.n !== xs.length)) h += '<p class="was">Before this change: ' + (before.n ? many(before.n, "design", "designs") + (before.r ? ", with " + esc(name(before.best)) + " at " + bytes(before.r) + (before.apart ? " at its own level or size" : "") : ", with no lead") : "no design") + ".</p>";
    const notions = thoughts.length ? '<h3>Ideas for this need</h3><p class="ideas">' + [...thoughts.slice(0, all ? 999 : 10).map((s) => link(s, s.name)), !all && thoughts.length > 10 && '<button class="link" data-n="all">and ' + (thoughts.length - 10) + " more</button>"].filter(Boolean).map((x, i, xs2) => "<span>" + x + (i < xs2.length - 1 ? "," : ".") + "</span>").join(" ") + " They are filed by what they aim at, and carry no price.</p>" : "";
    if (!xs.length) h += notions;
    const dealtBy = (s) => list(s.attrs?.keygen).join() === "k-dealer";
    if (ds.length) h += '<h3>Nearest ways round</h3><div class="doors">' + ds.map((d) => "<button data-n=\"door\" data-to='" + esc(JSON.stringify(d.change)) + "'><span>" + esc(d.text) + "</span>" + (d.named
      ? "<small>" + d.named.map((s) => { const r = any(s, d.M), t = turns(s, d.M), on = [ahead(s), dealtBy(s) && !d.named.every(dealtBy) && "a dealer", r.t && r.f < r.t - 1 && (r.f ? r.f + " corrupt at most" : "passive"), ourSum(s, r) || (/our sum/.test(r.tag ?? "") && "our sum")].filter(Boolean);
        return esc(name(s)) + " <b>" + bytes(r) + "</b>" + (t && r.what !== "rounds-online" ? " in " + bytes(t) + (tried(t) ? " an attempt" : "") : "") + (here(r, d.M) || !at(r) ? "" : " at " + esc(at(r))) + (on.length ? " (" + esc(on.join("; ")) + ")" : ""); }).join(", ") + (d.named.every(dealtBy) ? "; each with a dealer" : "") + esc([...new Set(d.named.map((s) => grade(s, any(s, d.M))))].filter(Boolean).map((x) => "; " + x).join("")) + "</small>"
      : "<em>" + esc(name(d.pick)) + ", <b>" + bytes(d.r) + "</b>" + (d.r.what === "verify-bytes" ? " read" : "") + "</em>" + ((x) => (x.length ? "<small>" + gloss(cap(dots(x))) + "</small>" : ""))(clauses([...where(d.pick, d.r, d.change.n ? { ...d.M, k: 0 } : N), ...d.says.filter((x) => !/^\d+ sign$/.test(x))]).slice(0, 5))) + "</button>").join("") + "</div>";
    if (serve.length || missed.length || close.length) h += (ds.length ? '<h3 class="brief">Beside ' + (yard === frost ? "FROST" : "BLS") + "</h3>" : "") + table((yard ? line(yard, N) : "") + sure.map((s) => line(s, N, tile.get(s), "", own(s) && leads.has(s))).join("") + group("Ours, under a condition", mine, (s) => bar(s, N)) + group("Ours, short of the goal", shorts.sort(up)) +
      group(N.who === "published" && sure.length ? "At another level or size, or under a condition" : "Published work", cited) + group("Near misses, published: not counted", missed, (s) => "misses: " + why(s, N)) + group("Near misses, ours: not counted", close, (s) => "misses: " + why(s, N)), N.ck[0] === "one" && by() !== "verify-bytes") +
      (cited.length < pool.length ? '<button class="link all" data-n="all">All ' + pool.length + " published schemes</button>" : "") + (best ? '<p class="rule"><b>First place</b> goes to the lowest full price for ML-DSA-65 at this size, among designs that meet the goal and have a written proof or a paper.' + whole1 + "</p>" : "") + terms(N);
    if (xs.length) h += notions;
    if (ws.length) h += '<h3>Bounds in the way</h3><div class="walls">' + ws.map((w) => '<button data-c="bound:' + w.b.id + '"><i class="v ' + w.as + '"><i></i></i><span><b>' + Rich(w.b.name).replace(/\^([\d.]+)/, "<sup>$1</sup>") + "</b><u>" + gloss(hyp(w)) + "</u><small>" + rich(w.r.price ?? w.b.price) + "</small>" + (w.paid ? "<em>" + esc(cap(name(w.paid[0])) + ": " + w.paid[1]) + "</em>" : "") + "</span></button>").join("") + "</div>";
    if (k > 0 && k < STOPS.length - 1) h += '<button class="next" data-n="stop" data-to="' + (k + 1) + '">Next: ' + esc(STOPS[k + 1][0].replace(/^[A-Z][a-z]/, (x) => x.toLowerCase())) + "</button>";
    return '<div class="answer">' + h + "</div>";
  }

  const stop = (i) => go({ ...Object.fromEntries(KEYS.map((k) => [k, ""])), c: "", ...(STOPS[i][1].only ? { v: "" } : {}), ...STOPS[i][1] });
  document.addEventListener("click", (e) => {
    const d = e.target.closest("button[data-n]")?.dataset;
    if (!d) return;
    if (d.n === "stop") stop(+d.to);
    else if (d.n === "door") go({ ...JSON.parse(d.to), c: "" });
    else if (d.n === "all") { all = true; go({}, false); }
    else if (d.to === "who" || d.to === "only") go({ [d.to]: "", c: "" });
    else { const lim = now().lim; delete lim[d.to]; go({ f: pack(lim), c: "" }); }
  });
  // “More” and the star open a row's other conditions in place, and a marked word shows what it means.
  const unfold = (e) => { const w = e.target.closest?.("[data-w]"), m = !w && e.target.closest?.("[data-m]"); $("#word")?.remove();
    if (!w && !m) return;
    e.stopPropagation(); e.preventDefault();
    if (m) { const r = m.closest("[data-s]"), x = $(".mgn", r), b = $(".unfold", r); x.hidden = !x.hidden; b.setAttribute("aria-expanded", !x.hidden); b.textContent = x.hidden ? "more" : "less"; return; }
    const q = w.getBoundingClientRect(), p = Object.assign(document.createElement("p"), { id: "word", innerHTML: "<b>" + esc(cap(w.textContent)) + ".</b> " + typeset(w.title.replace(/\^−/, "^-")).replace(/<sup>-/, "<sup>−") + ' <button class="link" data-c="guide:map">All words</button>' });
    document.body.append(p); p.since = Date.now(); p.style.left = Math.max(8, Math.min(q.left, innerWidth - p.offsetWidth - 8)) + "px"; p.style.top = (q.bottom + p.offsetHeight + 12 > innerHeight ? q.top - p.offsetHeight - 4 : q.bottom + 4) + "px"; };
  document.addEventListener("click", (e) => { if (e.target.closest?.("#word")) setTimeout(() => $("#word")?.remove()); else unfold(e); }, true);
  document.addEventListener("keydown", (e) => { if (e.key === "Enter" && e.target.matches?.("abbr[data-w]")) unfold(e); else if (e.key === "Escape") $("#word")?.remove(); }, true);
  addEventListener("scroll", () => { if (Date.now() - $("#word")?.since > 400) $("#word").remove(); }, true);
  // On a phone the answer stands above the view, so a tap on a view leads down to it.
  document.addEventListener("click", (e) => { if (innerWidth <= 760 && e.target.closest("button[data-v]")) setTimeout(() => scrollTo(0, $("#view").getBoundingClientRect().top + scrollY - (/sticky|fixed/.test(getComputedStyle($("header")).position) ? $("header").offsetHeight : 0))); });
  document.addEventListener("change", (e) => {
    const k = e.target.dataset.n, v = e.target.value, [a, o] = v.split(":");
    if (!k) return;
    go({ c: "", only: "", ...(k === "add" ? (a === "who" ? { who: o } : { f: pack({ ...now().lim, [a]: o }) }) : k === "n" ? { n: v === "17-25" ? "" : v } : k === "sees" ? { ck: checks(v, now().ck[3]) } : k === "life" ? { ck: checks(now().ck[1], v === "lasts") } : { [k]: v }) });
    $('select[data-n="' + k + '"]')?.focus();
  });
  document.addEventListener("keydown", (e) => { if (STOPS[e.key - 1] && !e.metaKey && !e.ctrlKey && !/INPUT|SELECT/.test(e.target.tagName)) stop(e.key - 1); });
  return { asked, k: () => now().k, trusting: () => now().out, fails: (s) => fails(s), inRounds: (v) => { const o = now().lim.rounds; return !o || (v != null && rank("rounds", pace(v)) <= rank("rounds", o)); }, why: (s, skip) => why(s, now(), skip), allowed: (a) => left(now())[a] ?? null, outside: (c) => outside(c), walls: (c) => walls(c),
    first: () => { if (!asked()) return; const N = seenNow(), xs = serving(N), best = cheapest(xs, N), f = !best && inFront(xs, [], best, N); return (best ?? f.early ?? f.printed)?.id; }, row: (s) => row(s), sent: (s) => cost(s, "bytes-later", now()), cheapest: (xs) => cheapest(xs), soft: (s) => soft(s, now()) || (dealt(s, now()) && "run on " + dealt(s, now())),
    asPriced: (s, r, all) => { const N = now(); return all || !r ? r : r.apart && lent(s, r, N) ? { ...r, apart: false } : hard(r, N, s); }, bar: (s) => bar(s, now()), tight: (s) => tight(s), weak, rule: RULE1, gloss, plateau, name, stops, sentence, answer };
})();
