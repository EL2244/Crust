// End-to-end tests against token-server. Runs in node and in browsers.
import { Engine, MAX_ARGS, MemoryStore, OprfClient, Remote, TokenClient, body, currentKey, opaqueFetch, start } from "sylvanite";
import { evaluate } from "../examples/oprf.mjs";
import { dayAhead, onDemand } from "../examples/tokens.mjs";

const TYPES = ["V192", "V192T", "B192"];
const DIRECTORY = "/.well-known/private-token-issuer-directory";
const EMPTY = new Uint8Array(2);

function check(ok, what) {
  if (!ok) throw new Error(what);
}

async function refused(promise, code) {
  const e = await promise.then(() => ({ code: "no error" }), e => e);
  check(e.code == code, `expected ${code}, got ${e.code} ${e.message}`);
}

/** A fetch that passes the body of matching responses with status 200 through change. */
const altering = (part, change) => async (url, init) => {
  const r = await fetch(url, init);
  if (!String(url).includes(part) || r.status != 200) return r;
  return new Response(change(new Uint8Array(await r.arrayBuffer())), { headers: r.headers });
};
const flip = at => b => { b[at < 0 ? b.length + at : at] ^= 1; return b; };
// Changes a stored record and gives it the check value that fits, as a writer of the store can.
const sha256 = async b => new Uint8Array(await crypto.subtle.digest("SHA-256", b));
const forge = async (store, key, change) => {
  let old;
  await store.update(key, b => (old = b));
  const record = change(old.slice(0, -16)), name = await sha256(Uint8Array.from(key.match(/../g), x => parseInt(x, 16)));
  const text = new Uint8Array(32 + record.length), out = new Uint8Array(record.length + 16);
  text.set(name), text.set(record, 32), out.set(record), out.set((await sha256(text)).subarray(0, 16), record.length);
  await store.update(key, () => out);
};
const find = (hay, needle) => {
  for (let i = hay.indexOf(needle[0]); i >= 0; i = hay.indexOf(needle[0], i + 1))
    if (needle.every((x, j) => hay[i + j] == x)) return true;
  return false;
};

// A list of keys. Its date is given in milliseconds and stored in seconds.
const dated = (text, ms) => { const b = new TextEncoder().encode("12345678" + text); new DataView(b.buffer).setBigUint64(0, BigInt(Math.floor(ms / 1000))); return b; };

// env: base URL, reference of the OPRF key, module(file) -> WebAssembly.Module, store(name) -> persistent Store
export async function tests(env) {
  const { base } = env, host = new URL(base).host, engine = await start(), log = [];
  // Bytes of an output and of a stored token.
  const OUT = env.reference.length / 2 - 1, HELD = 108 + OUT;
  const text = await (await fetch(base + DIRECTORY)).text();
  // A list that is always of today, and counts how often it is read.
  const fresh = (t = text) => ({ reads: 0, get shipped() { this.reads++; return dated(t, clock); } });
  const cell = t => ({ originInfo: host, extensions: t.includes("T") ? EMPTY : undefined });
  const client = (tokenType, more) => new TokenClient({ engine, refillEngine: { call: (...a) => (more?.engine ?? engine).call(...a) }, tokenType, issuer: host, issuerUrl: base,
    directory: fresh(), cells: [cell(tokenType)], store: new MemoryStore(), now: () => clock, ...more });
  // A clock that stands still at noon; next starts a new period.
  const DAY = 86400e3;
  const noon = Date.now() - Date.now() % DAY + DAY / 2;
  let clock = noon;
  const next = more => (clock += DAY, more);
  const filled = async (t, more) => { const c = client(t, more); await c.refill(); return next(c); };
  const named = (store = new MemoryStore()) => ({ update(k, f) { if (k.startsWith("02")) this.wallet = k; if (k.startsWith("01")) this.key = k; return store.update(k, f); } });
  const take = async (c, field, site = host) => { const v = c.visit(site); return v.authorize(field).finally(() => v.close()); };
  const challenge = async t => (await fetch(`${base}/protected/${t}`)).headers.get("WWW-Authenticate");
  const show = async (t, a) => (await fetch(`${base}/protected/${t}`, { headers: { Authorization: a } })).status;
  const counting = () => {
    const f = (url, init) => { f.urls.push(String(url)); return fetch(url, init); };
    f.urls = [];
    f.count = part => f.urls.filter(u => u.includes(part)).length;
    return f;
  };
  const pausing = f => ({ call: (op, ...a) => (op == "pause" ? f(a[0]) : engine.call(op, ...a)) });
  const cases = {};
  for (const t of TYPES) cases["fetch " + t] = async () => {
    const f = counting(), c = client(t, { fetch: f, batch: 2 }), url = `${base}/protected/${t}`;
    check((await c.visit(host).fetch(url)).status == 401 && f.urls.length == 1, "no request on demand");
    check(await c.refill() == (t[0] == "B" ? 31 : 2) && await c.refill() == 0, "once a period");
    check((await c.visit(host).fetch(url)).status == 401, "not in this period");
    next();
    const v = c.visit(host);
    check((await v.fetch(url)).status == 200 && (await v.fetch(url)).status == 401, "one token a visit");
    check((await c.visit(host).fetch(url)).status == 200, "status");
    check(f.count("token-request") == 1 && f.count("/sylvanite/") == 1, "requests");
  };
  Object.assign(cases, {
    async "the example tokens.mjs"() {
      const list = new Uint8Array(await (await fetch(base + "/test/list.bin")).arrayBuffer());
      check((await onDemand(base, list, base + "/protected/V192", env.store("demand"))).status == 200, "on demand");
      await refused(onDemand(base, list, base + "/protected/B192", env.store("demand")), "Challenge");
      const [reference] = await currentKey(engine, list, "V192"), first = s => new Response("", { status: s, headers: { "WWW-Authenticate": "x" } });
      for (const [url, s] of [["http://site.example/", 401], [base, 200]])
        await refused(OprfClient.use({ engine, scheme: "V192", server: "", keys: [reference], store: new MemoryStore() }, c => c.token(list, host, url, first(s))), "Challenge");
      await refused(body(new Response("abc"), 2), "Malformed");
      let time = Date.now() - Date.now() % DAY + 1.5 * DAY;
      const c = await dayAhead(base, list, host, env.store("ahead"), { now: () => time });
      c.stop();
      check(await c.refill() == 31, "refill");
      time += DAY;
      check((await c.visit(host).fetch(base + "/protected/B192")).status == 200, "day ahead");
      await c.close();
      await refused(c.refill(), "Crashed");
    },
    async "double spend"() {
      const a = await take(await filled("V192"), await challenge("V192"));
      check(await show("V192", a) == 200 && await show("V192", a) == 401, "second use");
    },
    async "altered responses"() {
      const store = new MemoryStore();
      for (const at of [0, 20, 40, -OUT - 1, -OUT, -1])
        await refused(client("V192", next({ store, fetch: altering("token-request", flip(at)) })).refill(), "Verify");
      await refused(client("V192", next({ store, fetch: altering("token-request", b => b.slice(1)) })).refill(), "Verify");
      await refused(client("V192", next({ store, fetch: altering("token-request", () => new Uint8Array(999)) })).refill(), "Malformed");
      await client("V192", next({ store })).refill();
      const refuse = (u, i) => String(u).includes("token-request") ? new Response("", { status: 422 }) : fetch(u, i);
      await refused(client("V192", next({ store, fetch: refuse })).refill(), "Refused");
      await refused(client("V192", next({ store, fetch: altering("token-request", flip(9)) })).refill(), "Verify");
      await client("V192", next({ store })).refill();
      await refused(client("V192", { failuresPerDay: 1 }).refill(), "Malformed");
      for (const [t, o] of [["V192", { periodSeconds: 86399 }], ["V192T", { cells: [cell("V192")] }], ["V192", { refillEngine: engine }], ["V192", { cells: [{ originInfo: base }] }]]) await refused((async () => client(t, o))(), "Malformed");
    },
    async "network errors are not counted"() {
      const cut = (u, i) => String(u).includes("token-request") ? Promise.reject(new Error("down")) : fetch(u, i);
      // Three tries in one period, each after the record of periods is removed. Two failures are the limit.
      for (const [f, first, last] of [[cut, "Network", "Network"], [altering("token-request", flip(9)), "Verify", "Budget"]]) {
        const kept = new MemoryStore(), store = { update: (k, g) => (k.startsWith("00") && (store.periods = k), kept.update(k, g)) };
        for (const code of [first, first, last]) {
          await refused(client("V192", { store, fetch: f, failuresPerDay: 2 }).refill(), code);
          await kept.update(store.periods, () => undefined);
        }
      }
    },
    async "a stalled operation sends nothing"() {
      let jump = 0, posts = 0;
      const slow = (u, i) => (String(u).includes("token-request") ? posts++ : (jump = wait), fetch(u, i));
      let wait = 3001e3;
      await refused(client("V192", { fetch: slow, now: () => clock + jump }).refill(), "Network");
      (wait = 3601e3), (jump = 0);
      await refused(client("V192", { fetch: slow, now: () => clock + jump }).refill(), "Store");
      if (posts) throw new Error("sent");
    },
    async "a fetch that ignores the signal; a refill during another's request"() {
      const deaf = part => (u, i) => (String(u).includes(part) ? new Promise(() => {}) : fetch(u, i));
      for (const part of ["token-request", "/sylvanite/"]) await refused(client("V192", { issuerFetch: deaf(part), timeoutSeconds: 0.3 }).refill(), "Network");
      let other;
      const f = counting(), store = new MemoryStore(), cells = [{ originInfo: host }, { originInfo: "" }];
      const slow = async (u, i) => (String(u).includes("token-request") && (other ??= await client("V192", { store, cells, fetch: f }).refill().catch(e => e.code + e.message)), f(u, i));
      const n = await client("V192", { store, cells, fetch: slow }).refill();
      check(n == 2 && other.startsWith("Store") && f.count("token-request") == 2, "a cell was lost");
    },
    async "altered batch responses"() {
      for (const [t, at] of [["B192", -OUT - 1], ["B192", 300]])
        await refused(client(t, { fetch: altering("token-request", flip(at)) }).refill(), "Verify");
    },
    async "altered key"() {
      for (const at of [0, 100, -100])
        await refused(client("V192", { fetch: altering("/sylvanite/", flip(at)) }).refill(), "Verify");
      await refused(client("V192", { fetch: altering("/sylvanite/", () => new Uint8Array(1 << 20)) }).refill(), "Malformed");
    },
    async "directories"() {
      const d = JSON.parse(text), uri = u => fresh(JSON.stringify({ ...d, "issuer-request-uri": u }));
      for (const u of ["//other.example/r", "http://["]) await refused(client("V192", { directory: uri(u) }).refill(), "Directory");
      await refused(client("V192", { now: () => clock + 500 * DAY, directory: { shipped: dated(text, clock + 500 * DAY) } }).refill(), "NoKey");
      for (const depth of [120, 30000]) {
        const deep = text.replace("{", `{"x":${"[".repeat(depth)}${"]".repeat(depth)},`);
        await refused(client("V192", { directory: fresh(deep) }).refill(), depth > 128 ? "Malformed" : "no error");
      }
      const f = counting(), aged = age => ({ shipped: dated(text, clock - age * 1000) });
      await client("V192", { directory: aged(7 * 86400 - 36000), fetch: f }).refill();
      for (const age of [7 * 86400 - 35999, -129601]) await refused(client("V192", { directory: aged(age) }).refill(), "Directory");
      check(f.count("directory") == 0, "shipped directory");
      // A list that fails leaves the period open.
      const store = new MemoryStore();
      await refused(client("V192", { store, directory: fresh("x") }).refill(), "Malformed");
      check(await client("V192", { store }).refill() == 1, "refilled");
      check(d["token-keys"].every(k => k["token-key"].length < 200), "short token keys");
    },
    async "a stored token is shown without the network"() {
      const store = new MemoryStore(), field = await challenge("B192");
      await filled("B192", { store });
      const f = () => { throw new Error("fetch"); }, read = [];
      const watched = { update: (name, g) => (read.push(name.slice(0, 2)), store.update(name, g)) };
      const value = await take(client("B192", { store: watched, fetch: f }), field);
      check(read.join() == "02,02" && await show("B192", value) == 200, "wallet only");
    },
    async "a stalled issuer does not hold a stored token back"() {
      const field = await challenge("B192");
      const store = new MemoryStore(), c = await filled("B192", { store });
      await new Promise(asked => client("B192", { store, timeoutSeconds: 1, issuerFetch: (u, i) => new Promise((_, no) => (asked(), (i.signal.onabort = no))) }).refill().catch(() => {}));
      check(await show("B192", await take(c, field)) == 200, "shown");
      await c.forget();
      await refused(take(c, field), "Empty");
    },
    async "the secret is copied"() {
      const keySecret = new Uint8Array(32).fill(5), store = new MemoryStore(), c = client("V192", { store, keySecret });
      keySecret.fill(0);
      await c.refill();
      const f = counting();
      await filled("V192", next({ store, keySecret: new Uint8Array(32).fill(5), fetch: f }));
      check(f.count("/sylvanite/") == 0, "loaded");
      await refused((async () => client("V192", { keySecret }))(), "Malformed");
    },
    async "tokens serve for one period"() {
      const store = named(), cells = [cell("B192"), { originInfo: "" }], c = client("B192", { store, cells }), field = await challenge("B192");
      check(await c.refill() == 62, "two cells");
      await take(next(c), field);
      await refused(take(next(c), field), "Empty");
      await c.refill();
      await store.update(store.wallet, h => (check(h.length == 26 + 62 * HELD, "replaced"), h));
      check(await client("B192", { store }).refill() == 31, "other cells have records of their own");
    },
    async "of two visits that read one wallet (the lock has run out), one shows; a late write does not happen"() {
      const store = new MemoryStore(), field = await challenge("B192"), waiting = [];
      await filled("B192", { store });
      let reads = 0;
      const slow = { update: (k, f) => (++reads % 2 == 0 ? new Promise(r => waiting.push(r)) : Promise.resolve()).then(() => store.update(k, f)) };
      const both = [0, 1].map(() => take(client("B192", { store: slow }), field));
      while (waiting.length < 2) await new Promise(f => setTimeout(f, 20));
      waiting.splice(0).forEach(go => go());
      check((await Promise.allSettled(both)).map(x => x.reason?.code).sort().join() == "Store,", "one of two");
      const late = take(client("B192", { store: slow }), field);
      while (!waiting.length) await new Promise(f => setTimeout(f, 20));
      clock += 301e3;
      waiting[0]();
      await refused(late, "Store");
      clock -= 301e3;
      for (let i = 0; i < 30; i++) await take(client("B192", { store }), field);
      await refused(take(client("B192", { store }), field), "Empty");
    },
    async "a stalled cell does not move the start of the next"() {
      const f = counting(), directory = fresh(), cells = [cell("V192"), { originInfo: "" }];
      const slow = (u, i) => f(u, i).finally(() => i.method == "POST" && (clock += 3601e3));
      await refused(client("V192", { cells, directory, issuerFetch: slow }).refill(), "Store");
      clock -= 3601e3;
      check(directory.reads == 1, "one cell");
    },
    async "a token that is taken too late is not shown"() {
      const store = new MemoryStore(), field = await challenge("B192");
      await filled("B192", { store });
      let n = 0;
      const slow = { update: (k, f) => store.update(k, f).then(() => { if (++n == 2) clock += 301e3; }) };
      await refused(take(client("B192", { store: slow }), field), "Store");
      clock -= 301e3;
    },
    async "visits that overlap take in turn; long fields are refused"() {
      for (const store of [new MemoryStore(), env.store("turns")]) {
        const field = await challenge("B192");
        await filled("B192", { store });
        const all = await Promise.all([0, 1, 2, 3].map(() => take(client("B192", { store }), field)));
        check(new Set(all).size == 4, "four tokens");
        await refused(take(client("B192", { store }), field + " ".repeat(16384)), "Challenge");
      }
    },
    async "outside the time for refills the timer waits for the next"() {
      const pauses = [], c = client("V192", { now: () => clock - clock % DAY + DAY - 3600e3, refillEngine: pausing(ms => (pauses.push(ms), new Promise(() => {}))) });
      for (let i = 0; i < 50; i++) c.start();
      check(pauses.every(ms => 7200e3 <= ms && ms < DAY - 7200e3) && Math.max(...pauses) - Math.min(...pauses) > 4 * 3600e3, "spread");
    },
    async "a request with a token stops at forget and at close; a late timer does not refill"() {
      for (const stop of [(c, v) => c.forget(), (c, v) => v.close()]) {
        let held;
        const f = (u, i) => new Headers(i.headers).has("Authorization") ? new Promise((_, no) => (held = i.signal).addEventListener("abort", no)) : fetch(u, i);
        const c = await filled("B192", { fetch: f }), v = c.visit(host), r = refused(v.fetch(base + "/protected/B192"), "Network");
        while (!held) await new Promise(g => setTimeout(g, 20));
        await stop(c, v);
        await r;
      }
      const f = counting(), fire = [], c = client("V192", { fetch: f, refillEngine: pausing(() => new Promise(g => fire.push(g))) });
      c.start();
      clock += 3606e3;
      fire[0]();
      await new Promise(g => setTimeout(g, 50));
      clock -= 3606e3;
      check(!f.urls.length && fire.length == 2, "drawn again");
    },
    async "a token taken before forget returns is not sent after it"() {
      let go;
      const f = counting(), slow = { call: (op, ...a) => engine.call(op, ...a).then(r => (new TextDecoder().decode(r[0]) == "header" ? new Promise(g => (go = () => g(r))) : r)) };
      const c = await filled("B192", { fetch: f, engine: slow, refillEngine: engine }), r = refused(c.visit(host).fetch(base + "/protected/B192"), "Network");
      while (!go) await new Promise(g => setTimeout(g, 20));
      await c.forget();
      const sent = f.urls.length;
      go();
      await r;
      check(f.urls.length == sent, "not sent");
    },
    async "one refill at a time"() {
      const store = new MemoryStore(), cells = [cell("V192"), { originInfo: "" }];
      let go;
      const held = (u, i) => (i.method == "POST" && !go ? new Promise(r => (go = r)) : Promise.resolve()).then(() => fetch(u, i));
      const first = client("V192", { store, cells, issuerFetch: held }).refill();
      while (!go) await new Promise(f => setTimeout(f, 20));
      await refused(client("V192", { store, cells }).refill(), "Store");
      clock += 3901e3;
      check(await client("V192", { store, cells }).refill() == 1, "the lease has ended");
      go();
      await refused(first, "Store");
      clock -= 3901e3;
    },
    async "a refill under way stores nothing after forget"() {
      const store = env.store("forget " + clock), field = await challenge("B192");
      let go;
      const held = (u, i) => (i.method == "POST" ? new Promise(r => (go = r)) : Promise.resolve()).then(() => fetch(u, i));
      const c = client("B192", { store, issuerFetch: held }), refill = c.refill();
      while (!go) await new Promise(f => setTimeout(f, 20));
      await client("B192", { store }).forget();
      go();
      await refused(refill, "Store");
      await refused(take(next(c), field), "Empty");
    },
    async "the timer refills"() {
      const f = counting(), field = await challenge("V192");
      const c = client("V192", { fetch: f, timeoutSeconds: 7, refillEngine: pausing(ms => engine.call("pause", ms == 7000 ? ms : 50)) });
      for (const at of [3599e3, DAY - 10800e3]) {
        clock += at - clock % DAY;
        c.start();
        await new Promise(f => setTimeout(f, 500));
        check(!f.urls.length, "not at the edge");
      }
      const refill = c.refill.bind(c);
      await new Promise(f => { c.refill = () => refill().then(n => (n && f(), n)); clock -= 1e3; setTimeout(f, 30e3); });
      c.stop();
      clock += DAY * 1.5 - clock % DAY;
      await take(c, field);
    },
    async "only https"() {
      for (const o of [{ issuerUrl: "http://a.example" }, { requestUrl: "http://a.example/r" }, { keyUrl: "http://a.example" }])
        await refused(client("V192", o).refill(), "Malformed");
    },
    async "requests from an opaque origin"() {
      if (!globalThis.document) return;
      const f = counting();
      check((await (await filled("B192", { fetch: f, issuerFetch: opaqueFetch() })).visit(host).fetch(base + "/protected/B192")).status == 200, "status");
      check(f.urls.length == 2, "only the origin sees the page");
      check(await opaqueFetch()(base + DIRECTORY, { signal: AbortSignal.abort() }).then(() => false, () => true), "aborted");
      check(globalThis.length == 0, "the frame cannot be named");
      const plain = globalThis.fetch;
      globalThis.fetch = () => Promise.reject(new Error("plain"));
      await client("V192").refill().finally(() => (globalThis.fetch = plain));
    },
    async "no copy of the key from the HTTP cache"() {
      // The server sends max-age of a year.
      const seen = [], f = (u, i) => { if (String(u).includes("/sylvanite/")) seen.push(i.cache); return fetch(u, i); };
      await client("V192", { fetch: f }).refill();
      check(seen.length == 1 && seen[0] == "no-store", "cache mode");
    },
    async "challenges"() {
      const field = await challenge("V192T"), c = await filled("V192T", { batch: 2 });
      await refused(take(c, field, "other.example"), "Challenge");
      await refused(take(client("V192T", { origins: ["a.example"] }), field), "Challenge");
      await refused(take(client("V192T", { issuer: "other.example" }), field), "Challenge");
      await refused(take(client("V192"), field), "Unsupported");
      check(await show("V192T", await take(c, field.replace(/token-key="./, 'token-key="Z'))) == 200, "token-key is ignored");
      await refused(take(client("V192T", { cells: [{ originInfo: "", extensions: EMPTY }] }), field), "Challenge");
      const raw = atob(field.match(/challenge="(.*?)"/)[1].replace(/-/g, "+").replace(/_/g, "/")), at = 4 + host.length;
      const bound = btoa(raw.slice(0, at) + " " + "c".repeat(32) + raw.slice(at + 1)).replace(/\+/g, "-").replace(/\//g, "_");
      await refused(take(c, `PrivateToken challenge="${bound}"`), "Challenge");
      check(await show("V192T", await take(c, 'Basic realm="a,b", ' + field)) == 200, "second challenge");
    },
    async "fetch leaves other cases alone"() {
      const field = await challenge("V192"), store = new MemoryStore(), cells = [cell("V192"), { originInfo: "a.example" }];
      const raw = atob(field.match(/challenge="(.*?)"/)[1].replace(/-/g, "+").replace(/_/g, "/")).slice(0, 5 + host.length) + "\0\ta.example";
      const own = `PrivateToken challenge="${btoa(raw).replace(/\+/g, "-").replace(/\//g, "_")}"`;
      await filled("V192", { store, cells });
      // The last case shows that the store holds a token for the site.
      for (const [url, value, requests] of [["http://a.example/", own, 1], ["https://a.example/", field, 1], ["https://a.example/", "Basic realm=x", 1], ["https://a.example/", own, 2]]) {
        const seen = [], fake = (u, i) => (seen.push(new Headers(i.headers).has("Authorization")), new Response("", { status: 401, headers: { "WWW-Authenticate": value } }));
        check((await client("V192", { store, cells, fetch: fake }).visit("a.example").fetch(url)).status == 401, url);
        check(seen.length == requests && seen.filter(x => x).length == requests - 1, url + " " + seen);
      }
    },
    async "visits use no cache, referrer, redirect or credentials"() {
      const seen = [], f = (u, i) => (String(u).includes("/protected/") && seen.push(i), fetch(u, i)), c = await filled("B192", { fetch: f });
      const given = { cache: "default", referrerPolicy: "unsafe-url", redirect: "follow", credentials: "same-origin" }, text = i => Object.keys(given).map(k => i[k]).join();
      check((await c.visit(host).fetch(base + "/protected/B192", given)).status == 200, "status");
      check(seen.length == 2 && seen.every(i => text(i) == "no-store,no-referrer,error,omit"), "options");
      await c.visit(host).fetch(base + "/protected/B192", given, true);
      check(text(seen[3]) == text(given), "linkable");
    },
    async "a stalled issuer, a closed engine"() {
      const stall = (u, i) => String(u).includes("token-request")
        ? new Promise((_, no) => i.signal.addEventListener("abort", () => no(new Error("aborted")))) : fetch(u, i);
      await refused(client("V192", { fetch: stall, timeoutSeconds: 1 }).refill(), "Network");
      const other = await start(), c = client("V192", { engine: other });
      await c.refill();
      await other.close();
      await refused(c.refill(), "Crashed");
    },
    async "stored key"() {
      for (const keySecret of [undefined, new Uint8Array(32).fill(7)]) {
        const store = named(env.store("key" + !!keySecret)), f = counting();
        await filled("V192", next({ store, keySecret, fetch: f }));
        await filled("V192", next({ store, keySecret, fetch: f }));
        check(f.count("/sylvanite/") == 1, "loaded from the store");
        await forge(store, store.key, flip(-1));
        await filled("V192", next({ store, keySecret, fetch: f }));
        await store.update(store.key, b => flip(-1)(b.slice()));
        await filled("V192", next({ store, keySecret, fetch: f }));
        await filled("V192", next({ store, keySecret, fetch: f }));
        check(f.count("/sylvanite/") == 3, "a damaged key is replaced");
        await forge(store, store.key, flip(100));
        check((await (await filled("V192", next({ store, keySecret, fetch: f }))).visit(host).fetch(base + "/protected/V192")).status == 200, "status");
        check(f.count("/sylvanite/") == 4, "fetched again");
      }
    },
    async "a damaged wallet does not reach the engine, and forget clears it"() {
      const field = await challenge("B192"), seen = [];
      const spy = { call: (op, ...a) => (op == "client_step" && a[2] == "bytes" && seen.push(a[3].length), engine.call(op, ...a)) };
      // The count, the length of the first token's extensions, a byte of that token, the check value, and the end.
      for (const [i, change] of [flip(9), flip(10 + HELD - 9), flip(20), flip(-1), b => b.slice(0, -16), b => b.slice(0, 1), b => b.slice(0, 16)].entries()) {
        const store = named(i % 2 ? new MemoryStore() : env.store("damaged" + i)), c = await filled("B192", { store, engine: spy });
        await store.update(store.wallet, b => change(b.slice()));
        seen.length = 0;
        await refused(take(c, field), "Store");
        check(seen.join() == "1", "read as " + seen);
        await c.forget();
        await refused(take(c, field), "Empty");
        check(await c.refill() == 31 && await show("B192", await take(next(c), field)) == 200, "refilled");
      }
      // What forget replaces is the damaged record that it read.
      const store = named(), c = await filled("B192", { store }), wallet = store.wallet;
      let good, n = 0;
      await store.update(wallet, b => flip(9)((good = b).slice()));
      const mended = { update: async (k, f) => (k == wallet && ++n == 2 && await store.update(k, () => good), store.update(k, f)) };
      await client("B192", { store: mended }).forget();
      check(n == 4, "tried again");
      await refused(take(c, field), "Empty");
      // A wallet under the name of another shelf.
      await c.refill();
      const other = "020" + (+store.wallet[3] + 1) % 3 + wallet.slice(4);
      await store.update(store.wallet, b => (good = b));
      await store.update(other, () => good);
      next();
      await refused(take(next(c), field), "Store");
    },
    async "generic batch"() {
      const f = counting(), c = client("V192T", { batch: 3, fetch: f }), field = await challenge("V192T");
      check(await c.refill() == 3, "count");
      next();
      for (let i = 0; i < 3; i++) check(await show("V192T", await take(c, field)) == 200, "status");
      check(f.count("token-request") == 1, "requests");
      const store = named();
      await refused(client("V192T", { batch: 3, store, fetch: altering("token-request", flip(-1)) }).refill(), "Verify");
      const part = altering("token-request", (b, n = (b.length - 2) / 3 * 2 + 1) => Uint8Array.of(0x40 | n >> 8, n & 255, ...b.subarray(2, n + 1), 0));
      await refused(client("V192T", next({ batch: 3, store, fetch: part })).refill(), "Refused");
      check(!store.wallet, "no token kept");
    },
    async "two clients never spend one token"() {
      const field = await challenge("B192"), a = client("B192", { store: env.store("two") }), b = client("B192", { store: env.store("two") });
      await a.refill();
      next();
      const insist = c => take(c, field).catch(e => (check(e.code == "Store", e.code), insist(c)));
      const all = await Promise.all(Array.from({ length: 30 }, (_, i) => insist(i % 2 ? a : b)));
      check(new Set(all).size == 30, "distinct");
    },
    async "the example oprf.mjs"() {
      const reference = Uint8Array.from(env.reference.match(/../g), x => parseInt(x, 16)), run = x => evaluate(base + "/oprf", reference, x, env.store("example"));
      const [a, b, c] = [await run("x"), await run("x"), await run("y")];
      check(a.length == OUT && String(a) == String(b) && String(a) != String(c), "outputs");
      const pk = new Uint8Array(await (await fetch(base + "/oprf/key")).arrayBuffer());
      await refused(OprfClient.use({ engine, scheme: "V192", server: "", keys: [reference], store: new MemoryStore() }, async c => (await c.validate(pk), c.evaluate(["x"], "",
        async r => (check((await fetch(base + "/oprf/other", { method: "POST", body: r })).status == 400, "other paths"), EMPTY)))), "Verify");
    },
    async "OPRF operations"() {
      const e = await Engine.load(await env.module("full.wasm")), call = async (op, ...args) => e.call(op, args);
      const memory = () => new Uint8Array(e.e.memory.buffer), input = crypto.getRandomValues(new Uint8Array(32));
      for (const s of ["P192T", "v192"]) {
        const [sk, pk] = await call("oprf_generate", s), [server, ref, ek] = await call("oprf_server", s, sk);
        const [key] = await call("oprf_validate", s, pk, ref), [direct] = await call("oprf_evaluator", s, ek);
        const [request, state] = await call("oprf_blind", key, "", input);
        const [response] = await call("oprf_blind_evaluate", server, "", request), [out] = await call("oprf_finalize", state, response);
        check(String(out) == String((await call("oprf_evaluate", direct, "", input))[0]), "outputs agree");
        await refused(call("oprf_finalize", state, response), "Malformed");
        const [, next] = await call("oprf_blind", key, "", input);
        check(String(next) != String(state), "a new number");
        await refused(call("oprf_finalize", state, response), "Malformed");
        await refused(call("oprf_blind", server, "", input), "Malformed");
        await refused(call("oprf_validate", s, pk), "Malformed");
        await refused(call("shape", "X192"), "Unsupported");
        for (const x of [input.buffer, new Uint16Array(1), "\ud800", -1, 0.5, 1n]) await refused(call("oprf_evaluate", direct, "", x), "Malformed");
        for (const h of [next, key, server, direct]) await call("free", h);
        for (const x of [input, out, sk.subarray(2), ek.subarray(-64)]) check(!find(memory(), x.subarray(0, 16)), "left");
      }
    },
    async "the OPRF client keeps its list and the limit"() {
      const s = await Engine.load(await env.module("full.wasm")), store = env.store("oprf");
      let time = 5e11, queue = Promise.resolve();
      const lock = globalThis.indexedDB ? undefined : () => { let f; const r = queue, held = new Promise(g => (f = g)); queue = r.then(() => held); return r.then(() => f); };
      if (lock) await refused(OprfClient.use({ engine, scheme: "V192", server: "", keys: [EMPTY], store: { update: (k, f) => store.update(k, f) } }), "Malformed");
      for (const scheme of ["V192T", "V192"]) {
        const [sk, pk] = s.call("oprf_generate", [scheme]), [server, ref, ek] = s.call("oprf_server", [scheme, sk]);
        const tag = scheme == "V192T" ? "t" : "", good = async r => s.call("oprf_blind_evaluate", [server, tag, r])[0];
        const use = (f, more) => OprfClient.use({ engine, scheme, server: String(ref), keys: [ref], trusted: true, store, lock, limit: 3, periodSeconds: 100, now: () => time, ...more }, f);
        const want = String(s.call("oprf_evaluate", [s.call("oprf_evaluator", [scheme, ek])[0], tag, "x"])[0]);
        const short = await use(async c => {
          await refused(c.evaluate(["x"], tag, good), "Unknown");
          const short = await c.validate(pk);
          for (const out of await Promise.all([0, 1].map(() => c.evaluate(["x"], tag, good)))) check(String(out[0]) == want, "output");
          await refused(c.evaluate([], tag, good), "Input");
          return short;
        });
        const run = (send, more) => use(async c => (await c.load(short), c.evaluate(["x"], tag, send)), more);
        for (const out of await Promise.all([0, 1, 2].map(() => run(good)))) check(String(out[0]) == want, "output");
        const x = new TextEncoder().encode("x");
        check(String((await use(async c => { await c.load(short); const r = c.evaluate([x], tag, good); x.fill(0); return r; }))[0]) == want, "read late");
        // A held response delays no other client.
        await run(async r => (await run(good), good(r)));
        // Sessions without a response do not count.
        const never = () => new Promise(() => {}), loaded = (f, timeoutSeconds) => use(async c => (await c.load(short), f(c)), { timeoutSeconds });
        for (let i = 0; i < 4; i++) {
          await loaded(c => Promise.all([0, 1, 2].map(() => c.evaluate(["x"], tag, good))));
          await loaded(c => new Promise(f => c.evaluate(["x"], tag, () => (f(), never())).catch(() => {})), 0.2);
          await refused(run(never, { timeoutSeconds: 0.01 }), "Network");
          await refused(run((_, signal) => ((signal.onabort = () => {}), never()), { timeoutSeconds: 0.01 }), "Network");
          await refused(run(() => { throw { code: "sync" }; }), "sync");
        }
        // Without exclusion a stale write fails.
        const free = { lock: async () => () => {}, server: "free " + ref }, ends = [];
        for (let i = 0; i < 6; i++) ends.push(...await Promise.all([0, 1, 2].map(() => run(async () => EMPTY, free).catch(e => e.code))));
        check(ends.filter(x => x == "Verify").length == 3, "past the limit: " + ends);
        await refused(run(() => Promise.reject({ code: "gone" })), "gone");
        await refused(run(async r => flip(0)(await good(r))), "Verify");
        await refused(run(async () => new Uint8Array(MAX_ARGS)), "Verify");
        await use(async c => {
          await c.load(short);
          await refused(c.evaluate(["x"], tag, async () => EMPTY), "Verify");
        });
        let sent = 0;
        const counted = async r => (sent++, good(r));
        await refused(run(counted), "Limit");
        await refused(run(counted, { store: { update: () => Promise.reject(new Error("no")) } }), "Store");
        await refused(run(counted, { store: { update: async (_, f) => void f(new Uint8Array()) } }), "Store");
        check(sent == 0, "sent past the limit");
        time += 1e5;
        await run(good);
        await refused(run(good, { trusted: false }), "Unknown");
        await refused(run(good, { keys: [] }), "Malformed");
        await refused(run(good, { keys: [flip(20)(ref.slice()), ref] }), "Key");
        await use(async c => {
          await c.load(short);
          await refused(c.evaluate(["x"], tag, async () => EMPTY), "Verify");
          await refused(c.evaluate(["x"], tag, good), "Limit");
        }, { burst: 1 });
        await refused((await use(async c => c)).load(short), "Malformed");
      }
      await refused(OprfClient.use({ engine, scheme: "X", server: "", keys: [], store, lock }), "Unsupported");
      await refused(OprfClient.use({ engine, scheme: "V192", server: "", keys: [EMPTY], store, lock, limit: 1025 }), "Malformed");
    },
    async "whatever is answered, the clients pass on the clock and keep the limit"() {
      const s = await Engine.load(await env.module("full.wasm")), [sk, pk] = s.call("oprf_generate", ["V192"]), [server, ref] = s.call("oprf_server", ["V192", sk]);
      const times = new Set(), at = { holder_begin: a => ({ blind: a[5], finalize: a[6] })[a[3]], client_start: a => a[2], client_step: a => a[1] };
      const spy = { call: (op, ...a) => (times.add(at[op]?.(a)), engine.call(op, ...a)) };
      const bytes = n => new Uint8Array(n).map(() => Math.random() * 256), any = most => bytes(Math.floor(most ** Math.random()));
      const store = new MemoryStore(), use = (f, server) => OprfClient.use({ engine: spy, scheme: "V192", server, keys: [ref], trusted: true, store, now: () => clock }, f);
      const short = await use(c => c.validate(pk), "");
      const run = (send, server) => use(async c => (await c.load(short), c.evaluate(["x"], "", send)), server).catch(e => e.code);
      const wrong = [async () => any(2 ** 21), async () => bytes(2 ** 18 + Math.floor(Math.random() * 2 ** 20)), async r => flip(-1)(s.call("oprf_blind_evaluate", [server, "", r])[0])];
      for (let i = 0; i < 3; i++) {
        const ends = [];
        for (let j = 0; j < 12; j++) ends.push(await run(wrong[(i + j) % 3], "s" + i));
        check(String(ends) == String([...Array(8).fill("Verify"), ...Array(4).fill("Limit")]), "past the limit: " + ends);
      }
      // Tokens: cells of one period draw on one count.
      const cells = Array.from({ length: 4 }, (_, i) => ({ originInfo: "s" + i })), answers = [];
      const reply = async (u, i) => {
        if (!String(u).includes("token-request")) return fetch(u, i);
        answers.push(any(900));
        return new Response(answers.at(-1), { headers: { "Content-Type": "application/private-token-response", Date: new Date(clock + DAY).toUTCString() } });
      };
      for (let i = 0; i < 4; i++) await client("V192", { engine: spy, cells, fetch: reply, store }).refill().catch(() => {});
      check(answers.length == 4, answers.length + " requests in a period");
      times.delete(undefined);
      check(String([...times]) == clock / 1000, "times: " + [...times]);
    },
    async "the locks of the OPRF client"() {
      const s = await Engine.load(await env.module("full.wasm")), [sk, pk] = s.call("oprf_generate", ["V192"]), [server, ref] = s.call("oprf_server", ["V192", sk]);
      const good = async r => s.call("oprf_blind_evaluate", [server, "", r])[0];
      const run = (store, send, more) => OprfClient.use({ engine, scheme: "V192", server: String(ref), keys: [ref], store, ...more }, async c => (await c.validate(pk), c.evaluate(["x"], "", send)));
      // Right responses that arrive together pass and leave the count at 0.
      const together = async (db, stores) => {
        for (let i = 0; i < 6; i++) {
          let go, n = 0;
          const all = new Promise(f => (go = f));
          await Promise.all(stores.map(store => run(store, async r => { const y = await good(r); if (++n == stores.length) go(); await all; return y; })));
          await db.update("oprf " + ref, r => (check(r[8] == 0, "count"), r));
        }
      };
      const db = new MemoryStore(), shared = new MemoryStore();
      await together(db, [db, db]);
      // A subclass may share its storage, so it needs Web Locks or a lock.
      class Shared extends MemoryStore { async update(k, f) { await new Promise(g => setTimeout(g, 2)); return shared.update(k, f); } }
      if (globalThis.indexedDB) await together(shared, [new Shared(), new Shared()]);
      else await refused(run(new Shared(), good), "Malformed");
      await together(env.store("both"), [env.store("both"), env.store("both")]);
      for (const [server, code] of [["https://a.example", "Verify"], ["https://A.example/", "Limit"]]) await refused(run(env.store("url"), async () => EMPTY, { server, limit: 1, burst: 1 }), code);
      await refused(run(db, good, { keys: ["00"] }), "Malformed");
      await refused(run(db, good, { now: () => 1.8e9 }), "Malformed");
      for (let i = 0; i < 2; i++) await refused(run(db, async r => (await good(r)).buffer, { server: "types", limit: 1, burst: 1 }), "Malformed");
      await refused(OprfClient.use({ engine, scheme: "V192", server: "", keys: [ref], store: db }, c => c.evaluate([5], "", good)), "Input");
      await run(db, good, { timeoutSeconds: 4.0005 });
      await run(db, good, { timeoutSeconds: 1e7 });
      await refused(run(db, good, { lock: () => { throw new Error("no"); } }), "Store");
      await refused(run(db, good, { lock: () => Promise.reject(new Error("no")) }), "Store");
    },
    async "a handle serves one engine"() {
      const full = await env.module("full.wasm"), s = await Engine.load(full), [sk, pk] = s.call("oprf_generate", ["P192T"]);
      const [server, ref] = s.call("oprf_server", ["P192T", sk]), open = async () => {
        const e = await Engine.load(full), [key] = e.call("oprf_validate", ["P192T", pk, ref]);
        return [e, ...e.call("oprf_blind", [key, "", "x"])];
      };
      const [, old, stale] = await open(), [e, request, state] = await open(), call = async (op, ...args) => e.call(op, args);
      const late = s.call("oprf_blind_evaluate", [server, "", old])[0];
      for (const h of [stale, stale.subarray(0, 8), 65537]) await refused(call("oprf_finalize", h, late), "Malformed");
      await call("oprf_finalize", state, s.call("oprf_blind_evaluate", [server, "", request])[0]);
      const [f, again, spent] = await open(), last = async r => f.call("oprf_finalize", [spent, r]);
      await refused(last(new Uint8Array(MAX_ARGS)), "Verify");
      await refused(last(s.call("oprf_blind_evaluate", [server, "", again])[0]), "Malformed");
    },
    async "long arguments are refused before they are copied"() {
      const e = await Engine.load(await env.module("full.wasm")), before = e.memory, big = new Uint8Array(MAX_ARGS);
      for (const args of [[big], Array(3).fill(big.subarray(MAX_ARGS / 2)), ["\u20ac".repeat(MAX_ARGS / 2)]])
        await refused((async () => e.call("shape", args))(), "Malformed");
      check(e.memory == before, "memory grew");
      e.call("shape", ["V192"]);
      await refused(engine.call("shape", big), "Malformed");
    },
    async "the worker gets the argument alone"() {
      const sent = [], remote = new Remote({ postMessage: (m, t) => sent.push(structuredClone(m, { transfer: t })), terminate() {} }, null);
      const pool = Uint8Array.of(1, 2, 3, 4, 5, 6);
      remote.call("shape", pool.subarray(2, 4));
      check(sent[1].args[0].buffer.byteLength == 2 && String(pool) == "1,2,3,4,5,6", "the whole buffer went along");
    },
    async "a key that met a fault answers no more"() {
      const e = await Engine.load(await env.module("full.wasm")), call = async (op, ...args) => e.call(op, args);
      const [sk, pk] = await call("oprf_generate", "P192T"), [, ref] = await call("oprf_server", "P192T", sk);
      const [request] = await call("oprf_blind", (await call("oprf_validate", "P192T", pk, ref))[0], "", "x");
      const s = await Engine.load(await env.module("full.wasm")), [server] = s.call("oprf_server", ["P192T", sk]);
      const ask = async () => s.call("oprf_blind_evaluate", [server, "", request]);
      await ask();
      // The two copies of S^T begin with 2048 equal words.
      const words = () => new BigUint64Array(s.e.memory.buffer), m = words(), seen = new Map(), pairs = [];
      for (let i = Math.ceil(s.e.__heap_base.value / 8); i + 2048 <= m.length; i++) {
        if (!m[i] || !m[i + 1]) continue;
        const k = m[i] + " " + m[i + 1], j = seen.get(k);
        if (j === undefined) seen.set(k, i);
        else if (m.subarray(i, i + 2048).every((x, n) => x == m[j + n])) pairs.push(i), (i += 2047);
      }
      for (const i of pairs) {
        words()[i] ^= 1n;
        const code = await ask().then(() => "", e => e.code);
        words()[i] ^= 1n;
        if (code == "Fault") return refused(ask(), "Malformed");
      }
      check(false, "no fault seen");
    },
    async "the calling convention"() {
      const e = await Engine.load(await env.module("client.wasm")), raw = e.e, memory = () => new Uint8Array(raw.memory.buffer);
      const mark = crypto.getRandomValues(new Uint8Array(16)), give = (b, at = raw.arg(b.length)) => memory().set(b, at);
      give(new TextEncoder().encode("V192"));
      check(raw.shape() == 0 && raw.results() == 4, "four numbers");
      const text = i => new TextDecoder().decode(memory().slice(raw.result(i), raw.result(i) + raw.result_len(i)));
      check(raw.shape() == 1 && raw.results() == 2 && text(0) == "Malformed" && text(1) == "malformed message", "an error has a name and a message");
      give(mark);
      raw.clear();
      check(raw.results() == 0 && !find(memory(), mark), "clear frees arguments and results");
      const [low, high] = [raw.stack_low(), raw.stack_high()];
      check(high - low == 2 ** 18, "the stack");
      memory().set(mark, low), memory().set(mark, high - 16);
      e.call("shape", ["V192"]);
      check(!find(memory(), mark), "the stack is erased after a call");
    },
    async "arguments of the clients"() {
      const e = await Engine.load(await env.module("client.wasm")), call = async (op, ...args) => e.call(op, args), text = b => new TextDecoder().decode(b);
      const [holder] = await call("holder_new", "V192", 8, 2, 86400, 0, EMPTY);
      check((await call("holder_begin", holder, 0, "", "cancel", 1)).map(text).join() == "fail,Unknown", "cancel");
      const open = (failures, ...secret) => call("client_new", "V192", "i", "https://i", "", "", 7 * 86400, 86400, 1, failures, secret.length, ...secret, 0, 1, "", 1, "", 1, "");
      await refused(open(0, new Uint8Array(32)), "Malformed");
      // At midnight no refill starts.
      const [name, last, count] = await call("client_start", (await open(0, new Uint8Array(32).fill(1)))[0], Uint8Array.of(0), 86400);
      check(text(name) == "count" && [...last, ...count].every(x => x == 0), "count");
      const input = async () => String((await call("client_ticket_new", "V192", "i", EMPTY, "", 'PrivateToken challenge="UwMAAWkAAAA="', "a"))[1]);
      check(await input() != await input(), "a new nonce for each ticket");
    },
    async "memory is erased"() {
      const e = await Engine.load(await env.module("client.wasm")), memory = () => new Uint8Array(e.e.memory.buffer);
      const local = { call: async (op, ...args) => (op == "pause" ? engine.call(op, ...args) : e.call(op, args)) }, store = named();
      await refused((await filled("B192", { engine: local, store })).visit(host).authorize(""), "Unsupported");
      let held;
      await store.update(store.wallet, h => (held = h));
      check(held.length == 26 + 31 * HELD && find(memory(), new TextEncoder().encode(host)), "the search finds the issuer's name");
      for (let t = 10; t < held.length - 16; t += HELD)
        check(!find(memory(), held.subarray(t + 2, t + 18)) && !find(memory(), held.subarray(t + 98, t + 114)), "left");
      await refused(local.call("no_such_operation"), "Crashed");
      check(memory().every(x => x == 0), "erased after a crash");
      await refused(local.call("shape", "V192"), "Crashed");
    },
  });
  let failed = 0;
  for (const [name, f] of Object.entries(cases))
    await ((clock = noon), f()).then(() => log.push("ok   " + name), e => { failed++; log.push(`FAIL ${name}: ${e.code ?? ""} ${e.message}`); });
  await engine.close();
  return { failed, text: log.join("\n") };
}
