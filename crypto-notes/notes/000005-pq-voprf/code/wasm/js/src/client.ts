// The Privacy Pass client (writeup/USE.md).
import { opaqueFetch } from "./opaque.js";
import { type Arg, type Bytes, SylvaniteError, asNumber, asText, checkSize, millis } from "./engine.js";
import type { Remote } from "./remote.js";
import { type Store, lock } from "./store.js";

export interface Options {
  engine: Remote;
  /** Another engine, for refills: in the same one their work would delay the showing of tokens. */
  refillEngine: Remote;
  /** V192, V192T or B192. Fixed by configuration, never negotiated. */
  tokenType: "V192" | "V192T" | "B192";
  /** The issuer's name as it appears in challenges. */
  issuer: string;
  /** Default: https:// and the name. This URL, requestUrl and keyUrl must be https or on localhost. */
  issuerUrl?: string;
  /** Where token requests go, if not to the directory's URI, which must be on the issuer's origin. */
  requestUrl?: string;
  /** Where the public key is fetched, if not from the issuer: the base URL of a relay or cache.
   * Set it if requestUrl is a relay, or the issuer sees the client's address. */
  keyUrl?: string;
  /** What is requested and shown, at most 16: a value of origin_info (a list of names, or "" for tokens that any origin
   * takes) and, for V192T, of the extensions. Challenges add nothing to this. */
  cells: { originInfo: string; extensions?: Uint8Array }[];
  /** The origins whose challenges are answered. Sites can read this list, so all clients must have the same. Default: all that a cell allows. */
  origins?: string[];
  /** The list of keys: a file from a publisher that the issuer does not control, which serves for up to one window from its date. */
  directory: { shipped: Uint8Array };
  /** Holds tokens, the failure count, the periods refilled and the key, so it should outlive the page.
   * Whoever can write to it can plant or take tokens and reset the count. Each value ends with a check value, which detects damage, not tampering
   * and needs crypto.subtle, so a page must be served over https or from localhost. */
  store: Store;
  /** 32 random bytes that writers of the store cannot read; the client keeps a copy. They authenticate the stored key.
   * Without them the key's proof is checked at each refill. */
  keySecret?: Uint8Array;
  /** Added to issuance requests, for example credentials for the attester. Method, body, redirect, referrer policy, signal, Content-Type and Accept are ignored. */
  requestInit?: RequestInit;
  /** Single-token types: tokens per cell and period, 1 to 16. Default 1. */
  batch?: number;
  /** Each cell is refilled once in this time, for the next. Default and least: 1 day. */
  periodSeconds?: number;
  /** At least twice the number of cells, at most 1024. Default 8 or that least value. */
  failuresPerDay?: number;
  /** For each request to the issuer or the key server, and for the headers of a visit's first request. Default 60. */
  timeoutSeconds?: number;
  fetch?: typeof fetch;
  /** For requests to the issuer and the key server, if not fetch: a relay, which the claims on privacy need. The default in a page is opaqueFetch(),
   * which sends no cookies; plain fetch shows them the page's origin. Both can share connections with the requests that carry tokens. */
  issuerFetch?: typeof fetch;
  /** Lets start run in a frame, where the page around it decides when the issuer sees the client. */
  framed?: boolean;
  /** Milliseconds, as Date.now. */
  now?: () => number;
}

const ANONYMOUS: RequestInit = { credentials: "omit", referrerPolicy: "no-referrer", redirect: "error", cache: "no-store" };
const NONE = new Uint8Array(), ZERO = new Uint8Array(8);
/** Reads all bytes, wherever the strings differ. */
const same = (a: Uint8Array, b: Uint8Array) => a.length == b.length && !a.reduce((d, x, i) => d | (x ^ b[i]), 0);

/** Bytes of the check value, and what the engine gets for a damaged record: too short to be read as any record, and never written. */
const CHECK = 16, DAMAGED = Uint8Array.of(0);
const sha256 = async (b: Bytes) => new Uint8Array(await crypto.subtle.digest("SHA-256", b));

async function check(name: Bytes, record: Bytes): Promise<Bytes> {
  const text = new Uint8Array(new ArrayBuffer(32 + record.length));
  text.set(await sha256(name));
  text.set(record, 32);
  return (await sha256(text).finally(() => text.fill(0))).subarray(0, CHECK);
}

/** The record and its check value, in a new array. An empty record is absent, and has none. */
async function sealed(name: Bytes, record: Bytes): Promise<Bytes> {
  const value = record.length ? await check(name, record) : NONE, out = new Uint8Array(new ArrayBuffer(record.length + value.length));
  out.set(record);
  out.set(value, record.length);
  return out;
}

/** The record, if it matches its check value. A parser would take bytes of tokens for lengths after a damaged length. */
async function opened(name: Bytes, stored: Bytes): Promise<Bytes> {
  const record = stored.subarray(0, Math.max(0, stored.length - CHECK));
  return !stored.length || same(await check(name, record), stored.subarray(record.length)) ? record : DAMAGED;
}

const hex = (b: Uint8Array) => Array.from(b, x => x.toString(16).padStart(2, "0")).join("");

/** The body, or Malformed if it is longer than the limit. */
export async function body(response: Response, limit: number): Promise<Bytes> {
  const out = new Uint8Array(limit), reader = response.body!.getReader();
  let len = 0;
  const next = () => reader.read().catch(cause => { throw new SylvaniteError("Network", String(cause)); });
  for (let r; !(r = await next()).done; len += r.value.length) {
    if (len + r.value.length > limit) {
      await reader.cancel();
      throw new SylvaniteError("Malformed", "response too long");
    }
    out.set(r.value, len);
  }
  return out.slice(0, len);
}

const dropped = new FinalizationRegistry<[Remote, Bytes]>(([engine, h]) => engine.call("free", h).catch(() => {}));

const MAX_FIELD = 16384;
let opaque: typeof fetch | undefined;
const inPage = () => (globalThis.document ? (opaque ??= opaqueFetch()) : undefined);

/** One visit to one site: a page load or the start of an application. It looks for a token once, and touches
 * nothing but the stored tokens. */
export class Visit {
  private queue: Promise<unknown>;
  private readonly sending = new AbortController();
  private last = 0;

  constructor(private readonly client: TokenClient, readonly site: string, private readonly handle: Promise<Bytes>) {
    this.queue = handle.then(h => dropped.register(this, [client.o.engine, h], this), () => {});
  }

  /** As fetch, and answers a PrivateToken challenge of this site, if it came over TLS (or from localhost) without a
   * redirect. Without a token, or if the store fails, it returns the first response. The body must not be a stream.
   * It uses no cache, referrer, redirect or credentials, which would link visits, and in a page, unless the option fetch is set,
   * it goes through opaqueFetch, whose network state in Chrome ends with the page; the site must then allow any origin. `linkable` turns this off. */
  async fetch(url: string | URL, given: RequestInit = {}, linkable = false): Promise<Response> {
    const init = linkable ? given : { ...given, ...ANONYMOUS };
    const to = new URL(url, globalThis.document?.baseURI ?? globalThis.location?.href);
    const fetch = this.client.o.fetch ?? (linkable ? undefined : inPage());
    // Timers run in the worker, and end with the headers.
    const after = (seconds: number, stop: AbortController) => {
      let on = true;
      this.client.o.engine.call("pause", Math.max(0, millis(seconds))).catch(() => {}).then(() => on && stop.abort());
      return () => (on = false);
    };
    const late = new AbortController(), also = (s: AbortSignal) => AbortSignal.any([s, ...(init.signal ? [init.signal] : [])]);
    const first = await send(to, { ...init, signal: also(late.signal) }, fetch).finally(after(this.client.o.timeoutSeconds ?? 60, late)), field = first.headers.get("WWW-Authenticate") ?? "";
    const [answer] = await this.inTurn(h => this.client.o.engine.call("client_answers", h, first.status, +first.redirected, to.protocol.slice(0, -1), to.hostname, to.host));
    if (!asNumber(answer)) return first;
    const headers = new Headers(init.headers);
    init.signal?.throwIfAborted();
    // The token leaves no later than the deadline, close or forget.
    const all = this.client.sending.add(this.sending);
    try {
      headers.set("Authorization", await this.authorize(field));
    } catch (e: any) {
      all.delete(this.sending);
      if (["Unsupported", "Challenge", "Empty", "Store"].includes(e.code)) return first;
      throw e;
    }
    first.body?.cancel().catch(() => {});
    const off = after(this.last - this.client.now(), this.sending), signal = also(this.sending.signal);
    return (signal.aborted ? Promise.reject(new SylvaniteError("Network", "closed or forgotten")) : send(to, { ...init, headers, signal }, fetch)).finally(() => (off(), all.delete(this.sending)));
  }

  /** The Authorization value that answers a WWW-Authenticate value that the site sent over TLS. Spends a token. */
  async authorize(field: string): Promise<string> {
    if (field.length > MAX_FIELD) throw new SylvaniteError("Challenge", "field too long");
    // Visits take in turn, so that sites do not see them overlap. Nothing else depends on the lock.
    let release = () => {};
    const o = this.client.o, turn = (name: string) => lock(o.store, "take " + name, AbortSignal.timeout(5000)).then(f => void (release = f), () => {});
    const value = await this.inTurn(h => this.client.run(o.engine, h, field, last => (this.last = last), turn).finally(() => release())), text = asText(value);
    value.fill(0);
    return text;
  }

  async close(): Promise<void> {
    if (this.client.sending.has(this.sending)) this.sending.abort();
    await this.inTurn(h => (dropped.unregister(this), this.client.o.engine.call("free", h)));
  }

  private inTurn<T>(f: (handle: Bytes) => Promise<T>): Promise<T> {
    const result = this.queue.then(() => this.handle).then(f);
    this.queue = result.catch(() => {});
    return result;
  }
}

async function send(url: string | URL, init: RequestInit, by = fetch): Promise<Response> {
  try {
    return await by(url, init);
  } catch (cause) {
    throw new SylvaniteError("Network", String(cause));
  }
}

/** Performs the I/O that the object in the engine asks for (code/tokens/src/desk.rs). */
export class TokenClient {
  private timer?: object;

  /** @internal Requests with a token that have no response yet. */
  readonly sending = new Set<AbortController>();
  /** @internal */
  readonly o: Options;

  constructor(options: Options) {
    this.o = { ...options, keySecret: options.keySecret && new Uint8Array(options.keySecret) };
    if (this.o.keySecret?.every(x => !x)) throw new SylvaniteError("Malformed", "keySecret is zero");
    if (this.o.engine == this.o.refillEngine) throw new SylvaniteError("Malformed", "engine and refillEngine must differ");
    if ([this.o.issuer, ...this.o.cells.map(c => c.originInfo)].some(x => x.includes("/"))) throw new SylvaniteError("Malformed", "issuer and originInfo are hosts, not URLs");
    if ((this.o.periodSeconds ?? 86400) < 86400) throw new SylvaniteError("Malformed", "periodSeconds is under a day");
    if (this.o.cells.some(c => !c.extensions == /T$/i.test(this.o.tokenType))) throw new SylvaniteError("Malformed", "cells have extensions for V192T, and only then");
  }

  /** The site is a host name, with the port if it has one. Default: that of the page. */
  visit(site = globalThis.location.host): Visit {
    return new Visit(this, site, this.open(this.o.engine, 0, site));
  }

  /** Calls refill after random pauses of up to an hour, and first at a random time of each period, until stop. In a page that a visit opens, the issuer sees when it is open;
   * service workers cannot run it. */
  start(report: (e: unknown) => void = () => {}): void {
    if (globalThis.top && globalThis.top != globalThis.self && !this.o.framed) throw new SylvaniteError("Malformed", "start in a frame");
    const [a, b] = crypto.getRandomValues(new Uint32Array(2)), period = this.o.periodSeconds ?? 86400, x = this.now() % period;
    // As desk::opens: from one hour after the start until three before the end.
    const wait = x < 3600 ? 3600 - x : x < period - 10800 ? 0 : period + 3600 - x;
    const pause = wait ? 1000 * (wait + (a + b) / 2 ** 33 * (period - 14400)) : a % 3600e3;
    // A timer that fires late shows when the page was resumed.
    const due = this.now() + pause / 1000, refill = async () => (this.now() > due + 5 ? 0 : this.refill());
    const timer = (this.timer = {}), mine = () => timer == this.timer;
    this.o.refillEngine.call("pause", millis(pause / 1000)).then(() => mine() && refill().catch(report).then(() => mine() && this.start(report)), e => mine() && report(e));
  }

  stop(): void {
    this.timer = undefined;
  }

  /** Stops, and ends both engines. For a new list, close and make a new client. */
  async close(): Promise<void> {
    this.stop();
    this.sending.forEach(x => x.abort());
    await Promise.all([this.o.engine.close(), this.o.refillEngine.close()]);
  }

  /** Fetches the tokens for the next period, for each cell that has not been tried in this one, and returns their number. It does nothing
   * in the first hour and the last three hours of a period, and throws the first error after trying all cells. While the browser reports
   * that it is offline it throws Network, and the cells count as not tried.
   * Never call it because of a challenge or an empty wallet. */
  async refill(): Promise<number> {
    const all = [], began = this.now(), engine = this.o.refillEngine;
    const cell = async (h: Bytes, i: number) => asNumber(asNumber((await engine.call("client_opens", h, began, this.now()))[0]) ? await this.run(engine, h, Uint8Array.of(i)) : ZERO);
    for (const i of this.o.cells.keys()) all.push(await this.once(1, h => cell(h, i)).catch(e => ({ e })));
    return all.reduce<number>((sum, n) => { if (typeof n != "number") throw n.e; return sum + n; }, 0);
  }

  /** Drops the stored tokens; IndexedDB can keep them on disk for a while. The cell that is being requested stores none; cells not yet tried are refilled later. After this period's refill, the next period has no tokens either. */
  async forget(): Promise<void> {
    this.sending.forEach(x => x.abort());
    for (let i = 0, tries = 0; i < 3;)
      await this.once(3, h => this.run(this.o.refillEngine, h, Uint8Array.of(i))).then(() => i++, e => {
        if (e.code != "Store" || ++tries > 40) throw e;
        return new Promise(f => setTimeout(f, 250));
      });
    this.sending.forEach(x => x.abort());
  }

  /** On a new object. */
  private async once<T>(op: number, f: (handle: Bytes) => Promise<T>): Promise<T> {
    const engine = this.o.refillEngine, handle = await this.open(engine, op, "");
    return f(handle).finally(() => engine.call("free", handle));
  }

  /** @internal */
  readonly now = () => Math.floor((this.o.now ?? Date.now)() / 1000);

  /** Ends at the deadline, also if the caller's fetch ignores the signal. */
  private timed<T>(f: (signal: AbortSignal) => Promise<T>): Promise<T> {
    const stop = new AbortController(), signal = stop.signal;
    this.o.refillEngine.call("pause", millis(this.o.timeoutSeconds)).catch(() => {}).then(() => stop.abort());
    return Promise.race([f(signal), new Promise<never>((_, no) => signal.addEventListener("abort", () => no(new SylvaniteError("Network", "no answer in time"))))]);
  }

  private get(url: string, limit: number): Promise<Bytes> {
    return this.timed(async signal => {
      const response = await send(url, { ...ANONYMOUS, signal }, this.o.issuerFetch ?? this.o.fetch ?? inPage());
      if (response.status != 200) throw new SylvaniteError("Network", `${url}: status ${response.status}`);
      return body(response, limit);
    });
  }

  private async open(engine: Remote, op: number, site: string): Promise<Bytes> {
    const o = this.o, list = (x: Arg[]) => [x.length, ...x];
    for (const { protocol, hostname } of [o.issuerUrl, o.requestUrl, o.keyUrl].flatMap(u => (u ? [new URL(u)] : [])))
      if (!asNumber((await engine.call("secure", protocol.slice(0, -1), hostname))[0])) throw new SylvaniteError("Malformed", hostname + ": not https");
    const [handle] = await engine.call("client_new", o.tokenType, o.issuer, new URL(o.issuerUrl ?? "https://" + o.issuer).origin,
      o.requestUrl ?? "", o.keyUrl ?? "", 7 * 86400, o.periodSeconds ?? 86400, o.batch ?? 1, o.failuresPerDay ?? 0,
      ...list(o.keySecret ? [o.keySecret] : []), ...(o.origins ? [1, ...list(o.origins)] : [0]),
      ...list(o.cells.map(c => c.originInfo)), ...list(o.cells.map(c => c.extensions ?? NONE)), op, site);
    return handle;
  }

  /** Performs one step and returns the event that reports it. It notes the clock at which a step on the store takes effect,
   * and keeps damaged records as read, for the swap that replaces them. */
  private async perform(step: string, last: number, a: Bytes[], note: (detail: string) => void, seen: () => number, damaged: Map<string, Bytes>): Promise<Arg[]> {
    const { store, directory, requestInit } = this.o;
    let stored: Bytes = NONE, done = 0;
    if (this.now() > last) throw new Error("too late");
    switch (step) {
      case "read": {
        await store.update<Bytes>(hex(a[0]), old => (seen(), (stored = old ?? NONE), old));
        const record = await opened(a[0], stored);
        if (record == DAMAGED) damaged.set(hex(a[0]), stored);
        return ["bytes", record];
      }
      case "swap":
      case "put": {
        // A transaction of the store cannot wait for a digest.
        const fresh = await sealed(a[0], a[1]), whole = await sealed(a[0], a[2] ?? NONE), before = same(a[2] ?? NONE, DAMAGED) ? damaged.get(hex(a[0])) ?? whole : whole;
        await store.update<Bytes>(hex(a[0]), old => (seen() <= last && (done = +(step == "put" || same(old ?? NONE, before))) ? fresh : old))
          .finally(() => [a[1], a[2], whole, done ? NONE : fresh].forEach(b => b?.fill(0)));
        if (this.now() > last) throw new Error("written too late");
        return ["flag", done];
      }
      case "file":
        if (globalThis.navigator?.onLine === false) throw new SylvaniteError("Network", "offline");
        return ["bytes", directory.shipped];
      case "get":
        return ["bytes", await this.get(asText(a[0]), asNumber(a[1]))];
      default: {
        const headers = new Headers(requestInit?.headers);
        headers.set("Content-Type", asText(a[2]));
        headers.set("Accept", asText(a[3]));
        const init: RequestInit = { ...ANONYMOUS, ...requestInit, referrerPolicy: "no-referrer", redirect: "error", method: "POST", headers, body: a[4] };
        return this.timed(async signal => {
          const response = await send(asText(a[0]), { ...init, signal }, this.o.issuerFetch ?? this.o.fetch ?? inPage());
          note("status " + response.status);
          return ["reply", response.status, response.headers.get("Content-Type") ?? "", response.status == 200 ? await body(response, asNumber(a[1])) : NONE];
        });
      }
    }
  }

  /** @internal */
  async run(engine: Remote, handle: Bytes, field: Arg, until = (_: number): unknown => 0, turn = async (_: string) => {}): Promise<Bytes> {
    let detail = "";
    const note = (text: string) => (detail = text), damaged = new Map<string, Bytes>();
    try {
      for (let [name, last, ...a] = await engine.call("client_start", handle, field, this.now()); ;) {
        const step = asText(name);
        if (step == "header" && this.now() > asNumber(last)) throw (a[0].fill(0), new SylvaniteError("Store", "too late"));
        if (step == "header" || step == "count") return until(asNumber(last)), a[0];
        if (step == "read") await turn(hex(a[0]));
        let at: number | undefined;
        const failed = (e: any) => (note(String(e?.message ?? e)), [e instanceof SylvaniteError ? e.code : "Store"]);
        const event = await this.perform(step, asNumber(last), a, note, () => (at = this.now()), damaged).then(ev => (checkSize([handle, 0, ...ev]), ev)).catch(failed);
        [name, last, ...a] = await engine.call("client_step", handle, at ?? this.now(), ...event);
      }
    } catch (e: any) {
      if (["Store", "Network", "Refused"].includes(e.code)) e.message += ": " + detail;
      throw e;
    }
  }
}
