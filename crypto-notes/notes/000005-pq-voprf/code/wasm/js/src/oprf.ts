// The OPRF client: the first key of a list and the limit on failed sessions (code/bridge/src/holder.rs).
import { type Arg, type Bytes, SylvaniteError, asNumber, asText, copy, millis } from "./engine.js";
import { type Remote, isBytes } from "./remote.js";
import { MemoryStore, type Store, lock } from "./store.js";

export interface OprfOptions {
  engine: Remote;
  /** P192T, V192, V192T or B192. Fixed by configuration. */
  scheme: "P192T" | "V192" | "V192T" | "B192";
  /** Names the server; of a URL the origin counts. The record and the lock have this name, for all schemes. */
  server: string;
  /** Key references, the same for all clients (SPEC.md 11). Only the first is used. */
  keys: Uint8Array[];
  /** Whether the maker of the list has validated the keys, so that short forms load. Never for a list from the server. */
  trusted?: boolean;
  /** Holds the count. Nobody else may read, write, roll back or erase it. */
  store: Store;
  /** Responses that may fail in a period. Default 8, at most 1024. */
  limit?: number;
  /** Responses that may fail in one client and period. Default 2. */
  burst?: number;
  /** Default 1 day. */
  periodSeconds?: number;
  /** For each send and for the default lock. Default 60. */
  timeoutSeconds?: number;
  /** Waits for the lock among all users of the store and returns its release. It is held while a response is checked.
   * Default: the store's, or Web Locks. Required where both are missing, except for a MemoryStore; it must exclude all processes
   * and fail after a bounded wait, since the client sets it no deadline. */
  lock?: (name: string) => Promise<() => void>;
  /** Milliseconds, as Date.now. */
  now?: () => number;
}

type Send = (request: Bytes, signal: AbortSignal) => Promise<Uint8Array>;

const NONE = new Uint8Array();

const same = (a: Uint8Array, b: Uint8Array) => a.length == b.length && a.every((x, i) => x == b[i]);

/** From a bundled list: the reference of the key for new requests on demand, and the path of its public key at the issuer. */
export async function currentKey(engine: Remote, list: Uint8Array, tokenType: string, now = Date.now()): Promise<[Bytes, string]> {
  const [reference, path] = await engine.call("list_key", list, tokenType, Math.floor(now / 1000));
  return [reference, asText(path)];
}

/** The engine refuses with the codes Key, Unknown, Input, Limit, Store, Blind and Verify. This class adds Malformed, Unsupported, Input, Network and Crashed, and for
 * token also Challenge, NoKey and Refused. */
export class OprfClient {
  private queue: Promise<unknown> = Promise.resolve();
  private constructor(private readonly o: OprfOptions, private readonly name: string, private readonly handle: Bytes) {}

  /** Runs f with a client, which ends with it. Of other clients on its record it shows only whether the limit is reached. It adds at most
   * burst to the count in a period, so k calls show a server whether the count was within k times burst of the limit. */
  static async use<T>(o: OprfOptions, f: (client: OprfClient) => Promise<T>): Promise<T> {
    if (!o.lock && !o.store.lock && o.store.constructor !== MemoryStore && !(globalThis.indexedDB && globalThis.navigator?.locks)) throw new SylvaniteError("Malformed", "without Web Locks, pass a lock");
    if (o.now && o.now() < 1e11) throw new SylvaniteError("Malformed", "now is in milliseconds");
    if (!o.keys.every(isBytes)) throw new SylvaniteError("Malformed", "keys are bytes");
    const [handle] = await o.engine.call("holder_new", o.scheme, o.limit ?? 8, o.burst ?? 2, o.periodSeconds ?? 86400, +!!o.trusted, ...o.keys);
    const client = new OprfClient(o, "oprf " + (/^https?:/i.test(o.server) ? new URL(o.server).origin : o.server), handle);
    try {
      return await f(client);
    } finally {
      await client.inTurn(() => o.engine.call("free", handle));
    }
  }

  /** Checks the key. Returns its short form if the list is trusted and the key was not loaded. */
  async validate(publicKey: Uint8Array): Promise<Bytes | undefined> {
    return (await this.run("validate", publicKey))[0];
  }

  /** Loads a short form, if the list is trusted. */
  async load(short: Uint8Array): Promise<void> {
    await this.run("load", short);
  }

  /** One session: send takes the request and returns the response, or throws if there is none (any status but 200): what it returns is checked, and counts. It should stop at the signal.
   * Inputs are bytes or text (UTF-8). The outputs are the caller's to erase. */
  async evaluate(inputs: (Uint8Array | string)[], info: Uint8Array | string, send: Send): Promise<Bytes[]> {
    if ([info, ...inputs].some(x => typeof x == "number")) throw new SylvaniteError("Input", "inputs are bytes or text");
    const job = crypto.getRandomValues(new Uint8Array(8)), now = () => Math.floor((this.o.now ?? Date.now)() / 1000);
    const [request] = await this.run("blind", job, now(), info, ...inputs);
    const stop = new AbortController();
    this.o.engine.call("pause", millis(this.o.timeoutSeconds)).catch(() => {}).then(() => stop.abort());
    try {
      const late = new Promise<never>((_, f) => stop.signal.addEventListener("abort", () => f(new SylvaniteError("Network", "no response in time"))));
      const response = await Promise.race([(async () => send(request, stop.signal))(), late]);
      if (!isBytes(response)) throw new SylvaniteError("Malformed", "send returns a Uint8Array");
      // A response that the engine cannot take is refused as an empty one.
      return await this.run("finalize", job, response.length <= 2 ** 20 ? response : NONE, now());
    } finally {
      await this.run("cancel", job).catch(() => {});
    }
  }

  /** Issuance on demand, for V192 and V192T: the Authorization value for the 401 that the URL gave over TLS (or on localhost), without a redirect. The key
   * must be currentKey of the list. send posts to the issuer as application/private-token-request. Weaker than TokenClient, and not
   * verified. Argued, not claimed: among clients with the same key and extensions, the bytes of a request do not link it to its token.
   * Time does. The issuer also marks a client by refusing, and wrong answers stop this client at burst and the store at limit, at all sites. */
  async token(list: Uint8Array, issuer: string, url: string | URL, first: Response, send: Send, extensions: Uint8Array = NONE): Promise<string> {
    const { engine, scheme, keys, now } = this.o, length = asNumber((await engine.call("shape", scheme))[3]);
    const to = new URL(url), site = to.host, field = first.headers.get("WWW-Authenticate") ?? "";
    if (first.status != 401 || first.redirected || field.length > 16384 || !asNumber((await engine.call("secure", to.protocol.slice(0, -1), to.hostname))[0])) throw new SylvaniteError("Challenge", "not a 401 over TLS");
    if (!same((await currentKey(engine, list, scheme, now?.()))[0], keys[0])) throw new SylvaniteError("NoKey", "not the current key");
    const [ticket, input, info] = await engine.call("client_ticket_new", scheme, issuer, keys[0], extensions, field, site), secrets = [input];
    const post: Send = async (request, signal) => {
      const response = await send((await engine.call("client_ticket_request", ticket, request))[0], signal);
      if (response.length != length) throw new SylvaniteError("Refused", "not a response");
      return response;
    };
    try {
      secrets.push(...await this.evaluate([input], info, post));
      secrets.push(...await engine.call("client_ticket_header", ticket, secrets[1]));
      return asText(secrets[2]);
    } finally {
      for (const s of secrets) s.fill(0);
      await engine.call("free", ticket).catch(() => {});
    }
  }

  private inTurn<T>(f: () => Promise<T>): Promise<T> {
    const result = this.queue.then(f);
    this.queue = result.catch(() => {});
    return result;
  }

  private run(...args: Arg[]): Promise<Bytes[]> {
    // Read now: the caller may erase or reuse its buffers.
    const call = args.map(a => (isBytes(a) ? copy(a) : a));
    return this.inTurn(async () => {
      const { engine, store } = this.o, op = args[0];
      // Only finalize writes, and only it and blind read.
      const wait = async () => (this.o.lock ? this.o.lock(this.name) : lock(store, this.name, AbortSignal.timeout(millis(this.o.timeoutSeconds))));
      const release = op == "finalize" ? await wait().catch(() => undefined) : () => {};
      let record: Uint8Array | undefined, hit = false, name: Bytes, out: Bytes[];
      try {
        // A record that exists and is empty is damaged.
        const read = !release || (op != "finalize" && op != "blind") ? 0 : await store.update<Uint8Array>(this.name, old => (record = old)).then(() => +(record?.length !== 0), () => 0);
        [name, ...out] = await engine.call("holder_begin", this.handle, read, record ?? NONE, ...call);
        while (asText(name) == "save") {
          const swap = (old?: Uint8Array) => ((hit = same(old ?? NONE, record ?? NONE)) ? out[0] : old);
          const saved = await store.update<Uint8Array>(this.name, swap).then(() => +hit, () => 0);
          record = out[0];
          [name, ...out] = await engine.call("holder_resume", this.handle, saved);
        }
      } finally {
        release?.();
      }
      if (asText(name) == "fail") throw new SylvaniteError(asText(out[0]), "the OPRF client refused: " + asText(out[0]));
      return out;
    }).finally(() => call.forEach(a => isBytes(a) && a.fill(0)));
  }
}
