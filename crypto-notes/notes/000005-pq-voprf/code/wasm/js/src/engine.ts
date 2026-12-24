// The WebAssembly module and its calling convention (code/wasm/src/lib.rs).

export type Bytes = Uint8Array<ArrayBuffer>;
export type Arg = Uint8Array | string | number;

/** `code` is the name of a Rust error (tokens::Error, sylvanite::Error or ClientError), or one that the scripts throw: Malformed, Unsupported,
 * Input, Challenge, NoKey, Refused, Store, Network, Crashed. */
export class SylvaniteError extends Error {
  constructor(readonly code: string, message: string) {
    super(message);
  }
}

export const asNumber = (b: Uint8Array) => Number(new DataView(b.buffer, b.byteOffset).getBigUint64(0, true));
export const asText = (b: Uint8Array) => new TextDecoder().decode(b);

/** A copy in a buffer of its own. V8 keeps short arrays in the heap, where the collector leaves copies that fill(0) misses. */
export function copy(a: Uint8Array): Bytes {
  const b = new Uint8Array(new ArrayBuffer(a.length));
  b.set(a);
  return b;
}

/** A time limit for a timer, which takes less than 2^31 ms. */
export const millis = (seconds = 60) => Math.min(Math.ceil(seconds * 1000), 2 ** 31 - 1);

function toBytes(a: Arg): Uint8Array {
  if (a instanceof Uint8Array) return a;
  if (typeof a == "string" && !/\p{Surrogate}/u.test(a)) return new TextEncoder().encode(a);
  if (typeof a != "number" || !Number.isSafeInteger(a) || a < 0) throw new SylvaniteError("Malformed", "not bytes, text or a number");
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, BigInt(a), true);
  return b;
}

/** The most that one call takes: the longest stored record and 1 MiB, counting 16 bytes for each argument. */
export const MAX_ARGS = 2 ** 24 + 2 ** 20;

/** Linear memory never shrinks, so longer arguments are refused before they reach it. */
export function checkSize(args: Arg[]) {
  let total = 0;
  for (const a of args) total += 16 + (typeof a == "string" || a instanceof Uint8Array ? a.length : 8);
  if (total > MAX_ARGS) throw new SylvaniteError("Malformed", "the arguments are too long");
}

/** As checkSize, but a response that is too long becomes an empty one, which spends the state and is refused. */
export function fitted(op: string, args: Arg[]): Arg[] {
  if (op == "oprf_finalize" && args.length == 2 && (args[1] as Uint8Array).length > 2 ** 20) args = [args[0], new Uint8Array()];
  checkSize(args);
  return args;
}

/** The operations whose first argument is not a handle, and the result that is a handle. */
const NO_HANDLE = /^(shape|secure|list_key|oprf_(validate|generate|server|evaluator)|\w+_new)$/;
const madeBy = (op: string) => (op == "oprf_blind" ? 1 : /^(oprf_(validate|server|evaluator)|\w+_new)$/.test(op) ? 0 : -1);

export class Engine {
  private dead = false;
  /** Follows the module's number in each handle. Numbers repeat in every engine; this does not. */
  private readonly mark = crypto.getRandomValues(new Uint8Array(16));
  private constructor(private readonly e: Record<string, any>) {}

  static async load(module: WebAssembly.Module): Promise<Engine> {
    const random = (at: number, len: number) => {
      for (let i = 0; i < len; i += 65536)
        crypto.getRandomValues(new Uint8Array(engine.e.memory.buffer, (at >>> 0) + i, Math.min(65536, len - i)));
    };
    const engine: Engine = new Engine((await WebAssembly.instantiate(module, { host: { random } })).exports);
    return engine;
  }

  /** Bytes of linear memory. It never shrinks, so this is the peak. */
  get memory(): number {
    return this.e.memory.buffer.byteLength;
  }

  /** Runs one operation. Handles are 24 bytes and serve this engine only. If there is no such operation or the module traps, the engine is erased and every later call fails with Crashed. */
  call(op: string, args: Arg[]): Bytes[] {
    if (this.dead) throw new SylvaniteError("Crashed", "the engine has crashed or was destroyed");
    args = fitted(op, args);
    const known = /^(free|shape|secure|list_key|(oprf|holder|client)_\w+)$/.test(op) && op in this.e;
    if (known && !NO_HANDLE.test(op)) args = [this.number(args[0]), ...args.slice(1)];
    const e = this.e, parts = args.map(toBytes), out: Bytes[] = [];
    let status: number;
    try {
      checkSize(parts);
      if (!known) throw "no such operation";
      for (const p of parts) {
        const at = e.arg(p.length) >>> 0;
        new Uint8Array(e.memory.buffer).set(p, at);
      }
      status = e[op]();
      for (let i = 0; i < e.results(); i++) out.push(copy(new Uint8Array(e.memory.buffer, e.result(i) >>> 0, e.result_len(i))));
      e.clear();
      new Uint8Array(e.memory.buffer).fill(0, e.stack_low(), e.stack_high());
    } catch (cause) {
      if (cause instanceof SylvaniteError) throw cause;
      this.destroy();
      throw new SylvaniteError("Crashed", String(cause));
    } finally {
      parts.forEach((p, i) => p != args[i] && p.fill(0));
    }
    if (status) throw new SylvaniteError(asText(out[0]), asText(out[1]));
    const made = madeBy(op);
    if (made >= 0) out[made] = Uint8Array.of(...out[made], ...this.mark);
    return out;
  }

  /** The module's number in a handle of this engine. */
  private number(handle: Arg): Uint8Array {
    if (handle instanceof Uint8Array && handle.length == 24 && this.mark.every((x, i) => x == handle[8 + i])) return handle.subarray(0, 8);
    throw new SylvaniteError("Malformed", "not a handle of this engine");
  }

  /** Erases all memory. The engine cannot be used again. */
  destroy() {
    this.dead = true;
    new Uint8Array(this.e.memory.buffer).fill(0);
  }
}

/** Answers the messages of a Remote. */
export function serve(post: (message: unknown, transfer: ArrayBuffer[]) => void): (message: any) => Promise<void> {
  let engine: Promise<Engine>;
  return async ({ id, module, op, args }) => {
    try {
      if (module) return void (engine ??= Engine.load(module));
      // Timers of hidden pages fall on a grid that marks the device; those of workers do not.
      if (op == "pause") return void setTimeout(() => post({ id, out: [] }, []), args[0]);
      const e = await engine;
      if (op == "destroy") return e.destroy(), post({ id, out: [] }, []);
      const start = performance.now(), out = e.call(op, args), ms = performance.now() - start;
      post({ id, out, ms, memory: e.memory }, out.map(b => b.buffer));
    } catch (error: any) {
      post({ id, code: error.code ?? "Crashed", message: error.message }, []);
    } finally {
      for (const a of args ?? []) if (a instanceof Uint8Array) a.fill(0);
    }
  };
}
