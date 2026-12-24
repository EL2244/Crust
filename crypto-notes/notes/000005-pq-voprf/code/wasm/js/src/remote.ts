// An engine in a worker, so that the page does not block.
import { type Arg, type Bytes, SylvaniteError, copy, fitted } from "./engine.js";

/** A port must move the buffers in `transfer`, not copy them. */
export interface Port {
  postMessage(message: unknown, transfer: ArrayBuffer[]): void;
  terminate(): unknown;
}

/** Bytes made in another frame are not instances of this frame's Uint8Array. */
export const isBytes = (a: any): a is Uint8Array => ArrayBuffer.isView(a) && (a as any)[Symbol.toStringTag] == "Uint8Array";

export class Remote {
  private next = 0;
  private dead = false;
  private readonly waiting = new Map<number, [(out: Bytes[]) => void, (e: Error) => void, string]>();
  /** Called after each operation that succeeds, but destroy and pause, with its time in the worker and the size of the engine's memory. */
  onCall?: (op: string, ms: number, memory: number) => void;

  constructor(private readonly port: Port, module: WebAssembly.Module) {
    port.postMessage({ module }, []);
  }

  receive({ id, out, ms, memory, code, message }: any) {
    if (this.dead) return;
    const [resolve, reject, op] = this.waiting.get(id)!;
    this.waiting.delete(id);
    if (code) return reject(new SylvaniteError(code, message));
    if (op != "destroy" && op != "pause") this.onCall?.(op, ms, memory);
    resolve(out);
  }

  fail(message: string) {
    this.dead = true;
    for (const [, reject] of this.waiting.values()) reject(new SylvaniteError("Crashed", message));
    this.waiting.clear();
  }

  call(op: string, ...args: Arg[]): Promise<Bytes[]> {
    return new Promise((resolve, reject) => {
      if (this.dead) return reject(new SylvaniteError("Crashed", "the worker has ended"));
      if (!args.every(a => isBytes(a) || typeof a == "string" || typeof a == "number")) throw new SylvaniteError("Malformed", "not bytes, text or a number");
      const views = args.map(a => (isBytes(a) ? new Uint8Array(a.buffer, a.byteOffset, a.length) : a));
      // A view would take its whole buffer along. The worker gets a copy of the bytes alone, and erases it.
      const own = fitted(op, views).map(a => (isBytes(a) ? copy(a) : a));
      this.waiting.set(this.next, [resolve, reject, op]);
      this.port.postMessage({ id: this.next++, op, args: own }, own.flatMap(a => (isBytes(a) ? [a.buffer as ArrayBuffer] : [])));
    });
  }

  /** Erases the engine's memory, unless contact with the worker was lost, and ends the worker. */
  async close() {
    await this.call("destroy").catch(() => {});
    this.fail("the worker has ended");
    await this.port.terminate();
  }
}

/** Starts an engine in a worker. The defaults are the files next to this script. Under node the package exports the start of node.ts instead. */
export async function start(wasm: URL | BufferSource | WebAssembly.Module = new URL("client.wasm", import.meta.url),
                            script: URL | string = new URL("worker.js", import.meta.url)): Promise<Remote> {
  if (!globalThis.Worker) throw new SylvaniteError("Unsupported", "no Worker here: the engine runs in a page or a worker that can start workers, not in a service worker");
  const module = wasm instanceof WebAssembly.Module ? wasm
    : await (wasm instanceof URL ? WebAssembly.compileStreaming(fetch(wasm)) : WebAssembly.compile(wasm));
  const worker = new Worker(script, { type: "module" });
  const remote = new Remote(worker, module);
  worker.onmessage = event => remote.receive(event.data);
  worker.onerror = event => remote.fail(event.message || "worker.js did not load: see worker-src in the CSP");
  worker.onmessageerror = () => remote.fail("a message from the worker was lost");
  return remote;
}
