// The package under node: the same, with its workers.
import { serve } from "./engine.js";
import { Remote } from "./remote.js";
import type { Store } from "./store.js";
// @ts-ignore
import { closeSync, fsyncSync, mkdirSync, openSync, statSync } from "node:fs";
// @ts-ignore
import { dirname, resolve } from "node:path";
// @ts-ignore
import { readFile } from "node:fs/promises";
// @ts-ignore
import { Worker, parentPort, workerData } from "node:worker_threads";

export * from "./index.js";

if (workerData == "sylvanite") parentPort.on("message", serve((m, transfer) => parentPort.postMessage(m, transfer)));

/** A lasting store in a directory of mode 0700, on SQLite, whose locks exclude processes and end with them. All names share one lock,
 * a write blocks the thread, a lost directory is a new count, and deleted values can stay on the disk. */
export class FileStore implements Store {
  private readonly db: any;

  constructor(private readonly dir: string) {
    const first = mkdirSync(dir, { recursive: true, mode: 0o700 });
    // The names of new directories become durable before any record in them.
    for (let d = resolve(dir); first && d.length > dirname(resolve(first)).length; d = dirname(d)) {
      const above = openSync(dirname(d), "r");
      fsyncSync(above);
      closeSync(above);
    }
    if (statSync(dir).mode & 0o77) throw new Error(dir + " is open to other users");
    this.db = this.open("store");
    this.db.exec("PRAGMA busy_timeout = 5000; PRAGMA synchronous = EXTRA; PRAGMA secure_delete = ON; CREATE TABLE IF NOT EXISTS records (name TEXT PRIMARY KEY, value BLOB)");
  }

  private open(file: string) {
    return new ((globalThis as any).process.getBuiltinModule("node:sqlite").DatabaseSync)(this.dir + "/" + file);
  }

  async update<T>(key: string, f: (old: T | undefined) => T | undefined) {
    this.db.exec("BEGIN IMMEDIATE");
    try {
      const old = this.db.prepare("SELECT value FROM records WHERE name = ?").get(key)?.value, value = f(old);
      if (value === undefined) this.db.prepare("DELETE FROM records WHERE name = ?").run(key);
      else if (value !== old) this.db.prepare("REPLACE INTO records VALUES (?, ?)").run(key, value);
      this.db.exec("COMMIT");
    } catch (e) {
      if (this.db.isTransaction !== false) this.db.exec("ROLLBACK");
      throw e;
    }
  }

  /** One lock for all names, so that files show none. */
  async lock(_: string, signal: AbortSignal) {
    const db = this.open("lock");
    for (;;) {
      try {
        return db.exec("BEGIN EXCLUSIVE"), () => db.close();
      } catch (e) {
        if (signal.aborted) throw (db.close(), e);
        await new Promise(f => setTimeout(f, 10));
      }
    }
  }
}

export async function start(wasm: URL = new URL("client.wasm", import.meta.url)): Promise<Remote> {
  const module = await WebAssembly.compile(await readFile(wasm));
  const worker = new Worker(new URL(import.meta.url), { workerData: "sylvanite" });
  const remote = new Remote(worker, module);
  worker.on("message", (m: unknown) => remote.receive(m)).on("error", (e: Error) => remote.fail(e.message));
  worker.on("exit", () => remote.fail("the worker has ended"));
  return remote;
}
