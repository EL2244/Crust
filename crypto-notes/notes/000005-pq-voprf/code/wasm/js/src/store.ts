// Where the client keeps tokens, keys and counters.

export interface Store {
  /** Replaces the value by `f(old)`, atomically also against other tabs, and durably: it resolves only once the new value survives a crash.
   * `undefined` means absent; `f` must not change `old`. */
  update<T>(key: string, f: (old: T | undefined) => T | undefined): Promise<void>;
  /** A lock among all users of the store, if it has one. */
  lock?(name: string, signal: AbortSignal): Promise<() => void>;
}

const queues = new WeakMap<Store, Map<string, Promise<void>>>();

/** Waits for the named lock and returns its release: the store's own, or across tabs where Web Locks exist and the store is not a plain MemoryStore, else in this process.
 * Fails when the signal, which must be new and serve this call alone, ends the wait. */
export function lock(store: Store, name: string, signal: AbortSignal): Promise<() => void> {
  if (store.lock) return store.lock(name, signal);
  let release!: () => void;
  const held = new Promise<void>(f => (release = f)), locks = store.constructor === MemoryStore ? undefined : globalThis.navigator?.locks;
  if (locks) return new Promise((f, reject) => locks.request("sylvanite " + name, { signal }, () => (f(release), held)).catch(reject));
  const map = queues.get(store) ?? new Map(), before = map.get(name) ?? Promise.resolve();
  queues.set(store, map.set(name, before.then(() => held)));
  return new Promise((f, reject) => {
    signal.onabort = () => (release(), reject(signal.reason));
    before.then(() => ((signal.onabort = null), f(release)));
  });
}

/** Forgets with the page or the process. */
export class MemoryStore implements Store {
  private readonly map = new Map<string, any>();

  async update<T>(key: string, f: (old: T | undefined) => T | undefined) {
    this.map.set(key, f(this.map.get(key)));
  }
}

export class IndexedDbStore implements Store {
  private readonly db: Promise<IDBDatabase>;

  constructor(name = "sylvanite-tokens") {
    this.db = new Promise((resolve, reject) => {
      const open = indexedDB.open(name, 1);
      open.onupgradeneeded = () => open.result.createObjectStore("values");
      open.onsuccess = () => resolve(open.result);
      open.onerror = () => reject(open.error);
    });
  }

  async update<T>(key: string, f: (old: T | undefined) => T | undefined) {
    const tx = (await this.db).transaction("values", "readwrite", { durability: "strict" });
    const values = tx.objectStore("values"), get = values.get(key);
    return new Promise<void>((resolve, reject) => {
      get.onsuccess = () => {
        try {
          const value = f(get.result);
          if (value === undefined) values.delete(key);
          else if (value !== get.result) values.put(value, key);
        } catch (e) {
          reject(e);
          tx.abort();
        }
      };
      tx.oncomplete = () => resolve();
      tx.onabort = () => reject(tx.error);
    });
  }
}
