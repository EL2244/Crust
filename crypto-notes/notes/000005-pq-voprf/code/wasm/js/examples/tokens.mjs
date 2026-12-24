// Tokens from code/sylvanite/examples/token_server.rs. node tokens.mjs BASE DIR/list STORE gets one on demand, presents it and prints the status.
// USE:
import { OprfClient, TokenClient, body, currentKey, opaqueFetch, start } from "sylvanite";

// list is the file that is bundled with the application. The store must last: new IndexedDbStore(name), or new FileStore(dir) under node.
// The issuer is on another host than the site, and issuerFetch reaches it through a relay. Tokens come a day ahead; in a page, refills follow its load.
export async function dayAhead(base, list, site, store, options) {
  const tokens = new TokenClient({ engine: await start(), refillEngine: await start(), tokenType: "B192", issuer: new URL(base).host,
    issuerUrl: base, cells: [{ originInfo: site }], directory: { shipped: list }, store, ...options });
  tokens.start(console.error); // Refills until stop() or close().
  return tokens; // At each page load: tokens.visit(site).fetch(url)
}

// A deadline from the worker: the timers of a hidden page show the device's phase to a server that stalls.
const after = (engine, ms, stop = new AbortController()) => (engine.call("pause", ms).then(() => stop.abort(), () => {}), stop.signal);

// On demand: the issuer and the site can link request and visit by time.
export async function onDemand(base, list, url, store) {
  const fetch = globalThis.document ? opaqueFetch() : globalThis.fetch; // Hides the page's origin.
  const bytes = async r => (r.ok ? body(r, 1 << 20) : Promise.reject(new Error("status " + r.status)));
  const engine = await start(), plain = { credentials: "omit", referrerPolicy: "no-referrer", redirect: "error", cache: "no-store", signal: after(engine, 120e3) };
  const send = async (body, signal) => bytes(await fetch(base + "/token-request",
    { ...plain, method: "POST", body, signal, headers: { "Content-Type": "application/private-token-request" } }));
  try {
    const [reference, path] = await currentKey(engine, list, "V192"), first = await fetch(url, plain);
    const token = await OprfClient.use({ engine, store, server: base, scheme: "V192", keys: [reference] }, async client => {
      await client.validate(await bytes(await fetch(base + path, plain)));
      return client.token(list, new URL(base).host, url, first, send);
    });
    return await fetch(url, { ...plain, headers: { Authorization: token } });
  } finally {
    await engine.close();
  }
}
// END

if (globalThis.process?.argv[1]?.endsWith("tokens.mjs")) {
  const [base, list, dir] = process.argv.slice(2), { FileStore } = await import("sylvanite"), { readFile } = await import("node:fs/promises");
  console.log((await onDemand(base, await readFile(list), base + "/protected/V192", new FileStore(dir))).status);
}
