// One evaluation against code/sylvanite/examples/oprf_server.rs: node oprf.mjs URL REFERENCE INPUT DIR
// USE:
import { OprfClient, body, opaqueFetch, start } from "sylvanite";

async function bytes(response) {
  if (!response.ok) throw new Error("status " + response.status); // Not a response of the OPRF, so it does not count as a failure.
  return body(response, 1 << 20);
}

// A deadline from the worker: the timers of a hidden page show the device's phase to a server that stalls.
const after = (engine, ms, stop = new AbortController()) => (engine.call("pause", ms).then(() => stop.abort(), () => {}), stop.signal);

// The key's reference is bundled with the application and is the same for all clients.
// The store counts wrong answers and must last: new IndexedDbStore("oprf"), or new FileStore(dir) under node.
export async function evaluate(server, reference, input, store) {
  const engine = await start(), plain = { credentials: "omit", referrerPolicy: "no-referrer", redirect: "error", cache: "no-store" };
  const fetch = globalThis.document ? opaqueFetch() : globalThis.fetch; // Hides the page's origin.
  const send = async (body, signal) => bytes(await fetch(server + "/evaluate", { ...plain, method: "POST", body, signal }));
  try {
    return await OprfClient.use({ engine, store, server, scheme: "V192", keys: [reference] }, async client => {
      await client.validate(await bytes(await fetch(server + "/key", { ...plain, signal: after(engine, 60e3) })));
      return (await client.evaluate([input], "", send))[0];
    });
  } finally {
    await engine.close();
  }
}
// END

if (globalThis.process?.argv[1]?.endsWith("oprf.mjs")) {
  const [server, reference, input, dir] = process.argv.slice(2), { FileStore } = await import("sylvanite");
  console.log(Buffer.from(await evaluate(server, Buffer.from(reference, "hex"), input, new FileStore(dir))).toString("hex"));
}
