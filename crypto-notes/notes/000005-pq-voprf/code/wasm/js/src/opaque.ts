// Requests from an opaque origin: the browser sends "Origin: null" in place of the page's origin. Chrome makes them from a
// credentialless frame, whose network state (NEL, dictionaries) ends with the page; others from a data: worker.

// It hands one port to the page and listens on nothing else. It has no timer: those of hidden pages mark the device.
const SCRIPT = `const { port1, port2 } = new MessageChannel();
port1.onmessage = async ({ data: { url, init }, ports: [port] }) => {
  try {
    if (origin != "null") throw new Error("there is an origin");
    const stop = new AbortController();
    port.onmessage = () => stop.abort();
    const r = await fetch(url, { ...init, signal: stop.signal });
    port.postMessage({ status: r.status, headers: [...r.headers], body: r.body }, r.body ? [r.body] : []);
  } catch (e) {
    port.postMessage({ error: String(e) });
  }
};
(globalThis.parent ?? globalThis).postMessage(globalThis.document?.title, { targetOrigin: "*", transfer: [port2] })`;

function inWorker(ready: (port: MessagePort) => void, fail: (e: Error) => void) {
  const worker = new Worker("data:text/javascript," + encodeURIComponent(SCRIPT));
  worker.onerror = () => fail(new Error("the data: worker did not start: allow data: in the CSP's worker-src, or set the options fetch and issuerFetch"));
  worker.onmessage = e => ready(e.ports[0]);
}

function inFrame(ready: (port: MessagePort) => void, fail: (e: Error) => void) {
  const nonce = crypto.getRandomValues(new Uint32Array(4)).join(), host = document.createElement("div");
  const frame = Object.assign(document.createElement("iframe"), { credentialless: true, hidden: true, srcdoc: "<title>" + nonce + "</title><script>" + SCRIPT + "</script>" });
  frame.sandbox.value = "allow-scripts";
  addEventListener("message", e => e.source == frame.contentWindow && e.data === nonce && ready(e.ports[0]));
  frame.onload = () => setTimeout(async () => {
    const hash = new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(SCRIPT)));
    fail(new Error(`the frame did not start: allow 'sha256-${btoa(String.fromCharCode(...hash))}' in the CSP's script-src, or set the options fetch and issuerFetch`));
  }, 3000);
  // Pages around this one cannot reach a frame in a shadow tree.
  host.attachShadow({ mode: "closed" }).append(frame);
  document.documentElement.append(host);
}

/** The default of visits in a page, and a value for the option issuerFetch. The page's CSP must allow it (the error says how), the servers must allow any origin,
 * cookies and redirects are refused, and bodies are bytes or text. A request stops at the caller's signal only. */
export function opaqueFetch(): typeof fetch {
  let ready!: (port: MessagePort) => void, up = false;
  const started = new Promise<MessagePort>(f => (ready = f)), framed = "credentialless" in HTMLIFrameElement.prototype;
  const broken = new Promise<never>((_, reject) => (framed ? inFrame(p => ((up = true), ready(p)), e => up || reject(e)) : inWorker(ready, reject)));
  broken.catch(() => {});
  return (url, { signal, headers, ...init } = {}) => Promise.race([broken, new Promise<Response>((resolve, reject) => {
    signal?.throwIfAborted();
    const { port1, port2 } = new MessageChannel();
    port1.onmessage = ({ data: d }) => {
      try {
        if (d.error) throw new Error(d.error);
        resolve(new Response([204, 205, 304].includes(d.status) ? null : d.body?.pipeThrough(new TransformStream({ flush: () => port1.close() })), d));
      } catch (e) {
        reject(e);
      }
    };
    signal?.addEventListener("abort", () => (port1.postMessage(0), reject(signal.reason)));
    const plain = { ...init, credentials: "omit", redirect: "error", headers: [...new Headers(headers)] };
    started.then(port => port.postMessage({ url: String(url), init: plain }, [port2])).catch(reject);
  })]);
}
