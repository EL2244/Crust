// headers.mjs: which response headers mark a client in Chrome, under plain fetch and under opaqueFetch. Needs ../../build.sh to have run, and openssl. One minute.
// One reply of a site carries NEL and Use-As-Dictionary with an identifier, and it and the later ones a Link to an image that sets a cookie. Later requests come from the same page, a new page and a new browser process.
import { execSync, spawn } from "node:child_process";
import fs from "node:fs";
import https from "node:https";

const sh = c => execSync(c, { encoding: "utf8", shell: "/bin/bash" }).trim(), sleep = ms => new Promise(f => setTimeout(f, ms));
const here = new URL(".", import.meta.url).pathname, tmp = sh("mktemp -d"), children = [];
process.on("exit", () => { for (const c of children) try { process.kill(-c.pid, "SIGKILL"); } catch {} fs.rmSync(tmp, { recursive: true, force: true, maxRetries: 5 }); });
setTimeout(() => { console.log("timeout"); process.exit(1); }, 300e3);
sh(`cd ${tmp}; openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes -keyout key -out cert -days 2 -subj /CN=test -addext subjectAltName=DNS:app.test,DNS:site.test 2>/dev/null`);
const pin = sh(`openssl x509 -in ${tmp}/cert -pubkey -noout | openssl pkey -pubin -outform der | openssl dgst -sha256 -binary | base64`);
const chrome = sh(`ls $(${here}../../../../tools/pkg playwright-driver.browsers)/chromium-*/*/chrome`);
console.log(sh(chrome + " --version"));

const page = (via, site) => `<!doctype html><body><script type=module>
import { opaqueFetch } from "/opaque.js";
const at = location.search.slice(1), f = ${via}, sleep = ms => new Promise(g => setTimeout(g, ms));
const get = p => f("${site}" + p, { credentials: "omit", referrerPolicy: "no-referrer", redirect: "error", cache: "no-store" }).then(r => r.text());
if (at == "page") await get("/plant"), await sleep(1000);
await get("/api/" + at), await sleep(4000);
if (at == "page") location = "/?reload"; else fetch("/done");
</script>`;

async function marks(via, plant, close) {
  const seen = new Set(), ports = {};
  let done;
  const server = https.createServer({ key: fs.readFileSync(tmp + "/key"), cert: fs.readFileSync(tmp + "/cert") }, (q, r) => {
    const path = q.url.split("?")[0], [, kind, arg] = path.split("/");
    r.setHeader("Access-Control-Allow-Origin", "*").setHeader("Access-Control-Allow-Headers", "content-type");
    if (close) r.setHeader("Connection", "close");
    if (q.method == "OPTIONS") return r.end();
    if (kind == "") return r.setHeader("Content-Type", "text/html").end(page(via, site));
    if (kind == "opaque.js") return r.setHeader("Content-Type", "text/javascript").end(fs.readFileSync(here + "../dist/opaque.js"));
    if (kind == "done") return r.end(), done();
    if (kind == "report") {
      let body = "";
      return q.on("data", d => (body += d)).on("end", () => { for (const x of JSON.parse(body)) if (x.url.includes("/api/")) seen.add("nel " + x.url.split("/").pop()); r.end(); });
    }
    if (kind == "image") {
      if (q.headers.cookie) seen.add("link " + arg);
      return r.setHeader("Set-Cookie", "id=7; Max-Age=9999; SameSite=None; Secure; Partitioned").end();
    }
    ports[arg ?? kind] = q.socket.remotePort;
    if (q.socket.isSessionReused() && kind == "api") seen.add("resumed " + arg);
    if (q.headers["dictionary-id"]) seen.add("dictionary " + arg);
    if (plant && /api|plant/.test(kind)) r.setHeader("Link", `<${site}/image/${arg}>; rel=preload; as=image`);
    if (plant && kind == "plant") r.setHeader("Use-As-Dictionary", 'match="/api/*", id="7"').setHeader("Cache-Control", "max-age=9999")
      .setHeader("Report-To", JSON.stringify({ group: "g", max_age: 9999, endpoints: [{ url: site + "/report/7" }] }))
      .setHeader("NEL", JSON.stringify({ report_to: "g", max_age: 9999, success_fraction: 1 }));
    r.end("some text");
  });
  server.keepAliveTimeout = 60e3;
  await new Promise(f => server.listen(0, "127.0.0.1", f));
  const port = server.address().port, site = "https://site.test:" + port, profile = sh("mktemp -d -p " + tmp);
  for (const stage of ["page", "restart"]) {
    // The disabled feature lets dictionaries work under a test certificate.
    const c = spawn(chrome, ["--headless=new", "--no-sandbox", "--disable-gpu", "--no-proxy-server", "--no-first-run", "--short-reporting-delay",
      "--disable-features=CompressionDictionaryTransportRequireKnownRootCert", "--host-resolver-rules=MAP *.test 127.0.0.1",
      "--ignore-certificate-errors-spki-list=" + pin, "--user-data-dir=" + profile, `https://app.test:${port}/?${stage}`],
      { stdio: "ignore", detached: true, env: { ...process.env, HOME: profile } });
    children.push(c);
    await new Promise(f => (done = f));
    // Chrome writes its network state to disk every 30 seconds.
    if (stage == "page") await sleep(35e3);
    process.kill(c.pid, "SIGTERM");
    await new Promise(f => c.on("exit", f));
    fs.rmSync(profile + "/Default/Sessions", { recursive: true, force: true });
  }
  server.closeAllConnections(), server.close();
  for (const at of ["page", "reload", "restart"]) if (ports[at] == ports.plant) seen.add("connection " + at);
  return [...seen].sort().join(", ");
}

const cases = [
  ["fetch", false, "connection page, connection reload"],
  ["fetch", true, "connection page, connection reload, " + ["dictionary", "link", "nel"].map(m => `${m} page, ${m} reload, ${m} restart`).join(", ")],
  ["opaqueFetch()", true, "connection page, link page, nel page"],
  // The site closes each connection, so that a later one can resume its TLS session.
  ["fetch", false, "resumed page, resumed reload", true],
  ["opaqueFetch()", false, "resumed page", true],
];
const results = await Promise.all(cases.map(([via, plant, , close]) => marks(via, plant, close)));
let failed = 0;
cases.forEach(([via, plant, expected, close], i) => {
  const ok = results[i] == expected;
  failed += !ok;
  console.log(ok ? "ok" : "FAIL", via, close ? "over closed connections:" : plant ? "with the headers:" : "without:", results[i]);
});
process.exit(failed ? 1 : 0);
