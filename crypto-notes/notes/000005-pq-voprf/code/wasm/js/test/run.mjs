// run.mjs [node chrome firefox]: tests the packed package, as installed in a new project. Needs ../../build.sh to have run.
import { execSync, spawn } from "node:child_process";
import fs from "node:fs";
import http from "node:http";

const named = process.argv.slice(2), hosts = named.length ? named : ["node", "chrome", "firefox"];
const sh = c => execSync(c, { encoding: "utf8", shell: "/bin/bash", stdio: ["ignore", "pipe", "inherit"] }).trim();
const root = new URL("../../../..", import.meta.url).pathname, tmp = sh("mktemp -d"), children = [];
const launch = (cmd, args, o) => { const c = spawn(cmd, args, { detached: true, ...o }); children.push(c); return c; };
const stop = c => { try { process.kill(-c.pid, "SIGKILL"); } catch {} };
process.on("exit", () => { children.forEach(stop); fs.rmSync(tmp, { recursive: true, force: true, maxRetries: 5 }); });
setTimeout(() => { console.log("timeout"); process.exit(1); }, 2700e3);

const app = tmp + "/app", pkg = app + "/node_modules/sylvanite";
sh(`mkdir ${app}; cd ${app}; echo '{"type":"module"}' > package.json; npm i --silent --offline --no-audit $(npm pack --silent ${root}code/wasm/js); cp -r ${pkg}/examples ${root}code/wasm/js/test .`);
// One origin for the project's files and both servers.
const types = { html: "text/html", js: "text/javascript", mjs: "text/javascript", wasm: "application/wasm", bin: "application/octet-stream" }, to = {};
const front = http.createServer((q, s) => {
  const path = q.url.split("?")[0], oprf = path.startsWith("/oprf/");
  if (/^\/(test|examples|node_modules)\/[\w\/]+\.\w+$/.test(path)) return s.setHeader("Content-Type", types[path.split(".").pop()]).end(fs.readFileSync(app + path));
  q.pipe(http.request(oprf ? to.oprf + q.url.slice(5) : to.tokens + q.url, { method: q.method, headers: q.headers, agent: false },
    r => r.pipe(s.writeHead(r.statusCode, r.headers))).on("error", () => s.destroy()));
});
await new Promise(f => front.listen(0, "127.0.0.1", f));
const host = "127.0.0.1:" + front.address().port, base = "http://" + host;
const serve = (cmd, ...args) => new Promise(f => launch(root + "target/release/examples/" + cmd, args, { stdio: ["ignore", "pipe", "inherit"] }).stdout.on("data", d => f(String(d))));
sh(`cd ${root}; unset CARGO_BUILD_BUILD_DIR; cargo build -q --release -p sylvanite --example token_server --example oprf_server && target/release/examples/token_server init ${tmp}/keys ${base}; cp ${tmp}/keys/list ${app}/test/list.bin`);
to.tokens = (await serve("token_server", "serve", tmp + "/keys", "127.0.0.1:0", host, "1000000")).match(/http:\S+/)[0];
const [oprf, reference] = (await serve("oprf_server", "127.0.0.1:0")).trim().split(" ");
to.oprf = oprf;

async function inNode() {
  const { FileStore } = await import(pkg + "/dist/node.js");
  return (await import(app + "/test/suite.js")).tests({ base, reference, store: n => new FileStore(tmp + "/" + n),
    module: f => WebAssembly.compile(fs.readFileSync(f == "full.wasm" ? app + "/test/full.wasm" : pkg + "/dist/client.wasm")) });
}

async function inBrowser(name) {
  const b = sh(new URL("../../../../tools/pkg", import.meta.url).pathname + " playwright-driver.browsers");
  const profile = `${tmp}/${name}`;
  fs.mkdirSync(profile);
  fs.writeFileSync(profile + "/user.js", 'user_pref("network.proxy.type", 0);');
  const [cmd, ...args] = name == "chrome"
    ? [sh(`ls ${b}/chromium_headless_shell-*/*/chrome-headless-shell`), "--no-sandbox", "--disable-gpu", "--no-proxy-server", "--remote-debugging-port=0", "--user-data-dir=" + profile]
    : [sh(`ls ${b}/firefox-*/firefox/firefox`), "--headless", "--no-remote", "--profile", profile];
  let done;
  const report = http.createServer((q, s) => {
    let body = "";
    q.on("data", d => (body += d)).on("end", () => { s.setHeader("Access-Control-Allow-Origin", "*"); s.end(); done(JSON.parse(body)); });
  });
  await new Promise(f => report.listen(0, "127.0.0.1", f));
  const url = `${base}/test/index.html?reference=${reference}&report=http://127.0.0.1:${report.address().port}/`;
  const child = launch(cmd, [...args, url], { stdio: "ignore", env: { ...process.env, HOME: profile } });
  const result = await new Promise(f => (done = f));
  stop(child);
  report.close();
  return result;
}

let failed = 0;
for (const h of hosts) {
  const r = await (h == "node" ? inNode() : inBrowser(h));
  console.log(`${h}\n${r.text}`);
  failed += r.failed;
}
process.exit(failed ? 1 : 0);
