// host.js WASM FILTER [BROWSER ARGS...]: runs wasm.js (or $BENCH_JS) here, or serves it on localhost to the browser.
const fs = require("fs"), js = process.env.BENCH_JS || __dirname + "/wasm.js", [wasm, filter, ...browser] = process.argv.slice(2);
if (!browser.length) require(js)(fs.readFileSync(wasm), filter).then(console.log);
else {
  const page = "<script>" + fs.readFileSync(js) + "fetch('w').then(r => r.arrayBuffer()).then(b => bench(b, " +
    JSON.stringify(filter) + ")).catch(e => 'error ' + e).then(body => fetch('done', {method: 'POST', body}))</script>";
  let child;
  const stop = rc => { try { process.kill(-child.pid, "SIGKILL"); } catch {} process.exit(rc); };
  const server = require("http").createServer((q, s) => {
    // Cross-origin isolation gives the page a finer clock.
    s.setHeader("Cross-Origin-Opener-Policy", "same-origin"); s.setHeader("Cross-Origin-Embedder-Policy", "require-corp");
    if (q.url == "/w") return s.end(fs.readFileSync(wasm));
    if (q.url != "/done") { s.setHeader("Content-Type", "text/html"); return s.end(page); }
    let body = ""; q.on("data", d => body += d).on("end", () => { console.log(body); stop(+body.startsWith("error ")); });
  }).listen(0, "127.0.0.1", () => {
    child = require("child_process").spawn(browser[0], [...browser.slice(1), "http://127.0.0.1:" + server.address().port + "/"],
      {detached: true, stdio: ["ignore", "ignore", process.env.BENCH_DEBUG ? "inherit" : "ignore"]});
    setTimeout(() => stop(1), 3600e3);
    process.on("SIGTERM", () => stop(1)).on("SIGINT", () => stop(1));
  });
}
