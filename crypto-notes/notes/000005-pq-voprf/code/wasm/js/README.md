# sylvanite

Sylvanite is a post-quantum (V)OPRF. This package supplies WebAssembly clients for it and for its Privacy Pass tokens, to run in browsers and node 22.13. To build and pack it, run

    code/wasm/build.sh && cd code/wasm/js && npm pack

No bundler is required. Serving dist/ (with .wasm as application/wasm) and naming it in an import map is enough for a page to load the package directly:

    <script type="importmap">{ "imports": { "sylvanite": "/dist/index.js" } }</script>

The calls are shown in examples/. What the surrounding page or application must provide is set out in writeup/USE.md, section 7. The compiler version and the hash of client.wasm are kept in dist/BUILD. On x86-64, build.sh gives the same client.wasm for the same source; `tools/gate.sh part browser` builds it in two folders and compares the results.
