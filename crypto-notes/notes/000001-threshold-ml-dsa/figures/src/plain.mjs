// The text of a label without its markup, for the description that a screen reader speaks.
const SIGNS = { alpha: "α", beta: "β", gamma: "γ", delta: "δ", varepsilon: "ε", epsilon: "ε", zeta: "ζ", eta: "η", theta: "θ", kappa: "κ", lambda: "λ", mu: "μ", nu: "ν", xi: "ξ",
  pi: "π", rho: "ρ", varrho: "ϱ", sigma: "σ", tau: "τ", phi: "ϕ", varphi: "φ", chi: "χ", psi: "ψ", omega: "ω", Gamma: "Γ", Delta: "Δ", Theta: "Θ", Lambda: "Λ", Xi: "Ξ", Pi: "Π",
  Sigma: "Σ", Phi: "Φ", Psi: "Ψ", Omega: "Ω", ell: "ℓ", ast: "∗", star: "⋆", dagger: "†", ddagger: "‡", approx: "≈", equiv: "≡", ne: "≠", le: "≤", ge: "≥", lt: "<", gt: ">",
  gtrsim: "≳", lesssim: "≲", times: "×", cdot: "·", div: "÷", pm: "±", oplus: "⊕", sum: "Σ", prod: "Π", to: "→", in: "∈", infty: "∞", dots: "…", cdots: "…", langle: "⟨", rangle: "⟩",
  lfloor: "⌊", rfloor: "⌋", lceil: "⌈", rceil: "⌉", lbrace: "\u0001", rbrace: "\u0002", lvert: "|", rvert: "|", lVert: "‖", rVert: "‖", Vert: "‖", parallel: "‖", bmod: " mod ", ln: "ln ", log: "log",
  rm: "", displaystyle: "" };
const MARKS = { tilde: "\u0303", bar: "\u0304", hat: "\u0302", vec: "\u20d7" };
const group = (s) => (/^([\p{L}\p{N}\p{M}.,'∗⋆†‡]*|\([^()]*\)|\u0001.*\u0002)$/u.test(s = s.trim()) ? s : "(" + s + ")");

function formula(s) {
  s = s.replace(/\\\{/g, "\u0001").replace(/\\\}/g, "\u0002").replace(/\\[,;: ]|~/g, " ").replace(/\\!/g, "").replace(/\\\|/g, "‖").replace(/\\([%#&_])/g, "$1")
    .replace(/\\([a-zA-Z]+) ?/g, (all, name) => (name in SIGNS ? SIGNS[name] + (all.endsWith(" ") ? " " : "") : all))
    .replace(/\\(tilde|bar|hat|vec) ?([^\\{ ])/gu, "\\$1{$2}");
  for (let last = ""; last !== s; ) {
    last = s;
    s = s.replace(/\\(?:mathbf|mathsf|mathrm|mathcal|mathbb|boldsymbol|pmb|text)\{([^{}]*)\}/g, "$1")
      .replace(/\\boldsymbol ?([^\\{])/gu, "$1")
      .replace(/\\(tilde|bar|hat|vec)\{([^{}\\]*)\}/g, (_, m, x) => x + MARKS[m])
      .replace(/\\sqrt\{([^{}\\]*)\}/g, (_, x) => "√" + group(x)).replace(/\\sqrt ?([^\\{])/gu, "√$1")
      .replace(/\\binom\{([^{}\\]*)\}\{([^{}\\]*)\}/g, "C($1, $2)").replace(/\\[dt]?frac\{([^{}\\]*)\}\{([^{}\\]*)\}/g, (_, a, b) => group(a) + "/" + group(b))
      .replace(/\\pmod ?\{([^{}\\]*)\}/g, " (mod $1)").replace(/\\pmod ?([^\\{])/gu, " (mod $1)")
      .replace(/([\^_])\{([^{}\\]*)\}/g, (_, op, x) => op + group(x)).replace(/(?<![a-zA-Z}\^_])\{([^{}\\]*)\}/g, "$1");
  }
  return s.replace(/-/g, "−").replace(/\u0001 */g, "{").replace(/ *\u0002/g, "}");
}

export const plain = (s) => String(s).split(/(\$\$[^$]+\$\$|\$[^$]+\$|\*\*[^*]+\*\*|\*[^*]+\*)/).map((part) =>
  part.startsWith("$") ? formula(part.replace(/^\$+|\$+$/g, "")) : /^\*.+\*$/s.test(part) ? part.replace(/^\*+|\*+$/g, "") : part).join("").replace(/\s+/g, " ").trim();
