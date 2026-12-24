// Colour carries one meaning in every figure. A hue says where a value lives, and a family of designs
// takes the hue of the place where it runs the rejection test. The hues follow the Okabe-Ito set.
const tone = (line, fill, text, on) => ({ line, fill, text, on });
export const THEMES = {
  light: {
    bg: "#ffffff", panel: "#f5f6f8", ink: "#1c2430", ink2: "#586373", ink3: "#98a1ad", rule: "#dce0e6",
    secret: tone("#cf5411", "#fdebe0", "#8e3605", "#ffffff"),
    shared: tone("#0a63b0", "#e0edfb", "#084a84", "#ffffff"),
    encrypted: tone("#b84aa4", "#f9e7f5", "#832a73", "#ffffff"),
    public: tone("#0b9370", "#def4eb", "#056049", "#ffffff"),
    budget: tone("#d99a06", "#fdf2d2", "#755100", "#2a1d00"),
    stock: tone("#47515f", "#e9ecf0", "#39424e", "#ffffff"),
    seed: tone("#2f9fc9", "#e0f3fa", "#14607d", "#04222e"),
    plain: tone("#98a1ad", "#ffffff", "#1c2430", "#ffffff"),
    obstacle: tone("#1c2430", "#eceef1", "#1c2430", "#ffffff"),
  },
  dark: {
    bg: "#0d1117", panel: "#161c25", ink: "#e8edf3", ink2: "#a2adba", ink3: "#66717e", rule: "#2b333d",
    secret: tone("#ff8c55", "#36200f", "#ffbd9b", "#241005"),
    shared: tone("#4a9df0", "#11283f", "#a6d2f9", "#04192b"),
    encrypted: tone("#ec9fe0", "#371a34", "#f6c9ef", "#290a25"),
    public: tone("#38c99b", "#0e2f25", "#96e6cb", "#03231a"),
    budget: tone("#f2b92f", "#33280b", "#f8d788", "#2a1d00"),
    stock: tone("#8b96a5", "#222a34", "#c9d1db", "#0d1219"),
    seed: tone("#6ccdf0", "#0f2d3a", "#b0e5f8", "#04222e"),
    plain: tone("#66717e", "#0d1117", "#e8edf3", "#0d1117"),
    obstacle: tone("#e8edf3", "#242c36", "#e8edf3", "#0d1117"),
  },
};

// Each family has one hue and one marker. Only rime and joint share a marker, so hue tells those two apart.
export const FAMILIES = {
  rime: { tone: "secret", marker: "circle" },
  moulin: { tone: "shared", marker: "square" },
  joint: { tone: "shared", marker: "circle" }, // local pieces under one hidden test
  graupel: { tone: "encrypted", marker: "diamond" },
  gyre: { tone: "public", marker: "triangle" },
  short: { tone: "budget", marker: "hexagon" },
  aggregate: { tone: "stock", marker: "down" },
  list: { tone: "stock", marker: "bars" },
  seed: { tone: "seed", marker: "star" },
  published: { tone: "plain", marker: "ring" },
  classical: { tone: "plain", marker: "cross" },
  dead: { tone: "plain", marker: "slash" },
  open: { tone: "plain", marker: "query" },
};

export const SIZE = { title: 21, head: 18, label: 17, small: 15, min: 14 };
export const STROKE = { thin: 1, line: 1.5, bold: 2.25 };

// One number names one obstacle in all figures. The numbers are not the order of steps in an attempt.
export const OBSTACLE = { short: 1, reject: 2, rounding: 3, hash: 4 };
