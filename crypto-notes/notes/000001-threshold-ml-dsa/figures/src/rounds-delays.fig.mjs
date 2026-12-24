import { figure } from "./kit.mjs";

export default figure({ alt: "Space-time diagrams of the coordinator, an honest signer j and a corrupt signer g. The signature follows after three delays on a mesh and four on a star." }, (f) => {
  const y0 = 16, top = y0 + 112, dt = 62, PW = 290, H = 112 + 4 * dt + 26;
  const panel = (x, name, star) => {
    f.panel(x, y0, PW, H); f.text(x + PW / 2 + 12, y0 + 20, name, { weight: 600, anchor: "middle" });
    const j = x + 70, c = x + 158, g = x + 246, T = (t) => top + t * dt, end = star ? 4 : 3, hear = end - 1;
    f.party(j, y0 + 78, "$j$", { r: 14 }); f.text(c, y0 + 48, "coordinator", { size: 14, color: "ink2", anchor: "middle" }); f.party(c, y0 + 78, "", { r: 14, corrupt: true }); f.party(g, y0 + 78, "$g$", { r: 14, corrupt: true });
    for (let t = 0; t <= 4; t++) { f.line([x + 34, T(t)], [x + PW - 14, T(t)], { stroke: "rule", sw: 1, layer: "back" }); f.text(x + 20, T(t), String(t), { size: 14, color: "ink2", anchor: "middle" }); }
    for (const lane of [j, c, g]) f.line([lane, top - 8], [lane, T(4) + 8], { stroke: "ink3", sw: 1.5 });
    f.rect(g - 13, T(0) - 4, 26, (hear - 0.28) * dt, { fill: f.hatch(), r: 3, opacity: 0.7 });
    f.arrow([c, T(0)], [g - 12, T(1) - 8], { color: "ink2" });
    f.arrow([c, T(0)], [j, T(1)], { color: "ink2" });
    if (star) { f.arrow([j, T(1)], [c, T(2)], { tone: "secret", sw: 2.2 }); f.arrow([c, T(2)], [g - 16, T(3) - 9], { tone: "secret", sw: 2.2 }); }
    else f.arrow([j, T(1)], [g - 16, T(2) - 5], { tone: "secret", sw: 2.2 });
    f.arrow([g - 15, T(hear) + 10], [c, T(end)], { tone: "public", sw: 2.2 });
    f.step(g, T(hear), "$H$", { size: 15, hard: true, w: 30, h: 26 });
    f.circle(c, T(end), 6, { fill: "public", stroke: "bg", sw: 1.5, layer: "top" });
    f.text(c - 14, T(end) - (star ? 12 : 0) + (star ? 0 : 14), "signature", { size: 15, anchor: "end", tone: "public", weight: 600, halo: "panel" });
  };
  panel(20, "mesh: 3 delays", false); panel(330, "star: 4 delays", true);
  const ly = y0 + H + 24;
  f.arrow([24, ly], [58, ly], { tone: "secret", sw: 2.2 }); f.note(66, ly, "$j$'s message");
  f.rect(226, ly - 9, 26, 18, { fill: f.hatch(), r: 3, opacity: 0.7 }); f.note(260, ly, "can be run offline");
  f.party(470, ly, "", { r: 10, corrupt: true }); f.note(488, ly, "corrupt");
});
