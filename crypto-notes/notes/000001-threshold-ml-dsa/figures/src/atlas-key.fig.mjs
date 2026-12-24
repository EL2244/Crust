import { figure } from "./kit.mjs";
import { key, PATHS, some } from "./atlas-key.mjs";
const n = (v) => some({ verifier: v }).length;
export default figure({ w: 940, pad: 10, alt: "The eight questions of the map with their answers. What the verifier checks starts three lines: " + n("shared") + " paths under a shared key, " + n("own") + " under a rule of its own and " + n("separate") +
  " under separate keys. Each line stops at the questions that apply to it and ends in a bar that counts its paths as held, held by an idea, held short of the goal, carried, dominated or barred. A key gives the totals over all " + PATHS.length + " paths." }, key);
