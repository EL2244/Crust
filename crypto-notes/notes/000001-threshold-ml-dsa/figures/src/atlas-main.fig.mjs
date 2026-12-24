// The head of the chart and its main land, one long-term key.
import { figure } from "./kit.mjs";
import { drawAtlas } from "./atlas.fig.mjs";
export default figure({ w: 1000, pad: 8, alt: "A chart of threshold ML-DSA under one long-term key. Columns are the trust assumption: an outsider, a majority, other key holders or none. Rows are the treatment of the rejection test: skip, split, hide or open. Tinted regions list designs with their bytes and rungs, pale regions list ideas, and hatched regions are excluded by an attack or for key-free proofs. The region of many unaided signers with kilobytes and milliseconds, in the last column, is blank and starred. A line at the foot names three further regions." }, (f) => drawAtlas(f, true));
