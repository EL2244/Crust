// The script of the Web Worker.
import { serve } from "./engine.js";

const handle = serve((message, transfer) => postMessage(message, { transfer }));
onmessage = event => handle(event.data);
