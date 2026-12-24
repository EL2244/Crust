import MoulinProg.KTopCode
import MoulinProg.PNextCode
import MoulinProg.SCode
/-! The engine of each kind of run. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

proc j_size (res : mut pub u64[4]) (hd : pub u8[608]) { if hd[1] == 4 { j_psize(res, hd); } else { j_sizeK(res, hd); } }
proc j_plan (pl : mut pub u64[2320]) (hd : pub u8[608]) { if hd[1] == 4 { j_pplan(pl, hd); } else { j_planK(pl, hd); } }
proc j_efirst (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[75048]) {
  if hd[1] == 4 { j_pfirst(px, sx, res, hd, ks); } else { j_firstK(px, sx, res, hd, ks); }
}
proc j_enext (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[75048]) (rho : pub u8[32])
    (inp : pub u8[]) (ix : pub u64[1288]) : u64 {
  let r : u64 := 0;
  if hd[1] == 4 { r := j_pnext(px, sx, res, hd, ks, rho, inp, ix); }
  else if hd[1] == 3 { r := j_nextR(px, sx, res, hd, ks, rho, inp, ix); }
  else { r := j_nextK(px, sx, res, hd, ks, rho, inp, ix); }
  return r;
}
end Threshold.JCode
