// ML-KEM-1024 (0 key, 1 encapsulation) and KMAC256 with customization "pq eo" (3) for Agree.lean.
#include <lean/lean.h>
#include "../../../delivery/trial-decapsulation/mlkem_plain.c"
lean_obj_res glue(uint32_t op, b_lean_obj_arg a, b_lean_obj_arg b) { u8 o[1600], m[512] = {1, 136, 1, 32, 'K', 'M', 'A', 'C', 1, 40, 'p', 'q', ' ', 'e', 'o'}; long n = 64, k = lean_sarray_size(b);
  if (op < 3) n = kem(op, lean_sarray_cptr(a), lean_sarray_size(a), lean_sarray_cptr(b), k, o);
  else if (lean_sarray_size(a) != 32 || k > 512 - 275) lean_internal_panic_unreachable();
  else { memcpy(m + 136, "\1\x88\2\1\0", 5); memcpy(m + 141, lean_sarray_cptr(a), 32); memcpy(m + 272, lean_sarray_cptr(b), k); memcpy(m + 272 + k, "\2\0\2", 3); sp(136, 4, m, 275 + k, o, 64); }
  lean_obj_res r = lean_alloc_sarray(1, n, n); memcpy(lean_sarray_cptr(r), o, n); return r; }
// The model imports this module for proofs only.
lean_obj_res initialize_batteries_Batteries_Data_List_Perm(uint8_t builtin) { return lean_io_result_mk_ok(lean_box(0)); }
