// prints the block matrices as Lean data: one numeral per row, base-65536 digits = column+1
use prover::block::*;
fn main() { let m = mats(); let mut mx = 0;
  println!("-- The matrices A, B and C of the circuit's BLAKE3 block, as data; Spec.lean gives the encoding of a row. The CheckRows files compare them in the kernel with the generator of RowGenerator.lean, and sat_iff and hash_sound in Block.lean describe their solutions.\nnamespace Dump");
  for k in 0..3 { let n = ["A", "B", "C"][k]; assert_eq!(m.ptr[k].len(), (1 << 14) + 1);
    for j in 0..256 { let rows: Vec<String> = (0..64).map(|i| { let r = i * 256 + j; let c = &m.col[k][m.ptr[k][r] as usize..m.ptr[k][r + 1] as usize]; mx = mx.max(c.len());
        let mut s = String::from("nat_lit 0x0"); for y in c.iter().rev() { s += &format!("{:04x}", *y as u32 + 1); } s }).collect();
      println!("def {}{} : List Nat := [{}]", n, j, rows.join(",")); }
    println!("def {} : List (List Nat) := [{}]", n, (0..256).map(|j| format!("{}{}", n, j)).collect::<Vec<_>>().join(",")); }
  assert!(mx <= 128);
  println!("-- word positions and the constant bit");
  println!("def consts : List Nat := {:?}", [J_T, J_LF, J_M, J_K, J_CUR, J_OUT, J_X, J_Y, J_C, J_CO, J_AND, J_AUX, CTL]);
  println!("end Dump"); }
