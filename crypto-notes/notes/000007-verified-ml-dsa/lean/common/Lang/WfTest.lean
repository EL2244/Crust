import Lang.WfSound
import Lang.Types
import Lang.Notation
/-! The statements on widths are not empty. -/
namespace MlDsa.Lang.WfTest
open MlDsa.Lang MlDsa.Lang.Notation

def O : Oracle := fun _ _ => 7
def faults (t : Events) : Bool := t.any fun | .fault => true | _ => false

proc good (inp msg : pub u8[]) (priv : sec u8[]) (coins : sec u8[128]) {
  local out : pub u8[2];
  let x : u16 := inp[0] + 300;
  if inp[0] < 5 && len(msg) == 0 { out[0] := low8(x); }
  let b : u8 := reveal(sel(priv[0] == 7, coins[0], coins[1]));
  out[1] := b;
  reply(out);
}
def ins (s : Nat) : List Bytes := [[3], [], [s], List.range 128]
#guard (Program.check [good]).isOk && good.entryChecked && !faults (trace O good.tight (ins 7))
/-- A value of 16 bits stored in a byte: the semantics has no fault, the check refuses, and the test of widths fires. -/
def wide : Proc := { good with body := .put 4 (.lit 0) (.lit 300) }
#guard !(Program.check [wide]).isOk && !faults (trace O wide (ins 7)) && faults (trace O wide.tight (ins 7))
-- An input that is no byte string makes the test fire.
#guard faults (trace O good.tight [[300], [], [7], List.range 128])
-- With priv labelled public the check of entries refuses.
#guard !({ good with head := { good.head with params := good.head.params.map fun a => { a with lab := .pub } } } : Proc).entryChecked

/-- The operators on Lean's bit vectors. -/
def onBits {n : Nat} (a b : BitVec n) : Op → Option (BitVec n)
  | .add => if a.uaddOverflow b then none else some (a + b) | .sub => if a.usubOverflow b then none else some (a - b)
  | .mul => if a.umulOverflow b then none else some (a * b)
  | .shl => if b.toNat < n ∧ a <<< b >>> b = a then some (a <<< b) else none | .wshl => if b.toNat < n then some (a <<< b) else none
  | .shr => if b.toNat < n then some (a >>> b) else none | .rotl => if b.toNat < n then some (a.rotateLeft b.toNat) else none
  | .wadd => some (a + b) | .wsub => some (a - b) | .wmul => some (a * b)
  | .mulhi => some ((a.setWidth (2 * n) * b.setWidth (2 * n)).extractLsb' n n)
  | .and => some (a &&& b) | .or => some (a ||| b) | .xor => some (a ^^^ b)
  | .div => if b = 0 then none else some (a / b) | .mod => if b = 0 then none else some (a % b)
  | .lt => some (BitVec.ofBool (a.ult b) |>.setWidth n) | .le => some (BitVec.ofBool (a.ule b) |>.setWidth n)
  | .eq => some (BitVec.ofBool (a == b) |>.setWidth n) | .ne => some (BitVec.ofBool (a != b) |>.setWidth n)
def near (n : Nat) : List Nat := [0, 1, 2, 3, 5, n - 1, n, n + 1, 2 ^ (n / 2) - 1, 2 ^ (n / 2), 2 ^ (n - 1) - 1, 2 ^ (n - 1), 2 ^ n - 2, 2 ^ n - 1]
#guard [(W.u8, 8), (.u16, 16), (.u32, 32), (.u64, 64)].all fun (w, n) => (near n).all fun a => (near n).all fun b =>
  ([Op.add, .sub, .mul, .wadd, .wsub, .wmul, .mulhi, .and, .or, .xor, .div, .mod, .lt, .le, .eq, .ne] ++
    if b ≤ n + 1 then [Op.shl, .wshl, .shr, .rotl] else []).all fun o => o.eval w a b == (onBits (.ofNat n a) (.ofNat n b) o).map (·.toNat)
-- What operators and expressions show, and where expressions fault.
#guard ([Op.shl, .wshl, .shr, .rotl, .div, .mod, .mul, .wmul, .mulhi, .add].map (·.leak .u64 (2 ^ 33 - 1) (2 ^ 34))) =
  .replicate 4 [2 ^ 34] ++ .replicate 2 [2 ^ 33 - 1, 2 ^ 34] ++ .replicate 3 [1, 4] ++ [[]] && Op.leak .u32 3 4 .mul = []
#guard let s : St := ⟨#[1, 256], #[#[4, 5]]⟩; let i := Expr.get 0 (.var 0); let j := Expr.tab ⟨"", .u8, #[6]⟩ (.lit 0)
  ([i, j, .get 0 (.len 0), .tab ⟨"", .u8, #[6]⟩ (.var 0), .sel (.lit 1) i j, .sel (.lit 0) i j, .sel (.lit 2) i j, .low .u8 (.var 1), .fit .u8 (.var 1),
    .fit .u8 (.lit 255)].map (·.eval s)) = [some 5, some 6, none, none, some 5, some 6, none, some 0, none, some 255] &&
  (Expr.sel (.get 0 i) (.low .u8 j) (.fit .u8 (.bin .div .u8 i j))).leak s = [1, 5, 0, 1, 0, 5, 6]

end MlDsa.Lang.WfTest
