namespace MoulinTracked.Proof.Lines18.Tight

noncomputable section

def force {α : Type} (n : Nat) (k : Nat → α) : α := Nat.casesOn (motive := fun _ => α) (Nat.add n 1) (k n) fun m => k m
def sumTo (f : Nat → Nat) (n : Nat) : Nat := Nat.rec 0 (fun k acc => Nat.add acc (f k)) n
def tabE (c : Nat) : Nat :=
  cond (Nat.beq c 0) 0x31319079797979797979799090404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404000000000
    (cond (Nat.beq c 1) 0x31319079797979797979799090646464646464646464646464646464515151515151515151515151515151515151515151515151515151515151515151515151515151515151515140404040404040404040404040404040404040404000000000
      0x10106464646464646464646464646464646464646464646464646464101010313140404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404000000000)
def ewN (c x : Nat) : Nat := Nat.mod (Nat.shiftRight (tabE c) (Nat.mul 8 x)) 256
def catN (a : Nat) : Nat := cond (Nat.blt a 11) 0 (cond (Nat.blt a 12) 1 2)
def fN (s c c' x : Nat) : Nat := cond (Nat.beq s 1) (cond (Nat.blt x 4) 1 0) (Nat.mul (ewN c x) (ewN c' x))
def pos (r w x : Nat) : Nat := Nat.mod (Nat.add w (Nat.mul r (Nat.sub (Nat.add x 193) w))) 193
def base : Nat := 18446744073709551557
def horn (B : Nat) (f : Nat → Nat) (n : Nat) : Nat := Nat.rec 0 (fun k acc => Nat.add (Nat.mul acc B) (f k)) n
def dA (s r a b c w x : Nat) : Nat :=
  force (pos r w x) fun y => cond (Nat.ble 97 y) 0 (Nat.mul (fN 0 a b x) (fN s b c y))
def dB (r c d w x : Nat) : Nat := force (pos r w x) fun y => cond (Nat.ble 97 y) 0 (fN 0 c d y)
def vecA (s r a b c : Nat) : Nat := horn (Nat.pow base 97) (fun w => horn base (dA s r a b c w) 97) 4
def vecB (r c d : Nat) : Nat := horn (Nat.pow base 97) (fun i => force (Nat.sub 3 i) fun w =>
  horn base (fun j => force (Nat.sub 96 j) (dB r c d w)) 97) 4
def dig (s p q a b c d : Nat) : Nat :=
  Nat.mod (Nat.div (Nat.mul (vecA s p a b c) (vecB q c d)) (Nat.pow base 387)) base
def df (a b : Nat) : Nat := Nat.sub (Nat.add a 193) b
def inv (n : Nat) : Nat := Nat.mod (Nat.pow n 191) 193
def quo (p q : Nat) : Nat := Nat.mod (Nat.mul p (force (Nat.mod q 193) inv)) 193
def r1 (a b c d : Nat) : Nat := quo (Nat.mul (df a b) (df (Nat.add c d) (Nat.add a b))) (Nat.mul (df b c) (df b d))
def r2 (a b c d : Nat) : Nat := quo (Nat.mul (df a b) (df a c)) (Nat.mul (df c d) (df b d))
def dot (s a b c d : Nat) : Nat :=
  force (r1 a b c d) fun p => force (r2 a b c d) fun q => force (catN a) fun ca => force (catN b) fun cb =>
    force (catN c) fun cc => force (catN d) fun cd => dig s p q ca cb cc cd
def flat (s a b : Nat) : Nat := sumTo (fun w => sumTo (fun x => sumTo (fun y => Nat.mul (Nat.mul (fN 0 a b x) (fN s b a y))
  (force (Nat.mod (Nat.add (Nat.sub (Nat.add w 193) x) y) 193) (fN 0 a b))) 97) 97) 4
def one (s a b c d : Nat) : Nat :=
  cond (Nat.beq d a || Nat.beq a b || Nat.beq b c || Nat.beq c d) 0 (cond (Nat.beq b d)
    (cond (Nat.beq a c) (force (catN a) fun ca => force (catN b) fun cb => flat s ca cb) 0)
    (cond (Nat.beq a c) 0 (dot s a b c d)))
def cnt (s lo n lo' m : Nat) : Nat := sumTo (fun i => force (Nat.add lo i) fun b => sumTo (fun j =>
  force (Nat.add lo' j) fun c => sumTo (fun a => sumTo (fun d => one s a b c d) 18) 18) m) n

end

end MoulinTracked.Proof.Lines18.Tight
