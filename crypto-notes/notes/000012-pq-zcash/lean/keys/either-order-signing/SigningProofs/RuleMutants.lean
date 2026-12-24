import SigningProofs.ToyCounterModel
import SigningProofs.Authority
/-! Mutants: delete one rule, or a pair for Nonce, and the statement is false. Keys 1, 2, 3 are shut; 4, 5, 7 are the thief's. -/
namespace EitherOrderSigning.Toy
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe List Rule
variable (l : List Rule)
def acct (th : Nat) (ks : List Nat) : Acct Term := ⟨th, ks.map fun k => if k = 0 then z E else pw E (G l) k, .adv 9⟩
def s := acct l 1 [1, 0, 0, 0]
def q := acct l 2 [2, 4, 3, 0]
def x := acct l 1 [5, 0, 0, 0]
def cell (a : Acct Term) (lo hi c : Nat) : Open Term :=
  ⟨.adv c, hs E (alC E (G l) (.adv c) lo hi), .adv (50 + c), [1, 2].map fun b => hs E (owC (a.au E (G l)) (.adv b)), [.adv 1, .adv 2]⟩
def head (memo : Nat) (cs : List (Open Term)) : Head Term := ⟨h 21 (.num memo :: cs.map (·.word E)), cs.map (·.word E)⟩
def row (a : Acct Term) (k : Nat × Nat) : LRow E :=
  ⟨kap E (G l) (.seed k.1) (E.t k.1), E.top (E.t k.1), (0 : Int), E.uw k.1, AppendTrees.path (nd E.o TermJoins.pn) (z E) 2 a.ks k.2⟩
/-- the witness of cell j on account a; ks = (key, place) of the rows, then dummies -/
def wit (cs : List (Open Term)) (j : Nat) (a : Acct Term) (lo hi : Nat) (ks : List (Nat × Nat)) : LWit E :=
  let c := cs.getD j (cell l a 0 0 0); let p := cs.getD ((if j = 0 then cs.length else j) - 1) c
  ⟨p.word E, c.word E, (head 0 cs).m, j, lo, hi, a.th, c, p, a.au E (G l), AppendTrees.root (nd E.o TermJoins.pn) (z E) 2 a.ks, a.xw, .adv 1,
    fun n => row l a (ks.getD n (7, 0))⟩
def neg (v : E.VK) : E.Wc × E.X := (Int.neg v, (0 : Int))
def ev (cs : List (Open Term)) (j : Nat) (w : LWit E) : Ev E :=
  let vk n := E.up (w.row n).h + E.f (w.row n).x
  ⟨vk, w, (head 0 cs).f E (G l) j, vk, fun n => neg (vk n), false⟩
def press (i : Nat) (a : Acct Term) (memo : Nat) (cs : List (Open Term)) (lo hi : Nat) (n : Nat := 0) : Pz E :=
  ⟨i, .adv 3, head memo cs, lo, hi, (cs.drop lo).take (hi - lo), true, .adv 0, a.au E (G l), E.kd (.adv 0) n (E.t i), n, Term.adv 4, 0⟩
def mk (cs : List (Open Term)) (ws : List (LWit E)) (hist : List (Pz E)) (j : Nat) (a : Acct Term) (g : Ev E → Ev E := id) : Theft :=
  ⟨hist, head 0 cs, (ws.zipIdx.map fun w => ev l cs w.2 w.1).modifyHead g, ev l cs 0 (wit l cs 0 a 0 0 []), j, cs.getD j (cell l a 0 0 0), a⟩
/-- one cell of a, range [0, 1), rows ks -/
def one1 (a : Acct Term) (ks : List (Nat × Nat)) (hist : List (Pz E) := []) (f : LWit E → LWit E := id) (g : Ev E → Ev E := id) : Theft :=
  let cs := [cell l a 0 1 0]; mk l cs [f (wit l cs 0 a 0 1 ks)] hist 0 a g
/-- cell 0 on a0 with al range [0, h0), cell 1 on s with al range [0, h1), claimed [0, h2); the target is cell 1 -/
def two (a0 : Acct Term) (k h0 h1 h2 : Nat) (pr : List (Open Term) → List (Pz E)) (f : LWit E → LWit E := id) (g : Ev E → Ev E := id) : Theft :=
  let cs := [cell l a0 0 h0 0, cell l (s l) 0 h1 1]; mk l cs [wit l cs 0 a0 0 h0 [(k, 0)], f (wit l cs 1 (s l) 0 h2 [])] (pr cs) 1 (s l) g
def other : List (Pz E) := [press l 1 (s l) 1 [cell l (s l) 0 1 0] 0 1]
def thief : LWit E := wit l [cell l (x l) 0 1 8] 0 (x l) 0 1 [(5, 0)]
def p01 (cs : List (Open Term)) : List (Pz E) := [press l 1 (s l) 0 cs 0 1]
def shift (v : Int) (w : LWit E) : LWit E := { w with row := fun n => { w.row n with x := v } }

def theft : Rule → List Rule → Theft
  | f_prev, l => two l (x l) 5 1 2 2 (fun _ => []) fun w => { w with prev := cell l (s l) 0 2 7, Ap := (cell l (s l) 0 2 7).word E }
  | f_A, l => one1 l (s l) [] [] fun w => { thief l with Ap := w.Ap, m := w.m }
  | f_m, l | mu_f, l => one1 l (s l) [(1, 0)] (other l)
  | f_j, l => let cs := [cell l (s l) 0 2 0]; mk l cs [{ wit l cs 0 (s l) 0 2 [] with k := 1 }] [] 0 (s l)
  | al_hi, l => two l (s l) 1 1 1 2 (p01 l)
  | au_th, l => one1 l (q l) [(4, 1)] [] fun w => { w with th := 1 }
  | l_shape, l => one1 l (s l) [] [] fun w => { w with k := 2 ^ 64, hi := 2 ^ 64 + 1 }
  | l_item, l => one1 l (s l) [] [] fun _ => thief l
  | l_cell, l => one1 l (s l) [] [] fun w => { thief l with Ap := w.Ap, A := w.A, m := w.m }
  | l_h, l => one1 l (s l) [] [] fun w => { thief l with Ap := w.Ap, A := w.A, m := w.m, cur := w.cur }
  | l_lo, l => let cs := [cell l (s l) 1 2 0]; mk l cs [wit l cs 0 (s l) 1 2 []] [] 0 (s l)
  | l_hi, l => two l (s l) 1 1 1 1 (p01 l)
  | l_au, l => one1 l (s l) [] [] fun w => { thief l with Ap := w.Ap, A := w.A, m := w.m, cur := w.cur, au := w.au }
  | l_th1, l => one1 l (acct l 0 [1, 0, 0, 0]) []
  | l_thT, l => one1 l (acct l 3 [4, 5, 3, 0]) [(4, 0), (5, 1)]
  | l_ring, l => one1 l (s l) [(1, 0)] [] id fun e => { e with vk := fun _ => (70 : Int), vkR := fun _ => (70 : Int), r := fun _ => neg (70 : Int) }
  | l_rng, l => one1 l (s l) [(1, 0)] [] (shift 5000)
  | l_rise, l => one1 l (q l) [(4, 1), (4, 1)]
  | l_pcell, l => two l (x l) 5 1 2 2 (fun _ => []) fun w => { w with prev := cell l (s l) 0 2 7 }
  | l_prng, l => two l (s l) 1 1 2 2 (p01 l)
  | l_pau, l => two l (x l) 5 2 2 2 fun _ => []
  | r_eq, l | alone, l => one1 l (s l) [(1, 0)] [] id fun e => { e with r := fun _ => neg (999 : Int) }
  | r_rng, l => one1 l (s l) [(1, 0)] [] id fun e => { e with r := fun n => (Int.sub 5000 (e.vk n), (5000 : Int)) }
  | kinds, l => two l (s l) 7 2 2 2 (fun _ => []) id fun e => { e with other := true }
  | wire_f, l => one1 l (s l) [(1, 0)] (other l) id fun e => { e with fR := (head 1 [cell l (s l) 0 1 0]).f E (G l) 0 }
  | wire_vk, l => one1 l (s l) [(1, 0)] [] id fun e => { e with vkR := fun _ => (70 : Int), r := fun _ => neg (70 : Int) }
  | d_shape, l => one1 l (s l) [(1, 0)] [press l 1 (s l) 0 [cell l (s l) 0 1 0] 0 0]
  | d_range, l => two l (s l) 1 2 2 2 fun cs => [{ press l 1 (s l) 0 cs 0 1 with hi := 2 }]
  | d_cell, l => two l (s l) 1 2 2 2 fun cs => [{ press l 1 (s l) 0 cs 0 1 with cells := [cell l (s l) 0 1 9] }]
  | d_al, l => two l (s l) 1 2 2 2 (p01 l)
  | d_h, l => one1 l (s l) [(1, 0)] [press l 1 (x l) 0 [cell l (s l) 0 1 0] 0 1]
  | _, l => one1 l (s l) []
def authRules := [f_prev, f_A, f_m, f_j, al_hi, au_th, mu_f, l_shape, l_item, l_cell, l_h, l_lo, l_hi, l_au, l_th1, l_thT, l_ring,
  l_rng, l_root, l_rise, l_pcell, l_prng, l_pau, r_eq, r_rng, kinds, alone, wire_f, wire_vk, d_shape, d_range, d_cell, d_al, d_h]
theorem auth_mut : ∀ r ∈ authRules, ¬ Auth (del [r]) := fun r m =>
  not_auth (theft r [r]) (all_eq_true.1 (show authRules.all (fun r => (theft r [r]).wins [r]) = true by decide +kernel) r m)
def p1 : Pz E := press l 1 (s l) 0 [cell l (s l) 0 1 0] 0 1
theorem ids_mut : ¬ Ids (del [mu_kd]) ∧ ¬ Ids (del [mu_n]) ∧ ¬ Ids (del [d_kd]) :=
  ⟨not_ids (one1 [mu_kd] (s [mu_kd]) [(1, 0)] [p1 [mu_kd]] (shift 1)) 0 (by decide +kernel),
   not_ids (one1 [mu_n] (s [mu_n]) [(1, 0)] [{ p1 [mu_n] with n := 1 }]) 0 (by decide +kernel),
   not_ids (one1 [d_kd] (s [d_kd]) [(1, 0)] [{ p1 [d_kd] with kd := E.kd (.adv 0) 0 (11 : Int) }] (shift 1)) 0 (by decide +kernel)⟩
def twin : Rule → List Rule → Pz E
  | sr_th, l => { p1 l with theta := Term.adv 5 }
  | sr_pid, l => { p1 l with pid := .adv 5, kd := E.kd (.adv 5) 0 (10 : Int) }
  | sr_kap, l => { p1 l with i := (2 : Nat), kd := E.kd (.adv 0) 0 (20 : Int) }
  | sr_bd, l => { p1 l with bd := .adv 5 }
  | sr_n, l => { p1 l with n := 1 }
  | d_kd, l => { p1 l with kd := .adv 5 }
  | mu_kd, l => { p1 l with a := 1, kd := E.kd (.adv 0) 0 (11 : Int) }
  | _, l => press l 1 (s l) 1 [cell l (s l) 0 1 0] 0 1
theorem one_mut : ∀ r ∈ [sr_th, sr_pid, sr_kap, sr_bd, sr_f, sr_n, d_kd, mu_kd], ¬ One (del [r]) := fun r m =>
  not_one (p1 [r]) (twin r [r]) (by revert r; decide +kernel)
theorem nonce_mut : ¬ Nonce (del [co_bd, sr_bd]) ∧ ¬ Nonce (del [co_mu, co_salt]) ∧ ¬ Nonce (del [co_mu, sr_f]) :=
  ⟨not_nonce (p1 [co_bd, sr_bd]) (twin sr_bd [co_bd, sr_bd]) (by decide +kernel), not_nonce (p1 [co_mu, co_salt]) (twin sr_f [co_mu, co_salt]) (by decide +kernel),
   not_nonce (p1 [co_mu, sr_f]) (twin sr_f [co_mu, sr_f]) (by decide +kernel)⟩
theorem ranges_mut : ¬ Ranges (del [al_lo]) := fun A =>
  let l := [al_lo]; let cs := [cell l (s l) 0 2 0, cell l (s l) 0 2 1]
  absurd (A _ E (G l) (press l 1 (s l) 0 cs 0 2) (press l 1 (s l) 0 cs 1 2) 1 rfl num (nc _) (by decide +kernel) (by decide +kernel) rfl
    (by decide) (by decide) (by decide) (by decide)).1 (by decide)
theorem load_mut : ¬ Load (del [kap_tlo]) := fun A =>
  absurd (A _ E (G [kap_tlo]) (Term.adv 0) (Term.adv 0) (10 : Int) (11 : Int) rfl enc (nc _) (nk _) (by decide +kernel)).2
    (show (10 : Int) ≠ 11 by decide)
/-- all rules on: an honest 2-of-3 spend over two cells meets every hypothesis, forges nothing and is approved;
    with both presses missing it is accepted, not approved, and a win of the trial game -/
def good (k : Nat) : Theft := let cs := [cell [] (q []) 0 2 0, cell [] (q []) 0 2 1]
  mk [] cs [wit [] cs 0 (q []) 0 2 [(2, 0), (3, 2)], wit [] cs 1 (q []) 0 2 []]
    ([press [] 2 (q []) 0 cs 0 2 0, press [] 3 (q []) 0 cs 0 2 1].take k) 1 (q [])
theorem sat : clean (good 2).run ∧ accept [] (good 2).run ∧ holds [] (good 2).run 1 (good 2).p (q []) (.adv 1) ∧
    !forged [] (good 2).run ∧ approved [] (good 2).run 1 (q []) ∧ accept [] (good 0).run ∧ forged [] (good 0).run ∧
    !approved [] (good 0).run 1 (q []) := by decide +kernel
end EitherOrderSigning.Toy
#print axioms EitherOrderSigning.Toy.auth_mut
#print axioms EitherOrderSigning.Toy.ids_mut
#print axioms EitherOrderSigning.Toy.one_mut
#print axioms EitherOrderSigning.Toy.nonce_mut
#print axioms EitherOrderSigning.Toy.ranges_mut
#print axioms EitherOrderSigning.Toy.load_mut
#print axioms EitherOrderSigning.Toy.sat
