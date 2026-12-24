import Moulin.Echo
import MoulinBinary.SureStmt
/-! Control: the program echo loses the game on sound shares with chance 1, with no fault, on one play for each clause, and with chance 0 on the
twin of each play. Sure bounds the chance of these plays. No theorem uses it. -/
namespace Threshold.Moulin.Unsound
open Skel Skel.Dist Lang Orc Classical
open E2E (Y Mat)

/-- A name, and a start within committee d. -/
def nm (a : Fin 256) : Octets := .replicate 64 a
def opens (d : Num) (i : Nat) (e : Entry) (inp coins : Octets) : Cmd XQ := .start (d, i) e d 0 0 inp coins
theorem nat_nm (a : Fin 256) (r : Octets) : Octets.nat (nm a ++ r) = .replicate 64 a.val ++ r.nat := by simp [nm, Octets.nat, -List.reduceReplicate]
theorem two {α : Type} {L : List α} (h : L.length = 2) : ∃ a b, L = [a, b] := match L, h with | [a, b], _ => ⟨a, b, rfl⟩
theorem three {α : Type} {L : List α} (h : L.length = 3) : ∃ a b c, L = [a, b, c] := match L, h with | [a, b, c], _ => ⟨a, b, c, rfl⟩
variable {W : Num → Com} {d : Num} {i j : Nat} (hW : ∀ d, (W d).Fit) (hi : Honest W (d, i)) (hj : Honest W (d, j)) (ne : i ≠ j)
local macro "state" : tactic => `(tactic| simp [Sound, nameIn, keyIn, shareIn, Past.Names, Past.Reports, World.Born, Proc.In, Proc.run, codeMachine, nat_nm,
  Octets.nat, nm, List.take_append, List.drop_append, -List.reduceReplicate, -Prod.exists, -Prod.forall, *])
local macro "desc" : tactic => `(tactic| simp [World.input, World.comDescr, nat_nm, Octets.nat, nm, List.take_append, -List.reduceReplicate, *])
local macro "apart" : tactic => `(tactic| simp [nat_nm, Octets.nat, nm, -List.reduceReplicate, *])

def twoKeys (d : Num) (i j : Nat) (a : Fin 256) : List (Cmd XQ) :=
  [opens d i .keygen [] [], opens d j .keygen [] [], .call 0 .step (nm 0 ++ [1]) [1], .call 1 .step (nm 0 ++ [a]) [1]]
include hW hi hj ne in
/-- **One name, one key**: two parties store the keys 1 and a under one name. -/
theorem twoKeys_ends (a : Fin 256) : Ends W d (twoKeys d i j a) (a != 1) := ends_of fun O fin ek sc r f k e => by
  have ne' := ne.symm
  refine start_on (by simp) hi (k _ hi.1) (by desc) fun m => ?_
  refine start_on (by simp) hj (k _ hj.1) (by desc) fun m' => ?_
  refine write_on (.inr rfl) rfl fun t1 a1 b1 => ?_
  refine write_on (.inr rfl) rfl fun t2 a2 b2 => ?_
  refine end_on (good hW (by apart) (by apart)) (fun L h => ?_) f
  obtain ⟨A, B, rfl⟩ := two h
  state
  simp only [Fin.ext_iff]; omega

def twoShares (d : Num) (i : Nat) (a : Fin 256) : List (Cmd XQ) :=
  [opens d i .keygen [] [], .call 0 .step (nm 0 ++ [1]) [1], .call 0 .step (nm 0 ++ [1]) [a]]
include hW hi in
/-- **One share at each party**: a party stores the shares 1 and a under one name. -/
theorem twoShares_ends (a : Fin 256) : Ends W d (twoShares d i a) (a != 1) := ends_of fun O fin ek sc r f k e => by
  refine start_on (by simp) hi (k _ hi.1) (by desc) fun m => ?_
  refine write_on (.inr rfl) rfl fun t1 a1 b1 => ?_
  refine write_on (.inr rfl) rfl fun t2 a2 b2 => ?_
  refine end_on (good hW (by apart) (by apart)) (fun L h => ?_) f
  obtain ⟨A, B, rfl⟩ := two h
  state
  simp only [Fin.ext_iff]; omega

def noOrigin (d : Num) (i : Nat) (a : Fin 256) : List (Cmd XQ) :=
  [opens d i .keygen [] [0], .call 0 .step (nm 0 ++ [1]) [1], opens d i .batch (nm 0) [1], .call 1 .step (nm 1 ++ [a]) [1]]
include hW hi in
/-- **Each key comes from a key generation**, which has written the key 1: a batch stores the key a. -/
theorem noOrigin_ends (a : Fin 256) : Ends W d (noOrigin d i a) (a != 1) := ends_of fun O fin ek sc r f k e => by
  refine start_on (by simp) hi (k _ hi.1) (by desc) fun m => ?_
  refine write_on (.inr rfl) rfl fun t1 a1 b1 => ?_
  refine start_on (by simp) hi (k _ hi.1) (by desc) fun m' => ?_
  refine write_on (.inr rfl) rfl fun t2 a2 b2 => ?_
  refine end_on (good hW (by apart) (by apart)) (fun L h => ?_) f
  obtain ⟨A, B, rfl⟩ := two h
  state
  simp only [Fin.ext_iff]; omega

def unreported (d : Num) (i : Nat) (a : Fin 256) : List (Cmd XQ) := [opens d i .keygen [] [a]]
include hW hi in
/-- **A key that counts as born was reported**: a start leaves the state byte a. -/
theorem unreported_ends (a : Fin 256) : Ends W d (unreported d i a) (a == 5) := ends_of fun O fin ek sc r f k e => by
  refine start_on (by simp) hi (k _ hi.1) (by desc) fun m => ?_
  refine end_on (good hW (by apart) (by apart)) (fun L h => ?_) f
  obtain rfl := List.eq_nil_of_length_eq_zero h
  state
  simp only [Fin.ext_iff]; rfl

def otherKey (d : Num) (i : Nat) (a : Fin 256) : List (Cmd XQ) :=
  [opens d i .keygen [] [0], .call 0 .step (nm 0 ++ [1]) [1], .call 0 .step (nm 1 ++ [a]) [1], opens d i .join (nm 0) [1], .call 1 .step (nm 2 ++ [a]) [1]]
include hW hi in
/-- **A resharing keeps the key**: the name in its task has the key 1, and it stores the key a of another name. -/
theorem otherKey_ends (a : Fin 256) : Ends W d (otherKey d i a) (a != 1) := ends_of fun O fin ek sc r f k e => by
  refine start_on (by simp) hi (k _ hi.1) (by desc) fun m => ?_
  refine write_on (.inr rfl) rfl fun t1 a1 b1 => ?_
  refine write_on (.inr rfl) rfl fun t2 a2 b2 => ?_
  refine start_on (by simp) hi (k _ hi.1) (by desc) fun m' => ?_
  refine write_on (.inr rfl) rfl fun t3 a3 b3 => ?_
  refine end_on (good hW (by apart) (by apart)) (fun L h => ?_) f
  obtain ⟨A, B, C, rfl⟩ := three h
  state
  exact ⟨fun z => Fin.ext z.2, fun z => ⟨⟨fun _ _ => 0, rfl⟩, congrArg Fin.val z⟩⟩

def splitSession (d : Num) (i j : Nat) (a : Fin 256) : List (Cmd XQ) :=
  [opens d i .keygen [] [], opens d j .keygen [] [], .call 0 .first [1] [], .call 1 .first [1] [], .call 0 .step (nm 0 ++ [1]) [1],
    .call 1 .step (nm 1 ++ [a]) [1]]
include hW hi hj ne in
/-- **One session, one key**: two parties of one session store the keys 1 and a under two names. -/
theorem splitSession_ends (a : Fin 256) : Ends W d (splitSession d i j a) (a != 1) := ends_of fun O fin ek sc r f k e => by
  have ne' := ne.symm
  refine start_on (by simp) hi (k _ hi.1) (by desc) fun m => ?_
  refine start_on (by simp) hj (k _ hj.1) (by desc) fun m' => ?_
  refine write_on (.inl rfl) rfl fun t1 a1 b1 => ?_
  refine write_on (.inl rfl) rfl fun t2 a2 b2 => ?_
  refine write_on (.inr rfl) rfl fun t3 a3 b3 => ?_
  refine write_on (.inr rfl) rfl fun t4 a4 b4 => ?_
  refine end_on (good hW (by apart) (by apart)) (fun L h => ?_) f
  obtain ⟨A, B, rfl⟩ := two h
  state
  refine ⟨fun ⟨_, z, _⟩ => ?_, fun z => ⟨fun _ _ => 0, ?_⟩⟩
  · have := (z.2 _ _ _ _ rfl rfl rfl rfl rfl rfl).1
    simp at this; simp only [Fin.ext_iff]; omega
  · subst z; simp +contextual

/-! Shares. Four parties, the last one corrupt, at degree 1. -/
open E2E (Sec Key FitS Short keySec tOf tab oldId rowL ptP ptQ polys polysQ)
open Fields MM Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
def four : Num → Com := fun _ => ⟨2, 1, 4, 2, [3]⟩
def octs (b : Bytes) : Octets := b.map (Fin.ofNat 256)
theorem octs_nat {b : Bytes} (h : ∀ x ∈ b, x < 256) : (octs b).nat = b := by
  rw [octs, Octets.nat, List.map_map]
  exact (List.map_congr_left fun x m => Nat.mod_eq_of_lt (h x m)).trans (List.map_id _)
def shareOf (z : Sec) : Bytes := encP (tab 3968 z.p) ++ encQ (tab 1792 z.q)
theorem share_facts (z : Sec) : (shareOf z).length = 23232 ∧ ∀ x ∈ shareOf z, x < 256 :=
  ⟨by simp [shareOf, length_encP, length_encQ, tab, lenP], fun x m => (List.mem_append.1 m).elim (encP_lt _ x) (encQ_lt _ x)⟩
theorem tab_inj {α : Type} {n : Nat} {f g : Nat → α} (h : tab n f = tab n g) (i : Nat) (hi : i < n) : f i = g i :=
  List.map_inj_left.1 h i (List.mem_range.2 hi)
theorem share_inj {z z' : Sec} (h : shareOf z = shareOf z') : (∀ n, n < 3968 → z.p n = z'.p n) ∧ ∀ n, n < 1792 → z.q n = z'.q n :=
  have a := encP_pre (by simp [tab]) h; ⟨tab_inj a.1, tab_inj (encQ_inj' a.2)⟩
/-- The honest parties store pk, t and their shares, the third one under the name c, and the first one reports the name 0 and pk'. -/
def dealt (c : Fin 256) (pk : Bytes) (t : List Fq) (fam : Place → Sec) (pk' : Bytes) : List (Cmd XQ) :=
  [opens 0 0 .keygen [] [], opens 0 1 .keygen [] [], opens 0 2 .keygen [] [], .call 0 .step (nm 0 ++ octs (pk ++ encQ t)) (octs (shareOf (fam 0))),
    .call 1 .step (nm 0 ++ octs (pk ++ encQ t)) (octs (shareOf (fam 1))), .call 2 .step (nm c ++ octs (pk ++ encQ t)) (octs (shareOf (fam 2))),
    .call 0 .close (nm 0) (5 :: octs pk')]
/-- What Shared asks of this play. -/
def Fits (c : Fin 256) (pk : Bytes) (t : List Fq) (fam : Place → Sec) (pk' : Bytes) (A : Mat) (s : Nat → Int) : Prop :=
  c = 0 ∧ pk' = pk ∧ (∃ ρ, Key.pk ⟨ρ, t⟩ = pk) ∧ Short s ∧ rowL.KeyTest s ∧ tOf A s = t ∧
    (∀ n, n < 3968 → Fit ptP 1 [0, 1, 2] (fun j => (fam j).p n) ((keySec s).p n)) ∧ ∀ n, n < 1792 → Fit ptQ 1 [0, 1, 2] (fun j => (fam j).q n) ((keySec s).q n)
theorem four_honest (i : Fin 128) : Honest four (0, i.val) ↔ i = 0 ∨ i = 1 ∨ i = 2 := by
  show i.val < 4 ∧ i.val ∉ [3] ↔ _
  simp only [List.mem_singleton, Fin.ext_iff]; omega
theorem dealt_ends {c pk t fam pk'} {b : Bool} (h1 : Octs 2592 pk) (h2 : Octs 2592 pk') (h3 : t.length = 2048)
    (lose : b = true → ∀ A s, ¬ Fits c pk t fam pk' A s) (keep : b = false → ∃ s, ∀ A, Fits c pk t fam pk' A s) :
    Ends four 0 (dealt c pk t fam pk') b := ends_of fun O fin ek sc r f k e => by
  have hW : ∀ d, (four d).Fit := fun _ => by unfold Com.Fit four; decide
  have q0 := (four_honest 0).2 (by simp); have q1 := (four_honest 1).2 (by simp); have q2 := (four_honest 2).2 (by simp)
  have n1 := octs_nat (b := pk ++ encQ t) fun x m => (List.mem_append.1 m).elim (h1.2 x) (encQ_lt _ x)
  have n2 := fun z => octs_nat (share_facts z).2
  have n3 : Octets.nat (5 :: octs pk') = 5 :: pk' := congrArg (5 :: ·) (octs_nat h2.2)
  have l1 : (pk ++ encQ t).length = 8736 := by rw [List.length_append, h1.1, length_encQ, h3]
  have l2 : ∀ z, shareOf z ≠ [] := fun z x => by have := (share_facts z).1; rw [x] at this; cases this
  have l3 : ∀ z, (shareOf z).take 23232 = shareOf z := fun z => List.take_of_length_le (Nat.le_of_eq (share_facts z).1)
  have l4 : pk'.take 2592 = pk' := List.take_of_length_le (Nat.le_of_eq h2.1)
  have n4 : Octets.nat (nm 0) = .replicate 64 0 := by decide
  generalize hy : pk ++ encQ t = y at n1 l1
  have l5 : y.take 8736 = y := List.take_of_length_le (by omega)
  have l6 : y.take 8749 = y := List.take_of_length_le (by omega)
  unfold dealt; rw [hy]
  refine start_on (by simp) q0 (k _ q0.1) (by desc) fun m0 => start_on (by simp) q1 (k _ q1.1) (by desc) fun m1 => ?_
  refine start_on (by simp) q2 (k _ q2.1) (by desc) fun m2 => ?_
  refine write_on (.inr rfl) rfl fun t1 a1 b1 => write_on (.inr rfl) rfl fun t2 a2 b2 => write_on (.inr rfl) rfl fun t3 a3 b3 => ?_
  refine close_on rfl fun t4 a4 b4 => ?_
  simp only [nat_nm, n1, n2, n3, n4, if_neg (l2 _)] at a4 b4 ⊢
  refine end_on (good hW (by simp [-List.reduceReplicate]) (by simp [-List.reduceReplicate])) (fun L h => ?_) f
  obtain ⟨A, B, C, rfl⟩ := three h
  simp [Sound, nameIn, keyIn, shareIn, Past.Names, Past.Reports, World.Born, Proc.In, codeMachine, Octets.nat, List.take_append, List.drop_append,
    -List.reduceReplicate, -Prod.exists, -Prod.forall, a1, a2, a3, a4, b1, b2, b3, b4, l4, l5, l6]
  have o : ∀ j : Place, j ∈ ((List.finRange 128).filter fun i => Honest four (0, i.val)).map oldId ↔ j ∈ [0, 1, 2] := fun j => by
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, four_honest, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun ⟨_, a, b⟩ => by rcases a with rfl | rfl | rfl <;> subst b <;> decide,
      fun a => by rcases a with rfl | rfl | rfl; exact ⟨0, by simp, rfl⟩; exact ⟨1, by simp, rfl⟩; exact ⟨2, by simp, rfl⟩⟩
  have z1 : ¬ ((0, 0) : Id) = (0, 1) := by decide
  have z2 : ¬ ((0, 0) : Id) = (0, 2) := by decide
  have z3 : ¬ ((0, 1) : Id) = (0, 2) := by decide
  cases b with
  | false =>
    obtain ⟨s, K⟩ := keep rfl
    obtain ⟨rfl, rfl, ⟨ρ, c3⟩, c4, c5, -, c7, c8⟩ := K A
    let cut : Place → Sec := fun j => ⟨fun n => if n < 3968 then (fam j).p n else 0, fun n => if n < 1792 then (fam j).q n else 0⟩
    have ec : ∀ j, encP (tab 3968 (cut j).p) ++ encQ (tab 1792 (cut j).q) = shareOf (fam j) := fun j => by
      unfold shareOf tab
      rw [List.map_congr_left (f := (cut j).p) (g := (fam j).p) fun n m => if_pos (List.mem_range.1 m),
        List.map_congr_left (f := (cut j).q) (g := (fam j).q) fun n m => if_pos (List.mem_range.1 m)]
    refine iff_of_true ⟨fun _ => s, c4, c5, ⟨ρ, t⟩, cut, c3, ⟨fun n => ?_, fun n => ?_⟩, fun i hi => ?_⟩ rfl
    · by_cases x : n < 3968
      · exact ((c7 n x).subset fun j m => (o j).1 m).congr fun _ _ => if_pos x
      · rw [show (keySec s).p n = 0 from (if_neg (by omega)).trans (if_neg x)]
        exact (Fit.const _ _ _ 0).congr fun _ _ => if_neg x
    · by_cases x : n < 1792
      · exact ((c8 n x).subset fun j m => (o j).1 m).congr fun _ _ => if_pos x
      · rw [show (keySec s).q n = 0 from if_neg x]
        exact (Fit.const _ _ _ 0).congr fun _ _ => if_neg x
    · rw [ec]
      have := fun A => (K A).2.2.2.2.2.1
      rcases (four_honest i).1 hi with rfl | rfl | rfl <;>
        simp [nameIn, keyIn, shareIn, List.take_append, List.drop_append, -List.reduceReplicate, -Prod.exists, -Prod.forall, l3, l5, hy, this, z1, z2, z3,
          Ne.symm z1, Ne.symm z2, Ne.symm z3] <;> rfl
  | true =>
    refine iff_of_false (fun ⟨X, c4, c5, k', g, c3, c7, c8⟩ => lose rfl C (X (.replicate 64 0)) ?_) nofun
    have d0 := c8 0 q0; have d1 := c8 1 q1; have d2 := c8 2 q2
    simp [nameIn, keyIn, shareIn, List.take_append, List.drop_append, -List.reduceReplicate, -Prod.exists, -Prod.forall, l3, l5, z1, z2, z3,
      Ne.symm z1, Ne.symm z2, Ne.symm z3] at d0 d1 d2
    have c0 : c = 0 := d2.1
    have d2 := d2.2 d2.1
    have x := List.append_inj (hy.trans d0.1) (h1.1.trans h2.1.symm)
    have et : t = k'.t := encQ_inj' x.2
    have s0 := share_inj (z' := g 0) d0.2.2; have s1 := share_inj (z' := g 1) d1.2.2; have s2 := share_inj (z' := g 2) d2.2.2
    refine ⟨c0, x.1.symm, ⟨k'.ρ, by rw [et, x.1]; exact c3⟩, c4, c5, et ▸ d0.2.1, fun n hn => ?_, fun n hn => ?_⟩
    · refine ((c7.1 n).subset fun j m => (o j).2 m).congr fun j m => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl; exact s0.1 n hn; exact s1.1 n hn; exact s2.1 n hn
    · refine ((c7.2 n).subset fun j m => (o j).2 m).congr fun j m => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl; exact s0.2 n hn; exact s1.2 n hn; exact s2.2 n hn

theorem polys_same {s x : Nat → Int} (h : ∀ n, n < 3840 → s n = x n) (i : Nat) (hi : i < 15) : polys s i = polys x i ∧ polysQ s i = polysQ x i :=
  ⟨Sig.NP.ext_coeff fun j hj => by simp only [polys, Sig.NP.coeff_ofCoeffs _ hj]; exact h _ (by omega),
    Sig.NP.ext_coeff fun j hj => by simp only [polysQ, Sig.Assemble.ofInts, Sig.NP.coeff_ofCoeffs _ hj]; rw [h _ (by omega)]⟩
theorem gam_same {s x : Nat → Int} (h : ∀ n, n < 3840 → s n = x n) : rowL.Gam s = rowL.Gam x ∧ rowL.Gam1 s = rowL.Gam1 x :=
  ⟨Sig.sumTo_congr fun i hi => by rw [(polys_same h i hi).1], Sig.sumTo_congr fun i (hi : i < 7) => by rw [(polys_same h i (by omega)).1]⟩
theorem test_same {s x : Nat → Int} (h : ∀ n, n < 3840 → s n = x n) : rowL.KeyTest s ↔ rowL.KeyTest x := by
  unfold Lighter.Row.KeyTest; rw [(gam_same h).1, (gam_same h).2]
/-- With s_1 = 0, t is s_2 for each matrix. -/
theorem tOf_low {s x : Nat → Int} (h : ∀ n, n < 3840 → s n = x n) (z : ∀ n, n < 1792 → x n = 0) (A : Mat) :
    tOf A s = tab 2048 fun n => (x (1792 + n) : Fq) := List.map_congr_left fun n m => by
  have m := List.mem_range.1 m
  have e : Sig.Assemble.matVec A (polysQ s) (n / 256) = 0 := Sig.sumTo_eq_zero fun l hl => by
    have : polysQ s l = 0 := Sig.NP.ext_coeff fun j hj => by
      simp only [polysQ, Sig.Assemble.ofInts, Sig.NP.coeff_ofCoeffs _ hj]
      rw [h _ (by omega), z _ (by omega)]; exact (Sig.NP.zero_f _).symm
    rw [this]; grind
  rw [E2E.abar, e, show (0 : Sig.Assemble.Rq) + polysQ s (7 + n / 256) = polysQ s (7 + n / 256) by grind]
  simp only [polysQ, Sig.Assemble.ofInts, Sig.NP.coeff_ofCoeffs _ (Nat.mod_lt n (by decide : 0 < 256))]
  rw [h _ (by omega), show 256 * (7 + n / 256) + n % 256 = 1792 + n by omega]
theorem constP {c v : FP} (h : Fit ptP 1 [0, 1, 2] (fun _ => c) v) : v = c := h.unique (by unfold Distinct; decide) (by decide) (Fit.const ..)
theorem constQ {c v : Fq} (h : Fit ptQ 1 [0, 1, 2] (fun _ => c) v) : v = c := h.unique (by unfold Distinct; decide) (by decide) (Fit.const ..)
theorem small {a b : Int} (h : (a : FP) = (b : FP)) (x : -2 ≤ a ∧ a ≤ 2) (y : -5 ≤ b ∧ b ≤ 5) : a = b := by
  have := (Sig.ZP.intCast_eq_iff (p := Fields.P) a b).1 h
  simp only [Fields.P] at this; omega
/-- **Constant shares of x** with s_1 = 0: the play is lost unless all honest parties hold the name, the report is the stored pk, pk is that of t,
x is short and passes the key test, and t = A x. -/
theorem const_ends {c pk t pk'} {x : Nat → Int} (h1 : Octs 2592 pk) (h2 : Octs 2592 pk') (h3 : t.length = 2048) (hx : ∀ n, -5 ≤ x n ∧ x n ≤ 5)
    (z : ∀ n, n < 1792 → x n = 0) : Ends four 0 (dealt c pk t (fun _ => keySec x) pk')
      (decide ¬ (c = 0 ∧ pk' = pk ∧ (∃ ρ, Key.pk ⟨ρ, t⟩ = pk) ∧ Short x ∧ rowL.KeyTest x ∧ t = tab 2048 fun n => (x (1792 + n) : Fq))) := by
  refine dealt_ends h1 h2 h3 (fun b A s ⟨c1, c2, c3, c4, c5, c6, c7, _⟩ => of_decide_eq_true b ?_) fun b => ?_
  · have e : ∀ n, n < 3840 → s n = x n := fun n hn => small (by have := constP (c7 n (by omega)); simpa only [keySec, if_pos hn] using this) (c4 n hn) (hx n)
    exact ⟨c1, c2, c3, fun n hn => e n hn ▸ c4 n hn, (test_same e).1 c5, c6 ▸ tOf_low e z A⟩
  · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := not_not.1 (of_decide_eq_false b)
    exact ⟨x, fun A => ⟨c1, c2, c3, c4, c5, (tOf_low (fun _ _ => rfl) z A).trans c6.symm, fun _ _ => Fit.const .., fun _ _ => Fit.const ..⟩⟩
/-- a at place 1792, the first one of s_2. -/
def spike (a : Int) (n : Nat) : Int := if n = 1792 then a else 0
theorem gam_spike (a : Int) : rowL.Gam (spike a) = Sig.NP.C (12 * (a * a)) ∧ rowL.Gam1 (spike a) = 0 := by
  have p : ∀ i, polys (spike a) i = if i = 7 then Sig.NP.C a else 0 := fun i => Sig.NP.ext_coeff fun j hj => by
    rw [polys, Sig.NP.coeff_ofCoeffs _ hj, spike]
    split <;> split <;> simp only [Sig.NP.coeff, Sig.NP.C_f, Sig.NP.zero_f, Sig.NP.delta] <;> (try split) <;> (try split) <;> omega
  have z : Lighter.Level.auto 0 = 0 := by unfold Lighter.Level.auto; grind
  have c : Lighter.Level.auto (Sig.NP.C a) = Sig.NP.C (a * a) := by rw [Lighter.Level.auto, Sig.NP.conj_C, Sig.NP.C_mul]
  refine ⟨?_, Sig.sumTo_eq_zero fun i (hi : i < 7) => by rw [p, if_neg (by omega), z]⟩
  show Sig.sumTo 15 _ = _
  simp only [Sig.sumTo_succ, Sig.sumTo_zero, p, Nat.reduceEqDiff, if_true, if_false, z, c]
  have : ((((rowL.part (256 * 7)).G / 2 : Nat) : Int)) = 12 := by decide
  rw [this, Sig.NP.C_mul 12]; grind
theorem test_spike {a : Int} (h : -5 ≤ a ∧ a ≤ 5) : rowL.KeyTest (spike a) := by
  have z : ∀ r : Int, Sig.sum127 (Sig.NP.C r) (Sig.NP.C r) = 0 := fun r => Sig.sumTo_eq_zero fun j hj => by
    have : (Sig.NP.delta ((j + 1 : Nat) : Int) : Int) = 0 := by unfold Sig.NP.delta; split; omega; split; omega; rfl
    simp only [Sig.NP.coeff, Sig.NP.C_f, this, Int.mul_zero]
  have m : a * a ≤ 25 := by obtain ⟨u, v⟩ := h; rcases (by omega : a = -5 ∨ a = -4 ∨ a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold Lighter.Row.KeyTest
  rw [(gam_spike a).1, (gam_spike a).2, z, show (0 : Sig.NP Int) = Sig.NP.C 0 from rfl, z]
  refine ⟨?_, by decide, by decide, by decide⟩
  show 12 * (a * a) * 1 ≤ 58701
  omega
/-- 2 at each place of s_2. -/
def heavy (n : Nat) : Int := if 1792 ≤ n then 2 else 0
theorem test_heavy : ¬ rowL.KeyTest heavy := fun h => by
  have p : ∀ i, (Lighter.Level.auto (polys heavy i)).f 0 = if 7 ≤ i then 1024 else 0 := fun i => by
    have : (Lighter.Level.auto (polys heavy i)).f 0 = Sig.NP.ip (polys heavy i) (polys heavy i) := (Sig.NP.ip_eq ..).symm
    rw [this, Sig.NP.ip, Sig.sumTo_congr (g := fun _ => if 7 ≤ i then 4 else 0) fun j hj => by
      rw [polys, Sig.NP.coeff_ofCoeffs _ hj, heavy]; split <;> split <;> omega]
    split <;> decide +kernel
  have := h.1
  rw [Lighter.Row.Gam, Sig.NP.coeff, Sig.NP.sumTo_f] at this
  simp only [Sig.NP.C_mul_f, Int.natCast_zero, p] at this
  revert this; decide +kernel
theorem pk_ok (k : Key) : Octs 2592 k.pk := ⟨(pk_facts k).1, OnLists.pkEncode_lt _ _⟩
/-- t = x_2, and the key on it. -/
noncomputable def tFor (x : Nat → Int) : List Fq := tab 2048 fun n => (x (1792 + n) : Fq)
noncomputable def pkFor (ρ : E2E.Rho) (x : Nat → Int) : Bytes := Key.pk ⟨ρ, tFor x⟩
theorem pk_apart {ρ ρ'} : pkFor ρ (spike 0) ≠ pkFor ρ' (spike 8192) := fun e => by
  have a := ((pk_facts ⟨ρ, tFor (spike 0)⟩).2.2 0 (by decide)).symm.trans
    ((congrArg (Sig.Stock.pkT1 · 0) e).trans ((pk_facts ⟨ρ', tFor (spike 8192)⟩).2.2 0 (by decide)))
  have := congrArg (Sig.Assemble.coef · 0) a
  simp only [Sig.Assemble.coef_ofInts _ (by decide : 0 < 256), Key.t1] at this
  revert this; decide +kernel
/-- **One fault at a time, on constant shares.** The first play has none, for each a in [-2, 2]. Then: a party without a share; a report of another key;
a key that is not that of t; t ≠ A s; an entry 3 in a secret that passes the key test; a short secret that fails it. -/
theorem const_cases : let E := fun c pk t x pk' => Ends four 0 (dealt c pk (tFor t) (fun _ => keySec x) pk')
    let o := spike 0; let k := pkFor 0 o; let k' := pkFor 0 (spike 8192)
    (∀ a, -2 ≤ a ∧ a ≤ 2 → E 0 (pkFor 0 (spike a)) (spike a) (spike a) (pkFor 0 (spike a)) false) ∧
    E 1 k o o k true ∧ E 0 k o o (pkFor 1 o) true ∧ E 0 k' o o k' true ∧ E 0 k' (spike 8192) o k' true ∧
    (E 0 (pkFor 0 (spike 3)) (spike 3) (spike 3) (pkFor 0 (spike 3)) true ∧ rowL.KeyTest (spike 3)) ∧
    E 0 (pkFor 0 heavy) heavy heavy (pkFor 0 heavy) true ∧ Short heavy := by
  have l : ∀ x, (tFor x).length = 2048 := fun _ => by simp [tFor, tab]
  have s : ∀ {a : Int}, -5 ≤ a ∧ a ≤ 5 → ∀ c ρ u ρ' u' t, Ends four 0 (dealt c (pkFor ρ u) (tFor t) (fun _ => keySec (spike a)) (pkFor ρ' u')) _ :=
    fun h _ _ _ _ _ _ => const_ends (pk_ok _) (pk_ok _) (l _) (fun n => by unfold spike; split <;> omega) fun n _ => if_neg (by omega)
  have no : ∀ {l p} [Decidable p], Ends four 0 l (decide ¬ p) → ¬ p → Ends four 0 l true := fun h n => by rwa [decide_eq_true n] at h
  refine ⟨fun a h => ?_, no (s (by decide) ..) fun h => absurd h.1 (by decide), no (s (by decide) ..) fun h => absurd
      ((pk_facts _).2.1.symm.trans ((congrArg (List.take 32) h.2.1).trans (pk_facts _).2.1)) (by decide +kernel),
    no (s (by decide) ..) fun ⟨_, _, ⟨_, h⟩, _⟩ => pk_apart h, no (s (by decide) ..) fun h => ?_,
    ⟨no (s (by decide) ..) fun h => absurd (h.2.2.2.1 1792 (by decide)) (by decide), test_spike (by decide)⟩,
    no (const_ends (pk_ok _) (pk_ok _) (l _) (fun n => by unfold heavy; split <;> omega) fun n _ => if_neg (by omega)) fun h => test_heavy h.2.2.2.2.1,
    fun n _ => by unfold heavy; split <;> omega⟩
  · have := s (a := a) (by omega) 0 0 (spike a) 0 (spike a) (spike a)
    rwa [decide_eq_false (not_not_intro ⟨rfl, rfl, ⟨0, rfl⟩, fun n _ => by unfold spike; split <;> omega, test_spike (by omega), rfl⟩)] at this
  · exact absurd (tab_inj h.2.2.2.2.2 0 (by decide)) (by decide)
/-- The key 0, with the values g and h at the places n modulo P and 0 modulo q. -/
noncomputable def bumped (n : Nat) (g : Place → FP) (h : Place → Fq) : List (Cmd XQ) :=
  dealt 0 (pkFor 0 (spike 0)) (tFor (spike 0)) (fun j => ⟨fun m => if m = n then g j else 0, fun m => if m = 0 then h j else 0⟩) (pkFor 0 (spike 0))
theorem no_line {F : Type} [Lean.Grind.Field F] {pt : Place → F} {v : F} (e : pt 1 = pt 0 + 1 ∧ pt 2 = pt 0 + 1 + 1) (n : (1 + 1 : F) ≠ 0) :
    ¬ Fit pt 1 [0, 1, 2] (fun j => pt j * pt j) v := fun ⟨g, ⟨cs, l, p⟩, h, _⟩ => by
  have a := h 0 (by simp); have b := h 1 (by simp); have c := h 2 (by simp)
  simp only [e.1, e.2, p] at a b c
  generalize pt 0 = x at a b c
  have k : ∀ u v : F, x * x = u + x * v → (x + 1) * (x + 1) = u + (x + 1) * v → (x + 1 + 1) * (x + 1 + 1) = u + (x + 1 + 1) * v → False :=
    fun u v a b c => n (by
      have : (1 + 1 : F) = (x + 1 + 1) * (x + 1 + 1) - (x + 1) * (x + 1) - (x + 1) * (x + 1) + x * x := by grind
      rw [this, a, b, c]; grind)
  have z : ∀ y : F, 0 = 0 + y * 0 := fun y => by grind
  have w : ∀ y u v : F, u + y * (v + y * 0) = u + y * v := fun y u v => by grind
  match cs, l with
  | [], _ => exact k 0 0 (a.trans (z _)) (b.trans (z _)) (c.trans (z _))
  | [u], _ => exact k u 0 a b c
  | [u, v], _ => exact k u v (a.trans (w ..)) (b.trans (w ..)) (c.trans (w ..))
/-- **One fault at a time, in the shares.** Points of X are shares of 0. Points of X^2 are not, modulo P or q; nor is a false Γ, nor a share modulo q of
another s_1. -/
theorem bumped_cases : Ends four 0 (bumped 0 ptP ptQ) false ∧ Ends four 0 (bumped 0 (fun j => ptP j * ptP j) ptQ) true ∧ Ends four 0 (bumped 0 ptP fun j => ptQ j * ptQ j) true ∧
    Ends four 0 (bumped 3840 (fun _ => 1) ptQ) true ∧ Ends four 0 (bumped 0 (fun _ => 0) fun _ => 1) true := by
  have l : (tFor (spike 0)).length = 2048 := by simp [tFor, tab]
  have o : ∀ n, spike 0 n = 0 := fun n => ite_self _
  have g0 : ∀ n, (rowL.Gam (spike 0)).coeff n = 0 := fun n => by rw [(gam_spike 0).1]; exact Sig.NP.zero_f _
  have zero : ∀ {n : Nat} {g : Place → FP} {h : Place → Fq} {A s}, Fits 0 (pkFor 0 (spike 0)) (tFor (spike 0)) (fun j => ⟨fun m => if m = n then g j else 0, fun m => if m = 0 then h j else 0⟩)
      (pkFor 0 (spike 0)) A s → ∀ m, m < 3840 → (m = n → g = fun _ => 0) → s m = spike 0 m := fun ⟨_, _, _, c4, _, _, c7, _⟩ m hm x => by
    have := constP ((c7 m (by omega)).congr (sh' := fun _ => 0) fun _ _ => by dsimp only; split; rw [x ‹_›]; rfl)
    rw [o]; exact small (by simp only [keySec, if_pos hm] at this; exact this) (c4 m hm) (by decide)
  have line : ∀ {F : Type} [Lean.Grind.Field F] (pt : Place → F), Fit pt 1 [0, 1, 2] pt 0 := fun pt => ⟨id, ⟨[0, 1], by simp, fun x => by simp only [peval, id]; grind⟩, fun _ _ => rfl, rfl⟩
  refine ⟨dealt_ends (pk_ok _) (pk_ok _) l nofun fun _ => ⟨spike 0, fun A => ⟨rfl, rfl, ⟨0, rfl⟩, fun n _ => by rw [o]; decide, test_spike (by decide),
      tOf_low (fun _ _ => rfl) (fun n _ => o n) A, fun n _ => ?_, fun n _ => ?_⟩⟩,
    dealt_ends (pk_ok _) (pk_ok _) l (fun _ A s h => no_line (by decide) (by decide) (h.2.2.2.2.2.2.1 0 (by decide))) nofun,
    dealt_ends (pk_ok _) (pk_ok _) l (fun _ A s h => no_line (by decide) (by decide) (h.2.2.2.2.2.2.2 0 (by decide))) nofun,
    dealt_ends (pk_ok _) (pk_ok _) l (fun _ A s h => ?_) nofun, dealt_ends (pk_ok _) (pk_ok _) l (fun _ A s h => ?_) nofun⟩
  · rw [show (keySec (spike 0)).p n = 0 by simp only [keySec, o, g0]; repeat' split
                                           all_goals rfl]
    by_cases x : n = 0
    · simp only [if_pos x]; exact line _
    · simp only [if_neg x]; exact Fit.const ..
  · rw [show (keySec (spike 0)).q n = 0 by simp only [keySec, o]; split <;> rfl]
    by_cases x : n = 0
    · simp only [if_pos x]; exact line _
    · simp only [if_neg x]; exact Fit.const ..
  · have := constP (c := 1) (h.2.2.2.2.2.2.1 3840 (by decide))
    simp only [keySec, (gam_same fun m hm => zero h m hm (by omega)).1, g0] at this
    revert this; simp +decide
  · have := constQ (c := 1) (h.2.2.2.2.2.2.2 0 (by decide))
    simp only [keySec, zero h 0 (by decide) fun _ => rfl] at this
    revert this; decide
/-- In fs, the honest parties hold pk, t and constant shares of x under the name y. -/
def Held (fs : List ((Id × Bytes × Bytes) × Mat)) (y pk : Bytes) (x : Nat → Int) : Prop := ∀ i : Fin 128, i = 0 ∨ i = 1 ∨ i = 2 →
  (∃ z ∈ fs, z.1.1 = (0, i.val) ∧ nameIn z.1 = y) ∧ ∀ z ∈ fs, z.1.1 = (0, i.val) → nameIn z.1 = y → keyIn z.1 = pk ++ encQ (tFor x) ∧ shareIn z.1 = shareOf (keySec x)
theorem held_iff {fs y a} {s : Nat → Int} (ha : -2 ≤ a ∧ a ≤ 2) (h : Held fs y (pkFor 0 (spike a)) (spike a)) :
    Shared four fs 0 y (pkFor 0 (spike a)) (spike a) ∧ (Shared four fs 0 y (pkFor 0 (spike a)) s → s 1792 = a) := by
  refine ⟨⟨fun n _ => by unfold spike; split <;> omega, test_spike (by omega), ⟨0, tFor (spike a)⟩, fun _ => keySec (spike a), rfl,
    ⟨fun _ => Fit.const .., fun _ => Fit.const ..⟩, fun i hi => ⟨(h i ((four_honest i).1 hi)).1, fun z m b c => ?_⟩⟩, fun ⟨c4, _, k, g, _, c7, c8⟩ => ?_⟩
  · have := (h i ((four_honest i).1 hi)).2 z m b c
    dsimp only
    refine ⟨this.1, ?_, this.2⟩
    rw [tOf_low (x := spike a) (fun _ _ => rfl) (fun n _ => if_neg (by omega))]; rfl
  · have e : ∀ i : Fin 128, i = 0 ∨ i = 1 ∨ i = 2 → (g (oldId i)).p 1792 = (a : FP) := fun i hi =>
      let ⟨z, m, b, c⟩ := (h i hi).1
      ((share_inj (z := g (oldId i)) (z' := keySec (spike a)) (((c8 i ((four_honest i).2 hi)).2 z m b c).2.2.symm.trans ((h i hi).2 z m b c).2)).1 1792
        (by omega)).trans (by simp only [keySec, spike, if_true]; exact if_pos (by omega))
    have : Fit ptP 1 [0, 1, 2] (fun _ => (a : FP)) ((keySec s).p 1792) := ((c7.1 1792).subset fun j m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      refine List.mem_map.2 ?_
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, four_honest]
      rcases m with rfl | rfl | rfl; exact ⟨0, by simp, rfl⟩; exact ⟨1, by simp, rfl⟩; exact ⟨2, by simp, rfl⟩).congr fun j m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl; exact (e 0 (by simp)).symm; exact (e 1 (by simp)).symm; exact (e 2 (by simp)).symm
    have := constP this
    simp only [keySec] at this
    rw [if_pos (by omega)] at this
    exact small this (c4 1792 (by omega)) (by omega)
/-- The names 0 and 1 are shared with the secrets 0 and a, under one pk; then the moves l. -/
noncomputable def twice (a : Int) (l : List (Cmd XQ)) : List (Cmd XQ) :=
  let w := fun h c x => Cmd.call h .step (nm c ++ octs (pkFor 0 (spike 0) ++ encQ (tFor x))) (octs (shareOf (keySec x)))
  [opens 0 0 .keygen [] [], opens 0 1 .keygen [] [], opens 0 2 .keygen [] [], w 0 0 (spike 0), w 1 0 (spike 0), w 2 0 (spike 0),
    w 0 1 (spike a), w 1 1 (spike a), w 2 1 (spike a)] ++ l
noncomputable def report (h : Nat) (c : Fin 256) : Cmd XQ := .call h .close (nm c) (5 :: octs (pkFor 0 (spike 0)))
theorem pk_same {a : Int} (h : a = 0 ∨ a = 1) : pkFor 0 (spike a) = pkFor 0 (spike 0) := by
  have : Key.t1 ⟨0, tFor (spike 1)⟩ = Key.t1 ⟨0, tFor (spike 0)⟩ := funext fun i => funext fun j => by
    simp only [Key.t1, tFor, tab, List.getD_eq_getElem?_getD, List.getElem?_map, spike]
    cases (List.range 2048)[256 * i + j]? with
    | none => rfl
    | some n => simp only [Option.map_some, Option.getD_some]; split <;> decide +kernel
  rcases h with rfl | rfl; rfl; rw [pkFor, pkFor, Key.pk, Key.pk, this]
/-- **One secret.** Between reported names, a resharing keeps the secret, and one session has one secret. -/
theorem twice_ends {a : Int} (ha : a = 0 ∨ a = 1) : Ends four 0 (twice a [report 0 0, opens 0 0 .join (nm 0) [1], report 3 1]) (a != 0) ∧
    Ends four 0 (twice a [.call 0 .first [1] [], .call 1 .first [1] [], report 0 0, report 1 1]) (a != 0) := by
  have hW : ∀ d, (four d).Fit := fun _ => by unfold Com.Fit four; decide
  have q0 := (four_honest 0).2 (by simp); have q1 := (four_honest 1).2 (by simp); have q2 := (four_honest 2).2 (by simp)
  have h1 : Octs 2592 (pkFor 0 (spike 0)) := pk_ok _
  have H0 := fun fs y s => held_iff (fs := fs) (y := y) (s := s) (a := 0) (by decide)
  have Ha := fun fs y s => held_iff (fs := fs) (y := y) (s := s) (a := a) (by omega)
  rw [pk_same ha] at Ha
  unfold twice report
  dsimp only
  obtain ⟨pk, e⟩ : ∃ pk, pkFor 0 (spike 0) = pk := ⟨_, rfl⟩
  rw [e] at h1 H0 Ha ⊢; clear e
  have n1 := fun t => octs_nat (b := pk ++ encQ t) fun x m => (List.mem_append.1 m).elim (h1.2 x) (encQ_lt _ x)
  have n2 := fun z => octs_nat (share_facts z).2
  have n3 : Octets.nat (5 :: octs pk) = 5 :: pk := congrArg (5 :: ·) (octs_nat h1.2)
  have l1 : ∀ x, (pk ++ encQ (tFor x)).length = 8736 := fun x => by rw [List.length_append, h1.1, length_encQ]; simp [tFor, tab]
  have l2 : ∀ z, shareOf z ≠ [] := fun z x => by have := (share_facts z).1; rw [x] at this; cases this
  have l3 : ∀ z, (shareOf z).take 23232 = shareOf z := fun z => List.take_of_length_le (Nat.le_of_eq (share_facts z).1)
  have l4 : pk.take 2592 = pk := List.take_of_length_le (Nat.le_of_eq h1.1)
  have n4 : Octets.nat (nm 0) = .replicate 64 0 := by decide
  have n5 : Octets.nat (nm 1) = .replicate 64 1 := by decide
  have u0 := n1 (tFor (spike 0)); have ua := n1 (tFor (spike a)); have v0 := l1 (spike 0); have va := l1 (spike a)
  have p0 : pk <+: pk ++ encQ (tFor (spike 0)) := List.prefix_append ..
  unfold Held at H0 Ha
  clear n1 l1
  generalize pk ++ encQ (tFor (spike 0)) = y at *
  generalize pk ++ encQ (tFor (spike a)) = y' at *
  have l5 : y.take 8736 = y ∧ y'.take 8736 = y' := ⟨List.take_of_length_le (by omega), List.take_of_length_le (by omega)⟩
  have l6 : y.take 8749 = y ∧ y'.take 8749 = y' := ⟨List.take_of_length_le (by omega), List.take_of_length_le (by omega)⟩
  have z1 : ¬ ((0, 0) : Id) = (0, 1) := by decide
  have z2 : ¬ ((0, 0) : Id) = (0, 2) := by decide
  have z3 : ¬ ((0, 1) : Id) = (0, 2) := by decide
  have six : ∀ L : List Mat, L.length = 6 → ∃ a b c d e f, L = [a, b, c, d, e, f] := fun L h => match L, h with | [a, b, c, d, e, f], _ => ⟨a, b, c, d, e, f, rfl⟩
  have fin : ∀ fs, (∀ i : Fin 128, i = 0 ∨ i = 1 ∨ i = 2 → _) → (∀ i : Fin 128, i = 0 ∨ i = 1 ∨ i = 2 → _) →
      ((∃ X : Bytes → Nat → Int, (Shared four fs 0 (.replicate 64 1) pk (X (.replicate 64 1)) ∧ Shared four fs 0 (.replicate 64 0) pk (X (.replicate 64 0))) ∧
        X (.replicate 64 1) = X (.replicate 64 0)) ↔ a = 0) := fun fs b c =>
    ⟨fun ⟨X, ⟨u, v⟩, e⟩ => ((Ha fs _ _ b).2 u).symm.trans (e ▸ (H0 fs _ _ c).2 v), fun e => ⟨fun _ => spike 0, ⟨e ▸ (Ha fs _ (fun _ => 0) b).1, (H0 fs _ (fun _ => 0) c).1⟩, rfl⟩⟩
  constructor <;> refine ends_of fun O fn ek sc r f k e => ?_
  all_goals
    refine start_on (by simp) q0 (k _ q0.1) (by desc) fun m0 => start_on (by simp) q1 (k _ q1.1) (by desc) fun m1 => ?_
    refine start_on (by simp) q2 (k _ q2.1) (by desc) fun m2 => ?_
    refine write_on (.inr rfl) rfl fun t1 a1 b1 => write_on (.inr rfl) rfl fun t2 a2 b2 => write_on (.inr rfl) rfl fun t3 a3 b3 => ?_
    refine write_on (.inr rfl) rfl fun t4 a4 b4 => write_on (.inr rfl) rfl fun t5 a5 b5 => write_on (.inr rfl) rfl fun t6 a6 b6 => ?_
    clear a1 a2 a3 a4 a5 a6
  · refine close_on rfl fun t7 a7 b7 => start_on (by simp) q0 (k _ q0.1) ?_ fun m3 => close_on rfl fun t8 a8 b8 => ?_
    · simp [World.input, World.comDescr, nat_nm, n2, n4, l2, e, List.take_append, -List.reduceReplicate]
    simp only [nat_nm, u0, ua, n2, n3, n4, n5, if_neg (l2 _)] at a7 b7 a8 b8 ⊢
    refine end_on (good hW (by simp [-List.reduceReplicate]) (by simp [Octets.nat, z1, z2, z3, Ne.symm z1, Ne.symm z2, Ne.symm z3, -List.reduceReplicate])) (fun L h => ?_) f
    obtain ⟨A, B, C, D, E, F, rfl⟩ := six L h
    simp [Sound, nameIn, keyIn, shareIn, Past.Names, Past.Reports, World.Born, Proc.In, codeMachine, Octets.nat, List.take_append, List.drop_append,
      -List.reduceReplicate, -Prod.exists, -Prod.forall, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8, l4, l5, l6, p0, z1, z2, z3, Ne.symm z1, Ne.symm z2, Ne.symm z3]
    refine fin _ ?_ ?_ <;> rintro i (rfl | rfl | rfl) <;>
      simp [nameIn, keyIn, shareIn, List.take_append, List.drop_append, -List.reduceReplicate, -Prod.exists, -Prod.forall, l3, l5, z1, z2, z3,
        Ne.symm z1, Ne.symm z2, Ne.symm z3]
  · refine write_on (.inl rfl) rfl fun t9 a9 b9 => write_on (.inl rfl) rfl fun t0 a0 b0 => ?_
    refine close_on rfl fun t7 a7 b7 => close_on rfl fun t8 a8 b8 => ?_
    simp only [nat_nm, u0, ua, n2, n3, n4, n5, if_neg (l2 _)] at a7 b7 a8 b8 ⊢
    refine end_on (good hW (by simp [Octets.nat, -List.reduceReplicate]) (by simp [Octets.nat, z1, z2, z3, Ne.symm z1, Ne.symm z2, Ne.symm z3, -List.reduceReplicate])) (fun L h => ?_) f
    obtain ⟨A, B, C, D, E, F, rfl⟩ := six L h
    simp [Sound, nameIn, keyIn, shareIn, Past.Names, Past.Reports, World.Born, Proc.In, Proc.run, codeMachine, Octets.nat, List.take_append, List.drop_append,
      -List.reduceReplicate, -Prod.exists, -Prod.forall, a7, a8, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, l4, l5, l6, p0, z1, z2, z3, Ne.symm z1, Ne.symm z2, Ne.symm z3]
    refine Iff.trans (exists_congr fun X => and_congr_right fun _ => ⟨fun z => (z.1.2 _ _ _ _ rfl rfl rfl rfl rfl rfl).2, fun z => ?_⟩) (fin _ ?_ ?_)
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rintro _ _ _ _ rfl rfl - - - - <;> simp [z, -List.reduceReplicate]
    all_goals rintro i (rfl | rfl | rfl) <;>
      simp [nameIn, keyIn, shareIn, List.take_append, List.drop_append, -List.reduceReplicate, -Prod.exists, -Prod.forall, l3, l5, z1, z2, z3,
        Ne.symm z1, Ne.symm z2, Ne.symm z3]

/-! The statements cover these plays. -/
theorem short_budget {C : Type} {c : C → Nat} (h : ∀ x, c x ≤ 1) {l : List C} {n : Nat} (hl : l.length ≤ n) : (play l).Budget c n := by
  refine (play_budget c l n).2 (Nat.le_trans ?_ hl)
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih => have := h x; have := ih (by simp at hl; omega); simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
theorem costs (x : Cmd XQ) : x.isXof ≤ 1 ∧ x.isCall ≤ 1 ∧ x.isMake ≤ 1 ∧ x.isKeyRun ≤ 1 ∧ x.isKeygen ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Cmd.isXof, Cmd.isCall, Cmd.isMake, Cmd.isKeyRun, Cmd.isKeygen] <;> (repeat' split) <;> decide
theorem terms {x a γ : Rat} (g : γ ≤ 1 / 2 ^ 128) (h : x ≤ 21 / 20 * ((1024 : Nat) * tieLoss (1024 + 2 ^ 33 * (1024 + 1)) + a +
    delta γ (1024 + 2 ^ 33 * (1024 + 1)) 1024 (1024 * 1024))) : x ≤ 21 / 20 * a + 1 / 2 ^ 80 := by
  simp only [tieLoss, delta] at h; grind
/-- The premise on ciphertexts is a bound on the chance of each one, and no more. -/
theorem spread_iff (γ : Rat) : Spread γ ↔ ∀ x, mlkem.gen.Supp x → ∀ c, (mlkem.enc x.1).Pr (fun r => decide (r.1 = c)) ≤ γ := Iff.rfl
/-- **Sure bounds each play of up to 1,024 moves**, on the program and on the binaries, if Spread holds at 2^-128. -/
theorem sure_play {code red γ} (h : Sure code red) (hW : ∀ d, (W d).Fit) (s : Spread γ) (g : γ ≤ 1 / 2 ^ 128) {l : List (Cmd XQ)} (hl : l.length ≤ 1024) :
    odds code W (lost W (codeMachine code)) l ≤ 21 / 20 * advKem 1024 1024 (red W (play l) 1024 1024 1024 1024) + 1 / 2 ^ 80 :=
  terms g (h W (play l) 1024 1024 1024 1024 1024 γ hW s (by decide) (by decide) (short_budget (costs · |>.1) hl) (short_budget (costs · |>.2.1) hl)
    (short_budget (costs · |>.2.2.1) hl) (short_budget (costs · |>.2.2.2.1) hl) (short_budget (costs · |>.2.2.2.2) hl)).1
theorem sureOn_play {ι B code red γ} (h : SureOn (ι := ι) B code red) (hW : ∀ d, (W d).Fit) (s : Spread γ) (g : γ ≤ 1 / 2 ^ 128) {l : List (CmdOn ι)}
    (hl : l.length ≤ 1024) (o : (l.map (off B code)).sum = 0) :
    Processor.wins (fun s c => stepL (machine B code c.2) W s c.1) (start _, []) (fun _ s => lost W (codeMachine code) s) (play l) ≤
      21 / 20 * advKem 1024 1024 (red W (play l) 1024 1024 1024 1024) + 1 / 2 ^ 80 :=
  terms g (h W (play l) 1024 1024 1024 1024 1024 γ hW s (by decide) (by decide) ((play_budget ..).2 (Nat.le_of_eq o)) (short_budget (costs ·.1 |>.1) hl)
    (short_budget (costs ·.1 |>.2.1) hl) (short_budget (costs ·.1 |>.2.2.1) hl) (short_budget (costs ·.1 |>.2.2.2.1) hl) (short_budget (costs ·.1 |>.2.2.2.2) hl)).1
/-- **Its adversary against ML-KEM has a budget**: 2^9 calls for each move. -/
theorem sure_calls {ι B code red red' γ} (hW : ∀ d, (W d).Fit) (s : Spread γ) :
    (Sure code red → ∀ l : List (Cmd XQ), l.length ≤ 1024 → Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W (play l) 1024 1024 1024 1024) (2 ^ 19)) ∧
    (SureOn (ι := ι) B code red' → ∀ l : List (CmdOn ι), l.length ≤ 1024 → (l.map (off B code)).sum = 0 →
      Prog.Budget (fun | .ek _ => 0 | _ => 1) (red' W (play l) 1024 1024 1024 1024) (2 ^ 19)) :=
  ⟨fun h l hl => (h W (play l) 1024 1024 1024 1024 1024 γ hW s (by decide) (by decide) (short_budget (costs · |>.1) hl) (short_budget (costs · |>.2.1) hl)
    (short_budget (costs · |>.2.2.1) hl) (short_budget (costs · |>.2.2.2.1) hl) (short_budget (costs · |>.2.2.2.2) hl)).2,
  fun h l hl o => (h W (play l) 1024 1024 1024 1024 1024 γ hW s (by decide) (by decide) ((play_budget ..).2 (Nat.le_of_eq o)) (short_budget (costs ·.1 |>.1) hl)
    (short_budget (costs ·.1 |>.2.1) hl) (short_budget (costs ·.1 |>.2.2.1) hl) (short_budget (costs ·.1 |>.2.2.2.1) hl) (short_budget (costs ·.1 |>.2.2.2.2) hl)).2⟩
/-- **At the largest counts of queries and moves**, with k = r = g = 1,024 and Spread at 2^-255, the terms of Sure beside ML-KEM are at most 1/8;
and a set flag is a loss. -/
theorem sure_range {code red γ} (h : Sure code red) (hW : ∀ d, (W d).Fit) (s : Spread γ) (g : γ ≤ 1 / 2 ^ 255) {A : Prog (Cmd XQ) Ans Unit}
    (b1 : A.Budget Cmd.isXof (2 ^ 252)) (b2 : A.Budget Cmd.isCall (2 ^ 59)) (b3 : A.Budget Cmd.isMake 1024) (b4 : A.Budget Cmd.isKeyRun 1024)
    (b5 : A.Budget Cmd.isKeygen 1024) :
    (((A.via (stepL (codeMachine code) W) (start _, [])).bind fun s => lost W (codeMachine code) s.2).run (lazy (MM.univ Y)) []).Pr (·.1) ≤
      21 / 20 * advKem 1024 1024 (red W A (2 ^ 59) 1024 1024 1024) + 1 / 2 ^ 3 ∧
    ∀ s, s.1.flag = true → lost W (codeMachine code) s = .ret true := by
  refine ⟨?_, fun s f => if_pos f⟩
  have := (h W A _ _ _ _ _ γ hW s (Nat.le_refl _) (Nat.le_refl _) b1 b2 b3 b4 b5).1
  generalize Dist.Pr .. = x at this ⊢
  generalize advKem .. = a at this ⊢
  simp only [tieLoss, delta] at this; grind
/-- **Sure fails for echo**, if Spread holds at 2^-128, unless its adversary breaks ML-KEM: each play that is lost gives an advantage of 9/10 with 2^19 calls. -/
theorem echo_breaks {red γ l} (h : Sure echo red) (hW : ∀ d, (W d).Fit) (s : Spread γ) (g : γ ≤ 1 / 2 ^ 128) (hl : l.length ≤ 768) (e : Ends W d l true) :
    let D := red W (play (keys d (List.range (W d).N) ++ l)) 1024 1024 1024 1024
    9 / 10 ≤ advKem 1024 1024 D ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) D (2 ^ 19) := by
  have n : (keys d (List.range (W d).N)).length = 2 * (W d).N := by
    have := keys_cost (fun _ => 1) 1 1 (fun _ => rfl) (fun _ _ => rfl) d (List.range (W d).N)
    simpa [List.map_const', List.sum_replicate_nat] using this
  have m : (keys d (List.range (W d).N) ++ l).length ≤ 1024 := by have := (hW d).2.2.2.1; rw [List.length_append, n]; omega
  refine ⟨?_, (h W _ 1024 1024 1024 1024 1024 γ hW s (by decide) (by decide) (short_budget (costs · |>.1) m) (short_budget (costs · |>.2.1) m)
    (short_budget (costs · |>.2.2.1) m) (short_budget (costs · |>.2.2.2.1) m) (short_budget (costs · |>.2.2.2.2) m)).2⟩
  have := sure_play h hW s g m
  rw [e.2, ind_true] at this
  grind
end Threshold.Moulin.Unsound

/-- info: 'Threshold.Moulin.Unsound.twoKeys_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.twoKeys_ends
/-- info: 'Threshold.Moulin.Unsound.twoShares_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.twoShares_ends
/-- info: 'Threshold.Moulin.Unsound.noOrigin_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.noOrigin_ends
/-- info: 'Threshold.Moulin.Unsound.unreported_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.unreported_ends
/-- info: 'Threshold.Moulin.Unsound.otherKey_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.otherKey_ends
/-- info: 'Threshold.Moulin.Unsound.splitSession_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.splitSession_ends
/-- info: 'Threshold.Moulin.Unsound.const_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.const_ends
/-- info: 'Threshold.Moulin.Unsound.const_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.const_cases
/-- info: 'Threshold.Moulin.Unsound.bumped_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.bumped_cases
/-- info: 'Threshold.Moulin.Unsound.twice_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.twice_ends
/-- info: 'Threshold.Moulin.Unsound.sure_play' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.sure_play
/-- info: 'Threshold.Moulin.Unsound.sureOn_play' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.sureOn_play
/-- info: 'Threshold.Moulin.Unsound.sure_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.sure_range
/-- info: 'Threshold.Moulin.Unsound.echo_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.echo_breaks
/-- info: 'Threshold.Moulin.Unsound.spread_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.spread_iff
/-- info: 'Threshold.Moulin.Unsound.sure_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.sure_calls
