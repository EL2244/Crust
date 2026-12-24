import LedgerRules.FrameFromRows
/-! The recursive back end, joined: checked circuit descriptions and a finite derivation of satisfying assignments give the joined statement (joined). Left as premises: block rows (bk), the links (each child slot of a
    verifier is an object further down: soundness of the proof system and of the fold, termination). -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe
/-- an id: circuit description, frame and its advice, the steps read off an assignment -/
structure Kd where
  b : ByteArray
  cap : Nat
  g : Cfg
  p : Prog
  L : Lay
  read : (Nat → K) → List (Step W4)
  pub : Bool      -- its children are stamps (not so for sgt)
abbrev Ob := Kd × (Nat → K)
variable (Lg : Calls) (I : Inst) (P : LedgerRules.ChainCircuits.Par) (Hs : Hist) (Au : LedgerRules.ChainCircuits.Auth)
def Ob.Sat (x : Ob) : Prop := x.2 168 = 1#64 ∧ (∀ i < x.1.cap, BK Lg (blk x.2 i)) ∧ (glueC x.1.b).Sat x.2
def Ob.σ (x : Ob) (o i : Nat) : K := ev x.2 (x.1.L.var (o + i))
def Kd.F (k : Kd) : List Nat := k.p.port.map (·.2)
def steps (l : List Ob) : List (Step W4) := l.flatMap fun x => x.1.read x.2
def heads (l : List Ob) : List (Nat → K) := l.flatMap fun x => (0 :: x.1.g.ks).map x.σ
/-- digest, id, rank of each child slot -/
def ten : List K → List (List K)
  | _ :: _ :: _ :: _ :: a :: b :: c :: d :: e :: f :: r => [a, b, c, d, e, f] :: ten r
  | _ => []
def Link (x : Ob) (l : List Ob) : Prop := ∀ s ∈ ten ((x.1.F.map x.2).drop 4), ∃ y ∈ l, s = (d4 y.2 169).l ++ [y.2 173, y.2 174]
def Links : List Ob → Prop
  | [] => True
  | x :: l => (x.1.pub → Link x l) ∧ Links l
def Ob.App (x : Ob) : Prop := ∀ us, valid I.o P Hs Au us → (x.1.pub → ∀ o ∈ x.1.g.ks, decW (d4 (x.σ o) 6) ∈ us.map (·.root I.o)) →
  valid I.o P Hs Au (x.1.read x.2 ++ us) ∧ decW (d4 (x.σ 0) 300) ∈ (x.1.read x.2 ++ us).map (·.root I.o)
def Ob.Hit (x : Ob) : Prop := realC 0 (n64 (33 + 2 ^ 32 * 27)) (d4 (x.σ 0) 308) x.1.g.kt ⟨255, 0, 0, 0⟩ = (x.1.g.t0, x.1.g.t1)
variable {Lg I P Hs Au} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {x : Ob} (s : x.Sat Lg) (k : check x.1.g x.1.b x.1.cap x.1.p x.1.L = true)
include hL
section
include s k
theorem fr : d4 x.2 169 = kh (fV realC) 0 x.1.g.n (x.σ 0) x.1.g.ka ∧ (d4 (x.σ 0) 6 = d4 (x.σ 0) 300 ∨ x.Hit) ∧
    x.1.F.map x.2 = (d4 (x.σ 0) 300).l ++ x.1.g.ks.flatMap fun o => (d4 (x.σ o) 6).l ++ (kh (fV realC) 0 x.1.g.n (x.σ o) x.1.g.ka).l ++ [x.σ o 0, x.σ o 1] := by
  have ⟨a, _, _, _, _, b, _, c⟩ := frame_rows hL s.1 s.2.1 s.2.2 k
  rw [Ob.Hit, show x.σ 0 = fun i => ev x.2 (x.1.L.var i) from funext fun i => by rw [Ob.σ, Nat.zero_add]]; exact ⟨a, b, c⟩
variable {p : Prog} {L : Lay}
omit hL s k in
theorem node {g y rs} (b : x.1.pub) (r : x.1.read x.2 = [.n g rs y]) (o : y.ok I.o P g rs) (e : decW (d4 (x.σ 0) 300) :: x.1.g.ks.map (fun o => decW (d4 (x.σ o) 6)) = (Step.n g rs y).root I.o :: rs) : x.App I P Hs Au :=
  fun _ v h => r ▸ ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 ((List.cons.inj e).2 ▸ List.forall_mem_map.2 fun o m => List.contains_iff_mem.2 (h b o m)), o⟩, v⟩, (List.cons.inj e).1 ▸ .head _⟩
theorem mg_app (b : x.1.pub) (n : x.1.g.kids = 2) (c : (mgR P).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ (x.1.F.drop 14).take 4) p L = true)
    (r : x.1.read x.2 = [.n mg ((mgR P).port (val I.o) (wit L decW x.2)).tail (mgW P (wit L decW x.2))]) : x.App I P Hs Au := by
  have h := relC_sound hL I.real s.1 s.2.1 s.2.2 (mg_nat P) c
  obtain ⟨rs, e, o⟩ := mg_ok h
  rw [h.2.2, e] at r; rw [List.map_append, List.map_take, List.map_take, List.map_drop, (fr hL s k).2.2, Cfg.ks, n] at e
  exact node b r o (by rw [Cfg.ks, n]; exact e)
theorem mv_app {m} (b : x.1.pub) (n : x.1.g.kids = 1) (c : (mvR P (m + 1)).checkC I.cv x.1.b x.1.cap (x.1.F.take 8) p L = true)
    (r : x.1.read x.2 = [.n (mv (m + 1) true) ((mvR P (m + 1)).port (val I.o) (wit L decW x.2)).tail (mvW P (wit L decW x.2) (m + 1))]) : x.App I P Hs Au := by
  have h := relC_sound hL I.real s.1 s.2.1 s.2.2 (mv_nat P _) c
  obtain ⟨rs, e, o⟩ := mv_ok h
  rw [h.2.2, e] at r; rw [List.map_take, (fr hL s k).2.2, Cfg.ks, n] at e
  exact node b r o (by rw [Cfg.ks, n]; exact e)
theorem seal_app (b : x.1.pub) (n : x.1.g.kids = 1) (c : x.1.F.take 4 = (x.1.F.drop 4).take 4) (r : x.1.read x.2 = []) : x.App I P Hs Au := fun _ v h => by
  have e := congrArg (fun l => grp (l.map x.2)) c
  simp only [List.map_take, List.map_drop, (fr hL s k).2.2, Cfg.ks, n] at e
  exact r ▸ ⟨v, (show d4 (x.σ 0) 300 = d4 (x.σ 1000) 6 from (List.cons.inj e).1) ▸ h b 1000 (by rw [Cfg.ks, n]; exact .head _)⟩
/-- a leaf: the relation on the witness read off, the root at the frame, the verifiers on the limbs of its ports -/
theorem leaf {R : Rel Ck} (hN : R.Natural) {Gs j t gs} (c : R.checkCL I.cv Gs x.1.b x.1.cap j t p L gs = true) (f : (p.port.map (·.2)).take 4 = x.1.F.take 4) : let v := wit L decW x.2
    (∀ c ∈ R.cks (val I.o) v, c.2.ok = true) ∧ decW (d4 (x.σ 0) 300) = (if t then I.o.H DomainTagNumber.it [R.out (val I.o) v, zero I.o] else R.out (val I.o) v) ∧
    Mets realC Gs ((R.port (val I.o) v).flatMap fun y => (encW y).l) (gs.map fun g i => ev x.2 (g.2.var i)) := by
  obtain ⟨_, _, ⟨a, rfl, rfl⟩, e, m⟩ := leaf_rows hL I.real s.1 s.2.1 s.2.2 hN c
  rw [← List.take_append_drop 4 (p.port.map _), f, List.map_append, List.map_take, (fr hL s k).2.2] at e
  exact ⟨a, (List.cons.inj e).1, m⟩
theorem s_app (hA : Au.Nat) {Gs j gs} (c : (sR P Au).checkCL I.cv Gs x.1.b x.1.cap j true p L gs = true) (f : (p.port.map (·.2)).take 4 = x.1.F.take 4)
    (r : let i := Tr.sin.ofVars (.blank P Au) (wit L decW x.2); x.1.read x.2 = [.s i.1 i.2]) : x.App I P Hs Au := fun _ v _ =>
  have h := leaf hL s k (s_nat P hA) c f
  r ▸ ⟨Bool.and_eq_true_iff.2 ⟨Option.isSome_iff_exists.2 ⟨_, (R_s P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(SIn.shape_iff P Au _).2 (Tr.sin.unit_ofVars _ _), (live_ok P).1 h.1⟩))⟩, v⟩, h.2.1 ▸ .head _⟩
omit hL s k in
theorem mets {G : Stm} (g : G.port.length = 8) : ∀ (l : List (W4 × W4)) r σ, Mets realC (.replicate r G) ((pairs l).flatMap fun y => (encW y).l) σ → ∀ y ∈ l, ∃ t ∈ σ, G.Met realC ((encW y.1).l ++ (encW y.2).l) t
  | [], _, _, _ => nofun
  | _ :: _, 0, _, m | _ :: _, _ + 1, [], m => nomatch m
  | _ :: l, r + 1, t :: σ, ⟨m1, m2⟩ => by
    rw [g] at m1 m2; exact List.forall_mem_cons.2 ⟨⟨t, .head _, m1⟩, fun y u => (mets g l r σ m2 y u).imp fun _ q => ⟨.tail _ q.1, q.2⟩⟩
/-- each (key, message) that the S leaf reports passes G on variables read off the assignment (allTrue's premise) -/
theorem s_ver (hA : Au.Nat) {G r j gs} (g : G.port.length = 8) (c : (sR P Au).checkCL I.cv (.replicate r G) x.1.b x.1.cap j true p L gs = true) (f : (p.port.map (·.2)).take 4 = x.1.F.take 4) :
    ∀ y ∈ SIn.ports (val I.o) P Au (Tr.sin.ofVars (.blank P Au) (wit L decW x.2)), ∃ t ∈ gs.map fun g i => ev x.2 (g.2.var i), G.Met realC ((encW y.1).l ++ (encW y.2).l) t :=
  mets g _ _ _ (leaf hL s k (s_nat P hA) c f).2.2
/-- V with no child -/
theorem v_app (hH : HN P Hs) {j} (c : (vR P Hs).checkCL I.cv [] x.1.b x.1.cap j false p L [] = true) (f : (p.port.map (·.2)).take 4 = x.1.F.take 4)
    (r : let i := Tr.vin.ofVars (.blank P Hs) (wit L decW x.2); x.1.read x.2 = [.v i.1 i.2]) : x.App I P Hs Au := fun _ v _ =>
  have h := leaf hL s k (v_nat P hH) c f
  r ▸ ⟨Bool.and_eq_true_iff.2 ⟨Option.isSome_iff_exists.2 ⟨_, (R_v P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(VIn.shape_iff P Hs _).2 (Tr.vin.unit_ofVars _ _), (live_ok P).1 h.1⟩))⟩, v⟩, h.2.1 ▸ .head _⟩
end
variable {n : Nat} {ka : Dg} {hs : List (Nat → K)} (inj : ∀ a ∈ hs, ∀ b ∈ hs, kh (fV realC) 0 n a ka = kh (fV realC) 0 n b ka → d4 a 6 = d4 b 6)
variable (Lg I P Hs Au n ka) in
def Good (x : Ob) : Prop := x.Sat Lg ∧ check x.1.g x.1.b x.1.cap x.1.p x.1.L = true ∧ x.App I P Hs Au ∧ x.1.g.n = n ∧ x.1.g.ka = ka
omit hL in
theorem ten_mem {f g : Nat → Dg} {a b : Nat → K} {o} : ∀ l : List Nat, o ∈ l → (g o).l ++ [a o, b o] ∈ ten (l.flatMap fun o => (f o).l ++ (g o).l ++ [a o, b o])
  | _ :: _, .head _ => .head _
  | _ :: l, .tail _ m => .tail _ (ten_mem l m)
include s k in
theorem Link.kid {l o} (h : Link x l) (m : o ∈ x.1.g.ks) : ∃ y ∈ l, kh (fV realC) 0 x.1.g.n (x.σ o) x.1.g.ka = d4 y.2 169 := by
  rw [Link, (fr hL s k).2.2] at h
  obtain ⟨y, u, e⟩ := h _ (ten_mem _ m)
  simp only [D.l, List.cons_append, List.cons.injEq] at e
  exact ⟨y, u, D.ext e.1 e.2.1 e.2.2.1 e.2.2.2.1⟩
include inj in
theorem down : ∀ l, (∀ x ∈ l, Good Lg I P Hs Au n ka x ∧ ¬ x.Hit) → Links l → heads l ⊆ hs → valid I.o P Hs Au (steps l) ∧
    ∀ a ∈ hs, ∀ y ∈ l, kh (fV realC) 0 n a ka = d4 y.2 169 → decW (d4 a 6) ∈ (steps l).map (·.root I.o)
  | [], _, _, _ => ⟨rfl, fun _ _ _ => nofun⟩
  | x :: l, g, k, h => by
    have h := List.append_subset.1 h; have ih := down l (List.forall_mem_cons.1 g).2 k.2 h.2
    obtain ⟨⟨s, c, a, rfl, rfl⟩, t⟩ := g x (.head _)
    have f := fr hL s c
    have a := a _ ih.1 fun b o m => let ⟨y, u, e⟩ := (k.1 b).kid hL s c m; ih.2 _ (h.1 (.tail _ (List.mem_map_of_mem m))) y u e
    refine ⟨a.1, fun b m => List.forall_mem_cons.2 ⟨fun e => ?_, fun y u e => List.map_subset _ (List.subset_append_right ..) (ih.2 b m y u e)⟩⟩
    rw [inj b m _ (h.1 (.head _)) (e.trans f.1), f.2.1.resolve_right t]; exact a.2
variable (n ka) in
/-- two headers with other roots collide under keyed BLAKE3, or the trapdoor call is hit -/
def Lost (m : Nat → K) (l : List Ob) : Prop := (∃ a ∈ m :: heads l, ∃ b ∈ m :: heads l, kh (fV realC) 0 n a ka = kh (fV realC) 0 n b ka ∧ d4 a 6 ≠ d4 b 6) ∨ ∃ x ∈ l, x.Hit
variable {l : List Ob} {m : Nat → K} {y : Ob} (g : ∀ x ∈ l, Good Lg I P Hs Au n ka x) (lk : Links l) (u : y ∈ l) (e : kh (fV realC) 0 n m ka = d4 y.2 169)
include g lk u e
/-- m = the header words that the node hashes, y = the object under that digest: the steps read off l derive m's root (the premise of LedgerRules.RecursiveRows.whole_R) -/
theorem derived : Lost n ka m l ∨ valid I.o P Hs Au (steps l) ∧ decW (d4 m 6) ∈ (steps l).map (·.root I.o) := Classical.or_iff_not_imp_left.2 fun i =>
  have d := down hL (fun a p b q z => Classical.byContradiction fun w => i (.inl ⟨a, p, b, q, z, w⟩)) l (fun x m => ⟨g x m, fun h => i (.inr ⟨x, m, h⟩)⟩) lk (List.subset_cons_self ..)
  ⟨d.1, d.2 m (.head _) y u e⟩
/-- JOINED: Lost, or the finder breaks H on the node's calls and two steps, or every fact of the pack holds on the witnesses read off l. -/
theorem joined (hP : P.Ok) {c ls a} {p : Pack W4} (r : decW (d4 m 6) = I.o.H DomainTagNumber.it [(LedgerRules.RecursiveRows.parts I.o c ls).1, a]) (one : ∀ y ∈ p, y.2.2 = a) (b : (els I.o P p).map (·.1) ⊆ ls.flatten) : Lost n ka m l ∨
    OrBad I.o.H (zero I.o) ((DomainTagNumber.it, [(LedgerRules.RecursiveRows.parts I.o c ls).1, a]) :: (LedgerRules.RecursiveRows.parts I.o c ls).2 ++ (els I.o P p).flatMap (·.2)) (steps l) (·.calls I.o) (∀ f ∈ p.facts I.o P, Held I.o P Hs Au (steps l) f) :=
  (derived hL g lk u e).imp_right fun d => sound hP I.num d.1 one (r ▸ d.2) b
#print axioms joined
#print axioms mg_app
#print axioms mv_app
#print axioms seal_app
#print axioms s_app
#print axioms v_app
#print axioms s_ver
end CompiledCircuits.FrameRows
