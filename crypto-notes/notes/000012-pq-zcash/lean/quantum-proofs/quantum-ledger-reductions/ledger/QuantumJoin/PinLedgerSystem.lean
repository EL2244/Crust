import QuantumJoin.SixRoundWallet
import QuantumJoin.HistoryChain
import QuantumJoin.JoinedStatements
/-! The ledger with pins as one system: the six-round wallet proof at the base set's sizes, any circuits, any block proof with (RB). -/
open Finset hiding dens
open Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option autoImplicit false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1024
noncomputable section
namespace LedgerJoin
open QuantumRewinding QueryEngine BindingLedger BindingLedger.Par BindingLedger.RealWidths FlatLedger.PaymentProof
/-- Two slots that show the rest of Dbl or Dev, if any; openings named, no account. -/
theorem Out.names_tidy {Wd : Type} {P : BindingLedger.Par Wd} (O : Out P) :
    ∃ sl, Out.Names { O with slots := sl } ∧ ∀ y ∈ sl, y.2.2.1 ∈ O.named ∧ y.2.2.2 = none := by
  by_cases h : ∃ sl, sl.length ≤ 2 ∧ Out.EvB { O with slots := sl }
  · obtain ⟨_, -, k, i, o, _, x, -, n, c, h | ⟨k', i', _, x', -, h⟩⟩ := h
    · exact ⟨[(k, i, o, none)], ⟨one_le_two, fun _ => ⟨k, i, o, none, x, List.mem_cons_self, n, c, .inl h⟩⟩, by simpa using n⟩
    · exact ⟨[(k, i, o, none), (k', i', o, none)], ⟨le_rfl, fun _ => ⟨k, i, o, none, x, List.mem_cons_self, n, c,
        .inr ⟨k', i', none, x', List.mem_cons_of_mem _ List.mem_cons_self, h⟩⟩⟩, by simpa using n⟩
  · exact ⟨[], ⟨Nat.zero_le _, fun c => absurd c h⟩, nofun⟩
namespace PinRoute
/-- Bit strings of bounded length. -/
def Sb (m n : ℕ) : Type := Up (12000 + 16 * m + n)
instance {m n} : Fintype (Sb m n) := @Fintype.ofFinite _ (List.finite_length_le _ _).to_subtype
instance {m n} : Nonempty (Sb m n) := ⟨⟨[], Nat.zero_le _⟩⟩
irreducible_def put {m n} (s : Str) : Sb m n := if h : s.length ≤ 12000 + 16 * m + n then ⟨_, h⟩ else ⟨[], Nat.zero_le _⟩
theorem put_val {m n s} (h : s.length ≤ 12000 + 16 * m) : (put (m := m) (n := n) s).1 = s := by
  rw [put_def]; exact congrArg Subtype.val (dif_pos (h.trans (Nat.le_add_right _ _)))
abbrev Mx := Fin 16 → G
/-- The fixed data. Under each matrix a: parsers of transactions and ports, the statement as the circuit's tables take it,
the witness in the rows, and the secrets in the bits of the word. -/
structure System {m : ℕ} (D : Free m) (Ty Tb Bl Fo Lk : Type) (n k : ℕ) where
  ht : Bl → ℕ
  fo : Bl → Fo
  f0 : Fo
  ty : Fo → Ty
  form : ∀ a, Fo → (D.par a).Form
  ports : ∀ a, Sb m n → (D.par a).Ports
  table : ∀ a, (D.par a).Stmt → (D.par a).Ports → Tb
  read : ∀ a, Ty → Rows6 → (D.par a).Wit
  secrets : ∀ a, Ty → (Fin k → Fin 7 → Fin 16 → F2) → (D.par a).Omega
  d : ℕ
  T : Types6 Ty Tb (Sb m n) (BitVec 512) Lk k
/-- The reader of the first messages of earlier proofs: it sees the cells of block proofs and looks up a place at most Γ times. -/
structure Past {X Pl : Type} [Fintype X] [LinearOrder X] (pl : X → Pl) (Y Bl Oth Ms V : Type) [DecidableEq Y] (Γ : ℕ) where
  rd : List Bl → (Oth → V) → Tr Pl X Y (List Ms)
  few : ∀ l g D π, (rd l g).count (lk pl D) π ≤ Γ
structure Entry (N : ℕ) (Bl Lk : Type) where
  bl : Bl
  a : Fin N
  ds : Fin 6 → BitVec 512
  lk : ℕ → Lk
/-- What the run outputs: entries, history digests, and under each matrix the game's accounts, log and openings. -/
structure Output {m : ℕ} (D : Free m) (N : ℕ) (Bl Lk Y : Type) where
  es : List (Entry N Bl Lk)
  zs : ℕ → Y
  game : ∀ a, Out (D.par a)
abbrev Point (N : ℕ) (Y Fo Lk Oth : Type) := Pnt (Fin N × Y × Fo) (BitVec 512) Lk Oth 5
/-- History with first messages, transaction, matrix. -/
abbrev Lab (N : ℕ) (Bl Fo Ms : Type) := Option (Hist (Bl × Ms) N × Fo) × Mx
variable {W X Y Pl Ty Tb Bl Fo Lk Oth Ex : Type} {m n k N Γ : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y]
  [DecidableEq Y] [Nonempty Y] [Fintype Ty] [Fintype Bl] [Fintype Fo] [Fintype Lk] [Fintype Oth] [Fintype Ex] [Nonempty Ex]
  [DecidableEq (Point N Y Fo Lk Oth)] {pl : X → Pl}
namespace System
variable {D : Free m} (S : System D Ty Tb Bl Fo Lk n k)
variable (Ex) in
/-- A cell also holds a matrix. -/
abbrev Cell := Vl GF k (S.T.Rest (Mx × Ex))
def mx (v : S.Cell Ex) : Mx := v.2.2.2.2.1
/-- Correct circuits: on a well-formed transaction, rows that meet the constraints hold a witness, whose secrets are the word. -/
def Circuits : Prop := ∀ a fo (x : (D.par a).Stmt) q y, x.f = S.form a fo → (∃ t, Mined.Ok ⟨t, x.f⟩) → x.R.length = (D.par a).ix x.f.l →
  (S.T.R (S.ty fo)).par.Rel (S.table a x q) y →
    Rel x q (S.read a (S.ty fo) y) ∧ (S.read a (S.ty fo) y).omega = S.secrets a (S.ty fo) (S.T.wordBits (S.ty fo) y)
def item (a : Mx) (x : Bl × Sb m n) : (D.par a).Item := (⟨S.ht x.1, S.form a (S.fo x.1)⟩, S.ports a x.2)
def Fits (a : Mx) (x : Hist (Bl × Sb m n) N × Fo) : Prop := (∀ b ∈ x.1.1, S.ht b.1 < (S.form a x.2).l) ∧ ∃ t, Mined.Ok ⟨t, S.form a x.2⟩
def parts (z : Lab N Bl Fo (Sb m n)) : List (Bl × Sb m n) × Fo × Prop :=
  (z.1.filter fun x => S.Fits z.2 x).elim ([], S.f0, False) fun x => (x.1.1, x.2, True)
def lab (a : Mx) (x : List (Bl × Sb m n) × Fo × Prop) (s : Sb m n) : (D.par a).Label :=
  ⟨onto (chain (x.1.map (S.item a))) (S.form a x.2.1), S.ports a s, x.1.map (S.item a), x.2.2⟩
def record (o : Output D N Bl Lk Y) (e : Entry N Bl Lk) : Form (Fin N × Y × Fo) (BitVec 512) Lk 5 := ⟨(e.a, o.zs e.a, S.fo e.bl), e.ds, e.lk, 6⟩
end System
variable (W Oth Ex) in
/-- A run against the system: the cell z0 of the matrix, the readers, the program with its flags, the parser of its output,
and a block proof Pf. -/
structure Attack {D : Free m} (S : System D Ty Tb Bl Fo Lk n k) (C : ZidChain pl Y Bl N) (z0 : Oth) (Γ Γ' : ℕ) (β β' : Bg) where
  past : Past pl Y Bl Oth (Sb m n) (S.Cell Ex) Γ
  𝒯 : Two W X Y (Point N Y Fo Lk Oth) (S.Cell Ex)
  f : 𝒯.Fl β.d
  out : W → Output D N Bl Lk Y
  bd : Point N Y Fo Lk Oth → B2 W X Y (Point N Y Fo Lk Oth) (S.Cell Ex) → Body (Sb m n) (Fin 65536) 10
  Pf : Seal 𝒯 pl Γ' β'
namespace Attack
variable {D : Free m} {S : System D Ty Tb Bl Fo Lk n k} {C : ZidChain pl Y Bl N} {z0 : Oth} {Γ' : ℕ} {β β' : Bg}
  (A : Attack W Oth Ex S C z0 Γ Γ' β β')
def brk (z : Lab N Bl Fo (Sb m n)) (s : Sb m n) (y : Rows6) : Sb m n × Sb m n :=
  (TapeTheorems.search (fun s : Sb m n => cutTo 456 (win 512 0 (D.H s.1))) (((S.read z.2 (S.ty (S.parts z).2.1) y).calls
    (S.lab z.2 (S.parts z) s).x.f ++ (S.lab z.2 (S.parts z) s).calls).map fun c => put (enc D.pid c))).getD (s, s)
def sys : Compiled W pl Y (Fin N × Y × Fo) Oth (S.T.wallet (Mx × Ex)) (Lab N Bl Fo (Sb m n)) N (1 + Γ) 9 where
  h s := win 512 0 (D.H s.1)
  hd s := cutTo S.d (win 512 0 (D.H s.1))
  hw s := cutTo 456 (win 512 0 (D.H s.1))
  ty z := S.ty (S.parts z).2.1
  inst z s := S.table z.2 (S.lab z.2 (S.parts z) s).x (S.ports z.2 s)
  R := ⟨fun x g => (C.walk x.1 x.2.1).bind fun o => o.elim (.ret (none, S.mx (g z0))) fun l =>
      (A.past.rd l g).bind fun ms => .ret (fit (l.zip ms) x.2.2, S.mx (g z0)), fun x g D π =>
    (Tr.count_bind _ _ _ _).trans_le (add_le_add ((C.walk_count _ π _ _).trans (by split_ifs <;> omega)) (by
      cases (C.walk x.1 x.2.1).eval (lk pl D)
      exacts [Nat.zero_le _, (Tr.count_bind _ _ _ _).trans_le (A.past.few _ _ _ _)])), (none, 0)⟩
  fs w := (A.out w).es.map (S.record (A.out w))
  bd := A.bd
  O := S.T.read (Mx × Ex) (fun z => S.ty (S.parts z).2.1) (fun u => {Ω | Val (S.lab u.2.2.2 (S.parts u.2.2) u.2.1)
    (S.secrets u.2.2.2 (S.ty (S.parts u.2.2).2.1) (S.T.unpack (S.ty (S.parts u.2.2).2.1) Ω))}) fun u _ => brk (S := S) u.2.2 u.2.1
theorem rows (c : S.Circuits) (z s y) (h : (S.lab z.2 (S.parts z) s).Sound) (r : A.sys.data.Rel z s y) :
    Rel (S.lab z.2 (S.parts z) s).x (S.ports z.2 s) (S.read z.2 (S.ty (S.parts z).2.1) y) ∧ (S.read z.2 (S.ty (S.parts z).2.1) y).omega =
      S.secrets z.2 (S.ty (S.parts z).2.1) (S.T.wordBits (S.ty (S.parts z).2.1) y) := by
  obtain ⟨_, r, rfl⟩ := r
  refine c _ _ _ _ _ rfl ?_ (by simp [System.lab, onto]) r
  have : (S.parts z).2.2 := h.ty
  show ∃ t, Mined.Ok ⟨t, S.form z.2 (S.parts z).2.1⟩
  unfold System.parts at this ⊢
  rcases e : z.1.filter fun x => S.Fits z.2 x with _ | x <;> rw [e] at this
  exacts [this.elim, (of_decide_eq_true (Option.filter_eq_some_iff.1 e).2).2]
def led (c : S.Circuits) : LedH A.sys.data D where
  mx z := z.2
  ty z := (S.parts z).2.2
  x z := onto (chain ((S.parts z).1.map (S.item z.2))) (S.form z.2 (S.parts z).2.1)
  Z z := (S.parts z).1.map (S.item z.2)
  q z := S.ports z.2
  wit z _ := S.read z.2 (S.ty (S.parts z).2.1)
  rows z s y h r := (A.rows c z s y h r).1
  str := .subtype _
  put := put
  put_str _ := put_val
  dg := .refl _
  d := S.d
  h _ := rfl
  hd _ := rfl
  hw _ := rfl
/-- The entries with the first messages that the reader gives. -/
def firsts (b : B2 W X Y (Point N Y Fo Lk Oth) (S.Cell Ex)) : List (Bl × Sb m n) :=
  (A.out b.1.1).es.map fun e => (e.bl, (A.bd ((S.T.wallet (Mx × Ex)).point Oth (S.record (A.out b.1.1) e) 0) b).msg 0)
def out0 (a : Mx) (w : W) : Out (D.par a) := { (A.out w).game a with ch := (A.out w).es.map fun e => ⟨S.ht e.bl, S.form a (S.fo e.bl)⟩ }
/-- The output with two named slots. -/
def named (a : Mx) (w : W) : Out (D.par a) := { A.out0 a w with slots := (A.out0 a w).names_tidy.choose }
/-- The validator's own tests, with (Tr) and the tests of Approve. -/
structure Native (w : W) (g : Point N Y Fo Lk Oth → S.Cell Ex) : Prop where
  listed : (S.T.wallet (Mx × Ex)).Listed N ((A.out w).es.map (S.record (A.out w))) g
  zid : C.Logged (A.Pf.log w) ((A.out w).es.map (·.bl)) (A.out w).zs
  anchor : ∀ e ∈ (A.out w).es, e.a ≤ (A.out w).es.length ∧ ∀ (j : ℕ) e', (A.out w).es[j]? = some e' →
    (j < e.a ↔ S.ht e'.bl < (S.form (S.mx (g (.inr z0))) (S.fo e.bl)).l)
  valid : Valid (A.out0 (S.mx (g (.inr z0))) w).len (A.out0 (S.mx (g (.inr z0))) w).ch
  tr : Tr (A.out0 (S.mx (g (.inr z0))) w).ch
  approved : ∀ z ∈ (A.out0 (S.mx (g (.inr z0))) w).lg, z.2.Ok
  fits : ∀ o ∈ (A.out0 (S.mx (g (.inr z0))) w).named, o.Fits
/-- The label that the chain and the reader's first messages give. -/
def mine (b : B2 W X Y (Point N Y Fo Lk Oth) (S.Cell Ex)) (e : Entry N Bl Lk) : Lab N Bl Fo (Sb m n) :=
  (fit ((A.firsts b).take e.a) (S.fo e.bl), S.mx (b.2 (.inr z0)))
/-- What a block proof shows: every entry has a body that passes Check and Tie, and the two readers agree. -/
def Bodies (b : B2 W X Y (Point N Y Fo Lk Oth) (S.Cell Ex)) : Prop := (∀ e ∈ (A.out b.1.1).es,
  A.sys.Checks (A.mine b e) (S.record (A.out b.1.1) e) b ∧ (A.past.rd (((A.out b.1.1).es.map (·.bl)).take e.a) fun o => b.2 (.inr o)).eval
    (lk pl b.1.2) = ((A.firsts b).take e.a).map (·.2)) ∧ ∀ x ∈ (A.firsts b).map (S.item (S.mx (b.2 (.inr z0)))), Tie x.1.f x.2
def block : Seal A.𝒯 pl Γ' β' := { A.Pf with acc := fun w g => A.Native w g ∧ A.Pf.acc w g, good := A.Bodies }
theorem block_ok {ϵ} (o : A.Pf.Ok ϵ) (h : ∀ b, A.Native b.1.1 b.2 → A.Pf.Pi b → A.Bodies b) : A.block.Ok ϵ :=
  ⟨o.ϵ0, o.steps, o.bud, o.shown, o.ne, o.zero, o.sub, o.dens, o.len, o.tr, fun b a c n => h b a.1 ⟨a.2, c, o.RB b a.2 c n⟩⟩
variable {A} {b : B2 W X Y (Point N Y Fo Lk Oth) (S.Cell Ex)} (p : A.block.Pi b)
include p
theorem occurs {e} (h : e ∈ (A.out b.1.1).es) : A.sys.data.occ ((S.T.wallet (Mx × Ex)).point Oth (S.record (A.out b.1.1) e) 0,
    (A.bd ((S.T.wallet (Mx × Ex)).point Oth (S.record (A.out b.1.1) e) 0) b).msg 0, A.mine b e) b := by
  refine Compiled.occurs (S := A.sys) p.1.1.listed (List.mem_map_of_mem h) ((Tr.eval_bind _ _ _).trans ?_) (p.2.2.1 e h).1
  have := ZidChain.walk_log (by simpa using p.1.1.listed.len) p.1.1.zid p.2.1 e.a (by rw [List.length_map]; exact (p.1.1.anchor e h).1)
  refine (congrArg (fun o => Tr.eval _ (Option.elim o _ _)) this).trans ((Tr.eval_bind _ _ _).trans ?_)
  rw [(p.2.2.1 e h).2, show (A.out b.1.1).es.map (·.bl) = (A.firsts b).map (·.1) by simp [firsts], ← List.map_take, List.zip_map', Tr.eval]
  simp [mine, System.record]
theorem label {e} (h : e ∈ (A.out b.1.1).es) (s) : S.lab _ (S.parts (A.mine b e)) s = ((A.named _ b.1.1).view
    ((A.firsts b).map (S.item (S.mx (b.2 (.inr z0)))))).label (S.item _ (e.bl, s)) := by
  have c : ((A.firsts b).take e.a).map (S.item (S.mx (b.2 (.inr z0)))) =
      upto ((A.firsts b).map (S.item _)) (S.form (S.mx (b.2 (.inr z0))) (S.fo e.bl)).l := by
    have := (p.1.1.anchor e h).2
    simp only [firsts, upto, List.map_take, List.map_map]
    generalize (A.out b.1.1).es = l at this
    generalize e.a.1 = a at this
    induction l generalizing a with
    | nil => simp
    | cons x l ih =>
      have t := this 0 x rfl
      rcases a with _ | a
      · refine (List.filter_eq_nil_iff.2 fun y hy => ?_).symm
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hz
        exact fun c => absurd ((this j z hj).2 (of_decide_eq_true c)) (Nat.not_lt_zero j)
      · rw [List.map_cons, List.take_succ_cons, List.filter_cons_of_pos (by exact decide_eq_true (t.1 a.succ_pos)),
          ih a fun j e' hj => Nat.succ_lt_succ_iff.symm.trans (this (j + 1) e' hj)]
  rw [System.parts, mine, fit, dif_pos ((List.length_take_le _ _).trans e.a.2.le), Option.filter_some_pos (by
    exact decide_eq_true ⟨fun x hx => (mem_upto.1 (c ▸ List.mem_map_of_mem (f := S.item _) hx)).2,
      _, p.1.1.valid.each _ (List.mem_map_of_mem h)⟩), Option.elim, System.lab, c, chain_upto]; rfl
omit p
variable (A)
/-- The clauses on Π are theorems. -/
def run : Run (𝒯 := fun _ : Unit => A.𝒯) (fun _ => A.block) fun _ => D.par where
  z0 := .inr z0
  μ := S.mx
  out _ := A.named
  pos _ w j := (A.out w).es[j]?.elim (.inr z0) fun e => (S.T.wallet (Mx × Ex)).point Oth (S.record (A.out w) e) 0
  items _ b := (A.firsts b).map (S.item _)
  chain _ b _ := by simp [chain, firsts, System.item, named, out0]
  clean _ b p :=
    have e : chain ((A.firsts b).map (S.item (S.mx (b.2 (.inr z0))))) = (A.out0 _ b.1.1).ch := by simp [chain, firsts, System.item, out0]
    ⟨(congrArg (Valid _) e).mpr p.1.1.valid, (congrArg Par.Tr e).mpr p.1.1.tr, p.2.2.2, p.1.1.approved, p.1.1.fits⟩
omit [Fintype Bl] [Fintype Fo] [Fintype Oth] [DecidableEq (Point N Y Fo Lk Oth)] in
theorem uniform (E : Mx → Prop) : share (fun v : S.Cell Ex => E (S.mx v)) = share E := by
  have u : ∀ {A : Type} [Fintype A] [Nonempty A] (E : A → Prop), share E = (TapeTheorems.Law.uniform A).P E := fun E => by
    rw [P_uniform, BindingLedger.share]
  have : Nonempty Lk := ⟨S.T.lk0⟩
  rw [u, u]
  exact (P_snd (α := Fin k → GF) fun x : S.T.Rest (Mx × Ex) => E x.2.2.2.1).trans ((P_snd (α := S.T.fam.Draws) fun x : _ × Lk × Mx × Ex => E x.2.2.1).trans
    ((P_snd fun x : Lk × Mx × Ex => E x.2.1).trans ((P_snd fun x : Mx × Ex => E x.1).trans (P_fst E))))
theorem mat {v b} (h : A.sys.data.occ v b) : v.2.2.2 = S.mx (b.2 (.inr z0)) := by
  obtain ⟨⟨⟨⟨f, l, -⟩, -⟩, -⟩, e⟩ := h
  rw [← e, ← l.2.2.1]
  refine (congrArg Prod.snd (Tr.eval_bind _ (C.walk f.st.1 f.st.2.1) _)).trans ?_
  cases (C.walk _ _).eval _
  exacts [rfl, congrArg Prod.snd (Tr.eval_bind _ _ _)]
end Attack
/-- Thresholds τ_i, weights γ_i, round error e and the parameters Φ of Fill, for grinding bits b_i; the read has error η = 0.031. -/
structure Thresholds (b : ℕ → ℕ) (τ γ : ℕ → ℝ) (e cb : ℝ) (Φ : FPar) : Prop where
  pos : ∀ i ≤ 5, 0 < τ i
  weight : ∀ i ≤ 5, 1 + eps6 i / τ i + (if i = 0 then 1 else 0) ≤ γ i
  err : ∀ i ≤ 5, γ i * (τ i * (1 / 2 ^ b i)) ≤ e
  max : ∀ i ≤ 5, γ i ≤ cb
  fill : FillPar Φ.ν Φ.ζ Φ.N Φ.N' Φ.J Φ.n Φ.C
  total : 1 + ∑ i ∈ range 6, γ (min i 5) ≤ Φ.ν
  places : 65536 ≤ Φ.N
  opened : 128 ≤ Φ.N'
/-- The parameters of Amp for n labels. -/
structure Amp (Φ : FPar) (P : EP) (n : ℕ) (y : ℝ) : Prop where
  hyp : P.Hyp
  same : P.ν = Φ.ν
  margin : 0 < 1 - P.e2 - (0.031 + Φ.ζ)
  tries : 1 ≤ P.C
  δ1 : P.δ < 1
  hy : (n : ℝ) ≤ y
  a1 : (4 * P.m ^ 2 - 1) / (3 * y) ≤ 1 / 4
namespace Attack
variable {D : Free m} {S : System D Ty Tb Bl Fo Lk n k} {C : ZidChain pl Y Bl N} {z0 : Oth} {Γ' : ℕ} {β β' : Bg}
  (A : Attack W Oth Ex S C z0 Γ Γ' β β') (ψ : AddChar GF ℂ) (τ γ : ℕ → ℝ) (e cb : ℝ) (Φ : FPar)
abbrev use := A.sys.use A.f ψ τ True
variable (β Γ) in
def num (n' : ℕ) (Cd Ch Cf Xc Xb : ℝ) (P : EP) : QueryEngine.Num :=
  ⟨β, 1 + Γ, 6, n', 128, 10, e, cb, 0.031, 0, Cd, Ch, Cf, Xc, Xb, 0, fun i => γ (min i 5), Φ, P⟩
/-- The second use of the engine, for charges. -/
abbrev charge (c : S.Circuits) (s : Bool) := A.run.charge (ν := num Γ β γ 0 0 Φ N 0 0 0 0 0 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  (U := fun _ => A.use ψ τ) (fun _ => (A.led c).led) s ()
variable {A ψ τ γ e cb Φ} (c : S.Circuits) (B : Compiled.Bud N A.f) (hψ : ψ ≠ 1) (t : Thresholds S.T.bits τ γ e cb Φ)
theorem all {Cd Ch Cf Xc P} : A.run.All (ν := num Γ β γ e cb Φ N Cd Ch Cf Xc 0 P) (fun _ => A.use ψ τ) fun _ => (A.led c).led :=
  ⟨fun _ => ⟨fun z Ω => S.secrets z.2 (S.ty (S.parts z).2.1) (S.T.unpack (S.ty (S.parts z).2.1) Ω), fun u y h r =>
    (congrArg _ (S.T.unpack_Om _ y)).trans (A.rows c _ _ y h r).2.symm, fun _ _ => mem_filter.trans (and_iff_right (mem_univ _)),
    fun _ _ _ => rfl⟩, fun _ b p j u hu => by
    obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans hu)
    obtain ⟨x, he, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans h)
    exact ⟨_, occurs p (List.mem_of_getElem? he), congrArg (Option.elim · _ _) he,
      congrArg (Sigma.mk _) (label p (List.mem_of_getElem? he) _)⟩⟩
include B hψ t
theorem use_ok : (A.use ψ τ).Ok e cb 0.031 (fun i => γ (min i 5)) Φ 6 N 128 10 :=
  A.sys.use_ok (S.T.errors _) B t.pos (by simpa using t.weight) (fun i hi => by rw [S.T.density]; exact t.err i hi) t.max
    (fun _ => ⟨hψ, by rw [cdF]; norm_num, S.T.ok_raw _ 0, S.T.sy _ A.sys rfl, by rw [cdF]; norm_num⟩) (fun c => absurd trivial c)
    (by norm_num) t.fill (by simpa using t.total) (by exact_mod_cast t.places) (by exact_mod_cast t.opened)
theorem cm1 (Z i) : 1 + (A.use ψ τ).M.eps Z i / (A.use ψ τ).τ Z i ≤ γ (min i 5) :=
  le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right (S.T.errors (Mx × Ex) _ _ (min_le_right i 5)) (t.pos _ (min_le_right i 5)).le))
    (le_trans (le_add_of_nonneg_right (by split_ifs <;> norm_num)) (t.weight _ (min_le_right i 5)))
theorem charge_fit (s) : (A.charge ψ τ γ Φ c s).inst.P.Fit Φ (fun i => γ (min i 5)) 6 128 :=
  ⟨t.fill, le_trans (add_le_add (by simp [QueryEngine.Charge.inst, Std.once]) le_rfl) t.total, (use_ok B hψ t).fit.N, t.opened⟩
theorem charge_ok (s) : (A.charge ψ τ γ Φ c s).inst.Ok (fun i => γ (min i 5)) Φ 6 2 128 10 0.031 :=
  have o := use_ok B hψ t
  have k := Run.charge_count (R := A.run) (s := s) (ν := num Γ β γ 0 0 Φ N 0 0 0 0 0 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
    (U := fun _ => A.use ψ τ) (L := fun _ => (A.led c).led) (fun _ _ _ => A.mat)
    (fun _ a w => (A.out0 a w).names_tidy.choose_spec.1.1) ()
  ⟨o.hyp.charge fun b => by convert k b, o.std.once_ok o.hyp o.cm0 (cm1 B hψ t), charge_fit c B hψ t s,
    A.𝒯.comp.φ_norm, (by norm_num : (0 : ℝ) ≤ 0.031), fun _ v => absurd rfl v⟩
/-- The games of both uses are collapsing games for H and its truncation to d bits, and the finders are programs. -/
theorem programs [NeZero N] (s) {P P' : EP} {y y'} (a : Amp Φ P N y) (a' : Amp Φ P' 2 y') :
    let I := (A.use ψ τ).inst
    let I' := (A.charge ψ τ γ Φ c s).inst
    (I.P.entryD (fun i => γ (min i 5)) 6 N).Valid (fun s : Sb m n => cutTo S.d (win 512 0 (D.H s.1))) ∧
    (I.P.entryH (fun i => γ (min i 5)) 6 N).Valid (fun s : Sb m n => win 512 0 (D.H s.1)) ∧
    ((grid Φ.J 10 ((I.P.eng Φ I.φ).game (I.amp Φ P N))).Valid (fun s : Sb m n => win 512 0 (D.H s.1)) ∧
      ∀ x : ℂ, ((I.P.eng Φ I.φ).find (I.amp Φ P N)).wt x ≤ ‖x‖ ^ 2) ∧
    (grid Φ.J 10 ((I'.P.eng Φ I'.φ).game (I'.amp Φ P' (2 : ℕ)))).Valid (fun s : Sb m n => win 512 0 (D.H s.1)) ∧
      ∀ x : ℂ, ((I'.P.eng Φ I'.φ).find (I'.amp Φ P' (2 : ℕ))).wt x ≤ ‖x‖ ^ 2 :=
  have o := (use_ok B hψ t).inst
  have o' := charge_ok c B hψ t s
  ⟨o.entry_valid.1, o.entry_valid.2, (o.after fun x => (o.starts (NeZero.pos N) (by norm_num) a.hyp a.same x).1).imp_left grid_valid,
    (o'.after fun x => (o'.starts two_pos (by norm_num) a'.hyp a'.same x).1).imp_left grid_valid⟩
variable [NeZero N] {ϵ : ℝ} (blk : A.block.Ok ϵ) {P P' : EP} {y y' Cd Ch Cf Xc Cf' Xc' : ℝ} (a : Amp Φ P N y)
  (entry : AdvIn (fun _ : Unit => 1) (fun _ => (A.use ψ τ).inst) (fun i => γ (min i 5)) 6 N Cd Ch)
  (games : AdvRun (fun _ : Unit => 1) (fun _ => (A.use ψ τ).inst) Φ 10 (fun _ => (A.use ψ τ).inst.amp Φ P N) Cf Xc)
include c blk a entry games
theorem first : A.𝒯.Pr (fun w g => (A.Native w g ∧ A.Pf.acc w g) ∧ (A.named (S.mx (g (.inr z0))) w).EvA) ≤ kap β' Γ' (Fintype.card Y) ϵ + 1 / 2 ^ 63 +
    ((num Γ β γ e cb Φ N Cd Ch Cf Xc 0 P).Psi (Fintype.card Y) + (num Γ β γ e cb Φ N Cd Ch Cf Xc 0 P).ph y / (1 - P.δ) ^ 2) +
    (A.run.colω (fun _ => 1) + A.run.col254 fun _ => 1) := by
  have := JoinResults.supply_bound_first (R := A.run) (ν := num Γ β γ e cb Φ N Cd Ch Cf Xc 0 P) (U := fun _ => A.use ψ τ) (L := fun _ => A.led c)
    (fun _ => zero_le_one) (by simp) (fun _ => blk) uniform ⟨fun _ => use_ok B hψ t, NeZero.pos N, (by norm_num : 0 < 6), a.hyp, a.same,
      a.margin, a.tries, rfl, entry, games⟩ (all c) rfl ⟨a.δ1, a.hy, a.a1⟩
  rwa [Fintype.sum_unique, one_mul] at this
theorem second (s : Bool) (a' : Amp Φ P' 2 y') (e1 : 1.03 * P.e1 ≤ P'.e1) (games' : AdvRun (fun _ : Unit => 1)
    (fun _ => (A.charge ψ τ γ Φ c s).inst) Φ 10 (fun _ => (A.charge ψ τ γ Φ c s).inst.amp Φ P' (2 : ℕ)) Cf' Xc') :
    A.𝒯.Pr (fun w g => (A.Native w g ∧ A.Pf.acc w g) ∧ (A.named (S.mx (g (.inr z0))) w).Three) ≤ kap β' Γ' (Fintype.card Y) ϵ + 1 / 2 ^ 63 +
    ((num Γ β γ e cb Φ N Cd Ch Cf Xc 0 P).Psi (Fintype.card Y) + (num Γ β γ e cb Φ N Cd Ch Cf Xc 0 P).ph y / (1 - P.δ) ^ 2) +
    (A.run.colω (fun _ => 1) + A.run.col254 fun _ => 1) + (num Γ β γ e cb Φ 2 0 0 Cf' Xc' (1 / 2 ^ 63) P').ph y' / (1 - P'.δ) ^ 2 := by
  have := JoinResults.supply_bound_second (s := s) (R := A.run) (ν := num Γ β γ e cb Φ N Cd Ch Cf Xc 0 P) (U := fun _ => A.use ψ τ)
    (L := fun _ => A.led c) (ν' := num Γ β γ e cb Φ 2 0 0 Cf' Xc' (1 / 2 ^ 63) P') (fun _ => zero_le_one) (by simp) (fun _ => blk) uniform
    ⟨fun _ => use_ok B hψ t, NeZero.pos N, (by norm_num : 0 < 6), a.hyp, a.same, a.margin, a.tries, rfl, entry, games⟩ (all c) rfl
    ⟨a.δ1, a.hy, a.a1⟩ ⟨rfl, (use_ok B hψ t).cm0, fun _ => cm1 B hψ t, (by norm_num : (0 : ℝ) ≤ 0.031), fun _ => charge_fit c B hψ t s,
      ⟨rfl, rfl, rfl⟩, e1, (by norm_num : 0 < 6), a'.hyp, a'.same, a'.margin, a'.tries, games'⟩ (fun _ _ _ => A.mat)
    (fun _ a w => (A.out0 a w).names_tidy.choose_spec.1) rfl ⟨a'.δ1, a'.hy, a'.a1⟩
  rwa [Fintype.sum_unique, one_mul] at this
end Attack
end PinRoute
end LedgerJoin
