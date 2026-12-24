import HostLayer.NonUnitDiskGames
import LedgerRules.GameCriterion
/-! Privacy: on plays with no stolen disk the coalition's view of a cached design is its view of the diskless design. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.HostCore
open List LedgerRules.Criterion LedgerRules.Criterion.TwoOrders
section
variable {W : Type} [DecidableEq W] {c : Core W} {Y : Cached c} {E : Env W} {priv : Bool} {Inv : (Acct → c.PK) → Y.D → Prop}
theorem no_theft' : ∀ (ms : List (Move c)) {w}, run E (World.start c) ms.reverse = some w → noDisk w.ev = true → ∀ m ∈ ms, theft m = false
  | [], _, _, _ => nofun
  | m :: ms, w, r, o => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨u, ru, s⟩ := bind_some r
    obtain ⟨e, _, a, _, t⟩ := step_said s
    rw [a] at o; obtain ⟨o1, o⟩ := Bool.and_eq_true_iff.1 o
    refine forall_mem_cons.2 ⟨?_, no_theft' ms ru o⟩
    cases m with
    | reveal x => cases x <;> first | rfl | (cases e <;> cases t; cases o1)
    | _ => rfl
theorem no_theft {ms : List (Move c)} {w} (r : run E (World.start c) ms = some w) (o : noDisk w.ev.reverse = true) : ∀ m ∈ ms, theft m = false :=
  fun m q => no_theft' ms.reverse (by rwa [reverse_reverse]) (by unfold noDisk at *; rwa [all_reverse] at o) m (mem_reverse.2 q)
theorem re_facts (m : Move Y.core) : (reM m).input = m.input ∧ (reM m).disk = m.disk ∧ theft (reM m) = theft m := by
  cases m with
  | reveal x => cases x <;> exact ⟨rfl, rfl, rfl⟩
  | _ => exact ⟨by krfl, rfl, rfl⟩
theorem re_onto (m : Move c) : ∃ n : Move Y.core, reM n = m := by
  cases m <;> first
    | exact ⟨.plan .., rfl⟩ | exact ⟨.part .., rfl⟩ | exact ⟨.join _ _ _ _, rfl⟩ | exact ⟨.press .., rfl⟩ | exact ⟨.pressX .., rfl⟩ | exact ⟨.prove .., rfl⟩
    | exact ⟨.job .., rfl⟩ | exact ⟨.send .., rfl⟩ | exact ⟨.agg .., rfl⟩ | exact ⟨.ask .., rfl⟩ | exact ⟨.serve .., rfl⟩ | exact ⟨.answer .., rfl⟩
    | exact ⟨.mine .., rfl⟩ | exact ⟨.forge .., rfl⟩ | exact ⟨.offer .., rfl⟩ | exact ⟨.deliver .., rfl⟩ | exact ⟨.credit .., rfl⟩ | exact ⟨.reveal _, rfl⟩ | exact ⟨.nop, rfl⟩
theorem re_ontoL : ∀ ms : List (Move c), ∃ ns : List (Move Y.core), ns.map reM = ms
  | [] => ⟨[], rfl⟩
  | m :: r => let ⟨n, a⟩ := re_onto (Y := Y) m; let ⟨ns, b⟩ := re_ontoL r; ⟨n :: ns, by rw [map_cons, a, b]⟩
theorem adm_put (L : Y.Law priv Inv) {w X} (h : Ok priv Inv E w) (m) :
    (step E (put w X) (reM m)).isSome = (step E w m).isSome ∧ (reM m).formed E (put w X) = m.formed E w := by
  have a : (step E (put w X) (reM m)).isSome = (step E w m).isSome := by
    cases t : theft m
    · exact (step_sim L h m fun _ => t).isSome
    · cases m with
      | reveal x => cases x <;> cases t
                    exact OR.isSome (R := fun _ _ => True) (OR.ite rfl fun _ => .some trivial)
      | _ => cases t
  refine ⟨a, ?_⟩
  cases m <;> first | exact a | rfl | (simp only [reM, Move.formed, put_len]; try rfl)
/-- Equal views, for any moves with no theft: requests, coins and hostile inputs fix all that the coalition sees, as in the diskless core -/
theorem view_eq (L : Y.Law priv Inv) (ms) (t : ∀ m ∈ ms, theft m = false) :
    OR (fun v v' => Ok priv Inv E v ∧ v' = put v v.view) (run E (World.start Y.core) ms) (run E (World.start c) (ms.map reM)) :=
  (run_simV L ms Ok.start (fun _ => t) []).imp fun _ _ _ _ ⟨o, _, q, g⟩ => ⟨o, by rw [q, g t rfl]⟩
end
abbrev Fam.des {D : Design} (F : Fam D) : Design := fun W _ o => (F W o).core
def Fam.Sym {D : Design} (F : Fam D) : Prop := ∀ lt, StrictTotal lt → ∃ priv Inv, (F Term (symOps lt)).Law priv Inv
variable {D : Design} {F : Fam D} {accts roles}
structure Pair (p : Play F.des accts roles) (u : Play D accts roles) : Prop where
  lt : u.lt = p.lt
  x : u.x = p.x
  act : u.act = p.act
  good : ∀ mde P, u.good mde P = p.good mde P
  seen : ∀ k l, u.seen k l = p.seen k l
  view : u.w.view = p.w.view
  ev : u.w.ev = p.w.ev
  fair : ∀ mde, fair mde u.w = fair mde p.w
  adm : ∀ m, ∃ n, n.input = m.input ∧ n.formed (symEnv accts roles u.lt) u.w = m.formed (symEnv accts roles p.lt) p.w ∧
    (step (symEnv accts roles u.lt) u.w n).isSome = (step (symEnv accts roles p.lt) p.w m).isSome
theorem pair_mk {lt ord ms w priv Inv} (L : (F Term (symOps lt)).Law priv Inv) (o : Ok priv Inv (symEnv accts roles lt) w) (a b) :
    Pair (F := F) (accts := accts) (roles := roles) ⟨lt, ord, ms, w, a⟩ ⟨lt, ord, ms.map reM, put w w.view, b⟩ :=
  ⟨rfl, rfl, by simp only [Play.act, map_map, Function.comp_def, (re_facts _).2.1]; rfl, fun _ _ => by
      have : Play.named (D := D) ⟨lt, ord, ms.map reM, put w w.view, b⟩ = Play.named (D := F.des) ⟨lt, ord, ms, w, a⟩ :=
        congrArg (_ && ·) (all_map.trans (congrArg ms.all (funext fun m => by cases m <;> rfl)))
      simp only [Play.good, fair_put, this]; rfl,
    fun _ _ => by simp only [Play.seen, map_map, Function.comp_def, (re_facts _).1]; rfl, rfl, rfl, fair_put,
    fun m => ⟨reM m, (re_facts m).1, (adm_put L o m).2, (adm_put L o m).1⟩⟩
theorem down (S : F.Sym) (p : Play F.des accts roles) (n : noDisk p.x = true) : ∃ u, Pair p u := by
  obtain ⟨lt, ord, ms, w, a⟩ := p; obtain ⟨_, _, L⟩ := S lt ord
  obtain ⟨_, b, o, rfl⟩ := (view_eq L ms (no_theft a n)).left a
  exact ⟨_, pair_mk L o a b⟩
theorem up (S : F.Sym) (u : Play D accts roles) (n : noDisk u.x = true) : ∃ p : Play F.des accts roles, Pair p u := by
  obtain ⟨lt, ord, ms, w, b⟩ := u; obtain ⟨_, _, L⟩ := S lt ord
  obtain ⟨ns, rfl⟩ := re_ontoL (Y := F Term (symOps lt)) ms
  have r := view_eq (E := symEnv accts roles lt) L ns fun m q => (re_facts m).2.2 ▸ no_theft b n _ (mem_map_of_mem q)
  generalize a : run _ _ ns = z at r; rw [b] at r
  cases r with | some g => obtain ⟨o, rfl⟩ := g; exact ⟨_, pair_mk L o a b⟩
theorem cls {D : Design} {p : Play D accts roles} {mde P} (g : p.good mde P = true) : P p.x = true := (Bool.and_eq_true_iff.1 g).2
variable (S : F.Sym) {mde} {P : List Ev → Bool} (nd : ∀ x, P x = true → noDisk x = true) {L : Leak}
include S
theorem oblivious_tr (h : Oblivious D) : Oblivious F.des := fun accts roles p q g a s e => by
  have nq : noDisk q.x = true := by
    have k : ∀ x : List Ev, noDisk (x.map Ev.req) = noDisk x := fun x => by
      unfold noDisk; rw [all_map]; congr 1; funext e; cases e <;> rfl
    rw [← k, ← show p.x.map Ev.req = q.x.map Ev.req from congrArg Prod.fst a, k]; exact cls g
  obtain ⟨u, x⟩ := down S p (cls g); obtain ⟨v, y⟩ := down S q nq
  have := h accts roles u v (x.good .. ▸ g) (by rw [x.act, y.act, a]) (by rw [x.seen, y.seen, s]) (by rwa [x.seen, y.seen, x.lt, y.lt])
  rwa [x.x, y.x, x.view, y.view] at this
include nd
theorem privOn_tr (h : PrivOn D mde P L) : PrivOn F.des mde P L := fun accts roles p q gp gq l => by
  obtain ⟨u, x⟩ := down S p (nd _ (cls gp)); obtain ⟨v, y⟩ := down S q (nd _ (cls gq))
  have k := h accts roles u v (x.good .. ▸ gp) (y.good .. ▸ gq) (by rwa [x.x, y.x])
  refine ⟨fun e => ?_, fun m0 m1 a b d e => ?_⟩
  · obtain ⟨r, a, b, d, e⟩ := k.1 (by rwa [x.seen, y.seen, x.lt, y.lt])
    obtain ⟨t, z⟩ := up S r (nd _ (cls b))
    exact ⟨t, by rw [← z.act, a, y.act], z.good .. ▸ b, by rwa [← x.x, ← z.x], by rwa [x.seen, z.seen, x.lt, z.lt] at e⟩
  · obtain ⟨n0, i0, f0, s0⟩ := x.adm m0; obtain ⟨n1, i1, f1, s1⟩ := y.adm m1
    rw [← s0, ← s1]
    exact k.2 n0 n1 (by rwa [i0, i1]) (f0 ▸ b) (f1 ▸ d) (by rw [i0, i1, x.seen, y.seen]; rwa [x.lt, y.lt])
theorem fr_iff {p q : Play F.des accts roles} {u v} (x : Pair p u) (y : Pair q v) {d} : Fr mde P L p q d ↔ Fr mde P L u v d := by
  constructor
  · rintro ⟨r, a, b, l, e, s⟩; obtain ⟨t, z⟩ := down S r (nd _ (cls b))
    exact ⟨t, by rw [z.act, a, y.act], z.good .. ▸ b, by rwa [y.x, z.x], by rwa [x.seen, z.seen, x.lt, z.lt], by rwa [z.seen]⟩
  · rintro ⟨r, a, b, l, e, s⟩; obtain ⟨t, z⟩ := up S r (nd _ (cls b))
    exact ⟨t, by rw [← z.act, a, y.act], z.good .. ▸ b, by rwa [← y.x, ← z.x], by rwa [x.seen, z.seen, x.lt, z.lt] at e, by rwa [← z.seen]⟩
theorem count_tr (h : Count D mde P L) : Count F.des mde P L := fun accts roles p q gp gq l e => by
  obtain ⟨u, x⟩ := down S p (nd _ (cls gp)); obtain ⟨v, y⟩ := down S q (nd _ (cls gq))
  obtain ⟨f, a, b⟩ := h accts roles u v (x.good .. ▸ gp) (y.good .. ▸ gq) (by rwa [x.x, y.x]) (by rwa [x.seen, y.seen, x.lt, y.lt])
  exact ⟨f, fun d g => (fr_iff S nd x y).2 (a d ((fr_iff S nd x x).1 g)), fun d e g k => b d e ((fr_iff S nd x x).1 g) ((fr_iff S nd x x).1 k)⟩
theorem extract_tr (h : Extract D mde P L) : Extract F.des mde P L := fun accts roles p q a b gp gq jb ea eb l e => by
  obtain ⟨u, x⟩ := down S p (nd _ (cls gp)); obtain ⟨v, y⟩ := down S q (nd _ (cls gq))
  obtain ⟨r, i, g, j, k⟩ := h accts roles u v a b (x.good .. ▸ gp) (y.good .. ▸ gq) (by rwa [x.x, y.x]) (x.ev ▸ ea) (y.ev ▸ eb) (by rwa [x.x, y.x]) (by rwa [x.seen, y.seen, x.lt, y.lt])
  obtain ⟨t, z⟩ := up S r (nd _ (cls g))
  exact ⟨t, by rw [← z.act, i, y.act], z.good .. ▸ g, by rwa [x.seen, z.seen, x.lt, z.lt] at j, by rwa [z.fair, x.x, z.x, x.seen, z.seen, x.lt, z.lt] at k⟩
theorem rerun_tr (h : Rerun D mde P) : Rerun F.des mde P := h.imp fun rd h => ⟨h.1, fun accts roles p lt g t e => by
  obtain ⟨u, x⟩ := down S p (nd _ (cls g))
  obtain ⟨r, a, b, c, d, i, j⟩ := h.2 accts roles u lt (x.good .. ▸ g) t (by rwa [x.seen, x.lt])
  obtain ⟨v, z⟩ := up S r (nd _ (cls d))
  exact ⟨v, z.lt ▸ a, by rw [← z.act, b, x.act], by rw [← z.x, c, x.x], z.good .. ▸ d, by rwa [x.seen, z.seen] at i, by rwa [← z.view, ← x.view]⟩⟩
omit S nd
theorem plain_nd {al : Ev → Bool} (a : ∀ p d, al (.reveal (.disk p d)) = false) {x} (h : plain al x = true) : noDisk x = true :=
  all_eq_true.2 fun e m => by
    have := all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 e m
    split; exact (a _ _).symm.trans this ▸ rfl; rfl
/-- the design with any lawful cache: Oblivious and the four privacy notions -/
theorem four_tr {D : Design} {G : Fam D} (S : G.Sym) (ad) (ob : Oblivious D) (h : LInd D ad ∧ NotePriv D ad ∧ NotePrivOOB D ad ∧ SpendUnlink D ad) :
    Oblivious G.des ∧ LInd G.des ad ∧ NotePriv G.des ad ∧ NotePrivOOB G.des ad ∧ SpendUnlink G.des ad :=
  have an := @Bool.and_eq_true_iff
  ⟨oblivious_tr S ob, privOn_tr S (fun _ g => plain_nd (fun _ _ => rfl) (an.1 g).2) h.1,
    privOn_tr S (fun _ g => plain_nd (fun _ _ => rfl) (an.1 g).2) h.2.1, privOn_tr S (fun _ g => plain_nd (fun _ _ => rfl) (an.1 g).2) h.2.2.1,
    privOn_tr S (fun _ g => plain_nd (fun _ _ => rfl) (an.1 (an.1 g).2).2) h.2.2.2⟩
theorem notions_tr {D : Design} {G : Fam D} (S : G.Sym) {lax} (ob : Oblivious D) (h : Notions D lax) : Notions G.des lax := (four_tr S _ ob h).2
/-- the eight privacy clauses of EqualLaws -/
def PrivClauses (D : Design) (mde : Mode) (d : AllowedLeakage.Decl) : Prop := Oblivious D ∧ PrivOn D mde (admBase d) (leakBaseD d) ∧ PrivOn D mde admPlus (leakBasePlus d) ∧
  Extract D mde (admBase d) (leakBaseD d) ∧ Extract D mde admPlus (leakBasePlus d) ∧ Rerun D mde admPlus ∧ Count D mde (admBase d) (leakBaseD d) ∧ Count D mde admPlus (leakBasePlus d)
theorem privClauses_tr {D : Design} {G : Fam D} (S : G.Sym) {mde d} : PrivClauses D mde d → PrivClauses G.des mde d := fun ⟨a, b, c, e, f, g, h, i⟩ =>
  have p (x) (u : admPlus x = true) : noDisk x = true := all_eq_true.2 fun e m => by
    have := all_eq_true.1 (Bool.and_eq_true_iff.1 u).2 e m; split; exact this; rfl
  have t (x) (u : admBase d x = true) := p x (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 u).1).1
  ⟨oblivious_tr S a, privOn_tr S t b, privOn_tr S p c, extract_tr S t e, extract_tr S p f, rerun_tr S p g, count_tr S t h, count_tr S p i⟩
theorem Fam.Law.sym {D : Design} {X : Fam D} {priv} (L : X.Law priv) : X.Sym := fun lt _ => ⟨priv, L Term (symOps lt)⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.notions_tr
#print axioms LedgerRules.HostCore.privClauses_tr
#print axioms LedgerRules.HostCore.four_tr
#print axioms LedgerRules.HostCore.privOn_tr
#print axioms LedgerRules.HostCore.count_tr
#print axioms LedgerRules.HostCore.oblivious_tr
