import LedgerRules.LiveLight
import LedgerRules.ClosedInstance
/-! Two call lists: core tags (BLAKE3) and the history's file hash. No claw is assumed. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
theorem Run.short {vs s} (r : Run o P Hs vs s) : vs.length < 2 ^ P.dH := by
  cases r with
  | nil => exact Nat.two_pow_pos _
  | snoc _ f => simpa using f.1
/-- only checks that pass, and files of chains that can exist, are listed -/
def trim (N : Slot o P Hs) : Slot o P Hs :=
  { N with
    chkC := fun a b c d => if P.ok (Hs.chk (val o) a b c d) then N.chkC a b c d else []
    fileC := fun vs => if vs.length < 2 ^ P.dH then N.fileC vs else []
    once := fun r nc f z => (N.once r nc (by rwa [if_pos r.short] at f) z).imp fun R mk b n sn ps rows a1 a2 a3 a4 a5 a6 a7 a8 a9 h =>
      R mk b n sn ps rows a1 a2 a3 a4 a5 a6 a7 a8 (by rwa [if_pos h.2] at a9) h }
/-- checks and files call outside the core's tags, inside dom -/
structure Two (S : SC o P Hs) (dom : Safe.Call W → Prop) : Prop where
  tgs : S.core.Tg
  chk : ∀ a b c d, ∀ x ∈ S.chkC a b c d, ¬ ledgerTag x.1 ∧ dom x
  file : ∀ vs, ∀ x ∈ S.fileC vs, ¬ ledgerTag x.1 ∧ dom x
/-- the history's part of a call list -/
def hist2 (l : List (Safe.Call W)) : List (Safe.Call W) := l.filter (¬ ledgerTag ·.1)
variable {N : Slot o P Hs} {dom : Safe.Call W → Prop}
variable (N dom) in
/-- a call list as a function of the slot's lists -/
structure Splits (f : SC o P Hs → List (Safe.Call W)) : Prop where
  tg : Tg (f N.sc.core)
  dm : ∀ x ∈ hist2 (f N.sc), dom x
  sp : ∀ D2 nc2, hist2 (f N.sc) ⊆ D2 → f (N.split D2 nc2).sc ⊆ f N.sc.core
theorem Splits.same {f} (h : Tg (f N.sc.core)) (e : f N.sc = f N.sc.core := by rfl)
    (e' : ∀ D2 nc2, f (N.split D2 nc2).sc = f N.sc.core := by exact fun _ _ => rfl) : Splits N dom f :=
  ⟨h, fun x m => absurd (h x (e ▸ (mem_filter.1 m).1)) (by simpa using (mem_filter.1 m).2), fun _ _ _ => e' _ _ ▸ Subset.refl _⟩
theorem Splits.flat {α} {l : List α} {f : α → SC o P Hs → List (Safe.Call W)} (h : ∀ a, Splits N dom (f a)) :
    Splits N dom fun S => l.flatMap (f · S) :=
  ⟨Tg_flat fun a => (h a).tg, fun x m => let ⟨q, r⟩ := mem_filter.1 m; let ⟨a, _, q⟩ := mem_flatMap.1 q; (h a).dm x (mem_filter.2 ⟨q, r⟩),
   fun D2 nc2 k _ m => let ⟨a, ma, q⟩ := mem_flatMap.1 m; mem_flatMap.2 ⟨a, ma, (h a).sp D2 nc2 (fun _ u =>
     k (mem_filter.2 ⟨mem_flatMap.2 ⟨a, ma, (mem_filter.1 u).1⟩, (mem_filter.1 u).2⟩)) q⟩⟩
theorem Splits.app {f g} (a : Splits N dom f) (b : Splits N dom g) : Splits N dom fun S => f S ++ g S :=
  ⟨Tg_app.2 ⟨a.tg, b.tg⟩, fun x m => (mem_append.1 (filter_append .. ▸ m)).elim (a.dm x) (b.dm x), fun D2 nc2 k =>
    have k := append_subset.1 (filter_append .. ▸ k : hist2 _ ++ hist2 _ ⊆ D2)
    fun _ m => mem_append.2 ((mem_append.1 m).imp (a.sp D2 nc2 k.1 ·) (b.sp D2 nc2 k.2 ·))⟩
theorem Splits.slot {f} (h : ∀ x ∈ f N.sc, ¬ ledgerTag x.1 ∧ dom x) (e : f N.sc.core = [])
    (e' : ∀ D2 nc2, f N.sc ⊆ D2 → f (N.split D2 nc2).sc = []) : Splits N dom f :=
  ⟨e ▸ Tg_nil, fun x m => (h x (mem_filter.1 m).1).2,
   fun D2 nc2 k => e' D2 nc2 (fun x m => k (mem_filter.2 ⟨m, decide_eq_true (h x m).1⟩)) ▸ nil_subset _⟩
theorem mC_tg (b : Hd W) : Tg (mC o b) := (Tg_app.1 (hdC_tg b)).1
theorem openC_tg (k m) : Tg (openC o k m) := by unfold openC cmC; tg
theorem planC_tg {S : SC o P Hs} (h : S.Tg) (p all f e fee) : Tg (planC o P S.nfC p all f e fee) := by
  unfold planC ChainCircuits.itemC ChainCircuits.noteC; tg
  all_goals exact h.nf _ _
theorem heldC_tg {S : SC o P Hs} (h : S.Tg) (k m x) : Tg (heldC S k m x) := Tg_app.2 ⟨openC_tg _ _, Tg_flat fun _ => h.nf _ _⟩
theorem versC_tg {S : SC o P Hs} (h : S.Tg) (ks nk q ck p a sig fee n) : Tg (versC S ks nk q ck p a sig fee n) :=
  Tg_app.2 ⟨Tg_app.2 ⟨Tg_app.2 ⟨Tg_app.2 ⟨hdC_tg _, planC_tg h _ _ _ _ _⟩, Tg_map⟩, Tg_flat fun _ => heldC_tg h _ _ _⟩,
    Tg_flat fun | .own _ _ => witC_tg h _ | .via .. => Tg_nil⟩
theorem testC_tg {S : SC o P Hs} (h : S.core.Tg) (vs k m q x) : Tg (testC S.core vs k m q x) :=
  Tg_app.2 ⟨Tg_app.2 ⟨Tg_app.2 ⟨Tg_app.2 ⟨openC_tg _ _, Tg_map⟩, h.nf _ _⟩, h.nf _ _⟩, Tg_nil⟩
theorem nReads_age {x A} {ps : Ps W} (h : ∀ p ∈ ps, p.1 = true → x - p.2.2.toNat ≤ A) :
    nReads false x ps ≤ (ps.filter (·.1)).length * A := by
  induction ps with
  | nil => simp [nReads]
  | cons p r ih =>
    have l := length_reads false p.2.2.toNat x
    have ih := ih fun q m => h q (.tail _ m)
    have := h p (.head _)
    cases q : p.1 <;> simp [nReads, q, Nat.add_mul] at ih l this ⊢ <;> omega
theorem Run.start {u vs} {s : Hist.S { Hs with start := u } W} (r : Run o P { Hs with start := u } vs s) : Run o P Hs vs s := by
  induction r with | nil => exact .nil | snoc _ f e ih => exact ih.snoc f e
/-- the law does not read the start-up test -/
def Law.start (l : Law o P Hs) (u : Bool) : Law o P { Hs with start := u } :=
  { l with
    once := fun r nc f z => (l.once (Run.start (u := u) r) nc f z).imp fun R mk c n sn ps rows a1 a2 a3 a4 a5 a6 =>
      R mk c n sn ps rows a1 a2 a3 a4 a5 (Run.start (u := u) a6)
    live := fun r => l.live (Run.start (u := u) r), build_ok := fun r => l.build_ok (Run.start (u := u) r)
    build_some := fun r => l.build_some (Run.start (u := u) r), undo := fun r => l.undo (Run.start (u := u) r), small := fun r => l.small (Run.start (u := u) r) }
/-- the history's calls in the proofs of a version: all the checks that pass -/
def versS (S : SC o P Hs) (nk : Nat → W) (p : Plan W) (a : Arch W (Hs.S W)) (sig : Rows W) (fee n : Nat) : List (Safe.Call W) :=
  (((prove o P Hs a nk p sig fee n).map (·.2)).getD []).flatMap fun | .own f w => slotC S (f, w) | _ => []
theorem vers_split {N : Slot o P Hs} {D2 nc2 ks nk q ck p a sig fee n} (h : versS N.sc nk p a sig fee n ⊆ D2) :
    versC (N.split D2 nc2).sc ks nk q ck p a sig fee n = versC N.sc.core ks nk q ck p a sig fee n := by
  refine congrArg (HAppend.hAppend _) (flatMap_congr fun s m => ?_)
  cases s
  · exact witC_split fun _ u => h (mem_flatMap.2 ⟨_, m, u⟩)
  · rfl
theorem versS_ok (hP : P.Ok) {S : SC o P Hs} {nk p a sig fee n c} (m : c ∈ versS S nk p a sig fee n) :
    ∃ hr x ps rs, P.ok (Hs.chk (val o) hr x ps rs) = true ∧ c ∈ S.chkC hr x ps rs := by
  obtain ⟨s, ms, m⟩ := mem_flatMap.1 m
  cases e : prove o P Hs a nk p sig fee n with
  | none => rw [e] at ms; cases ms
  | some y =>
    rw [e] at ms
    obtain ⟨an, ws, _, _, ok, _, e2⟩ := prove_inv o P Hs (k := y.1) (st := y.2) e
    obtain ⟨z, mz, rfl⟩ := mem_map.1 (e2 ▸ (show s ∈ y.2 from ms))
    obtain ⟨j, u, mu, rfl | rfl⟩ := (mem_tabOf o P).1 mz
    · exact slot_ok hP ((vOk_iff o P Hs box).1 (Bool.and_eq_true_iff.1 ok).2 j u mu) m
    · cases m
section
variable (t : Two N.sc dom)
include t
theorem Two.files (vs) : Splits N dom (·.fileC vs) := .slot (t.file vs) rfl fun _ _ h => if_pos h
theorem Two.chks (a b c d) : Splits N dom (·.chkC a b c d) := .slot (t.chk a b c d) rfl fun _ _ h => if_pos h
theorem Two.chain (ch) : Splits N dom (chainC · ch) :=
  ((Splits.same (f := fun _ => _) (Tg_app.2 ⟨ancsC_tg _, treesC_tg _⟩)).app (t.files _)).app
    (.same (f := fun _ => _) (Tg_flat fun _ => Tg_flat fun _ => hdC_tg _))
theorem Two.wit (y) : Splits N dom (witC · y) := by
  have g := witC_tg t.tgs y
  obtain ⟨_ | _ | _, _ | _ | _⟩ := y
  · exact (Splits.same (f := fun _ => _) (Tg_app.1 g).1).app (.app (.same (Tg_app.1 (Tg_app.1 g).2).1) (t.chks ..))
  all_goals exact .same g
theorem Two.held (k m x) : Splits N dom (heldC · k m x) := .same (heldC_tg t.tgs _ _ _)
theorem Two.vers (ks nk q ck p a sig fee n) : Splits N dom (versC · ks nk q ck p a sig fee n) := by
  refine .app (.app (.same (Tg_app.2 ⟨Tg_app.2 ⟨hdC_tg _, planC_tg t.tgs _ _ _ _ _⟩, Tg_map⟩)) (.flat fun _ => t.held ..)) (.flat fun s => ?_)
  cases s
  · exact t.wit _
  · exact .same Tg_nil
end
theorem test_split {D2 nc2 vs k m q x} (h : N.fileC (vs ++ [probe o Hs (k.mkk o P m) x]) ⊆ D2) :
    testC (N.split D2 nc2).sc vs k m q x = testC N.sc.core vs k m q x := congrArg (HAppend.hAppend _) (file_split (nc2 := nc2) h)
variable {Au : Auth} {a : Arch W (Hs.S W)} {D D2 : List (Safe.Call W)} (nc2 : NC o.H (zero o) D2) {spent : Note W → Prop}
  (c : ArchOk o P Hs a) (cx : Cx o P D) (H2 : GuardAnchor o P Hs D a.leaves a.views spent) (room : a.views.length + 1 < 2 ^ P.dH)
include c cx H2 room
/-- light Scan, two lists -/
theorem ArchOk.acceptL_sound2 {used k m q rows} (H : Guard Au (N.split D2 nc2) D a.leaves a.views spent used) (hN : 0 < P.maxN)
    (d0 : heldC N.sc k m (P.x a.views.length) ⊆ D) (d : testC N.sc.core a.views k m q (P.x a.views.length) ⊆ D)
    (d2 : N.fileC (a.views ++ [probe o Hs (k.mkk o P m) (P.x a.views.length)]) ⊆ D2)
    (d3 : N.chkC (Hs.root o a.st.hs) (.ofNat (P.x a.views.length)) (psOne o P (k.mkk o P m) (ChainCircuits.birth o P q)) rows ⊆ D2)
    (h : acceptL o P Hs a.st k m q rows = true) : accept o P Hs a k m = true :=
  c.acceptL_sound cx H H2 hN room d0 (test_split d2 ▸ d) ((show (N.split D2 nc2).chkC _ _ _ _ = [] from if_pos d3) ▸ nil_subset _) h
include nc2 in
/-- light prover, two lists -/
theorem ArchOk.prove_light_two_lists {n} (age : a.views.length ≤ Hs.exp (P.x n)) {ks nk x q ck p all f rg sig fee find hist y st}
    (b : Built o P Au ks nk x q ck p all f rg) (pk : ∀ y ∈ q.ins, y.2.pk = (ks y.1).pk o P)
    (e : proveOn o P Hs ⟨find, hist, ChainCircuits.liveL o Hs a.st (P.x n)⟩ a nk p sig fee n = some (y, st))
    (d : ∀ y ∈ q.ins, testC N.sc.core a.views (ks y.1) y.2 ((find (y.2.cm o)).getD []) (P.x n) ⊆ D ∧
      N.fileC (a.views ++ [probe o Hs ((ks y.1).mkk o P y.2) (P.x n)]) ⊆ D2)
    (d' : ∀ g w, .own g w ∈ st → witC N.sc.core (g, w) ⊆ D ∧ slotC N.sc (g, w) ⊆ D2) :
    ∀ y ∈ q.ins, (∃ l ∈ a.leaves.take n, y.2.cm o ∈ l) ∧ ¬ spent y.2 :=
  c.prove_light (N := N.split D2 nc2) cx H2 age room b pk e (fun y m => test_split (d y m).2 ▸ (d y m).1)
    fun g w m => witC_split (d' g w m).2 ▸ (d' g w m).1
end LedgerRules.ChainCircuits
