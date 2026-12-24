import LedgerRules.Device
/-! The branch table: one record a branch, read by nodes, devices and readers. -/
namespace LedgerRules.ChainCircuits
inductive Signer | sc | spread | recSig | e deriving DecidableEq
structure Branch (W : Type) where
  par : Par
  au : Signer               -- the one authority file; e: either order
  (r tmax : Nat)            -- rows a cell; largest quorum
  (cc shares : Bool)        -- shares off: whole bundles only; shares on is refused
  memo : List (Vs W × Bool)
  pin : W                   -- the closer's image
  alg : Nat := 1            -- the leaf that Enrol makes (leafK at alg)
  d : Nat := 4              -- depth of key trees
  nst : Nat := 2            -- stamps a block
  cap : Nat := 1024         -- cells a stamp
  on : ∀ k, par.off k = false := by intro _; rfl  -- no check is switched off
structure Table (W : Type) where
  rows : List (Branch W)    -- in the order in which they take effect
  m : PS W
  cap : Nat
variable {W : Type} [DecidableEq W] (o : Ops W) (Hs : Hist) (T' : Table W) (KL : Nat → W → W × W) (sd : W) (R : Reads W)
def Branch.row (b : Branch W) : BrRow := ⟨b.par, b.r, b.cc, b.tmax⟩
/-- only a file that spreads a quorum meets t > r; the tower's hash-tree files read no cc -/
def Branch.ok (b : Branch W) : Bool := 0 < b.r && b.r ≤ b.tmax && (b.tmax ≤ b.r || b.au == .spread || b.au == .e) && b.tmax ≤ b.r * b.par.cells b.par.maxN &&
  (!b.cc || b.au == .e || b.au == .recSig) && !b.memo.isEmpty && (!b.shares && (b.memo.map (·.1.s.ver)).Nodup &&
  b.memo.all fun V => V.2 && V.1.s.ver < 128 && 0 < V.1.s.g && b.memo.all (·.1.s.t == V.1.s.t))
/-- numbers fit their fields on the screen -/
def Pg.fit : Pg W → Bool | .pg (.acct _ _ _ n) => n < 256 ^ 8 | .inf _ _ ns => ns.all (·.natAbs < 256 ^ 16) | _ => true
/-- at most four notes of value come back (change, fee note, two splits): a host that cuts change to dust strands four fees at most -/
def few (ps : List (Pg W)) : Bool := ps.countP (fun | .pg (.own v _) => v != 0 | _ => false) ≤ 4
/-- full cells, one entry (and one cc) a cell, no other tail -/
def Branch.shaped (b : Branch W) (h : Hd W) : Bool := h.n.toNat == b.par.C * h.As.length &&
  b.memo.any fun V => h.memo.head? == some (V.1.s.par o) && h.memo.length == 3 + (V.1.s.wide + b.cc.toNat) * h.As.length
/-- the dials that no branch moves (upP) -/
def Branch.base (b : Branch W) := let P := b.par; (P.pid, P.MAX, [P.lgE, P.L, P.lag, P.dI, P.dH])
namespace Table
def dev : List BrRow := T'.rows.map (·.row)
def tab : Tab W := ⟨T'.rows.map fun b => (b.par.branch, b.memo), T'.m, T'.cap⟩
/-- a version number names one format, in all rows; one leaf and depth, so one avk a view root; branch numbers from 2^32 are reserved -/
def ok : Bool := T'.rows.all (·.ok) && tabOk T'.dev && ((T'.rows.all fun a => T'.rows.all fun b => a.alg == b.alg && a.d == b.d && a.base == b.base && a.par.branch < 2 ^ 32 && a.alg < 256 &&
    0 < a.nst && a.par.cells a.par.maxN ≤ a.cap) && (T'.rows.map (·.pin)).Nodup && 0 < T'.cap && T'.cap ≤ 256 &&
  (DefaultFormat.all T'.tab).all fun V => (DefaultFormat.all T'.tab).all fun X =>
  V.s.ver != X.s.ver || V.isLeft == X.isLeft && (V.s.g, V.s.t, V.s.len) == (X.s.g, X.s.t, X.s.len))
/-- the release's test, beside ok: under every row the default builder can spend for every account; the index turns on the closers' grid -/
def live : Bool := T'.rows.all fun b => let P := b.par; !P.own && P.win != 0 && 3 ≤ P.C * (P.maxN / P.C) && b.d < 8 && (P.lag + 1) % min 16 P.E == 0 && b.tmax ≤ b.r * (P.maxN / P.C) &&
  b.memo.all (fun V => V.1.s.g ≤ 256 && V.1.s.ver != T'.m.ver && 3 + (V.1.s.wide + 1) * b.tmax ≤ 32768)
/-- a duty of each release (a seed-only device cannot test it): rows are only added, m stays, cap never falls -/
def Follows (T0 : Table W) : Prop := T0.rows <+: T'.rows ∧ T0.m = T'.m ∧ T0.cap ≤ T'.cap ∧ T'.ok = true ∧ T'.live = true
def at? (br : U) : Option (Branch W) := (T'.rows.find? (·.par.branch == br)).filter fun _ => T'.ok
/-- the device's entry points; occ: a row signer's own tests (cc, rows, date) -/
def enrol (br : U) (LZ lz a) := (T'.at? br).bind fun b => enrolK o b.par T'.tab (KL b.alg) b.d sd T'.dev LZ lz a
def shw (br : U) (c en j) := (T'.at? br).bind fun b => showK o b.par T'.tab b.d sd c en j
def shwM (br : U) (c en k) := (T'.at? br).bind fun b => (DefaultFormat.shwM o b.par T'.tab b.d sd c en k).map (·, banner o b.d sd c)
def press (occ : W → Card W → SReq W → Bool) (one sole ys gs c en ln own) (F : FReq W) (x) := (T'.at? F.q.hd.branch).bind fun b =>
  (pressK o T'.tab b.d sd R one sole T'.dev ys gs c en ln own F x).filter fun r =>
    (b.shares || F.whole) && (!(b.cc || b.au == .e) || occ sd c F.q) && (r.2.all (·.fit) && (b.shaped o F.q.hd && few r.2))
/-- signatures leave only on consent -/
def release (M : Means W) (occ one sole ys gs c en ln own F x) := ((T'.press o sd R occ one sole ys gs c en ln own F x).filter (consents M ·.2)).map (·.1.2)
/-- readers need no cc bit -/
def credit (P : Par) (ch ms a au vr) := DefaultFormat.credit o P Hs T'.tab ch ms a au vr
/-- restore tries the leaf of every row, so every card that enrol gave (DefaultFormat.wallet_has) -/
def wallet (P : Par) (ch ms a) := DefaultFormat.wallet o P Hs T'.tab ch ms a (T'.rows.map fun b => (KL b.alg, b.d)) sd
variable {o T' KL sd R}
theorem press_inv {occ one sole ys gs c en ln own F x r} (h : T'.press o sd R occ one sole ys gs c en ln own F x = some r) :
    T'.ok = true ∧ ∃ b ∈ T'.rows, b.par.branch = F.q.hd.branch ∧ pressK o T'.tab b.d sd R one sole T'.dev ys gs c en ln own F x = some r ∧
      F.whole = true ∧ ((b.cc || b.au == .e) = true → occ sd c F.q = true) ∧ ∀ p ∈ r.2, p.fit = true := by
  obtain ⟨b, a, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a, k⟩ := Option.filter_eq_some_iff.1 a; obtain ⟨h, g⟩ := Option.filter_eq_some_iff.1 h
  have m := List.mem_of_find?_eq_some a
  have z := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 k).1).1 b m
  simp only [Branch.ok, Bool.and_eq_true, Bool.not_eq_true'] at z
  simp only [z.2.1.1, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at g
  exact ⟨k, b, m, by simpa using List.find?_some a, h, g.1.1, fun e => by simpa only [e, Bool.not_true, Bool.false_or] using g.1.2, g.2.1⟩
theorem press_few {occ one sole ys gs c en ln own F x r} (h : T'.press o sd R occ one sole ys gs c en ln own F x = some r) : few r.2 = true :=
  let ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Option.filter_eq_some_iff.1 h).2).2).2).2
theorem dev_on : ∀ B ∈ T'.dev, ∀ k, B.par.off k = false := List.forall_mem_map.2 fun b _ => b.on
/-- no later row strands an enrolled account -/
theorem no_strand {br LZ lz Ro y later} (h : T'.enrol o KL sd br LZ lz (.inr Ro) = some y)
    (k : tabOk (T'.dev ++ later) = true) : ∀ B ∈ T'.dev ++ later, y.1.t.toNat ≤ B.tmax := by
  obtain ⟨b, a, h⟩ := Option.bind_eq_some_iff.1 h
  have m := List.mem_of_find?_eq_some (Option.filter_eq_some_iff.1 a).1
  obtain ⟨_, h⟩ := Option.ite_none_right_eq_some.1 h
  obtain ⟨_, h⟩ := Option.ite_none_right_eq_some.1 h; obtain ⟨g, h⟩ := Option.ite_none_right_eq_some.1 h; cases h
  have t := List.all_eq_true.1 g _ (.head _)
  simp only [b.on, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at t
  have f : ∀ (l : List BrRow) B, B ∈ l → l.foldr (min ·.tmax) (2 ^ b.d) ≤ B.tmax := fun l => by
    induction l with
    | nil => nofun
    | cons a _ ih => exact fun B q => (List.mem_cons.1 q).elim (· ▸ Nat.min_le_left ..) fun q => Nat.le_trans (Nat.min_le_right ..) (ih B q)
  have u := fun B q => Nat.le_trans t.1.1.1.2 (f _ B q)
  exact fun B q => (List.mem_append.1 q).elim (u B) fun q =>
    Nat.le_trans (u _ (List.mem_map_of_mem m)) ((List.pairwise_append.1 (of_decide_eq_true k)).2.2 _ (List.mem_map_of_mem m) B q).2
end Table
def Branch.takes (b : Branch W) (k : Blk W) : Bool := k.length ≤ b.nst && k.all fun p => (p.map (·.1.As.length)).sum ≤ b.cap
variable (b : Branch W4) (o : Ops W4) (L : Lim) (Lb : LaneB W4) (Ck : List W4 → List (W4 × W4) → Bytes → Bool)
def Branch.port (x : Bytes) : List W4 → Bytes → Bool := if b.cc then portB b.par o Ck x else (Ck · [])
/-- The node under a row: checkNode at its dials and port, and the row's two counts -/
def checkRow (s : St W4 (Hs.S W4) × Lb.S) (hd : (W4 × W4) × W4) (lb x : Bytes) :=
  (checkNode b.par o Hs L Lb (b.port o Ck x) s hd lb x).bind fun y => if b.takes y.2.1 then .ok y else .error (some Rej.size)
theorem checkRow_ok {s hd lb x y} : checkRow Hs b o L Lb Ck s hd lb x = .ok y ↔ checkNode b.par o Hs L Lb (b.port o Ck x) s hd lb x = .ok y ∧ b.takes y.2.1 = true := by
  unfold checkRow; cases checkNode b.par o Hs L Lb (b.port o Ck x) s hd lb x <;> simp [Except.bind]
  constructor
  · intro h; split at h <;> cases h; exact ⟨rfl, ‹_›⟩
  · rintro ⟨rfl, h⟩; simp [h]
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.Table.press_inv
#print axioms LedgerRules.ChainCircuits.Table.no_strand
