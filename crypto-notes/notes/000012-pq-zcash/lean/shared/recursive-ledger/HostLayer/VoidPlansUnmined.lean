import HostLayer.MinedBlockTheorems
import HostLayer.ChainMeaningLog
import LedgerRules.SafeDevice
import LedgerRules.ParamSchedule
/-! On the build: a mined body matches the request its device tested; a mined form keeps its till, expiry and branch; void plans cannot be mined. -/
variable [WalletNet.Prims]
namespace WalletNet
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.Safe List
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Safe.Fam o P Hs} {Sg D lv vs lv1 vs1 Z1 Z2 Z3 M M1 au ks} {z : WB W} {q : SReq W}
/-- z, a body with true facts on a witnessed chain above Z1, has the txid of a request q that passed the device's test -/
theorem ledger (c : Cx o P D) (H : F.Ok Sg D lv vs (Z1 ++ Z2 ++ z :: Z3) M) (H1 : F.Ok Sg D lv1 vs1 Z1 M1) (dv : Dev o (F.at' z.t) D au q ks)
    (mq : mC o q.hd ⊆ D) (sq : q.hd.short = true) (e : q.hd.m o P = z.b.m o P) : q.hd = z.b.toHd ∧ z.b.n ≠ 0 ∧ (∀ x ∈ q.cells, z.b.x ≤ x.x1) ∧
    ∀ y ∈ Z1, y.b.m o P ≠ q.hd.m o P ∧ (y.b.coin ≠ 0 → y.b.coin ≠ q.hd.coin) ∧ ∀ (k : PK W) (n : Note W), n.cm o ∈ (q.acts true).map (·.cm o) → openC o k n ⊆ D →
      n.pk = k.pk o P → (∃ l ∈ lv1, n.cm o ∈ l) → (F.N 0).nfC (k.mkk o P n) y.b.x ⊆ D → ∀ g ∈ y.b.pairs, g.1 ≠ Hs.Nf (val o) (k.mkk o P n) y.b.x := by
  have h := (H.body z (by simp)).1; have hd := c.hd mq (mC_sub h.hd) sq h.short e; have s := (Fam.cx c z.t).shown h dv hd
  have rt : ∀ y ∈ Z1, ∀ r ∈ F.sig.roots z, r ∉ F.sig.roots y := fun y m => (pairwise_append.1 (H.roots c)).2.2 y (mem_append_left _ m) z mem_cons_self
  refine ⟨hd, fun u => by have := h.count.1; simp [u] at this, s.win, fun y m => ⟨fun u => ?_, hd ▸ (pairwise_append.1 H.coins).2.2 y (mem_append_left _ m) z mem_cons_self,
    fun k n i oc pk ⟨l, ml, lf⟩ nf g mg u => ?_⟩⟩
  · obtain ⟨r, a, b⟩ := Fam.m_share c (H1.body y m).1 h (u.trans e); exact rt y m r b a
  · have sp {x : WB W} {n} (m : n ∈ (F.mv x).ins) : n.cm o ∈ F.sig.roots x := by
      obtain ⟨a, j, rfl⟩ := mem_map.1 m; exact mem_append_left _ (mem_map.2 ⟨a, j, (note_cm (mem_filter.1 j).2).symm⟩)
    obtain ⟨y', m', v⟩ := H1.noBurn c oc pk ml lf nf (d := (y.b.x.toNat, g.1))
      (mem_flatMap.2 ⟨(y.b.x.toNat, g), H1.acts ▸ mem_flatMap.2 ⟨y, m, mem_map_of_mem mg⟩, mem_cons_self⟩) u
    obtain ⟨n', i, w⟩ := mem_map.1 i; exact rt y' m' _ (sp (s.inz.subset i)) (w ▸ sp v)
end
variable {d : Dial} {Mi : List Rec → Prop} {op} (m : Mined d Mi op) (ok : ∀ c, (d.sel c).P.Ok)
include m ok in
theorem mined_native {r M y} (a : Mi (r :: M)) (u : y ∈ bodies r.b) (z : y.n ≠ 0) :
    (y.till = 0 ∨ M.length ≤ y.till.toNat) ∧ M.length ≤ d.hs.exp y.x.toNat ∧ (d.hi M.length = true → d.nb y.branch = true) := by
  obtain ⟨c, g⟩ := good m ok a; obtain ⟨_, _, x, -, eb, nz, -⟩ := g r M rfl
  have u : y ∈ bodies x.2.1 := (addM_bodies (d := d) nz).1 ▸ mem_filter.2 ⟨eb ▸ u, by simpa using z⟩
  obtain ⟨t, ut, rfl⟩ := mem_map.1 u; rw [map_cons, map_cons, show mb d r.b = _ from eb ▸ (addM_kept nz).1] at c
  generalize (archM d _).st = s' at c; cases c with | cons c ap => ?_
  have l := (idx_le (fun t => ok _) c).1; simp only [length_map] at l
  have k := ((apply_iff (ok _)).1 ap).2.1 t ut; simp only [ChainCircuits.St.cks, forall_mem_cons, decide_eq_true_eq, l, Bool.or_eq_true, beq_iff_eq] at k
  refine ⟨k.2.2.2.2.1, k.2.2.2.2.2.1, fun h => ?_⟩
  have b := k.2.2.2.1; simp only [h] at b; rw [b]; unfold Dial.hi at h; unfold Dial.nb; cases e : d.up <;> simp_all
variable (d) in
/-- void, read on bodies; B: the notes found -/
def Dead (key : Nat → PK W) (B : Nat × Note W → Prop) (ys : List (Body W)) (l : Nat) (p : Plan W) : Prop :=
  (∃ x, B x ∧ x.2.cm d.o ∈ (p.q.acts true).map (·.cm d.o) ∧ x.2.pk = (key x.1).pk d.o d.P ∧ (∃ y ∈ ys, x.2.cm d.o ∈ y.leaves) ∧
    ∃ y ∈ ys, ∃ g ∈ y.pairs, g.1 = d.hs.Nf (val d.o) ((key x.1).mkk d.o d.P x.2) y.x) ∨ (∃ y ∈ ys, y.m d.o d.P = p.q.hd.m d.o d.P) ∨
  (∃ y ∈ ys, y.coin ≠ 0 ∧ y.coin = p.q.hd.coin) ∨ (p.q.hd.till ≠ 0 ∧ p.q.hd.till.toNat < l) ∨ (d.hi l = true ∧ d.nb p.q.hd.branch = false) ∨ d.hs.exp p.dr.x1.toNat < l
def allB (M : List Rec) : List (Body W) := M.flatMap (bodies ·.b)
/-- The mined chain r :: N ++ M has true facts (proofs sound, listed calls apart): Z1 witnesses M, z is a body of r. Fam.Ok.coins is the lane's
    duty (a coin once); mints: their pseudo-bodies share no txid and no coin number with p. -/
structure Wit (d : Dial) (F : Safe.Fam d.o d.P d.hs) (D : List (Safe.Call W)) (M : List Rec) (r : Rec) (z : WB W) (p : Plan W) : Prop where
  cx : Cx d.o d.P D
  chain : ∃ Sg lv vs lv1 vs1 Z1 Z2 Z3 A A1, F.Ok Sg D lv vs (Z1 ++ Z2 ++ z :: Z3) A ∧ F.Ok Sg D lv1 vs1 Z1 A1 ∧
    ∀ y ∈ allB M, (∃ l ∈ lv1, y.leaves ⊆ l) ∧ ((∃ w ∈ Z1, w.b = y) ∨ y.pairs = [] ∧ y.m d.o d.P ≠ p.q.hd.m d.o d.P ∧ y.coin ≠ p.q.hd.coin)
  mem : z.b ∈ bodies r.b
  dev : ∃ au ks, Dev d.o (F.at' z.t) D au p.q ks
  hd : mC d.o p.q.hd ⊆ D ∧ p.q.hd.short = true
  x1 : ∃ x ∈ p.q.cells, x.x1 = p.dr.x1
variable (mono : ∀ a b, a ≤ b → d.hs.exp a ≤ d.hs.exp b)
include m ok mono
/-- a mined form of p: inside till, exp x1 and its branch -/
theorem mined_by {F D M M' r z p} (a : Mi (r :: M')) (w : Wit d F D M r z p) (e : p.q.hd.m d.o d.P = z.b.m d.o d.P) :
    (p.q.hd.till = 0 ∨ M'.length ≤ p.q.hd.till.toNat) ∧ M'.length ≤ d.hs.exp p.dr.x1.toNat ∧ (d.hi M'.length = true → d.nb p.q.hd.branch = true) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, H, H1, -⟩ := w.chain; obtain ⟨_, _, dv⟩ := w.dev; obtain ⟨x, u, v⟩ := w.x1
  obtain ⟨hd, nz, win, -⟩ := ledger w.cx H H1 dv w.hd.1 w.hd.2 e; obtain ⟨t, g, b⟩ := mined_native m ok a w.mem nz
  exact hd ▸ ⟨t, Nat.le_trans g (mono _ _ (v ▸ UInt64.le_iff_toNat_le.1 (win x u))), b⟩
theorem dead_unmined {key B F D N M r z p} (a : Mi (r :: (N ++ M))) (w : Wit d F D M r z p) (h : Dead d key B (allB M) M.length p)
    (cl : ∀ x, B x → openC d.o (key x.1) x.2 ⊆ D ∧ ∀ y ∈ allB M, (F.N 0).nfC ((key x.1).mkk d.o d.P x.2) y.x ⊆ D) : p.q.hd.m d.o d.P ≠ z.b.m d.o d.P := fun e => by
  obtain ⟨t, g, b⟩ := mined_by m ok mono a w e; rw [length_append] at t g b
  obtain ⟨_, _, _, _, _, _, _, _, _, _, H, H1, c⟩ := w.chain; obtain ⟨_, _, dv⟩ := w.dev
  have L := (ledger w.cx H H1 dv w.hd.1 w.hd.2 e).2.2.2
  rcases h with ⟨x, bx, i, pk, ⟨y', u', lf⟩, y, u, g, mg, v⟩ | ⟨y, u, v⟩ | ⟨y, u, v⟩ | h | h | h
  · obtain ⟨l, ml, s⟩ := (c y' u').1; obtain ⟨_, k, rfl⟩ | k := (c y u).2
    · exact (L _ k).2.2 _ _ i (cl x bx).1 pk ⟨l, ml, s lf⟩ ((cl x bx).2 _ u) g mg v
    · simp [k.1] at mg
  · obtain ⟨_, k, rfl⟩ | k := (c y u).2; exact (L _ k).1 v; exact k.2.1 v
  · obtain ⟨_, k, rfl⟩ | k := (c y u).2; exact (L _ k).2.1 v.1 v.2; exact k.2.2 v.2
  · have := t.resolve_left h.1; omega
  · have : d.hi (N.length + M.length) = true := by have := h.1; unfold Dial.hi at *; cases e : d.up <;> simp_all; omega
    simp [b this] at h
  · omega
omit m ok mono
include m in
theorem Mined.low : ∀ {N M}, Mi (N ++ M) → Mi M | [], _, a => a | _ :: _, _, a => Mined.low (m.down a).1
end WalletNet
