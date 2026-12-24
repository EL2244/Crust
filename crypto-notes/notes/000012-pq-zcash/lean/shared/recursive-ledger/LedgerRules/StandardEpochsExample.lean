import LedgerRules.LiveFree
import LedgerRules.LiveChains
import LedgerRules.QuadSlotDuties
import LedgerRules.DesignLaws
import LedgerRules.SafeNode
import LedgerRules.TwoCallLists
import LedgerRules.StandardAccountExample
/-! A spend across epochs at the standard dials, with the quorum rows and the split nullifier, for a model hash on naturals that has no collision
    outside the two halves of the nullifier: a note is minted, any number of empty blocks follow, and the note is spent with one read of each closed epoch. -/
namespace LedgerRules.Safe.Demo.Epochs
open LedgerRules.ChainCircuits List Fam
def top : Nat := oneQuad (val natOps)
/-- natOps, with a nullifier that splits and the all-ones word above every other -/
def o : Ops Nat where
  H t xs := if t = DomainTagNumber.ka then xs.headD 0 + 1 else if t = DomainTagNumber.fin then natOps.H DomainTagNumber.nf [xs.headD 0 - 1, zero natOps, xs.getD 1 0] else natOps.H t xs
  num := natOps.num
  lt a b := a != top && (b == top || a < b)
theorem ord : Gap.Ord o.lt := ⟨fun a => by simp [o], fun a b c => by simp only [o, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]; omega,
  fun a b => by simp only [o, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]; omega⟩
theorem even : top % 2 = 0 ∧ top ≠ 0 := by decide +kernel
theorem ends : Ends o := fun x => ⟨fun h => by
  have : x ≠ 0 := h; show ((0 : Nat) != top && (x == top || 0 < x)) = true; have := even.2; simp; omega, fun h => by
  have : x ≠ top := h; show (x != top && (top == top || x < top)) = true; simpa⟩
abbrev P := Par.stdFour
abbrev H := hQuad P false true 13 8 16384
theorem split : Split o P true := fun _ _ => rfl
def law : Law o P H := hQuad_law (two := false) o stdFour_ok nofun 13 8 16384 ord natOps_num split (by decide) (by decide)
def N : Slot o P H := .plain law.toSound rfl
/-- r signature checks in a group, and trees of keys of depth 4 -/
def F (r : Nat) : Fam o P H := .const (quorum r 4) N stdFour_ok
/-- no call is a half of a nullifier, which counts as one call -/
def Whole (D : List (Call Nat)) : Prop := ∀ c ∈ D, c.1 < 67 ∨ 68 < c.1
theorem cx {D} (h : Whole D) : Cx o P D := by
  have e : ∀ c ∈ D, o.H c.1 c.2 = natOps.H c.1 c.2 := fun c m => by
    have := h c m; simp only [o, DomainTagNumber.ka, DomainTagNumber.fin]; rw [if_neg (by omega), if_neg (by omega)]
  exact ⟨⟨fun a u b v z => (natOps_nc D).inj a u b v (by rw [← e a u, ← e b v, z]), fun a u => e a u ▸ (natOps_nc D).nz a u⟩, natOps_num, stdFour_ok⟩
theorem Whole.tg {D} (h : Tg D) : Whole D := fun c m => by have := h c m; unfold ledgerTag at this; omega
theorem Whole.app {D E} (a : Whole D) (b : Whole E) : Whole (D ++ E) := forall_mem_append.2 ⟨a, b⟩
theorem Whole.flat {α} {l : List α} {f} (h : ∀ a, Whole (f a)) : Whole (l.flatMap f) := fun c m => let ⟨a, _, u⟩ := mem_flatMap.1 m; h a c u
theorem quadTag (l) : tagQuad l < 67 := by unfold tagQuad; split <;> decide
theorem core : N.sc.core.Tg := ⟨fun _ _ => Tg_pair Tg_nil, fun _ _ => Tg_nil, fun _ _ _ => Tg_nil, fun _ _ _ _ => Tg_nil⟩
theorem wit_whole (y) : Whole (witC N.sc y) := by
  have t := Whole.tg (witC_tg core y)
  unfold witC at t ⊢; split
  · simp only [callsV, SC.core, append_nil] at t; rw [callsV, ← append_assoc]
    exact .app t (.flat fun _ => forall_mem_cons.2 ⟨.inl (show 66 < 67 by decide), forall_mem_map.2 fun l _ => .inl (quadTag l)⟩)
  · exact t
  · nofun
theorem clear_whole (r ch) : Whole (clear (o := o) (P := P) (Hs := H) (F r).sch (fun t => ((F r).N t).fileC) ch) := by
  have t := Whole.tg (clear_tg (o := o) (P := P) (Hs := H) (sch := (F r).sch) (fun _ _ => Tg_nil) ch)
  simp only [clear, Whole, forall_mem_append] at t ⊢
  refine ⟨⟨⟨t.1.1.1, fun c m => ?_⟩, t.1.2⟩, t.2⟩
  exact Whole.flat (fun _ => .flat fun _ => forall_mem_cons.2 ⟨.inl (show 66 < 67 by decide), Whole.flat fun l => forall_mem_map.2 fun _ _ => .inl (quadTag l)⟩) c (mem_eraseDups.1 m)
theorem vers_whole (ks nk q ck p a sig fee n) : Whole (versC N.sc ks nk q ck p a sig fee n) :=
  .app (.tg (Tg_app.2 ⟨Tg_app.2 ⟨Tg_app.2 ⟨hdC_tg _, planC_tg core _ _ _ _ _⟩, Tg_map⟩, Tg_flat fun _ => heldC_tg core _ _ _⟩)) (.flat fun | .own _ _ => wit_whole _ | .via .. => nofun)
/-- the account: one signing key -/
def signer : Nat := o.H DomainTagNumber.key [2]
def acct : Quo Nat := solo o 2 signer
def k : PK Nat := pakV o (acct.au o 4) (ChainCircuits.key o 2 4 0) 0
def m : Note Nat := ⟨k.pk o P, mintPsi o 3, 4, 40⟩
variable {r : Nat}
def quiet (n : Nat) : List (Blk Nat × List (Mt Nat)) := replicate n ([], []) ++ [([], [(3, kOf (val o) 4 (k.pk o P), 40)])]
theorem idle {ch : List (MB Nat)} {s} (c : ChainS o P H (F r).sch ch s) (l : ch.length + 1 < 2 ^ 32) (ms) (w : ms.length ≤ 1) : ∃ s', ChainS o P H (F r).sch (([], ms) :: ch) s' :=
  let ⟨_, e⟩ := Spec.accepts (b := []) (ms := ms) stdFour_ok law (c.spec (F r).sch_ok P H) (by rw [viewsM, length_map, length_reverse]; exact l) (Nat.le_trans w (by decide)) rfl nofun .nil nofun
  ⟨_, c.cons e⟩
theorem runs : ∀ n, n + 2 < 2 ^ 32 → ∃ s, ChainS o P H (F r).sch ((quiet n).map (mb o)) s
  | 0, _ => idle .nil (by decide) _ (Nat.le_refl _)
  | n + 1, l => let ⟨_, c⟩ := runs n (by omega); idle c (by simp [quiet]; omega) [] (Nat.zero_le _)
theorem bare {n l r} (e : l :: r <:+ quiet n) : l.1 = [] := by
  have := e.subset (.head _); simp only [quiet, mem_append, mem_replicate, mem_singleton] at this; rcases this with ⟨_, rfl⟩ | rfl <;> rfl
theorem minted (n) : mints (quiet n) = [(3, kOf (val o) 4 (k.pk o P), 40)] := by simp [mints, quiet]
theorem none (n) : bodies ((quiet n).map (·.1)) = [] := by simp [bodies, quiet]
theorem px (t) : P.x t = (t - 1 - 511) / 4096 := rfl
/-- At every age up to 16,384 epochs the chain with the spend is witnessed, and its calls, with those of the account, are clean. Only the account's key signs. -/
theorem late_spend (r0 : 0 < r) (rl : r < 2 ^ 32) (n) (age : P.x (n + 1) ≤ 16384) : ∃ (y : Body Nat × Nat × Nat) (D : _),
    WitS (F r) (SgQ o 4 1 (·.1 = signer) D) D (([[y]], []) :: quiet n) ∧ keyC o k ++ polQ o 4 1 acct ⊆ D ∧
    y.1.x.toNat = P.x (n + 1) ∧ y.1.coin = 0 ∧ toInt y.1.vbal = 40 := by
  have l : n + 2 < 2 ^ 32 := by rw [px] at age; omega
  obtain ⟨s, c⟩ := runs (r := r) n l
  have mi : ∀ {ch}, mints ch = mints (quiet n) → ((mints ch).map (·.1)).Nodup ∧ ∀ x ∈ mints ch, x.2.2 ≤ P.MAX ∧ x.1 < 2 ^ 256 := fun e => by
    rw [e, minted]; exact ⟨by simp, forall_mem_singleton.2 (by decide)⟩
  let q : Req (Note Nat) Nat := ⟨[((0, 0), m)], [], 40, 0, k.pk o P, [], {}⟩; let x := P.x (n + 1)
  obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 (build_some (Au := quorum r 4) (low := fun _ => 0) stdFour_ok (draft_some (o := o) (P := P) (live := fun _ => true) (ks := fun _ => k) (x := x) (q := q) (z := 6) (lane := 0)
    (by decide) rfl (by decide) (by simp [q]) (fun _ _ => rfl) (by decide) (by change x + 2 + 1 < _; omega) (by decide) (.inl nofun)))
  obtain ⟨ck, all, f, b⟩ := build_ok (nk := fun _ => k.nk) (rg := True) stdFour_ok e (forall_mem_singleton.2 ⟨rfl, rfl, rfl⟩) fun _ => forall_mem_singleton.2 (by decide)
  have pa : p.au = acct.au o 4 := b.au.elim (·.2.2) fun h => nomatch h.1
  let sig := acct.rows o r 4 [0]
  obtain ⟨q1, q2, q3⟩ := quorum_full (o := o) (r := r) (d := 4) (alg := 1) acct [0] (p.q.msg o P) (by omega) (by decide) (by decide) nofun (by decide) (by decide) r0 (by decide)
  let a := archS o P H (F r).sch ((quiet n).map (mb o))
  obtain ⟨es, ev, el⟩ := c.arch
  have ln : a.views.length = n + 1 := by rw [ev]; simp [viewsM, quiet]
  have ao : ArchOk o P H a := archS_ok (F r).sch_ok _ P H
  let D := clear (o := o) (P := P) (Hs := H) (F r).sch (fun t => ((F r).N t).fileC) (quiet n) ++ (ancsC o P a.ancs ++ versC ((F r).N 0).sc (fun _ => k) (fun _ => k.nk) q ck p a sig 0 (n + 1))
  have cD : Cx o P D := cx (.app (clear_whole _ _) (.app (.tg (ancsC_tg _)) (vers_whole _ _ _ _ _ _ _ _ _)))
  have g := guard_fam cD (Fam.link (F := F r) (Sg := fun _ => True) (lk := fun _ _ => .none) cD c (subset_append_left ..) (fun _ _ e y my => by rw [bare e] at my; cases my)
    (by rw [OneUse, none]; exact .nil) (mi rfl))
  have z : (F r).mkZ (fun _ _ => .none) (quiet n) = [] := map_eq_nil_iff.1 (Fam.mkZ_b.trans (none n))
  rw [← ev, ← el, z] at g
  obtain ⟨an, ea⟩ : ∃ an, a.ancs[n + 1]? = some an := ⟨_, getElem?_eq_getElem (by have := ao.spec.anc.len; omega)⟩
  have cap : ∀ ps : Ps Nat, (ps.filter (·.1)).length ≤ 1 → capQuad o P false 16384 x ps := fun ps h =>
    capQuad_of o ends (Nat.le_trans (nReads_le false x ps) (Nat.mul_le_mul h age)) fun u _ _ v _ => by
      have : nfAt o P u.2.1 v % 2 = 1 := by show (2 * _ + 1) % 2 = 1; omega
      have t := even.1
      exact ⟨fun e => by rw [show nfAt o P u.2.1 v = 0 from e] at this; omega, fun e => by rw [show nfAt o P u.2.1 v = top from e] at this; omega⟩
  have ag : a.views.length ≤ H.exp x := by rw [ln]; show n + 1 ≤ ((n + 1 - 1 - 511) / 4096 + 2) * 4096 - 1 - 0; omega
  have wd : ∀ v ∈ a.views, v.pairs.length ≤ law.wide := fun v u => by
    rw [ev] at u; obtain ⟨_, u1, rfl⟩ := mem_map.1 u; obtain ⟨c, u2, rfl⟩ := mem_map.1 (mem_reverse.1 u1)
    obtain ⟨_, _, e⟩ := append_of_mem u2; have z : c.1 = [] := bare ⟨_, e.symm⟩
    show (Blk.view o P c.1 _).pairs.length ≤ _; rw [z]; exact Nat.zero_le _
  have lf : ∃ l ∈ a.leaves.take (n + 1), m.cm o ∈ l := ⟨[m.cm o], by rw [el]; simp [leavesM, quiet, mb, Blk.leaves, take_succ_cons]; rfl, .head _⟩
  obtain ⟨ws, s', -, w, -, rs, -, ap⟩ := ArchOk.version (P := P) (Au := quorum r 4) (N := (F r).N 0) (sig := sig) (fee := 0) law ao cD g (fun _ u => mem_append_right _ (mem_append_left _ u)) (fun _ => b)
    (fun _ u => mem_append_right _ (mem_append_right _ u)) ea (forall_mem_singleton.2 ⟨rfl, lf, nofun⟩) (.inl rfl) (.inl rfl)
    (fun ps h _ => cap ps h.2) ag (.inr (Nat.le_add_right ..)) (Nat.le_refl _) (ln ▸ l)
    (by rw [pa]; exact ⟨q1, all_eq_true.2 fun c g => by rw [q2 c g, Bool.or_true]⟩) wd
  let y := (p.body o P H x 0 ws, n + 1, an.word o P); let T := ChainCircuits.tabOf o P y.1 y.2.2 ws
  let E := clear (o := o) (P := P) (Hs := H) (F r).sch (fun t => ((F r).N t).fileC) (([[y]], []) :: quiet n) ++
    (T.flatMap (fun u => witC N.sc u ++ authC 4 o u) ++ (keyC o k ++ polQ o 4 1 acct))
  have cE : Cx o P E := cx (.app (clear_whole _ _) (.app (.flat fun u => .app (wit_whole u) (.tg (authC_tg 4 u))) (.tg (by unfold keyC polQ; tg))))
  have sub : ∀ u ∈ T, witC N.sc u ++ authC 4 o u ⊆ E := fun u t _ v => mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨u, t, v⟩))
  have cv : ∀ f ∈ y.1.facts o P y.2.2, ∃ u, True1 o P H (quorum r 4) (SgQ o 4 1 (·.1 = signer) E) (f, u) ∧ witC N.sc (f, u) ⊆ E := fun f mf => by
    obtain ⟨i, mi, mf⟩ := mem_flatMap.1 mf
    have li : i < ws.length := by rw [(b.ok.wits_inv w).1, ← b.ok.lenAs]; exact mem_range.1 mi
    have := rs i _ (getElem?_eq_getElem li)
    rcases mem_cons.1 mf with rfl | mf
    · exact ⟨_, ⟨Option.isSome_of_eq_some this.1, nofun⟩, (append_subset.1 (sub _ ((mem_tabOf ..).2 ⟨i, _, getElem?_eq_getElem li, .inl rfl⟩))).1⟩
    · cases mem_singleton.1 mf
      have u := append_subset.1 (sub _ ((mem_tabOf ..).2 ⟨i, _, getElem?_eq_getElem li, .inr rfl⟩))
      exact ⟨_, true_quorum cE (by omega) this.2 (fun x t => by obtain ⟨_, j, rfl⟩ := q3 x t; cases mem_singleton.1 j; rfl) u.2, u.1⟩
  classical
  have ok := Fam.link (F := F r) (Sg := SgQ o 4 1 (·.1 = signer) E) (lk := fun _ f => if h : ∃ u, True1 o P H (quorum r 4) (SgQ o 4 1 (·.1 = signer) E) (f, u) ∧ witC N.sc (f, u) ⊆ E then some h.choose else .none)
    (ch := ([[y]], []) :: quiet n) cE (c.cons (b := ([[y]], [])) (es ▸ ap)) (subset_append_left ..) (fun _ _ e u mu f mf => by
      rcases suffix_cons_iff.1 e with e | e
      · cases e; cases mem_singleton.1 mu; have g := cv f mf; exact ⟨_, dif_pos g, g.choose_spec.1.1, g.choose_spec.2, g.choose_spec.1.2⟩
      · rw [bare e] at mu; cases mu)
    (by have := none n; simp only [OneUse, bodies, map_cons, reverse_cons, flatMap_append] at this ⊢; rw [this]; simp) (mi (by simp [mints]))
  exact ⟨y, E, ⟨cE, _, Fam.mkZ_b, ok, ok.ledger cE⟩, fun _ u => mem_append_right _ (mem_append_right _ u), by show (UInt64.ofNat x).toNat = x; rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt age (by decide)),
    b.hd.2.2.1, b.hd.1⟩
/-- At r = 16 the parameters, the history check and the authority are those of ledger_std. -/
theorem late_dials (t) : (F 16).p t = (Standard.FS 16384).p t ∧ (F 16).h t = (Standard.FS 16384).h t ∧ (F 16).Au t = (Standard.FS 16384).Au t := ⟨rfl, rfl, rfl⟩
end LedgerRules.Safe.Demo.Epochs
#print axioms LedgerRules.Safe.Demo.Epochs.late_spend
#print axioms LedgerRules.Safe.Demo.Epochs.late_dials
