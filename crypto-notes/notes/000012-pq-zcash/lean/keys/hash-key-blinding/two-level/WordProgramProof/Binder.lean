import WordProgramProof.WitnessLedger
import WordProgramProof.BinderCheck
/-! THE BINDER on units: a cell on a host's descriptor stands only with a row under that host's key, or at lo with all rows owed by members. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam TowerProofs.SlotPrograms
open CompiledCircuits (pairs)
variable [δ : DialE] (net : UInt64) (chid : W4) (o : Ops W4) (P : Par) (r d : Nat)
/-- a cell as its host built it: opening w, policy p, binding key a, coin z, and the forms sg (place, neighbour, txid) signed under a -/
structure Bnd where
  w : Lw W4
  p : Quo W4
  a : W4 × W4
  z : W4
  sg : List (SPub W4 U)
namespace Bnd
variable (b : Bnd)
def A : W4 := openA (val o) P b.w.au b.w.z b.w.rest b.w.blinds b.w.lo b.w.hi
def Ok : Prop := b.w.z = o.H 206 [b.z, tkOf net chid b.a] ∧ b.p.au o d = b.w.au
def calls : List (Call W4) := oaC o P b.w.au b.w.z b.w.rest b.w.blinds b.w.lo b.w.hi ++ ((206, [b.z, tkOf net chid b.a]) :: tkC b.a :: polQ o d 1 b.p)
def Owed (Row : W4 × W4 → Prop) (k : U) : Prop := (k = b.w.lo ∧ r ≤ max 1 b.p.t.toNat) ∧ MetE b.p fun k => ∃ a, Row a ∧ tkOf net chid a = k
end Bnd
def EU.callsK (u : EU) : List (Call W4) := u.calls net chid o P r d ++ u.i.2.2.tail.map fun y => (206, [y.key (val o), y.tk (val o)])
variable {net chid o P r d}
theorem EU.Ok.bind {D u} {b : Bnd} (b3 : ∀ t xs, ledgerTag t → o.H t xs = hashT net chid t xs) (c : Cx o P D) (c3 : NC (H3 net chid) .z (u.sha net chid o)) (h : EU.Ok net chid o P r d u) (bk : P.ok (u.i.bk (val o)) = true)
    (rl : r ≤ 12) (k : u.callsK net chid o P r d ⊆ D) (g : b.Ok net chid o d) (q : b.calls net chid o P d ⊆ D) (e : u.x.A = b.A o P) : (∃ n < r, (u.a n).1 = b.a) ∨ b.Owed net chid r (fun a => ∃ n < r, (u.a n).1 = a) u.x.k := by
  obtain ⟨k, kb⟩ := append_subset.1 k
  obtain ⟨ok, mt, cs⟩ := (h.ok b3 c c3 rl k (Subset.refl _)).1
  obtain ⟨x, ⟨y, w, rs⟩, ch, tx, a⟩ := u
  obtain ⟨sh, ck, lk, rw, s⟩ := h; dsimp only at ck lk rw s bk kb ok mt cs e ⊢
  simp only [Bnd.calls, EU.calls, callsE, append_subset, cons_subset] at k q cs
  obtain ⟨l1, -, a1, -⟩ := okL_ok c.ok.on ok
  obtain ⟨e1, e2⟩ := c.oa cs.1.1 (fun _ m => q.1 (.tail _ (.tail _ m))) (q.1 (.tail _ (.head _))) l1 (a1.symm.trans e)
  have e3 := c.al (cs.1.1 (.head _)) (q.1 (.head _)) e2
  simp only [alOf, u_on c.ok.on] at e2; replace e2 := (c.two (cs.1.1 (.head _)) (q.1 (.head _)) e2).1
  have sh : (y.map unit, w.map unit, rs.map (Row.map unit)) = OIn.blank P r d := sh
  have ln : rs.length = r + 1 := by simpa [OIn.blank, ordShape] using congrArg (·.2.2.length) sh
  have cn : ∀ n ≤ r, ch n = cvOf net chid (EU.mix net chid o n ⟨x, (y, w, rs), ch, tx, a⟩) := fun n => by
    induction n with
    | zero => exact fun _ => (cons.inj (c3.args (.head _) (.tail _ (.head _)) s).2).1.symm
    | succ n ih => intro l; rw [rw n l, ih (by omega), EU.mix, EU.mix, range_succ, map_append, ← append_assoc, cvOf, cvOf, pairs, pairs, flatMap_append (ys := map _ [n])]; exact (chn_app [(a n).2, tkOf net chid (a n).1] _ _).symm
  have v := cv_inj b3 c (by simp [OIn.blocks, SPub.head]; omega) (by simp [EU.mix, hd0, SPub.head]; omega) k.2.2.1 k.2.2.2.1 (lk.symm.trans (cn r (Nat.le_refl _)))
  simp only [OIn.blocks, EU.mix, hd0, SPub.head, cons_append, nil_append, cons.injEq, Prod.mk.injEq] at v
  simp only [OIn.cksE, Par.ok, all_append, all_cons, c.ok.on, Bool.false_or, Bool.and_eq_true] at ck
  obtain _ | ⟨hd, _ | ⟨z, l⟩⟩ := rs; · cases ln
  · simp [eMet, Chk.ok, Alg.tt, val] at ck
  have m : l.getLastD z ∈ z :: l := getLastD_mem_cons
  simp only [OIn.bk, Par.ok, all_cons, all_nil, c.ok.on, Chk.ok, Bool.false_or, Bool.and_true, Bool.or_eq_true, beq_iff_eq] at bk
  refine bk.symm.imp (fun bk => ?_) fun lv => ?_
  · obtain ⟨j, t, u⟩ := mem_map.1 (v.2.2 ▸ mem_map_of_mem m)
    exact ⟨j, mem_range.1 t, tk_inj b3 c (k.2.2.2.2.2 (mem_map_of_mem t)) q.2.2.1 ((congrArg Prod.snd u).trans (c.two (kb (mem_map_of_mem m)) q.2.1 (bk.symm.trans (e2.trans g.1))).2)⟩
  have t : b.p.au o d = auOf (val o) 1 d (hd.ns.headD 0) hd.ws := by have := ck.2; simp only [eMet, all_cons, Bool.and_eq_true] at this; simpa [Chk.ok, Alg.tt, val, zero, g.2, ← e1] using this.1
  replace t := (c.num.pk (cons.inj (c.nc.args (q.2.2.2 (.head _)) (k.2.1 (.head _)) t).2).1).1
  have lv : w.hd = true ∧ r ≤ max 1 b.p.t.toNat := by
    simp only [length_cons] at ln; rw [show b.p.t = _ from t]
    split at lv <;> simp [val, UInt64.lt_iff_toNat_lt] at lv ⊢
    · subst l; exact ⟨lv, by simp at ln; omega⟩
    · exact ⟨lv.1, by omega⟩
  exact ⟨⟨by simpa [Chk.ok, lv.1, c.num.n v.2.1.1, e3.1] using ck.1.2.1, lv.2⟩, (mt lv.1 _ q.2.2.2 (g.2.trans e1.symm)).imp fun _ ⟨n, x, y⟩ => ⟨_, ⟨n, x, rfl⟩, y⟩⟩
variable (net chid r d) {Hs : Hist} (F : Fam o P Hs) (X : List UE) (ch : List (Blk W4 × List (Mt W4))) (bs : List Bnd)
/-- each cell of the chain on a listed descriptor is a form that its host signed or has members' rows only, or the finder breaks SHA3-256 or BLAKE3 -/
def EndBk : Prop := OrBreak (fun l => decW (sha l)) (shaL net chid) (H3 net chid) .z (bs.flatMap (·.sg.map (sC net chid o))) X (ce3 net chid o)
  (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (bs.flatMap fun b => b.calls net chid o P d ++ b.sg.map (blC <| hd0 o ·)) X (fun x => x.2.elim (fun _ => []) (·.callsK net chid o (F.at' x.1) r d))
    (∀ l s, l :: s <:+ ch → ∀ y ∈ l.1.flatten, ∀ k < y.1.As.length, let x := y.1.spub o (F.at' s.length) k; ∀ b ∈ bs, x.A = b.A o P → x ∈ b.sg ∨ b.Owed net chid r (RowOn r X x) x.k))
variable {net chid r d F X ch bs}
/-- uf: rows under a binding key stand on words signed under it (the event Unf) -/
theorem whole_K {β G enc dom B} (hP : P.Ok) (ro : Reads (β := β) o net chid G enc dom) (rl : r ≤ 12) (tr : ∀ t u, (t, .inr u) ∈ X → u.Ok net chid o (F.at' t) r d ∧ (F.at' t).ok (u.i.bk (val o)) = true)
    (bt : BuiltE F X B ch) (hb : ∀ b ∈ bs, b.Ok net chid o d) (uf : ∀ b ∈ bs, ∀ x, RowOn r X x b.a → ∃ y ∈ b.sg, sOf net chid o y = sOf net chid o x) : EndBk net chid r d F X ch bs := by
  refine OrBad.enc (orBad fun c3 => ?_) (fun a => a.1 = Ts ∧ a.2.length = 2) (fun _ _ => rfl) (fun _ _ => shaL_inj) (forall_mem_flatMap.2 fun _ _ => forall_mem_map.2 fun _ _ => ⟨rfl, rfl⟩)
    (by rintro ⟨_, _ | _⟩ - _ m; cases m; rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> exact ⟨rfl, rfl⟩)
  refine OrBad.b3 ro.b3 (orBad fun nc l s e y my k lt b mb q => ?_) (Tg_flat fun b => by unfold Bnd.calls oaC rkC tkC polQ blC; tg) ?_
  · obtain ⟨u, m, x⟩ := (bt l s e y my k lt).1
    have c := cx (F := F) ⟨nc, ro.num, hP⟩ s.length
    have p : b.calls net chid o (F.at' s.length) d = b.calls net chid o P d ∧ b.A o (F.at' s.length) = b.A o P := by
      simp only [Bnd.calls, Bnd.A, oaC, alOf, openA, rkOf, funext₂ (u_on (o := o) c.ok.on), funext₂ (u_on (o := o) hP.on), and_self]
    have := (tr _ _ m).1.bind ro.b3 c (c3.mono fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, m, q⟩)) (tr _ _ m).2 rl (fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, m, q⟩)) (hb b mb)
      (fun _ q => mem_append_left _ (mem_flatMap.2 ⟨b, mb, mem_append_left _ (p.1 ▸ q)⟩)) (x ▸ p.2 ▸ q)
    refine x ▸ this.imp (fun z => ?_) (.imp_right (·.imp fun _ => .imp fun _ => .imp_left (⟨_, u, m, rfl, ·⟩)))
    obtain ⟨v, mv, z⟩ := uf b mb _ ⟨_, u, m, rfl, z⟩
    exact s_inj ro.b3 c c3 (mem_append_left _ (mem_flatMap.2 ⟨b, mb, mem_map_of_mem mv⟩)) (mem_append_right _ (mem_flatMap.2 ⟨_, m, .head _⟩)) (mem_append_left _ (mem_flatMap.2 ⟨b, mb, mem_append_right _ (mem_map_of_mem mv)⟩))
      (mem_append_right _ (mem_flatMap.2 ⟨_, m, by simp [EU.callsK, EU.calls]⟩)) z ▸ mv
  · rintro ⟨t, _ | u⟩ -; exacts [nofun, Tg_app.2 ⟨u.tg _ _ _ _ _ _, by tg⟩]
#print axioms whole_K
end LedgerRules.Safe
