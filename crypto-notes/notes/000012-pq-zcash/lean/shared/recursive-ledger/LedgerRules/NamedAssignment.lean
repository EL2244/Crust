import LedgerRules.CompleteLiveFact
/-! Complete, with the assignment NAMED: outside the planes it is the program Rel.asg, run on the witness and on the signatures or the child's proof. -/
namespace CompiledCircuits
open TowerField LedgerRules.ChainCircuits
theorem io_d4 {u w} (i : Io u w) : Leaf.d4 u 169 = Leaf.d4 w 169 := by
  rw [Leaf.d4, i 169 (by omega), i (169 + 1) (by omega), i (169 + 2) (by omega), i (169 + 3) (by omega), Leaf.d4]
theorem rel_named {ν} {R : Rel ν} {I : Inst} (hN : R.Natural) {ex n p gs a} (k : R.fullL I.cv ex n p gs a = true) {v y q σ} (t : R.Holds I.o v y q) (m : Mets realC (gs.map (·.1)) (limbsW q) σ) (id X) :
    ∃ w, Fills ex n id (encW y) X w ∧ Io w (R.asg I.o realC I.cv decW encW p gs a off0 v σ y fun j => if j = 173 then .ofNat 64 id else X j) := by
  obtain ⟨a, b, c, d, e⟩ := rel_asg hN I.real k t m zip_self off0 fun j => if j = 173 then .ofNat 64 id else X j
  generalize R.asg _ _ _ _ _ _ _ _ _ _ _ _ _ = w at *
  have i : Io (fun x => BlockPlanes.zK (RowChecker.blk w (x / 256)) (x % 256)) w := fun x l => (BlockPlanes.zK_hi l).trans (congrArg w (Nat.div_add_mod ..))
  exact ⟨fun x => BlockPlanes.zK (RowChecker.blk w (x / 256)) (x % 256), ⟨⟨(i _ (by omega)).trans a, fun b _ => graph_real ▸ (good_congr (fun j _ _ => i _ (by omega)) (d b)).1, e _ i, (io_d4 i).trans b,
    (i _ (by omega)).trans (c 173 (by omega) (by omega))⟩, (i _ (by omega)).trans (c 174 (by omega) (by omega)), (i _ (by omega)).trans (c 175 (by omega) (by omega)),
    fun b => ⟨_, _, fun j l => by dsimp only; rw [show (256 * b + j) / 256 = b by omega, show (256 * b + j) % 256 = j by omega], (d b).rows⟩⟩, i⟩
theorem mets_of {G : Stm} {l σ} (h : List.Forall₂ (fun (x : W4 × W4) s => G.Met realC ((encW x.1).l ++ (encW x.2).l) s) l σ) :
    ∀ gs : List Prog, gs.length = l.length → Mets realC ((gs.map (G, ·)).map (·.1)) (limbsW (pairs l)) σ := by
  induction h with
  | nil => rintro (_ | _) ⟨⟩; rfl
  | cons a _ ih =>
    rintro (_ | ⟨_, gs⟩) e; cases e
    have n : G.port.length = 8 := by simpa [Leaf.D.l] using congrArg List.length a.2
    exact ⟨by rw [n]; exact a, by rw [n]; exact ih gs (Nat.succ.inj e)⟩
namespace Cfg
variable {c : Cfg} {I : Inst} (F : c.Fit I) {c0 ex : ByteArray} {p : Prog} {L : Lay} {a : Adv}
include F
theorem named_h {gh n x w l σ} (k : c.checkP c0 ex p L gh a = true) (r : LedgerRules.ChainCircuits.R I.o c.P (hQuad c.P (c.two == 1) (c.ts == 1) c.dQuad c.m n) c.Au (.v x) (.v [] w) = some l)
    (m : c.H.Met realC (limbsW (wordsQuad (val I.o) w.hr (w.hist.take c.m))) σ) (id X) : ∃ u, Fills ex 8192 id (encW (itemV (val I.o) x)) X u ∧
      Io u (c.cut.R.asg I.o realC I.cv decW encW p [(c.H, gh.1)] a off0 ((Tr.vin.flat (x, cutW (c.m + c.P.C) w)).fn .z 0 false) [σ] (itemV (val I.o) x) fun j => if j = 173 then .ofNat 64 id else X j) := by
  have s := cutQuad_split (n' := c.K) r
  have e : c.cut.inp ((Tr.vin.flat (x, cutW (c.m + c.P.C) w)).fn .z 0 false) = _ := Tr.vin.ofVars_flat _ ((VIn.shape_iff c.P _ _).1 s.1) ..
  have l := congrArg List.length m.2; rw [List.length_map] at l
  refine rel_named (σ := [σ]) (q := wordsQuad (val I.o) w.hr (w.hist.take c.m)) (cutQuad_ok (o := I.o) c.vt_nat).natural (partsP F k).2.2 ⟨(live_ok c.P).2 ((congrArg (fun j : VIn _ _ _ => c.P.ok (V (val I.o) c.P c.cut.out j.1 j.2)) e).trans s.2.1),
    congrArg (fun j : VIn _ _ _ => itemV (val I.o) j.1) e, (congrArg (c.cut.port (val I.o)) e).trans ?_⟩ ⟨(List.take_of_length_le l.ge).symm ▸ m, List.drop_of_length_le l.ge⟩ id X
  simp only [cut, cutP, cutQuad, cutW, List.take_take, Nat.le_add_right, Nat.min_eq_left]
theorem named_s {gs x w l σ} (k : c.check .s c0 ex p L gs a = true) (r : LedgerRules.ChainCircuits.R I.o c.P c.Hs c.Au (.s x) (.s w) = some l)
    (m : List.Forall₂ (fun y s => c.G.Met realC ((encW y.1).l ++ (encW y.2).l) s) l σ) (id X) : ∃ u, Fills ex 8192 id (encW (itemS (val I.o) x)) X u ∧
      Io u ((c.R .s).asg I.o realC I.cv decW encW p ((gs.map (·.1)).map (c.G, ·)) a off0 ((Tr.sin.flat (x, w)).fn .z 0 false) σ (itemS (val I.o) x) fun j => if j = 173 then .ofNat 64 id else X j) := by
  rw [R_s] at r; split at r; swap; cases r
  have z := Bool.and_eq_true_iff.1 ‹_›; cases r
  have e := Tr.sin.ofVars_flat (x, w) ((SIn.shape_iff c.P c.Au _).1 z.1) W4.z 0 false
  exact rel_named (s_nat c.P c.au_nat) (parts F k).2.2.2 ⟨(live_ok c.P).2 (by rw [e]; exact z.2), congrArg (fun j : SIn _ _ _ => itemS (val I.o) j.1) e, congrArg (fun j => pairs (SIn.ports (val I.o) c.P c.Au j)) e⟩
    (mets_of m _ (by rw [List.length_map, (parts F k).2.1]; exact (ports_len (beq_iff_eq.1 (Bool.and_eq_true_iff.1 z.1).2)).symm)) id X
omit F
/-- the variables are computed from the device's signature g -/
theorem named_g (e : c.sc = 2) {m sd pa op g} (h : ChainSigSet.signOf realC c.Su m sd pa op = some g) : let k := ChainSigSet.keyOf realC c.Su sd pa
    c.G.Met realC (k.l ++ m.l) ((ChainSigSet.varsOf c.Su realC k m g).getD · 0) := by
  have o : c.Su.Ok := ⟨nofun, show 64 ≤ 64 by decide, show 8 * 23 ≤ 192 by decide⟩
  rw [G, if_neg (by omega), if_pos e]; exact ChainSigSet.verify_met _ (ChainSigSet.signOf_ok o h).1 (ChainSigSet.signOf_ok o h).2
#print axioms named_h
#print axioms named_s
#print axioms named_g
end Cfg
end CompiledCircuits
