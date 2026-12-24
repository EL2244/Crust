import LedgerRules.MergingNodePort
/-! The node under the merging profile: the wire of a block stamp, and its reading as checkM behind the port Check. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable (o : Ops W4) (P : Par)
/-- evidence = runs m (1 B) | lg m bits a bundle | proof -/
def lgM (m : Nat) : Nat := if m ≤ 1 then 0 else (m - 1).log2 + 1
def runOf (ev : Array UInt8) (b i : Nat) : Nat := ((ev.getD (1 + i * b / 8) 0).toNat + 256 * (ev.getD (2 + i * b / 8) 0).toNat) / 2 ^ (i * b % 8) % 2 ^ b
def cutsM (p : Pack W4) (ev : Bytes) : Cuts W4 := let m := (ev.headD 0).toNat; let v := (ev.take (p.length + 3)).toArray; Cuts.of o P p (runOf v (lgM m)) m
def headM (p : Pack W4) (ev : Bytes) : Nat := (p.length * lgM (ev.headD 0).toNat + 15) / 8
/-- one canonical form: 1..16 runs, numbered by first bundle, none empty or over cap, unused bits 0 -/
def canonM (cap : Nat) (p : Pack W4) (ev : Bytes) : Bool := let c := cutsM o P p ev; let n := p.length * lgM c.k
  (0 < c.k && c.k ≤ 16 && (c.cells.map (·.1)).eraseDups == range c.k) && (c.runs.1.all (·.length ≤ cap) && (n % 8 == 0 || (ev.getD (headM p ev - 1) 0).toNat / 2 ^ (n % 8) == 0))
variable (Hs : Hist) (L : Lim) (Ln : Lane W4) (cap : Nat) (Wc : List W4 → Bytes → Bool)
def stampM (q : Pack W4 × Bytes) : Bool := canonM o P cap q.1 q.2 && checkM o (fun _ _ => cutsM o P q.1 q.2) (fun l _ => Wc l (q.2.drop (headM q.1 q.2))) (q.1.stmt o P L) q.2
def checkU (s : St W4 (Hs.S W4) × Ln.S) (hd : W4 × W4) (x : Bytes) : Except Rej ((St W4 (Hs.S W4) × Ln.S) × Blk W4 × List Mint) :=
  (checkBlock P o Hs L Ln (fun _ _ => true) s hd x).bind fun r => if (r.2.1.zip (evs P x)).all (stampM o P L cap Wc) then .ok r else .error .proof
/-- byte strings accepted in turn; A = all stamps with their evidence -/
inductive AccU : List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) → List (Pack W4 × Bytes) → Prop
  | nil : AccU [] (genesis o P Hs) []
  | cons {ch s A l hd x b s'} : AccU ch s A → checkU o P Hs L Ln cap Wc (s, l) hd x = .ok (s', b) → AccU (b :: ch) s'.1 (b.1.zip (evs P x) ++ A)
variable {o P Hs L Ln cap Wc}
theorem AccU.node {ch s A} (h : AccU o P Hs L Ln cap Wc ch s A) : NodeO o P Hs (fun _ => (P, Hs)) Ln ch s ∧ (∀ l ∈ ch, ∀ p ∈ l.1, p ∈ A.map (·.1)) ∧
    ∀ q ∈ A, q.1.stmt o P L ⊆ (cutsM o P q.1 q.2).runs.items o ∧ Wc ((cutsM o P q.1 q.2).runs.stm o) (q.2.drop (headM q.1 q.2)) = true := by
  induction h with
  | nil => exact ⟨.nil, nofun, nofun⟩
  | cons _ a ih =>
    obtain ⟨r, a, k⟩ := bind_ok.1 a
    split at k <;> cases k
    rename_i g
    have a := check_evs ((checkBlock_ok ..).1 a).1
    refine ⟨.cons ih.1 a.1, forall_mem_cons.2 ⟨fun p m => ?_, fun l u p m => map_subset _ (subset_append_right ..) (ih.2.1 l u p m)⟩,
      forall_mem_append.2 ⟨fun q m => checkM_ok o (Bool.and_eq_true_iff.1 (all_eq_true.1 g q m)).2, ih.2.2⟩⟩
    obtain ⟨e, m, -⟩ := a.2 p m; exact mem_map.2 ⟨_, mem_append_left _ m, rfl⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.AccU.node
