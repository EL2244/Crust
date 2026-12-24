import Twins.JoinFurtherTables
import PrunedLedger.DerivedChainResults
/-! The supply, respend, preempt, display and theft statements for light twins, joined to the pruned ledger model with tokens for each cell (any fixed H, one hash, one row). The premise Steps is a hypothesis. -/
open Classical PrunedLedger PrunedLedger.M PrunedLedger.LedgerResults
namespace LazyTwins.Stamp
variable {T : Ty} {Ξ Γ : Type} (Tb : Table) (H : Hash Nat) (Sc : Scheme Nat) (Tk : Tokens) (dc : Nat) (r : M.Row)
  (rt : T.Root → Nat) (stp : List (Row T) → Row T → Ξ → Option Step) (tc : List (Row T) → Ξ → List Call)
/-- the validator's files: chain, stamps (h, ℓ, forms; the field ds is not read) with their objects, mint words -/
structure Files (T : Ty) where (ch : Chain) (st : List (M.Stamp × Node T)) (κs : List Nat)
/-- **the reader**: the derived chain whose steps are read from the rows -/
def Files.read (γ : Files T) (l : List (Row T)) (x : Ξ) : DChain :=
  ⟨γ.ch, γ.st.map fun s => { s.1 with ds := l.filterMap (stp l · x) }, γ.κs⟩
/-- the validator's tests on public words: N4, N6, ℓ ≤ h, the root of each stamp, each form in a stamp of its block, and in the file Eo a memo at least as long as the cell count -/
def Files.Ok (γ : Files T) : Prop := N4 Tb.P γ.ch ∧ N6 γ.ch ∧
  (∀ s ∈ γ.st, Tb.row s.1.h = r ∧ s.1.ℓ ≤ s.1.h ∧ s.1.h ≤ γ.ch.length ∧ rt s.2.root = H .it [s.1.W Tb H, an Tb H γ.ch s.1.ℓ]) ∧
  ∀ x ∈ forms γ.ch, (∃ κ ∈ γ.κs, IsMint H x.2 κ) ∨ Pub Tb x.1 x.2 ∧
    ((Tb.row x.1).file = .Eo → x.2.eff.c ≤ x.2.eff.memo.length) ∧ ∃ s ∈ γ.st, s.1.h = x.1 ∧ x.2 ∈ s.1.forms
/-- **Steps**: on an unfolding l whose tables' tagged calls and links tc are clean, the reader, who sees all rows,
gives for each row a move from the children's roots to the root (none: a copy, or output 0) -/
def Steps (S : Sys T) (G : (T.C → Option T.V) → List (Row T) → Ξ → Prop) : Prop := ∀ B l x, G B l x → S.Lk B l →
  PrunedLedger.Clean H (tc l x) → ∀ n ∈ l, let rs := (S.frame n.id n.W).kids.map (·.root); match stp l n x with
    | some s => s.Ok Tb H Sc Tk dc r (rs.map rt) ∧ s.out H dc = rt n.root
    | none => rt n.root ∈ 0 :: rs.map rt
variable {Tb H Sc Tk dc r rt stp tc} {S : Sys T} {G : (T.C → Option T.V) → List (Row T) → Ξ → Prop}
theorem drop0 {o} {s : Step} (k : s.Ok Tb H Sc Tk dc r (0 :: o)) (z : ∀ c ∈ s.calls Tb H dc r, c.val H ≠ 0) :
    s.Ok Tb H Sc Tk dc r o := by
  have ch : ∀ {c : M.Child}, c.Ok H dc (0 :: o) → c.calls H ⊆ s.calls Tb H dc r → c.Ok H dc o := fun k m =>
    ⟨(List.mem_cons.1 k.1).resolve_left (z _ (m List.mem_cons_self)), k.2⟩
  rcases s with ⟨x, w, sp, _ | c⟩ | ⟨an, ks, l, W⟩ | ⟨_, _, _, _, _, _, _⟩ | ⟨c, _⟩ | ⟨c, c', _, _⟩
  · exact k
  · exact ⟨k.1, ch k.2.1 (by intro; simp [Step.calls]; tauto), k.2.2⟩
  · exact ⟨fun y m => ⟨(List.mem_cons.1 (k.1 y m).1).resolve_left (z (.it, [y.1, y.2.1]) (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨y, m, List.mem_cons_self⟩)))), (k.1 y m).2⟩, k.2⟩
  · exact k
  · exact ⟨ch k.1 (by intro; simp [Step.calls, CStep.calls]; tauto), k.2⟩
  · exact ⟨ch k.1 (by intro; simp [Step.calls, CStep.calls]; tauto), ch k.2.1 (by intro; simp [Step.calls, CStep.calls]; tauto), k.2.2⟩
theorem der (A : Steps Tb H Sc Tk dc r rt stp tc S G) {B l x} (g : G B l x) (kl : S.Lk B l) (cl : PrunedLedger.Clean H (tc l x)) {m} (s : m ⊆ l) (k : S.Lk B m)
    (z : ∀ c ∈ derCalls Tb H dc r (m.filterMap (stp l · x)), c.val H ≠ 0) : Der Tb H Sc Tk dc r (m.filterMap (stp l · x)) ∧
    ∀ n ∈ m, rt n.root ∈ 0 :: (m.filterMap (stp l · x)).map (·.out H dc) := by
  induction m with
  | nil => exact ⟨trivial, by simp⟩
  | cons n m ih =>
    have a := A B l x g kl cl n (s List.mem_cons_self)
    have u : (∀ n ∈ m, rt n.root ∈ 0 :: (m.filterMap (stp l · x)).map (·.out H dc)) →
        ((S.frame n.id n.W).kids.map (·.root)).map rt ⊆ 0 :: (m.filterMap (stp l · x)).map (·.out H dc) := fun o v e => by
      simp only [List.map_map, List.mem_map] at e
      obtain ⟨c, e, rfl⟩ := e
      obtain ⟨n', e, i⟩ := k.2.1 c e
      have := o n' e
      rwa [i.2.2] at this
    cases e : stp l n x with
    | none =>
      simp only [List.filterMap_cons, e] at a z ⊢
      obtain ⟨d, o⟩ := ih (fun _ a => s (List.mem_cons_of_mem _ a)) k.2.2 z
      exact ⟨d, List.forall_mem_cons.2 ⟨(List.mem_cons.1 a).elim (· ▸ List.mem_cons_self) (u o ·), o⟩⟩
    | some t =>
      simp only [List.filterMap_cons, e] at a z ⊢
      obtain ⟨d, o⟩ := ih (fun _ a => s (List.mem_cons_of_mem _ a)) k.2.2 fun c m => z c (List.mem_append_right _ m)
      exact ⟨⟨drop0 (a.1.mono (u o)) fun c m => z c (List.mem_append_left _ m), d⟩, List.forall_mem_cons.2
        ⟨by simp [a.2], fun n e => (List.mem_cons.1 (o n e)).elim (· ▸ List.mem_cons_self) fun y => .tail _ (.tail _ y)⟩⟩
/-- on a list with no value 0, a graph gives a derived chain -/
theorem read_ok (A : Steps Tb H Sc Tk dc r rt stp tc S G) {B l x} {γ : Files T} (g : G B l x) (k : S.Graph B (γ.st.map (·.2)) l)
    (v : γ.Ok Tb H r rt) (cl : PrunedLedger.Clean H (tc l x)) (z : ∀ c ∈ (γ.read stp l x).calls Tb H dc, c.val H ≠ 0) : (γ.read stp l x).Ok Tb H Sc Tk dc := by
  refine ⟨v.1, v.2.1, fun s m => ?_, fun y m => (v.2.2.2 y m).imp_right fun ⟨a, b, s, c, e⟩ =>
    ⟨a, b, _, List.mem_map_of_mem c, e⟩⟩
  replace z := fun c y => z c (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, m, y⟩))
  obtain ⟨s, w, rfl⟩ := List.mem_map.1 m
  obtain ⟨a, b, c, e⟩ := v.2.2.1 s w
  obtain ⟨d, o⟩ := der A g k.1 cl (List.Subset.refl _) k.1 fun c y => z c (List.mem_append_right _ (by rw [← a] at y; exact y))
  obtain ⟨n, m', i⟩ := k.2 _ (List.mem_map_of_mem w)
  have := o n m'
  rw [(congrArg rt i.2.2).trans e] at this
  exact ⟨b, c, by rw [a]; exact d, (List.mem_cons.1 this).resolve_left (z (.it, _) List.mem_cons_self)⟩
variable [Fintype T.V] {acc ev sz} {X : Sys.L T → Ξ} {Q κ} (Y : S.TwinX acc ev sz X G Q κ)
  (A : Steps Tb H Sc Tk dc r rt stp tc S G) (hT : Tb.Ok) (fl : Γ → Files T) {P : Sys.P T Γ} {D0} (K : S.Keys D0) (fr : Free ev D0)
  (hb : Sys.UptoX sz ev P D0 Q)
variable (S stp X Q) in
/-- the derived chain read from the log -/
noncomputable abbrev rd (γ : Files T) (E : Sys.L T) : DChain := γ.read stp (S.gr E Q (γ.st.map (·.2))) (X E)
variable (S tc X Q) in
/-- the tagged calls and links of the tables read -/
noncomputable abbrev tcs (γ : Files T) (E : Sys.L T) : List Call := tc (S.gr E Q (γ.st.map (·.2))) (X E)
variable (Tb H r rt acc) in
abbrev Passed (γ : Files T) (E : Sys.L T) : Prop := (∀ u ∈ γ.st.map (·.2), acc E u) ∧ γ.Ok Tb H r rt
include Y A K fr hb
theorem any (C : Γ → DChain → Prop) (D : Γ → DChain → List Call) (sub : ∀ γ d, d.calls Tb H dc ⊆ D γ d)
    (h : ∀ γ d, UpTo H (D γ d) (d.Ok Tb H Sc Tk dc → C γ d)) :
    prr P D0 (fun γ E => Passed Tb H r rt acc (fl γ) E ∧ ¬ C γ (rd stp S X Q (fl γ) E)) ≤
      κ + prr P D0 fun γ E => ∃ b, finder H (tcs tc S X Q (fl γ) E ++ (D γ (rd stp S X Q (fl γ) E))) = some b ∧ PrunedLedger.Break H b := by
  refine (prr_or fun γ E x a => ?_).trans (add_le_add (prr_le_pr.trans (Y.rare _ _ _ fr hb)) le_rfl)
  refine (Classical.em _).symm.imp_right fun n => (upTo_iff.2 fun c => upTo_iff.1 (h γ _) (c.mono (List.subset_append_right _ _)) ?_).resolve_left a.2
  obtain ⟨g1, -, g2⟩ := Y.graph _ _ _ (K.ends x) n.1 a.1.1 n.2
  exact read_ok A g2 g1 a.1.2 (c.mono (List.subset_append_left _ _)) fun y m => c.2 y (List.mem_append_right _ (sub _ _ m))
include hT
/-- the supply bound -/
theorem supply (Ns : Γ → List (Full Nat)) :
    prr P D0 (fun γ E => Passed Tb H r rt acc (fl γ) E ∧ ¬ (Covers Tb.P H (fl γ).ch (Ns γ) ∧
      ((forms (fl γ).ch).flatMap fun x => x.2.shows ++ [x.2.cms]).Nodup ∧ Apart H (fl γ).ch)) ≤
      κ + prr P D0 fun γ E => let d := rd stp S X Q (fl γ) E
        ∃ b, finder H (tcs tc S X Q (fl γ) E ++ (d.all Tb H dc ++ (Ns γ).flatMap (·.calls H (epochs Tb.P (d.wit Tb H))))) = some b ∧ PrunedLedger.Break H b :=
  any Y A fl K fr hb _ _ (fun _ _ _ m => by simp [DChain.all, m]) fun γ d => derived_covers_apart hT H Sc Tk dc d (Ns γ)
/-- the bound on respending -/
theorem respend (N N' : Γ → Full Nat) (f f' : Γ → Nat) :
    prr P D0 (fun γ E => Passed Tb H r rt acc (fl γ) E ∧ ¬ (((shown Tb.P (fl γ).ch).Pairwise fun a b =>
      ¬ ((a.tg.1 = (N γ).nf H (f γ) ∨ a.tg.2 = (N γ).nf H (f γ)) ∧ (b.tg.1 = (N γ).nf H (f' γ) ∨ b.tg.2 = (N γ).nf H (f' γ)))) ∧
      (Leaf (fl γ).ch ((N γ).cm H) → Leaf (fl γ).ch ((N' γ).cm H) → (N γ).cm H ≠ (N' γ).cm H →
        (N γ).ψ ≠ (N' γ).ψ ∧ (N γ).nf H (f γ) ≠ (N' γ).nf H (f' γ)))) ≤
      κ + prr P D0 fun γ E => ∃ b, finder H (tcs tc S X Q (fl γ) E ++ ((rd stp S X Q (fl γ) E).all Tb H dc ++ (N γ).calls H [f γ, f' γ] ++
        (N' γ).calls H [f' γ])) = some b ∧ PrunedLedger.Break H b :=
  any Y A fl K fr hb _ _ (fun _ _ _ m => by simp [DChain.all, m]) fun γ d => derived_nf_once hT H Sc Tk dc d (N γ) (N' γ) (f γ) (f' γ)
theorem preempt (ρ : Γ → M.Row) (ℓ : Γ → Nat) (Z : Γ → WForm) :
    prr P D0 (fun γ E => Passed Tb H r rt acc (fl γ) E ∧ ¬ (M.AtAnchor Tb H (ρ γ) ((rd stp S X Q (fl γ) E).wit Tb H) (ℓ γ) (Z γ) →
      (∀ N ∈ (Z γ).ins, Credited Tb.P H (fl γ).ch N) → Unused (fl γ).ch (Z γ).eff.id →
      ∀ x ∈ forms (fl γ).ch, ¬ Meets x.2 (Z γ).toForm)) ≤ κ + prr P D0 fun γ E => let d := rd stp S X Q (fl γ) E
        ∃ b, finder H (tcs tc S X Q (fl γ) E ++ (d.all Tb H dc ++ formCalls Tb H (Tb.par (ρ γ)) d.ch (Z γ) ++
          (Z γ).ins.flatMap (·.calls H (epochs Tb.P (d.wit Tb H))))) = some b ∧ PrunedLedger.Break H b :=
  any Y A fl K fr hb _ _ (fun _ _ _ m => by simp [DChain.all, m]) fun γ d => derived_no_meet hT H Sc Tk dc d (ρ γ) (ℓ γ) (Z γ)
/-- **display**: the chain read is witnessed, shows the files' chain, and no form departs from the display R -/
theorem display (R : Γ → Press) : prr P D0 (fun γ E => Passed Tb H r rt acc (fl γ) E ∧ ¬ (let w := (rd stp S X Q (fl γ) E).wit Tb H
      w.pub = (fl γ).ch ∧ M.Wd Tb H w ∧ M.SeenTxMatch Tb H w (R γ))) ≤ κ + prr P D0 fun γ E =>
      ∃ b, finder H (tcs tc S X Q (fl γ) E ++ ((rd stp S X Q (fl γ) E).all Tb H dc ++ (R γ).calls Tb H)) = some b ∧ PrunedLedger.Break H b :=
  any Y A fl K fr hb (fun γ d => (d.wit Tb H).pub = d.ch ∧ M.Wd Tb H (d.wit Tb H) ∧ M.SeenTxMatch Tb H (d.wit Tb H) (R γ))
    (fun γ d => d.all Tb H dc ++ (R γ).calls Tb H) (fun _ _ _ m => by simp [DChain.all, m]) fun γ d => upTo_iff.2 fun C k =>
      ⟨d.wit_pub, d.wd hT C k (fun _ m => by simp [DChain.all, m]), M.seen_tx_match hT (C.mono (by intro; simp [DChain.all]; tauto))⟩
/-- devices are code, so the log is the machine's own; the last event is a forgery among the slots read -/
theorem theft (hl : ∀ r ∈ Tb.rows, 1 ≤ r.lam) (runs : Γ → List Press) (lost : Γ → M.Row → Nat × Nat → Prop) (o : Γ → OwnNamed)
    (f : Γ → Nat) : prr P D0 (fun γ E => Passed Tb H r rt acc (fl γ) E ∧ (∀ R ∈ runs γ, R.Ok Tb H) ∧
      (o γ).1.Of H ((o γ).2.1.avk H) (o γ).2.2 ∧ ∃ x ∈ forms (fl γ).ch, (o γ).1.nf H (f γ) ∈ x.2.shows ∧
      (o γ).2.1.Safe (lost γ (Tb.row x.1)) ∧ ¬ ∃ R ∈ runs γ, R.avk = (o γ).2.1.avk H ∧ R.eff = x.2.eff ∧
        ∃ v, R.Lists { (o γ).1.note H with v := v } ∧ (Leaf (fl γ).ch ((o γ).1.cm H) → v = (o γ).1.v)) ≤
      κ + prr P D0 (fun γ E => ∃ b, finder H (tcs tc S X Q (fl γ) E ++ ((rd stp S X Q (fl γ) E).all Tb H dc ++ (runs γ).flatMap (·.calls Tb H) ++
        [o γ].flatMap (·.calls H [f γ]))) = some b ∧ PrunedLedger.Break H b) +
      prr P D0 fun γ E => let d := rd stp S X Q (fl γ) E; ∃ s ∈ d.st,
        ¬ Unforged Tb H Sc Tk (d.calls Tb H dc) (Tb.row s.h).file s.ds (runs γ) (lost γ (Tb.row s.h)) (o γ).2.1 := by
  have := any Y A fl K fr hb (fun γ d => (∀ R ∈ runs γ, R.Ok Tb H) → (o γ).1.Of H ((o γ).2.1.avk H) (o γ).2.2 →
      ∀ x ∈ forms d.ch, (o γ).1.nf H (f γ) ∈ x.2.shows → d.Fine Tb H Sc Tk dc (runs γ) (lost γ) (o γ).2.1 x.1 →
      ∃ R ∈ runs γ, R.avk = (o γ).2.1.avk H ∧ R.eff = x.2.eff ∧
        ∃ v, R.Lists { (o γ).1.note H with v := v } ∧ (Leaf d.ch ((o γ).1.cm H) → v = (o γ).1.v))
    (fun γ d => d.all Tb H dc ++ (runs γ).flatMap (·.calls Tb H) ++ [o γ].flatMap (·.calls H [f γ])) (fun _ _ _ m => by simp [DChain.all, m]) fun γ d =>
    (derived_safe_account hT H Sc Tk dc hl d (runs γ) (lost γ) (o γ) (f γ)).imp_left fun h k u w => h ⟨k, u, by simpa using w⟩
  refine (prr_or fun γ E _ y => ?_).trans (add_le_add this le_rfl)
  obtain ⟨a, b, c, x, m, n, s, t⟩ := y
  refine (Classical.em _).symm.imp_left fun u => ⟨a, fun h => t (h b c x m n ⟨s, fun y i e => by_contra fun z => u ⟨y, i, ?_⟩⟩)⟩
  rwa [e]
end LazyTwins.Stamp
#print axioms LazyTwins.Stamp.supply
#print axioms LazyTwins.Stamp.respend
#print axioms LazyTwins.Stamp.preempt
#print axioms LazyTwins.Stamp.display
#print axioms LazyTwins.Stamp.theft
