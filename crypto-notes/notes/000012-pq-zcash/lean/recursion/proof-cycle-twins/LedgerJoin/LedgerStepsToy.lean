import LedgerJoin.LightTwinLedger
import LedgerJoin.FreeAnchorToy
import Twins.LightTwinAnyApp
/-! The premise Steps can be met for light twins joined to the pruned ledger model: a light twin whose tables hold a move of the pruned ledger model, repeat 0 or a child's root,
or open a child's root twice and drop the anchor (a copy, but for a collision). -/
open Classical PrunedLedger PrunedLedger.M PrunedLedger.LedgerResults
noncomputable section
namespace LazyTwins.StampFreeToy
open StampFree Sys
variable (K : Type) [Field K] (Tb : Table) (H : Hash Nat) (Sc : Scheme Nat) (Tk : Tokens) (dc : Nat) (r : M.Row) (a : ℕ)
abbrev St := Step ⊕ ℕ ⊕ ℕ × ℕ × ℕ
abbrev cp (v : ℕ) : St := .inr (.inl v)
def ok : St → List ℕ → Prop
  | .inl s, o => s.Ok Tb H Sc Tk dc r o | .inr (.inl v), o => v ∈ 0 :: o
  | .inr (.inr y), o => H .it [y.1, y.2.1] ∈ o ∧ H .it [y.1, y.2.1] = H .it [y.2.2, 0]
def out : St → ℕ := Sum.elim (·.out H dc) (Sum.elim id fun y => H .it [y.1, 0])
abbrev S : Sys (ApplicationToy.T K St) := ApplicationToy.S (ok Tb H Sc Tk dc r) (out H dc) a (cp 0)
/-- a copy node over each stamp, all moves, and an object with root 0 -/
def plan (d : DChain) : List St :=
  (d.st.map fun s => cp (H .it [s.W Tb H, an Tb H d.ch s.ℓ])) ++ ((d.st.flatMap (·.ds)).map .inl ++ [cp 0])
variable {K}
def tc (l : List (Row (ApplicationToy.T K St))) (_ : Unit) : List Call := l.flatMap fun n => match (n.W.getD ⟨cp 0, 0, 0, []⟩).s with
  | .inr (.inr y) => [(.it, [y.1, y.2.1]), (.it, [y.2.2, 0])] | _ => []
def stp (_ : List (Row (ApplicationToy.T K St))) (n : Row (ApplicationToy.T K St)) (_ : Unit) : Option Step := (n.W.getD ⟨cp 0, 0, 0, []⟩).s.getLeft?
/-- prove the plan, then file each stamp with the newest object of its root, a copy node -/
def hon (d : DChain) : P (ApplicationToy.T K St) (Files (ApplicationToy.T K St)) :=
  (ApplicationToy.hon (out H dc) (plan Tb H d)).bind fun y => .ret ⟨d.ch, d.st.map fun s =>
    (s, ApplicationToy.nd ((y.1.find? (·.1 = H .it [s.W Tb H, an Tb H d.ch s.ℓ])).getD 0)), d.κs⟩
variable {Tb H Sc Tk dc r a}
theorem steps : Steps Tb H Sc Tk dc r id stp tc (S K Tb H Sc Tk dc r a) fun _ _ _ => True := fun B l x _ k c n m => by
  have e : run B ((S K Tb H Sc Tk dc r a).app n.id n.W (((S K Tb H Sc Tk dc r a).frame n.id n.W).kids.map (·.root))) =
      some n.root := by
    clear c
    induction l with
    | nil => cases m
    | cons y l ih => exact (List.mem_cons.1 m).elim (· ▸ k.1.2.2.2.2) (ih trivial k.2.2)
  replace c := c.mono fun _ i => List.mem_flatMap.2 ⟨n, m, i⟩
  obtain ⟨_, a, b⟩ := run_bind_some.1 e
  replace a := run_test.1 a
  replace b := Option.some.inj b
  change out H dc (n.W.getD ⟨cp 0, 0, 0, []⟩).s = n.root at b
  change ok Tb H Sc Tk dc r (n.W.getD ⟨cp 0, 0, 0, []⟩).s _ at a
  unfold stp
  simp only [List.map_id]
  generalize (n.W.getD ⟨cp 0, 0, 0, []⟩).s = s at a b c
  rcases s with _ | _ | ⟨w, x, y⟩
  · exact ⟨a, b⟩
  · exact (show _ = n.root from b) ▸ a
  · cases c.1 _ List.mem_cons_self _ (.tail _ List.mem_cons_self) a.2
    exact (show _ = n.root from b) ▸ .tail _ a.1
/-- **The collision clause is needed**: at a collision an unfolding has a row with no move, so Steps fails with an empty list -/
theorem needs {s w x y} (k : ok Tb H Sc Tk dc r s []) (e : H .it [w, x] = out H dc s) (e' : H .it [w, x] = H .it [y, 0])
    (n : H .it [w, 0] ∉ [0, out H dc s]) :
    ¬ Steps Tb H Sc Tk dc r id stp (fun _ _ => []) (S K Tb H Sc Tk dc r (a + 1)) fun _ _ _ => True := fun A => by
  have o : ok Tb H Sc Tk dc r (.inr (.inr (w, x, y))) [out H dc s] := ⟨e ▸ List.mem_cons_self, e'⟩
  refine n (A (fun _ => some 0) [⟨(.hdr, 0), (), 0, H .it [w, 0], some ⟨.inr (.inr (w, x, y)), 0, 0, [(out H dc s, 0)]⟩⟩,
    ⟨(.hdr, 0), (), 0, out H dc s, some ⟨s, 0, 0, []⟩⟩] () trivial ⟨⟨⟨_, _, rfl, _, rfl, rfl, o, by simp⟩, ?_, trivial, ?_,
      run_bind_some.2 ⟨(), run_test.2 o, rfl⟩⟩, ?_, ⟨⟨_, _, rfl, _, rfl, rfl, k, by simp⟩, ?_, trivial, nofun,
      run_bind_some.2 ⟨(), run_test.2 k, rfl⟩⟩, nofun, trivial⟩ ⟨nofun, nofun⟩ _ List.mem_cons_self) <;>
    simp [ApplicationToy.S, ApplicationToy.cells, ApplicationToy.nd, Row.Is]
/-- such a hash exists, with no value 0 -/
theorem needs_example : ¬ Steps Tb (fun _ l => if l = [1, 0] then 2 else 1) Sc Tk dc r id stp (fun _ _ => [])
    (S K Tb (fun _ l => if l = [1, 0] then 2 else 1) Sc Tk dc r (a + 1)) fun _ _ _ => True :=
  needs (s := .inl (.node 0 [] [] 0)) (w := 1) (x := 1) (y := 0) ⟨nofun, by simp [Takes]⟩ rfl rfl
    (by simp [out, Step.out, Step.call, Call.val])
theorem hon_ends {d : DChain} (k : d.Ok Tb H Sc Tk dc) (w : ∀ s ∈ d.st, Tb.row s.h = r) (l : (plan Tb H d).length ≤ a + 1)
    {D o E} (x : Ends (hon (K := K) Tb H dc d) D o E) : E.length ≤ D.length + 4 * (a + 1) ∧
    ∃ γ ∈ o, γ.ch = d.ch ∧ γ.st.map (·.1) = d.st ∧ Passed Tb H r id ((S K Tb H Sc Tk dc r a).AccBoth ApplicationToy.b0) γ E := by
  have e : ∀ l, Der Tb H Sc Tk dc r l → ApplicationToy.Der (ok Tb H Sc Tk dc r) (out H dc) (l.map .inl ++ [cp 0]) := fun l h => by
    induction l with
    | nil => exact ⟨List.mem_cons_self, trivial⟩
    | cons s l ih => exact ⟨h.1.mono (by intro; simp [out]; exact fun x m e => .inl ⟨x, m, e⟩), ih h.2⟩
  have e' : ∀ (l : List St) (vs : List ℕ), ApplicationToy.Der (ok Tb H Sc Tk dc r) (out H dc) l → vs ⊆ l.map (out H dc) →
      ApplicationToy.Der (ok Tb H Sc Tk dc r) (out H dc) (vs.map cp ++ l) := fun l vs h m => by
    induction vs with
    | nil => exact h
    | cons v vs ih => exact ⟨.tail _ (by rw [List.append_eq, List.map_append]; exact List.mem_append_right _ (m (.head _))),
        ih fun _ x => m (.tail _ x)⟩
  have f : ∀ l ⊆ d.st, Der Tb H Sc Tk dc r (l.flatMap (·.ds)) := fun l m => by
    induction l with
    | nil => trivial
    | cons s l ih => exact (ih fun _ x => m (.tail _ x)).append (w s (m (.head _)) ▸ (k.2.2.1 s (m (.head _))).2.2.1)
  rcases x.of_bind with y | ⟨y, _, x, z⟩
  · cases (ApplicationToy.hon_ends y).1
  cases z
  obtain ⟨i1, i2, i3⟩ := ApplicationToy.hon_ok (s0 := cp 0) (ds := plan Tb H d) (by
    have := e' _ (d.st.map fun s => H .it [s.W Tb H, an Tb H d.ch s.ℓ]) (e _ (f _ fun _ => id)) fun v m => by
      obtain ⟨s, m', rfl⟩ := List.mem_map.1 m
      obtain ⟨t, t1, t2⟩ := List.mem_map.1 (k.2.2.1 s m').2.2.2
      exact List.mem_map.2 ⟨.inl t, List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨s, m', t1⟩)), t2⟩
    rwa [List.map_map] at this) l x.ran
  have g : ∀ s ∈ d.st, ∃ c ∈ y.1, y.1.find? (·.1 = H .it [s.W Tb H, an Tb H d.ch s.ℓ]) = some c ∧
      c.1 = H .it [s.W Tb H, an Tb H d.ch s.ℓ] := fun s m => by
    obtain ⟨c, c1, c2⟩ := List.mem_map.1 (i1 ▸ List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map_of_mem m), rfl⟩ :)
    obtain ⟨c, h⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨c, c1, decide_eq_true c2⟩ :
      (y.1.find? (·.1 = H .it [s.W Tb H, an Tb H d.ch s.ℓ])).isSome)
    exact ⟨c, List.mem_of_find?_eq_some h, h, by simpa using List.find?_some h⟩
  refine ⟨by have := (ApplicationToy.hon_ends x).2; omega, _, rfl, rfl, by simp [Function.comp_def], fun u m => ?_, k.1, k.2.1, fun s m => ?_,
    fun x m => (k.2.2.2 x m).imp_right fun ⟨a, s, c, e⟩ => ⟨a, _, List.mem_map_of_mem c, e⟩⟩
  · rw [List.map_map] at m
    obtain ⟨s, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨c, c1, c2, -⟩ := g s m'
    obtain ⟨j, _, n⟩ := i3 c c1
    simp only [Function.comp, c2, Option.getD_some]
    exact accBoth_ok i2 ⟨ApplicationToy.ver_ok j, nofun, fun _ => trivial⟩ n
  · obtain ⟨s, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨c, -, c2, c3⟩ := g s m'
    exact ⟨w s m', (k.2.2.1 s m').1, (k.2.2.1 s m').2.1, by simp only [c2]; exact c3⟩
variable [Fintype K]
/-- **closed**: the supply bound for any caller with Q calls; only the finder's chance on H is left -/
theorem closed (hT : Tb.Ok) {Γ : Type} (fl : Γ → Files (ApplicationToy.T K St)) (Ns : Γ → List (Full Nat)) {G : P (ApplicationToy.T K St) Γ} {Q}
    (l : Len G Q) : prr G [] (fun γ E => Passed Tb H r id ((S K Tb H Sc Tk dc r a).AccBoth ApplicationToy.b0) (fl γ) E ∧
      ¬ (Covers Tb.P H (fl γ).ch (Ns γ) ∧ ((forms (fl γ).ch).flatMap fun x => x.2.shows ++ [x.2.cms]).Nodup ∧ Apart H (fl γ).ch)) ≤
      Q * ((a + 3) * Q + 8) / Fintype.card K + prr G [] fun γ E => let d := rd stp (S K Tb H Sc Tk dc r a) (fun _ => ()) Q (fl γ) E
        ∃ b, finder H (tcs tc (S K Tb H Sc Tk dc r a) (fun _ => ()) Q (fl γ) E ++
          (d.all Tb H dc ++ (Ns γ).flatMap (·.calls H (epochs Tb.P (d.wit Tb H))))) = some b ∧ PrunedLedger.Break H b :=
  StampFree.supply (ApplicationToy.twin Q).toX steps hT fl ApplicationToy.keys (D0 := []) trivial (fun _ _ x _ s _ =>
    List.countP_le_length.trans (s.length_le.trans (by simpa using l _ _ _ x))) Ns
/-- **Completeness**: a derived chain of one row passes under copy nodes, with no event; the reader returns a derived
chain unless tc is not clean or a listed call has value 0 -/
theorem complete {d : DChain} (k : d.Ok Tb H Sc Tk dc) (w : ∀ s ∈ d.st, Tb.row s.h = r) (l : (plan Tb H d).length ≤ a + 1)
    {Q} (hQ : Q = 4 * (a + 1)) : 1 - (Q * ((a + 3) * Q + 8) : ℝ) / Fintype.card K ≤ prr (hon Tb H dc d) [] fun γ E =>
      γ.ch = d.ch ∧ γ.st.map (·.1) = d.st ∧ Passed Tb H r id ((S K Tb H Sc Tk dc r a).AccBoth ApplicationToy.b0) γ E ∧
      Free (S K Tb H Sc Tk dc r a).EvLast E ∧ let d' := rd stp (S K Tb H Sc Tk dc r a) (fun _ => ()) Q γ E
      PrunedLedger.Clean H (tcs tc (S K Tb H Sc Tk dc r a) (fun _ => ()) Q γ E) → (∀ c ∈ d'.calls Tb H dc, c.val H ≠ 0) → d'.Ok Tb H Sc Tk dc := by
  have Y := ApplicationToy.twin (K := K) (ok := ok Tb H Sc Tk dc r) (out := out H dc) (a := a) (s0 := cp 0) Q
  have := Y.rare _ (hon Tb H dc d) [] trivial fun _ _ x _ s _ =>
    List.countP_le_length.trans (s.length_le.trans (by simpa [hQ] using (hon_ends k w l x).1))
  rw [pr_not, sub_le_comm] at this
  refine this.trans (ex_mono fun o E x => ?_)
  split_ifs with i j <;> try norm_num
  obtain ⟨-, γ, m, h1, h2, h3⟩ := hon_ends k w l x
  exact j ⟨γ, m, h1, h2, h3, i.1, read_ok steps trivial (Y.graph _ _ _ ApplicationToy.keys i.1 h3.1 i.2).1 h3.2⟩
/-- the derived example of the pruned ledger model meets the premises, so it passes Files.Ok and Passed with no event -/
theorem example_ok : let d := M.ToyDerivedChain.d PrunedLedger.ToySizeRuns.H 7 2 0 [M.ToyDerivedChain.up PrunedLedger.ToySizeRuns.H]; let a := (plan M.ToyDerivedChain.T PrunedLedger.ToySizeRuns.H d).length; let Q := 4 * (a + 1)
    let Z := S K M.ToyDerivedChain.T PrunedLedger.ToySizeRuns.H PrunedLedger.ToySizeRuns.S M.ToyDerivedChain.G 1 M.ToyDerivedChain.r a
    d.st ≠ [] ∧ 1 - (Q * ((a + 3) * Q + 8) : ℝ) / Fintype.card K ≤ prr (hon M.ToyDerivedChain.T PrunedLedger.ToySizeRuns.H 1 d) [] fun γ E => γ.ch = d.ch ∧
      γ.st.map (·.1) = d.st ∧ Passed M.ToyDerivedChain.T PrunedLedger.ToySizeRuns.H M.ToyDerivedChain.r id (Z.AccBoth ApplicationToy.b0) γ E ∧ Free Z.EvLast E ∧
      let d' := rd stp Z (fun _ => ()) Q γ E
      PrunedLedger.Clean PrunedLedger.ToySizeRuns.H (tcs tc Z (fun _ => ()) Q γ E) → (∀ c ∈ d'.calls M.ToyDerivedChain.T PrunedLedger.ToySizeRuns.H 1, c.val PrunedLedger.ToySizeRuns.H ≠ 0) → d'.Ok M.ToyDerivedChain.T PrunedLedger.ToySizeRuns.H PrunedLedger.ToySizeRuns.S M.ToyDerivedChain.G 1 :=
  ⟨List.cons_ne_nil _ _, complete M.ToyDerivedChain.good.1 (List.forall_mem_singleton.2 rfl) (Nat.le_succ _) rfl⟩
end LazyTwins.StampFreeToy
#print axioms LazyTwins.StampFreeToy.needs_example
#print axioms LazyTwins.StampFreeToy.closed
#print axioms LazyTwins.StampFreeToy.complete
#print axioms LazyTwins.StampFreeToy.example_ok
