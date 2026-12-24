import MoulinBinary.OutJoin
import MoulinBinary.BatchCoordStmt
/-! The statement on tables, on machine code. -/
namespace Threshold.Moulin.Out
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor On
variable {ι ι' ε : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {D : ι' → Binary ε} {phaseEntry : ε → Lang.Proc}
  {tr : ι → Entry → Processor.Place → List Nat → Tr} {W : Num → Com} {O : Oracle} {w : World Store} {c : Copies} {m m' : Nat → Machine XQ Store}

/-- m answers short calls as m', unless m' faults. -/
def Echoes (O : Oracle) (W : Num → Com) (w : World Store) (m m' : Nat → Machine XQ Store) : Prop := ∀ p a, ∃ r,
  Gives O (answerOn m' W w p a) r ∧ (Upto (2 ^ 32) a → r.2.2 = true ∨ Gives O (answerOn m W w p a) r)
theorem echoes_text : Echoes O W w (fun _ => prog code) fun _ => prog code := fun p a => by
  unfold answerOn
  split
  · exact ⟨_, (events_gives O _ _).map _, fun _ => .inr ((events_gives O _ _).map _)⟩
  · exact ⟨_, rfl, fun _ => .inr rfl⟩
theorem echoes_of (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) {X : Nat → Picks ι Entry} (hX : ∀ j, (X j).Ok B code)
    (hw : Short w) : Echoes O W w (fun j => roving B code (X j)) fun _ => prog code := fun p a => by
  unfold answerOn
  cases e : w.input W p .batch 0 a with
  | none => exact ⟨_, rfl, fun _ => .inr rfl⟩
  | some x =>
    refine ⟨_, (events_gives O _ _).map _, fun u => ?_⟩
    refine (like_of (O := O) (hB _) (hX p.2 .hear [[], [], a, x.1, x.2, []]) (e := .hear) nofun ([], []) (a := a) (b := x.1) (c := x.2) (d := []) (by
      simp only [List.forall_mem_cons]
      exact ⟨.nil, .nil, u, (hw.file e).1.mono (by decide), (hw.file e).2.mono (by decide), .nil, nofun⟩)).imp decide_eq_true fun ⟨v, g, e1, _, e3⟩ => ?_
    have := g.map fun l => (heard l, (), decide (wrong l))
    rwa [e1, e3] at this
theorem index_lt (v : Fin 128) : v.val < 256 := Nat.lt_trans v.isLt (by decide)
theorem row_upto (h : Upto (2 ^ 31) c.name.nat) (v : Fin 128) : Upto (2 ^ 32) (c.name.nat ++ [v.val, 0]) :=
  (h.append (Upto.cons (index_lt v) (Upto.cons (by decide) (Upto.nil (n := 0))))).mono (by decide)
attribute [local irreducible] answerOn Threshold.hash
theorem kept_apes (h : Echoes O W w m m') (k) : ∃ r, Gives O (c.kept m' W w k) r ∧
    (Upto (2 ^ 31) (c.name ++ k.2.2.1 ++ k.2.2.2).nat → r.2 = true ∨ Gives O (c.kept m W w k) r) := by
  obtain ⟨r, g, t⟩ := h (c.d, k.1) (c.name.nat ++ k.1.val :: if k.1 = c.i then [0] else [4, c.i.val] ++ k.2.2.1.nat ++ k.2.2.2.nat)
  refine ⟨_, (Lang.hash_gives ..).bind (g.bind rfl), fun u => (t ?_).imp_right fun y => (Lang.hash_gives ..).bind (y.bind rfl)⟩
  have l := u.1
  simp only [Octets.nat, List.length_map, List.length_append] at l
  split
  · exact row_upto (Upto.nat (by omega)) _
  · exact ((Upto.nat (Nat.le_refl _)).append (Upto.cons (index_lt _) (((Upto.cons (by decide) (Upto.cons (index_lt _) (Upto.nil (n := 0)))).append
      (Upto.nat (Nat.le_refl _))).append (Upto.nat (Nat.le_refl _))))).mono (by omega)
attribute [local irreducible] Copies.kept
theorem keepers_ape (h : Echoes O W w m m') : ∀ l : List _, ∃ r, Gives O (l.mapM (c.kept m' W w)) r ∧
    ((∀ k ∈ l, Upto (2 ^ 31) (c.name ++ k.2.2.1 ++ k.2.2.2).nat) → true ∈ r.unzip.2 ∨ Gives O (l.mapM (c.kept m W w)) r)
  | [] => ⟨[], rfl, fun _ => .inr rfl⟩
  | k :: l => by
    obtain ⟨a, g, t⟩ := kept_apes (c := c) h k
    obtain ⟨r, g', t'⟩ := keepers_ape h l
    rw [mapM_cons', mapM_cons']
    refine ⟨a :: r, g.bind (g'.map _), fun u => ?_⟩
    rw [List.unzip_cons]
    exact (t (u k List.mem_cons_self)).elim (fun e => .inl (List.mem_cons.2 (.inl e.symm))) fun e =>
      (t' fun j q => u j (List.mem_cons_of_mem _ q)).imp (List.mem_cons_of_mem _) fun e' => e.bind (e'.map _)
theorem misheld_apes (h : Echoes O W w m m') (P P' : Player Unit) : ∃ b, Gives O (misheld m' W c w P') b ∧ (w.flag = true → b = true) ∧
    (Upto (2 ^ 31) c.name.nat → (∀ k ∈ c.ks, Upto (2 ^ 31) (c.name ++ k.2.2.1 ++ k.2.2.2).nat) → b = true ∨ Gives O (misheld m W c w P) b) := by
  obtain ⟨r, g1, t1⟩ := h (c.d, c.i) (c.name.nat ++ [c.i.val, 0])
  obtain ⟨r', g2, t2⟩ := h (c.d, c.j) (c.name.nat ++ [c.j.val, 0])
  obtain ⟨v, g3, t3⟩ := keepers_ape (c := c) h (c.ks.take 128)
  refine ⟨_, g1.bind (g2.bind (g3.bind rfl)), fun f => decide_eq_true (.inl (List.mem_cons.2 (.inl f.symm))), fun a b => ?_⟩
  rcases t1 (row_upto a _) with e1 | e1
  · exact .inl (decide_eq_true (.inl (.tail _ (List.mem_cons.2 (.inl e1.symm)))))
  rcases t2 (row_upto a _) with e2 | e2
  · exact .inl (decide_eq_true (.inl (.tail _ (.tail _ (List.mem_cons.2 (.inl e2.symm))))))
  exact (t3 fun k q => b k (List.mem_of_mem_take q)).imp (fun e => decide_eq_true (.inl (.tail _ (.tail _ (.tail _ e))))) fun e3 =>
    e1.bind (e2.bind (e3.bind rfl))
def noCopies : Copies := ⟨0, 0, 0, 0, 0, [], [], []⟩
theorem tables_on (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (hD : ∀ i, ∃ F, InPlace (D i) phaseEntry (fun _ => False) F)
    (hN : ∀ e, Tidy fun _ => phaseEntry e) {red} (g : Tables (fun e => opened (code e)) red) : TablesOn B code D phaseEntry (reduceOn tr noCopies red) := by
  refine bounded_on hB hT hD hN _ g (fun O W c w X _ P _ hw hX _ hs _ => ?_) fun O W c w _ f => ?_
  · obtain ⟨b, u, -, v⟩ := misheld_apes (c := c) (echoes_of (O := O) (W := W) hB hX hw) P (halt P)
    rw [gives_under u]
    rcases v (hs _ List.mem_cons_self) fun k q => hs _ (List.mem_cons_of_mem _ (List.mem_map_of_mem q)) with e | e
    · rw [e, ind_true]; exact le_one _
    · exact le_of_eq' (gives_under e _)
  · obtain ⟨b, u, v, -⟩ := misheld_apes (c := c) (echoes_text (O := O) (W := W) (w := w) (code := code)) (.ret []) (.ret [])
    rw [gives_under u, v f, ind_true]
end Threshold.Moulin.Out
