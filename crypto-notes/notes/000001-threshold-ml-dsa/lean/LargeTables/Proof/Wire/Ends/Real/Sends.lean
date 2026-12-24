import LargeTables.Proof.Wire.Ends.Real.Calm
import LargeTables.Proof.Wire.Ends.Always.Frame

/-! # The steps after the message, on both sides -/
noncomputable section
namespace LargeTables.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Shares)
open MoulinCores (coupled_maps coupled_binds)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key}
variable {s : State R} {B : Rec R} {M : Mem R} {T : Cells R} {m : p.Party → Mine R} {w : Item → Option (p.Party → Mine R → Mine R)}
variable (F : Messages (R := R) g C C' key) (i : Inv g C C' key s B) (hM : M.set = fun _ => none) (pt : Points C' key (stock s m w) s T)
include F i hM pt

theorem calm_list (j l) : Calms g C C' Q ν key s B M T m w (.move (.late (.list j l))) := fun W => by
  simp only [turn, Desk.move, outerTurn, outerMove] at W ⊢
  rw [served_sample, lawWith_sample_seq, _root_.map_bind, toCells_bind, lawWith_seq, law_booked, booked, PMF.bind_map, PMF.bind_map]
  refine coupled_binds _ fun r hr => ?_
  have hb : _ ∈ (booked g C Q s.desk (.list j l)).support := (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  have W := Wp.sample_iff.1 (Wp.bind_iff.1 W) _ hb
  have q := lawWith_leaves (step_quiet C Q _ (.list j l) (by simp) (by simp)) _ r hr
  simp only [comp_apply] at W ⊢
  by_cases e : r.1.1.isSome
  · rw [if_pos e] at W
    rw [if_pos e, if_pos e]
    simp only [Functor.map_map]
    obtain ⟨al, W⟩ := Wp.post_iff.1 (Wp.map_iff.1 W)
    obtain ⟨z, -⟩ | ⟨-, t, ρ, S, z⟩ := Always.booked_list hb
    · rw [show r.1.1 = none from z] at e; cases e
    have k : r.1.2.key = s.desk.book.key := congrArg (·.book.key) z
    rw [show Desk.matrix (R := R) { book := r.1.2, committed := s.desk.committed, shifts := r.2, mine := m } = s.desk.matrix by simp only [Desk.matrix, k]]
    have same := F.send (stock s m w) s T B M j (.list l) l [] i.1 pt (fun y hy => by rw [t.items y hy]; nofun) (.inl rfl)
    dsimp only at same
    refine sends (l := .list l) (q := (m j).send C j [] s.desk.matrix 0 (.list l)) al (.refl T) same fun u T' o => ?_
    exact good _ (W 0 trivial) hM q (.refl ..) o
  · rw [if_neg e] at W
    rw [if_neg e, if_neg e]
    exact .pure (good _ W hM q (.refl ..) (.refl T))

theorem calm_number (j n t) : Calms g C C' Q ν key s B M T m w (.move (.late (.number j n t))) := fun W => by
  simp only [turn, Desk.move, outerTurn, outerMove] at W ⊢
  rw [served_sample, lawWith_sample_seq, _root_.map_bind, toCells_bind, lawWith_seq, law_booked, booked, PMF.bind_map, PMF.bind_map]
  refine coupled_binds _ fun r hr => ?_
  have hb : _ ∈ (booked g C Q s.desk (.number j n t)).support := (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  have W := Wp.sample_iff.1 (Wp.bind_iff.1 W) _ hb
  have q := lawWith_leaves (step_quiet C Q _ (.number j n t) (by simp) (by simp)) _ r hr
  simp only [comp_apply] at W ⊢
  obtain ⟨U, -, ⟨z, -⟩ | ⟨o, chals, D, ρ, ho, -, -, z, z'⟩⟩ := Always.booked_number i.1.keyed hb
  · replace z : r.1.1 = none := z
    rw [z] at W ⊢
    exact .pure (good _ W hM q (.refl ..) (.refl T))
  · replace z : r.1.1 = _ := z
    rw [z] at W ⊢
    simp only [Option.elim, Functor.map_map] at W ⊢
    obtain ⟨al, W⟩ := Wp.post_iff.1 (Wp.map_iff.1 W)
    have k : r.1.2.key = s.desk.book.key := congrArg (·.book.key) z'
    rw [show Desk.matrix (R := R) { book := r.1.2, committed := s.desk.committed, shifts := r.2, mine := m } = s.desk.matrix by simp only [Desk.matrix, k]]
    obtain ⟨oc, -, -, om⟩ := i.1.loc.opened j n o ho
    have va := (i.1.loc.called j _ oc).2.2.1
    have same := F.send (stock s m w) s T B M j (.number (Signer.Using.tossed o.view.list t)) o.view.list chals i.1 pt (fun y hy => by rw [om y hy]; nofun)
      (.inr ⟨Signer.Using.tossed o.view.list t, rfl, va.2.1, va.2.2.1.trans most_le, .inl rfl⟩)
    dsimp only at same
    refine sends (l := .number (Signer.Using.tossed o.view.list t)) (q := (m j).send C j chals s.desk.matrix 0 (.number (Signer.Using.tossed o.view.list t)))
      al (.refl T) same fun u T' o => ?_
    exact good _ (W 0 trivial) hM q (.refl ..) o

theorem calm_release (j n D c π) : Calms g C C' Q ν key s B M T m w (.move (.release j n D c π)) := fun W => by
  simp only [turn, Desk.move, outerTurn, outerMove] at W ⊢
  cases e : s.desk.book.next j n D c with
  | none => rw [e] at W; exact .pure (calm_none hM _ W)
  | some o =>
    rw [e] at W
    simp only [Option.elim] at W ⊢
    obtain ⟨o₀, t, ho, ht, la, ch, cs⟩ := i.1.loc.next_later e
    obtain ⟨oc, oi, -, om⟩ := i.1.loc.opened j n o₀ ho
    have va := (i.1.loc.called j _ oc).2.2.1
    rw [← la.list] at om va
    have marks (y) (hy : y ∈ o.view.list.all) : s.desk.book.mark j y ≠ none := by rw [om y hy]; nofun
    have q := still_quiet C Q s.desk.book (.release j n D c) (by simp) (by simp)
    have fin (ok : Prop) (B' : Rec R) (T' : Cells R) (gr : Off T T') (W : Always C (if ok then (fun u => (some (⟨.release o.view, u⟩ : Message R),
        s.onBook (still C Q s.desk.book (.release j n D c)))) <$> post (.send j (.release o.view) (s.listJob key o.view.list) o.chals) else pure (none, s)) B'
        fun r B' => Inv g C C' key r.2 B') : Coupled (Good g C C' key (stock s m w) s T) 1 0
        (lawWith (ro Cell.law) (toCells g ((fun r : Option (Message R) × Desk R => (r.1, { stock s m w with desk := r.2 })) <$> if ok then
          (fun u => (some u, { s.desk with book := still C Q s.desk.book (.release j n D c), mine := m })) <$>
            (m j).send C j o.chals s.desk.matrix 0 (.release o.view) else pure (none, { s.desk with mine := m }))) T')
        (lawWith (ro Cell.law) (served C C' (if ok then (fun u => (some (⟨.release o.view, u⟩ : Message R),
          s.onBook (still C Q s.desk.book (.release j n D c)))) <$> post (.send j (.release o.view) (s.listJob key o.view.list) o.chals)
          else pure (none, s)) B' M) T') := by
      by_cases h : ok
      · rw [if_pos h] at W
        rw [if_pos h, if_pos h]
        simp only [Functor.map_map]
        obtain ⟨al, W⟩ := Wp.post_iff.1 (Wp.map_iff.1 W)
        have same := F.send (stock s m w) s T B' M j (.release o.view) o.view.list o.chals i.1 pt marks (.inr ⟨_, rfl, va.2.1, va.2.2.1.trans most_le,
          .inr ⟨rfl, (la.form.2 (by simp [cs])).2.1⟩⟩)
        dsimp only at same
        refine sends (l := .release o.view) (q := (m j).send C j o.chals s.desk.matrix 0 (.release o.view)) al gr.1 same fun u T'' o => ?_
        exact good _ (W 0 trivial) hM q (.refl ..) (gr.trans o)
      · rw [if_neg h] at W
        rw [if_neg h, if_neg h]
        exact .pure (good _ W hM (.refl _) (.refl ..) gr)
    by_cases k : j ∈ keepers o.view.list.signers ∧ o.view.counts.length = 1
    swap
    · rw [if_neg k] at W
      rw [if_neg k, if_neg k]
      exact fin True B T (.refl T) W
    rw [if_pos k] at W
    rw [if_pos k, if_pos k, served_post, _root_.map_bind, toCells_bind, lawWith_seq, lawWith_seq]
    obtain ⟨al, W⟩ := Wp.post_iff.1 (Wp.bind_iff.1 W)
    have job : B.jobs (.number (numbered o.view)) = some (s.listJob key o.view.list, o.chals) := by
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mt (i.2.jobs (.number (numbered o.view))).1.1 (ne_empty_of_mem al.1))
      obtain ⟨a, b⟩ := (i.2.jobs _).2 y hy
      have pk := i.1.picks.2 j n o₀ t ho ht
      rw [← la.list, ← ch] at pk
      rw [hy, ← (b t la.toss).unique pk, ← show y.1 = s.listJob key o.view.list from a]
    have law : lawWith (ro Cell.law) (runOps C C' (realO C C' (.test j o.view π) (B, M))) T =
        (lawWith (ro Cell.law) (toCells g (π.holds C o.view j ((m j).numbers o.chals o.view))) T).map
          fun r => ((r.1, B.after C (.test j o.view π) r.1, M), r.2) := by
      have known : Same T (coversWith (fun κ => cell (.cover κ)) o.view : OnCells R (Covers R)) (pure fun a => if a.val < o.view.list.positions.length then
          (T (.cover (position o.view a).kit)).getD 0 else 0) := Same.each_pure fun a => by
        split
        · rename_i lt
          obtain ⟨⟨y, seen⟩, hy⟩ := Option.ne_none_iff_exists'.1 (i.1.marks j _ (marks _ (mem_all_at lt).2))
          obtain ⟨d, hd, -⟩ := pt.named _ y seen hy
          exact .known (by rw [show T (.cover (position o.view a).kit) = some d.2 from hd]; rfl)
        · exact .refl _
      simp only [realO, board, if_pos al, probed, job, Option.elim, runOps_map, false_imp_iff, and_true]
      have ts := F.test (stock s m w) s T j o.view π o.chals i.1 pt marks T (.refl T)
      dsimp only at ts
      rw [lawWith_map, ts]
      congr 1
      split
      · simp only [runOps_bind, runOps_map, id_map', bind_map_left]
        have : runOps C C' (coversO (R := R) o.view) = coversWith (fun κ => cell (.cover κ)) o.view := by
          simp only [coversO, coversWith, runOps_each, runOps_ite, runOps_pure]
          exact congrArg _ (funext fun a => if_congr Iff.rfl (runOps_cell ..) rfl)
        rw [this]
        exact (Same.skip known (.of_eq (runOps_probe ..).symm) T (.refl T)).symm
      · simp only [runOps_bind, runOps_pure, pure_bind, runOps_map, id_map']
        exact congrArg (lawWith _ · T) (runOps_probe ..)
    rw [law, PMF.bind_map]
    exact coupled_binds _ fun r hr => fin r.1 _ r.2 (toCells_off g _ T r hr) (W r.1 trivial)

end LargeTables.Wire.Ends.Real
