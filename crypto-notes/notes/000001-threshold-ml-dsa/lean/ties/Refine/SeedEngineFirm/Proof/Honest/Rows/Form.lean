import Refine.SeedEngineFirm.Proof.Honest.Rows.Typed
/-! # A mirror after form: each wire that it has formed, on its last memory -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
variable {aes : Cipher} {g : Glass} {y m m' : Mem} {w : ℕ} {wanted : List ℕ}

/-- The point of w in m is that which the mirror forms from m, where y holds the drawn points. -/
def Gives (g : Glass) (y m : Mem) (w : ℕ) : Prop :=
  (∃ a ∈ keptAs g.plan w, if g.shadow then (Check.shownAt g.plan m a.1).There ∧ m.points w = (m.points a.2).add (Check.shownAt g.plan m a.1)
    else m.points w = m.points a.2) ∨ keptAs g.plan w = none ∧
  (SeedEngineFirm.IsDrawn g.plan w ∧ m.points w = (if g.shadow then zeroAt g.plan w else y.points w) ∨
    Local (node g.bent w).op ∧ Fed (node g.bent w) m ∧ m.points w = linear (node g.bent w) m.points m.publics)
theorem Gives.keep (hP : Mirrored g.plan) (hw : w < g.plan.nodes.val.length) (h : Gives g y m w) (a : ∀ u ≤ w, m'.points u = m.points u)
    (b : m'.publics = m.publics) : Gives g y m' w := by
  have op {u} (hu : u ∈ operands (node g.bent w).op) : m'.points u = m.points u :=
    a u (Terms.before (hP.framed.nodes w hw) u (Mirror.bent_operands hw ▸ hu)).le
  refine h.imp (fun ⟨c, hc, h⟩ => ⟨c, hc, ?_⟩) (And.imp_right (Or.imp (And.imp_right (a w le_rfl ▸ id)) fun ⟨l, f, e⟩ =>
    ⟨l, ⟨fun u hu => op hu ▸ f.1 u hu, b ▸ f.2⟩, by rw [a w le_rfl, e, b, linear_congr (fun _ => op) fun _ _ => rfl]⟩))
  rwa [Check.shownAt, b, a w le_rfl, a _ (hP.kept w c hc).1.le]
theorem one_gives {j g'} (no : ∀ U, (node g.plan w).op ≠ .OfSet U) (hP : Mirrored g.plan) (hw : w < g.plan.nodes.val.length) (e : g.formOne j w = some g')
    (hy : g.shadow = false → SeedEngineFirm.IsDrawn g.plan w → g.mem.points w = y.points w) :
    Gives g y g'.mem w ∧ (∀ u ≠ w, g'.mem.points u = g.mem.points u) ∧ g'.mem.publics = g.mem.publics := by
  have no' (U) : (node g.bent w).op ≠ .OfSet U := fun c => no U ((Mirror.bent_ofSet ..).1 c)
  have set (v : Vec) : (g.setPoint w v).mem.points w = v ∧ (∀ u ≠ w, (g.setPoint w v).mem.points u = g.mem.points u) ∧
      (g.setPoint w v).mem.publics = g.mem.publics := ⟨update_self .., fun u c => update_of_ne c .., rfl⟩
  unfold Glass.formOne at e
  dsimp only at e
  split at e <;> rename_i q <;> split_ifs at e <;> cases e
  · rename_i a s t
    exact ⟨.inl ⟨a, q, by rw [if_pos s, (set _).1, (set _).2.1 _ (hP.kept w a q).1.ne]; exact ⟨t, rfl⟩⟩, (set _).2⟩
  · rename_i a s
    exact ⟨.inl ⟨a, q, by rw [if_neg s, (set _).1, (set _).2.1 _ (hP.kept w a q).1.ne]⟩, (set _).2⟩
  · rename_i s
    exact ⟨.inr ⟨q, .inl ⟨s.2.resolve_right (not_exists.2 no'), by rw [if_pos s.1, (set _).1]⟩⟩, (set _).2⟩
  · rename_i s d
    have : g.shadow = false := by simpa [d] using s
    exact ⟨.inr ⟨q, .inl ⟨d, by simp [this, hy this d]⟩⟩, fun _ _ => rfl, rfl⟩
  · rename_i f
    obtain ⟨a, b, -⟩ := formed_eq (P := g.bent) (m := g.mem) (j := j) no'
    have op {u} (hu : u ∈ operands (node g.bent w).op) : (formed g.bent g.mem w j).points u = g.mem.points u := by
      rw [a, update_of_ne (Terms.before (hP.framed.nodes w hw) u (Mirror.bent_operands hw ▸ hu)).ne]
    have F := formable_fed no' f.2
    exact ⟨.inr ⟨q, .inr ⟨f.1, ⟨fun u hu => op hu ▸ F.1 u hu, b ▸ F.2⟩, by
      rw [b, linear_congr (fun _ => op) fun _ _ => rfl, a, update_self]⟩⟩, fun u c => by rw [a, update_of_ne c], b⟩
theorem form_gives {keys names} (hP : Mirrored g.plan) (no : ∀ w < g.plan.nodes.val.length, ∀ U, (node g.plan w).op ≠ .OfSet U)
    (hw : ∀ w ∈ wanted, w < g.plan.nodes.val.length) (ok : (g.form aes keys names wanted).1 = true) : let z := (g.form aes keys names wanted).2
    z.plan = g.plan ∧ z.shadow = g.shadow ∧ z.mem.publics = g.mem.publics ∧ (∀ w, ¬ Needs g wanted w → z.mem.points w = g.mem.points w) ∧
      ∀ w, Needs g wanted w → Gives g (drawnBy aes g.plan keys names) z.mem w := by
  unfold Glass.form at ok ⊢
  dsimp only at ok ⊢
  split at ok
  swap
  · cases ok
  rw [if_pos ‹_›]
  generalize drawnBy aes g.plan keys names = y at *
  generalize hs : Glass.mk g.plan g.shadow _ = start at *
  have s1 : start.plan = g.plan ∧ start.shadow = g.shadow ∧ start.mem.publics = g.mem.publics ∧ ∀ w, start.mem.points w =
    if g.shadow = false ∧ Needs g wanted w ∧ SeedEngineFirm.IsDrawn g.plan w then y.points w else g.mem.points w := hs ▸ ⟨rfl, rfl, rfl, fun _ => rfl⟩
  suffices ∀ n ≤ g.plan.nodes.val.length, let s := (List.range n).foldl (Mirror.turn (Needs g wanted) (keys.elim 0 (·.me.val))) (true, start)
      s.1 = true → s.2.plan = g.plan ∧ s.2.shadow = g.shadow ∧ s.2.mem.publics = g.mem.publics ∧
        (∀ w, ¬ (Needs g wanted w ∧ w < n) → s.2.mem.points w = start.mem.points w) ∧ ∀ w < n, Needs g wanted w → Gives g y s.2.mem w by
    obtain ⟨a, b, c, d, e⟩ := this _ le_rfl ok
    exact ⟨a, b, c, fun w n => (d w fun c => n c.1).trans ((s1.2.2.2 w).trans (if_neg fun c => n c.2.1)),
      fun w n => e w (Mirror.needs_lt hP hw n) n⟩
  intro n hn
  induction n with
  | zero => exact fun _ => ⟨s1.1, s1.2.1, s1.2.2.1, fun _ _ => rfl, nofun⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    replace ih := ih (by omega)
    generalize (List.range n).foldl _ _ = s at *
    dsimp only at ih ⊢
    unfold Mirror.turn
    split
    swap
    · rename_i c
      intro t
      obtain ⟨a, b, c', d, e⟩ := ih t
      have nn : ¬ Needs g wanted n := fun q => c ⟨t, q⟩
      exact ⟨a, b, c', fun w q => d w fun z => q ⟨z.1, by omega⟩, fun w q z => e w (lt_of_le_of_ne (by omega) fun c => nn (c ▸ z)) z⟩
    rename_i c
    obtain ⟨a, b, c', d, e⟩ := ih c.1
    cases o : s.2.formOne (keys.elim 0 (·.me.val)) n with
    | none => nofun
    | some g' =>
      obtain ⟨G, o1, o2⟩ := one_gives (y := y) (a ▸ no n hn) (a ▸ hP) (a ▸ hn) o fun sh dr => by
        rw [d n (by omega), s1.2.2.2, if_pos ⟨b ▸ sh, c.2, a ▸ dr⟩]
      refine fun _ => ⟨(Mirror.formOne_same o).1.trans a, (Mirror.formOne_same o).2.trans b, o2.trans c', fun w q => ?_, fun w q z => ?_⟩
      · exact (o1 w fun e => q ⟨e ▸ c.2, by omega⟩).trans (d w fun z => q ⟨z.1, by omega⟩)
      · by_cases h : w = n
        · subst h
          exact (show Gives s.2 = Gives g by unfold Gives Glass.bent; rw [a, b]) ▸ G
        · exact (e w (by omega) z).keep hP (by omega) (fun u hu => o1 u (by omega)) (o2.trans rfl)
theorem form_typed (W : Words64) {keys} {names : Slice (Array U8 64#usize)} (hP : Mirrored g.plan) (h : ∃ M, IsMirror M g) (hk : Serves g.plan keys)
    (hw : ∀ w ∈ wanted, w < g.plan.nodes.val.length) : ∃ M, IsMirror M (g.form aes keys (names.val.map (bytes ·.val)) wanted).2 := by
  obtain ⟨X, A, L⟩ := lawful aes
  obtain ⟨M, h⟩ := h
  have len := Safe.nodup_le (List.nodup_dedup wanted) fun a ha => hw a (List.mem_dedup.1 ha)
  have := g.plan.nodes.property
  have back {a} (ha : a ∈ wanted.dedup) : (Build.word a).val = a := Mirror.word_val (by have := hw a (List.mem_dedup.1 ha); omega)
  have e : nats (Slice.from (wanted.dedup.map Build.word) (by simp; omega)).val = wanted.dedup := by
    rw [Slice.from_val, nats, List.map_map]
    exact (List.map_congr_left fun a ha => back ha).trans (List.map_id _)
  obtain ⟨⟨b, M'⟩, -, r⟩ := WP.spec_imp_exists (formsWires_holds W X aes A L M g keys names (.from (wanted.dedup.map Build.word) (by simp; omega)) hP h hk (by
    intro w q
    have : w.val ∈ wanted.dedup := e ▸ List.mem_map_of_mem q
    exact hw _ (List.mem_dedup.1 this)))
  have n : Needs g wanted.dedup = Needs g wanted := funext fun w => propext ⟨fun h => by
    induction h with
    | wanted a b => exact .wanted (List.mem_dedup.1 a) b
    | read _ a b ih => exact .read ih a b, fun h => by
    induction h with
    | wanted a b => exact .wanted (List.mem_dedup.2 a) b
    | read _ a b ih => exact .read ih a b⟩
  rw [e] at r
  exact ⟨M', by simpa only [Glass.form, n] using r.2.1⟩
/-- All needed wires are there after form. -/
theorem gives_there {M z keys names} (hP : Mirrored g.plan) (no : ∀ w < g.plan.nodes.val.length, ∀ U, (node g.plan w).op ≠ .OfSet U)
    (hw : ∀ w ∈ wanted, w < g.plan.nodes.val.length) (h : IsMirror M z) (e1 : z.plan = g.plan) (e2 : z.shadow = g.shadow)
    (hk : g.shadow = false → keys.isSome) (a : ∀ w, ¬ Needs g wanted w → z.mem.points w = g.mem.points w)
    (b : ∀ w, Needs g wanted w → Gives g (drawnBy aes g.plan keys names) z.mem w) (w) (n : Needs g wanted w) : (z.mem.points w).There := by
  induction w using Nat.strong_induction_on with | h w ih =>
  have lt := Mirror.needs_lt hP hw n
  rcases b w n with ⟨c, hc, q⟩ | ⟨-, ⟨d, q⟩ | ⟨-, f, q⟩⟩
  · have t : (z.mem.points c.2).There := by
      by_cases m : Needs g wanted c.2
      · exact ih _ (hP.kept w c hc).1 m
      · rw [a _ m]; by_contra t; exact m (.read n (by simp [Glass.reads, show keptAs g.plan w = some c from hc]) t)
    split at q
    swap
    · exact q ▸ t
    obtain ⟨-, -, ha, -, u, eu, hu⟩ := Mirror.kept_place (p := c.1) (a := c.2) hP.framed hc
    obtain ⟨l, el⟩ := Mirror.bent_shownLow (b := z.shadow) hP hu.1
    have hd := (Mirror.stands h).publics.at (e1 ▸ l) (e1 ▸ el ▸ hu.2.2.2)
    rw [e1, el, hu.2.1, hu.2.2.1, Mirror.bent_deg] at hd
    have hp := Mirror.point_of h (e1 ▸ ha.1)
    rw [e1, ha.2.1, ha.2.2] at hp
    simp only [Check.shownAt, eu, Option.elim] at q
    exact q.2 ▸ Mirror.add_there hp hd t q.1
  · rw [q]
    split
    · unfold zeroAt; split
      exacts [by simp [Vec.There], (Vec.has_zero _ _).there]
    · obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.1 (hk (by simp_all))
      exact Mirror.drawn_there d
  · have S := Mirror.stands h
    rw [e1, e2] at S
    exact q ▸ Mirror.linear_there S (lt.trans_eq Mirror.bent_len.symm) (Mirror.bent_near hP lt fun _ => no w lt).rules f.1 f.2

end Refine.SeedEngineFirm.Honest.Rows
