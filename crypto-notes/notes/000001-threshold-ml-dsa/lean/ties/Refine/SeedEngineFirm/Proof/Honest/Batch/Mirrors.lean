import Refine.SeedEngineFirm.Proof.Honest.Batch.Steps
/-! # Honest batches: each point of a mirror is that which it forms from its memory -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Parts
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem operand_bit local_bit)
open Refine.SeedEngineFirm.Proof.Safe (batch_of flows moves mem_moves has_public public_in link_ok now_eq no_second bang_set bang_sub)
open Rows (linear_congr add_left allDrawn_eq drawnAt halts_loop Fed coefficient_lt formed_eq formable_fed)
variable {aes : Cipher} {k : keys.Keys} {P : Plan} {b : Bool} {j w : ℕ} {y m m' : Mem} {x : Member} {g : Glass}

/-- The point of w in m is that which a holder or a shadow forms from m, where y holds what the holder draws. -/
structure Made (P : Plan) (b : Bool) (j : ℕ) (y m : Mem) (w : ℕ) : Prop where
  kept : ∀ a ∈ keptAs P w, if b then (Check.shownAt P m a.1).There ∧ m.points w = (m.points a.2).add (Check.shownAt P m a.1)
    else m.points w = m.points a.2
  drawn : SeedEngineFirm.IsDrawn P w → if b then m.points w = zeroAt P w else m.points w = y.points w ∧ m.values w = y.values w
  set : ∀ U, (node P w).op = .OfSet U → if b then m.points w = zeroAt P w
    else m.points w = ofSet P j w U.val (m.values w) ∧ (Knows P w j → (m.values w).There)
  sum : Local (node P w).op → (∀ U, (node P w).op ≠ .OfSet U) →
    Fed (node (bent P b) w) m ∧ m.points w = linear (node (bent P b) w) m.points m.publics
theorem set_zero (N : NodeOk P w) (hj : j < P.terms.n.val) (hn : P.terms.n.val ≤ 31) {U} (e : (node P w).op = .OfSet U) (kn : ¬ Knows P w j) (u v : Vec) :
    ofSet P j w U.val u = ofSet P j w U.val v := by
  have N := N.2.2.2.2
  rw [e] at N
  have zero : phi (pointE (deg P)) (slotE P.terms (node P w).slot.val) U.val j = 0 := by
    refine Finset.prod_eq_zero (i := j) (SeedEngine.Proof.mem_members.2 ⟨by omega, ?_⟩) (by simp)
    rw [Knows, N.2.2, Nat.sub_sub, Nat.add_comm 1, Nat.testBit_two_pow_sub_succ N.2.1] at kn
    simpa [hj] using kn
  simp only [ofSet, zero, mul_zero]
/-- m' holds all points and public vectors of m, its values on sets, and its values on drawn wires with points. -/
structure Over (P : Plan) (m m' : Mem) : Prop where
  points : ∀ w, (m.points w).There → m'.points w = m.points w
  publics : ∀ p, (m.publics p).There → m'.publics p = m.publics p
  values : ∀ w, SeedEngineFirm.IsDrawn P w ∧ (m.points w).There ∨ (∃ U, (node P w).op = .OfSet U) ∧ (m.values w).There → m'.values w = m.values w
theorem Made.over (F : FirmOk P) (hj : j < P.terms.n.val) (hw : w < P.nodes.val.length) (h : Made P b j y m w) (t : (m.points w).There)
    (O : Over P m m') : Made P b j y m' w := by
  refine ⟨fun a ha => ?_, fun d => ?_, fun U e => ?_, fun l no => ?_⟩ <;> rw [O.points w t]
  · have q := h.kept a ha
    split at q
    · have : Check.shownAt P m' a.1 = Check.shownAt P m a.1 := by
        have := q.1
        unfold Check.shownAt at this ⊢
        cases e : (step P a.1).public <;> rw [e] at this
        exacts [rfl, O.publics _ this]
      rwa [if_pos ‹_›, this, O.points _ (add_left (q.2 ▸ t))]
    · rwa [if_neg ‹_›, O.points _ (q ▸ t)]
  · rw [O.values w (.inl ⟨d, t⟩)]; exact h.drawn d
  · have q := h.set U e
    split at q
    · rwa [if_pos ‹_›]
    by_cases c : (m.values w).There
    · rwa [if_neg ‹_›, O.values w (.inr ⟨⟨U, e⟩, c⟩)]
    · rw [if_neg ‹_›]
      exact ⟨q.1.trans (set_zero (F.nodes w hw) hj F.n_le e (mt q.2 c) ..), fun k => absurd (q.2 k) c⟩
  · obtain ⟨f, e⟩ := h.sum l no
    exact ⟨⟨fun a ha => O.points a (f.1 a ha) ▸ f.1 a ha, fun p hp => O.publics p (f.2 p hp) ▸ f.2 p hp⟩,
      e.trans (linear_congr (fun a ha => O.points a (f.1 a ha)) fun p hp => O.publics p (f.2 p hp)).symm⟩
theorem bent_local (hw : w < P.nodes.val.length) : Local (node (bent P b) w).op ↔ Local (node P w).op := by
  rw [Mirror.bent_node hw]
  cases b
  · simp only [Mirror.bentNode, bentOp, Bool.false_eq_true, if_false]
    split <;> simp_all [Local]
  · rfl
theorem one_made (hP : Mirrored g.plan) (hw : w < g.plan.nodes.val.length) {i g'} (e : g.formOne i w = some g') (hi : g.shadow = false → i = j)
    (hy : g.shadow = false → SeedEngineFirm.IsDrawn g.plan w → g.mem.points w = y.points w ∧ g.mem.values w = y.values w) :
    Made g.plan g.shadow j y g'.mem w ∧ (∀ u ≠ w, g'.mem.points u = g.mem.points u) ∧ g'.mem.publics = g.mem.publics ∧
      g'.mem.values = g.mem.values ∧ (g.shadow = false → SeedEngineFirm.IsDrawn g.plan w → g' = g) := by
  have put (v : Vec) : (g.setPoint w v).mem.points w = v ∧ (∀ u ≠ w, (g.setPoint w v).mem.points u = g.mem.points u) ∧
      (g.setPoint w v).mem.publics = g.mem.publics ∧ (g.setPoint w v).mem.values = g.mem.values := ⟨update_self .., fun u c => update_of_ne c .., rfl, rfl⟩
  have kept {m : Mem} {a} (q : keptAs g.plan w = some a) (h : if g.shadow then (Check.shownAt g.plan m a.1).There ∧
      m.points w = (m.points a.2).add (Check.shownAt g.plan m a.1) else m.points w = m.points a.2) :
      Made g.plan g.shadow j y m w ∧ ¬ SeedEngineFirm.IsDrawn g.plan w := by
    have s := (hP.kept w a q).2.1
    exact ⟨⟨fun _ c => Option.mem_unique c q ▸ h, fun ⟨_, _, c⟩ => by simp [s] at c, fun _ c => by simp [s] at c, fun c => by simp [s, Local] at c⟩,
      fun ⟨_, _, c⟩ => by simp [s] at c⟩
  unfold Glass.formOne at e
  dsimp only at e
  split at e <;> rename_i q <;> split_ifs at e <;> cases e
  · rename_i a s t
    obtain ⟨c, d⟩ := kept (m := (g.setPoint w ((g.mem.points a.2).add (Check.shownAt g.plan g.mem a.1))).mem) q (by
      rw [if_pos s, (put _).1, (put _).2.1 _ (hP.kept w a q).1.ne]; exact ⟨t, rfl⟩)
    exact ⟨c, (put _).2.1, rfl, rfl, fun _ t => absurd t d⟩
  · rename_i a s
    obtain ⟨c, d⟩ := kept (m := (g.setPoint w (g.mem.points a.2)).mem) q (by rw [if_neg s, (put _).1, (put _).2.1 _ (hP.kept w a q).1.ne])
    exact ⟨c, (put _).2.1, rfl, rfl, fun _ t => absurd t d⟩
  · rename_i s
    refine ⟨⟨by simp [q], fun _ => by rw [if_pos s.1, (put _).1], fun _ _ => by rw [if_pos s.1, (put _).1], fun l no => ?_⟩,
      (put _).2.1, rfl, rfl, by simp [s.1]⟩
    rcases s.2 with ⟨_, _, c⟩ | ⟨U, c⟩
    exacts [by simp [c, Local] at l, absurd ((Mirror.bent_ofSet ..).1 c) (no U)]
  · rename_i s d
    have sh : g.shadow = false := by simpa [d] using s
    obtain ⟨_, _, c⟩ := id d
    exact ⟨⟨by simp [q], fun _ => by simpa [sh] using hy sh d, by simp [c], by simp [c, Local]⟩, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl⟩
  rename_i s d f
  by_cases o : ∃ U, (node g.plan w).op = .OfSet U
  · obtain ⟨U, o⟩ := o
    have o' : (node g.bent w).op = .OfSet U := (Mirror.bent_ofSet ..).2 o
    have sh : g.shadow = false := by simpa [o'] using s
    have f := f.2
    simp only [Formable, formed, o'] at f ⊢
    refine ⟨⟨by simp [q], fun c => absurd c d, fun U' c => ?_, fun _ no => absurd o (no U)⟩, fun u c => update_of_ne c .., trivial, trivial,
      fun _ c => absurd c d⟩
    obtain rfl : U = U' := by simpa [o] using c
    rw [if_neg (by simp [sh]), ← hi sh]
    dsimp only
    rw [update_self]
    refine ⟨by simp [ofSet, Glass.bent], fun c => f ?_⟩
    simpa [Knows, Glass.bent, Mirror.bent_node hw, Mirror.bentNode, sh, o] using c
  · have no := not_exists.1 o
    have no' (U) : (node g.bent w).op ≠ .OfSet U := fun c => no U ((Mirror.bent_ofSet ..).1 c)
    obtain ⟨a, c, -⟩ := formed_eq (P := g.bent) (m := g.mem) (j := i) no'
    have op {u} (hu : u ∈ operands (node g.bent w).op) : (formed g.bent g.mem w i).points u = g.mem.points u := by
      rw [a, update_of_ne (Terms.before (hP.framed.nodes w hw) u (Mirror.bent_operands hw ▸ hu)).ne]
    have F := formable_fed no' f.2
    refine ⟨⟨by simp [q], fun c => absurd c d, fun U c => absurd c (no U), fun _ _ => ⟨⟨fun u hu => op hu ▸ F.1 u hu, c ▸ F.2⟩, ?_⟩⟩,
      fun u t => by rw [a, update_of_ne t], c, ?_, fun _ c => absurd c d⟩
    · exact (congrFun a w).trans ((update_self ..).trans (by rw [c]; exact (linear_congr (fun _ => op) fun _ _ => rfl).symm))
    · unfold formed; dsimp only; split
      · rfl
      · exact if_neg (by cases c : g.shadow <;> simp [Knows, Glass.bent, Mirror.bent_node hw, Mirror.bentNode, c, o])
/-- The invariant of a mirror on the batch x. -/
structure Clear (x : Member) (j : ℕ) (y : Mem) (g : Glass) : Prop where
  plan : g.plan = x.plan
  made : ∀ w < x.plan.nodes.val.length, (g.mem.points w).There → Made x.plan g.shadow j y g.mem w
  publics : ∀ p < x.plan.publics.val.length, (g.shadow = true ∨ (shown x.plan p).given → (g.mem.publics p).There → g.mem.publics p = x.mem.publics p) ∧
    (g.shadow = false → (g.mem.publics (p + x.plan.publics.val.length)).There → g.mem.publics (p + x.plan.publics.val.length) = x.mem.publics p)
  values : ∀ w U, (node x.plan w).op = .OfSet U → (g.mem.values w).There → g.mem.values w = x.mem.values w
section
variable (F : FirmOk x.plan) (hj : j < x.plan.terms.n.val)
include F hj
theorem Clear.over (C : Clear x j y g) (O : Over x.plan g.mem m)
    (new : ∀ w < x.plan.nodes.val.length, ¬ (g.mem.points w).There → (m.points w).There → Made x.plan g.shadow j y m w) :
    ∀ w < x.plan.nodes.val.length, (m.points w).There → Made x.plan g.shadow j y m w := fun w hw t => by
  by_cases c : (g.mem.points w).There
  exacts [(C.made w hw c).over F hj hw c O, new w hw c t]
theorem Clear.setPublic (C : Clear x j y g) {p q} (hp : p < x.plan.publics.val.length)
    (e : q = p ∧ (g.shadow = true ∨ (shown x.plan p).given) ∨ q = p + x.plan.publics.val.length ∧ g.shadow = false) :
    Clear x j y (g.setPublic q (x.mem.publics p)) := by
  have same : (g.mem.publics q).There → g.mem.publics q = x.mem.publics p := by
    rcases e with ⟨rfl, e⟩ | ⟨rfl, e⟩
    exacts [(C.publics _ hp).1 e, (C.publics _ hp).2 e]
  refine ⟨C.plan, Clear.over (g := g) F hj C ⟨fun _ _ => rfl, fun u t => ?_, fun _ _ => rfl⟩ fun _ _ n t => absurd t n,
    fun u hu => ⟨fun s => ?_, fun s => ?_⟩, C.values⟩ <;>
    dsimp only [Glass.setPublic] at *
  · by_cases c : u = q
    exacts [by subst c; rw [update_self, same t], update_of_ne c ..]
  · by_cases c : u = q
    · obtain rfl : u = p := by omega
      rw [← c, update_self]; exact fun _ => rfl
    · rw [update_of_ne c]; exact (C.publics u hu).1 s
  · by_cases c : u + x.plan.publics.val.length = q
    · obtain rfl : u = p := by omega
      rw [← c, update_self]; exact fun _ => rfl
    · rw [update_of_ne c]; exact (C.publics u hu).2 s
theorem Clear.form (C : Clear x j y g) {keys names wanted} (hk : g.shadow = false → keys.elim 0 (·.me.val) = j ∧ drawnBy aes x.plan keys names = y) :
    Clear x j y (g.form aes keys names wanted).2 := by
  have hP := firmMirrored_holds _ F
  unfold Glass.form
  dsimp only
  split
  swap
  · exact C
  generalize hs : Glass.mk g.plan g.shadow _ = start
  have s1 : start.plan = g.plan ∧ start.shadow = g.shadow ∧ start.mem.publics = g.mem.publics ∧ ∀ w,
      if g.shadow = false ∧ Needs g wanted w ∧ SeedEngineFirm.IsDrawn x.plan w then start.mem.points w = y.points w ∧ start.mem.values w = y.values w
      else start.mem.points w = g.mem.points w ∧ start.mem.values w = g.mem.values w := by
    subst hs
    refine ⟨rfl, rfl, rfl, fun w => ?_⟩
    dsimp only
    rw [C.plan]
    split
    · rw [(hk ‹_ ∧ _›.1).2]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have old {w} (t : ¬ Needs g wanted w ∨ ¬ SeedEngineFirm.IsDrawn x.plan w) := (if_neg fun c => t.elim (· c.2.1) (· c.2.2)).mp (s1.2.2.2 w)
  have there {w} (t : (g.mem.points w).There) : ¬ Needs g wanted w := fun n => (Mirror.needs_iff.1 n).1 t
  have S : Clear x j y start := by
    refine ⟨s1.1.trans C.plan, s1.2.1 ▸ C.over F hj ⟨fun w t => (old (.inl (there t))).1, fun _ _ => s1.2.2.1 ▸ rfl, fun w t => (old (t.imp (there ·.2)
      fun ⟨⟨_, e⟩, _⟩ ⟨_, _, e'⟩ => by simp [e] at e')).2⟩ fun w _ n t => ?_, s1.2.1 ▸ s1.2.2.1 ▸ C.publics, fun w U e => ?_⟩
    · have q := s1.2.2.2 w
      split at q
      swap
      · exact absurd (q.1 ▸ t) n
      rename_i c
      obtain ⟨s, -, _, _, e⟩ := c
      exact ⟨fun a ha => by simpa [e] using (hP.kept w a ha).2.1, fun _ => by simpa [s] using q, by simp [e], by simp [e, Local]⟩
    · rw [(old (.inr fun ⟨_, _, e'⟩ => by simp [e] at e')).2]; exact C.values w U e
  suffices ∀ n ≤ g.plan.nodes.val.length, let s := (List.range n).foldl (Mirror.turn (Needs g wanted) (keys.elim 0 (·.me.val))) (true, start)
      Clear x j y s.2 ∧ s.2.shadow = g.shadow ∧ s.2.mem.values = start.mem.values ∧ ∀ w, n ≤ w → s.2.mem.points w = start.mem.points w from
    (this _ le_rfl).1
  intro n hn
  induction n with
  | zero => exact ⟨S, s1.2.1, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨I, a, v, d⟩ := ih (by omega)
    generalize (List.range n).foldl _ _ = s at *
    unfold Mirror.turn
    split
    swap
    · exact ⟨I, a, v, fun w q => d w (by omega)⟩
    rename_i c
    cases o : s.2.formOne (keys.elim 0 (·.me.val)) n with
    | none => exact ⟨I, a, v, fun w q => d w (by omega)⟩
    | some g' =>
      have lt : n < x.plan.nodes.val.length := C.plan ▸ hn
      obtain ⟨M, o1, o2, o3, o4⟩ := one_made (j := j) (y := y) (I.plan ▸ hP) (I.plan ▸ lt) o (fun t => (hk (a ▸ t)).1) fun t dr => by
        rw [d n le_rfl, v]
        exact (if_pos ⟨a ▸ t, c.2, I.plan ▸ dr⟩).mp (s1.2.2.2 n)
      have sh := (Mirror.formOne_same o).2
      refine ⟨⟨(Mirror.formOne_same o).1.trans I.plan, sh ▸ I.over F hj ⟨fun w t => ?_, fun _ _ => o2 ▸ rfl, fun _ _ => o3 ▸ rfl⟩ fun w _ q t => ?_,
        sh ▸ o2 ▸ I.publics, o3 ▸ I.values⟩, sh.trans a, o3.trans v, fun w q => (o1 w (by omega)).trans (d w (by omega))⟩
      · by_cases e : w = n
        swap
        · exact o1 w e
        subst e
        have q := s1.2.2.2 w
        split at q
        · rename_i z
          exact congrArg (·.mem.points w) (o4 (a.trans z.1) (I.plan ▸ z.2.2))
        · exact absurd c.2 (there (q.1 ▸ d w le_rfl ▸ t))
      · by_cases e : w = n
        exacts [e ▸ I.plan ▸ M, absurd (o1 w e ▸ t) q]
theorem reflects_clear {s} (X : Stands x.plan s x.mem) (me : k.me.val = j) (h : Reflects aes k x g) : Clear x j (allDrawn aes x.plan k [x.rid]) g := by
  induction h with
  | holder => exact ⟨rfl, fun _ _ t => absurd rfl t, fun p _ => ⟨fun s t => absurd (if_neg (by simpa [Glass.holder] using fun _ => s)) t,
      fun _ t => absurd (if_neg (by omega)) t⟩, fun _ _ _ t => absurd rfl t⟩
  | shadow u h => exact ⟨rfl, fun _ _ t => absurd rfl t, fun p _ => ⟨fun _ => h p, nofun⟩, fun _ _ _ t => absurd rfl t⟩
  | picks g p l _ hp e C =>
    refine e ▸ C.setPublic F hj hp (.inl ⟨rfl, .inr ?_⟩)
    rcases X.publics.any hp with q | q
    · rw [e] at q
      generalize s.publics.val[p]! = d at q
      cases d <;> exact q.elim
    · exact q.1.1
  | «show» g p _ hp C => exact C.setPublic F hj hp (by cases g.shadow <;> simp)
  | enter g w U _ e C =>
    refine ⟨C.plan, Clear.over (g := g) F hj C ⟨fun _ _ => rfl, fun _ _ => rfl, fun u t => ?_⟩ fun _ _ n t => absurd t n, C.publics, fun u V q => ?_⟩ <;>
      dsimp only [Glass.setValue] <;> by_cases c : u = w
    · subst c
      rw [update_self, C.values u U e (t.resolve_left fun ⟨⟨_, _, q⟩, _⟩ => by simp [e] at q).2]
    · exact update_of_ne c ..
    · subst c; rw [update_self]; exact fun _ => rfl
    · rw [update_of_ne c]; exact C.values u V q
  | give g w v _ e n C =>
    refine ⟨C.plan, Clear.over (g := g) F hj C ⟨fun u t => update_of_ne (fun c : u = w => n (c ▸ t)) .., fun _ _ => rfl, fun _ _ => rfl⟩
      fun u _ q (t : (update g.mem.points w v u).There) => ?_, C.publics, C.values⟩
    obtain rfl : u = w := by_contra fun c => q (by rwa [update_of_ne c] at t)
    exact ⟨fun a ha => by simpa [e] using ((firmMirrored_holds _ F).kept u a ha).2.1, fun ⟨_, _, q⟩ => by simp [e] at q, by simp [e], by simp [e, Local]⟩
  | form g keys names wanted _ hk C => exact C.form F hj fun s => by obtain ⟨rfl, rfl⟩ := hk s; exact ⟨me, rfl⟩
end

end Refine.SeedEngineFirm.Honest.Parts
