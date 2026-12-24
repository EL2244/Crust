import Refine.SeedEngine.Proof.Run.Base
import Refine.SeedEngineFirm.Proof.Safe.Take
/-! # Firm parties: the steps before a message find what they read -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {me σ : ℕ} {m : Mem} {x : Member} {y : Party}

/-! ## The steps of the engine -/
theorem bang_set {l : List (List ℕ)} {i j : ℕ} {a : List ℕ} : (l.set i a)[j]! = if j = i ∧ i < l.length then a else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split <;> split <;> simp_all
theorem bang_sub {l : List (List ℕ)} {i w : ℕ} (h : w ∈ l[i]!) : i < l.length ∧ l[i]! ∈ l := by
  by_cases c : i < l.length
  · exact ⟨c, bang_mem c⟩
  · rw [getElem!_neg l i c] at h; cases h
theorem form_at (h : FirmOk y.plan) (s : Shaped y.plan y.mem) (A : Waits y.plan y.me y.mem y.waiting y.done y.done) :
    Grows y.plan σ y.mem y.form.mem ∧ Waits y.plan y.me y.form.mem y.form.waiting y.done y.done := by
  have hl : ∀ w ∈ y.waiting[y.done]!, w < y.plan.nodes.val.length ∧ Local (node y.plan w).op := fun w h => A.1 _ (bang_sub h).2 w h
  obtain ⟨g, h1, -, h3⟩ := form_pass (me := y.me) (σ := σ) h.toFramed _ hl y.mem [] s
  refine ⟨g, fun l hm w hw => ?_, fun w a b l => ?_⟩
  · rcases List.mem_or_eq_of_mem_set hm with c | rfl
    · exact A.1 l c w hw
    · exact hl w ((h1 w hw).resolve_left (by simp))
  · rcases A.2 w a b l with c | ⟨c1, c2⟩
    · exact .inl (c.grows g)
    · by_cases e : max (node y.plan w).ready.val y.done = y.done
      · rw [e] at c2
        refine (h3 w c2).symm.imp_right fun c => ⟨c1, ?_⟩
        simp only [Party.form, e, bang_set, (bang_sub c2).1, and_self, if_true]
        exact c
      · exact .inr ⟨c1, by simpa only [Party.form, bang_set, e, false_and, if_false] using c2⟩
theorem Waits.close {wait d} (A : Waits P me m wait d d) (e : wait[d]! = []) : Waits P me m wait d (d + 1) :=
  ⟨A.1, fun w a b l => (A.2 w a b l).imp_right fun c => ⟨Nat.le_of_not_lt fun n => by
    rw [show max (node P w).ready.val d = d by omega, e] at c
    exact (List.not_mem_nil c.2), c.2⟩⟩
theorem Mems.close (p : y.Prepares) (M : Mems y.plan y.me y.mem y.done y.done y.done) (co : y.Complete) :
    Mems y.plan y.me y.mem y.done (y.done + 1) y.done := by
  have key (w) (hw : w < y.plan.nodes.val.length) (du : Due y.plan (y.done + 1) y.done w) :
      Due y.plan y.done y.done w ∨ Formed y.plan y.me y.mem w := by
    by_cases c : (node y.plan w).op = .Given ∧ (node y.plan w).ready.val = y.done
    · exact .inr ((co w (List.mem_filter.2 ⟨List.mem_range.2 hw, by simp [c.1]⟩) c.2).imp_left (· p))
    · refine .inl (du.imp_left fun b => ⟨b.1, ?_⟩)
      have := b.2; have : _ ≠ _ := fun t => c ⟨b.1, t⟩; omega
  exact ⟨fun w hw l du => (key w hw du).elim (M.points w hw l) (·.1), fun b w hw l du => (key w hw du).elim (M.values b w hw l) (·.2),
    M.publics, M.shaped, M.stars, M.few⟩
theorem Links.idle {o d} (h : Links P o d d) (t : ∀ l ∈ P.link, d ≠ l.after.val + 3) : Links P o d (d + 1) :=
  ⟨h.there, h.early, h.weights, fun y a l b c => h.before y a l b (by omega), fun y a l b c => by have := t l b; omega⟩
theorem linkStep_fine (h : FirmOk y.plan) (M : Mems y.plan y.me y.mem y.done y.done y.done)
    (A : Waits y.plan y.me y.mem y.waiting y.done (y.done + 1)) (L : Links y.plan y.link y.done y.done) : Fine y.linkStep fun a =>
    ∃ m o, a.2 = { y with mem := m, link := o } ∧ Grows y.plan y.done y.mem m ∧ Links y.plan o y.done (y.done + 1) := by
  have one {l l' : Link} (a : l ∈ y.plan.link) (b : l' ∈ y.plan.link) : l' = l := Option.mem_unique b a
  unfold Party.linkStep
  split
  · rename_i hy
    exact .pure ⟨y.mem, y.link, rfl, .refl .., hy ▸ links_none ..⟩
  rename_i z hy
  split
  · rename_i t
    obtain ⟨l, hl, t⟩ := t
    refine .need (M.sums h hl A (by omega) le_rfl le_rfl) (.pure ?_)
    rw [linkSums, if_pos (L.complete h hy hl t.ge)]
    exact ⟨_, y.link, rfl, grows_enterK z, L.idle fun l' b => by obtain rfl := one hl b; omega⟩
  split
  · rename_i t
    obtain ⟨l, hl, t⟩ := t
    refine .need ⟨L.complete h hy hl (by omega), M.coin h hl 1 (by omega) (by omega), M.prove h hl A t rfl le_rfl⟩
      ((Fine.draws (Q := fun a => linkProve y.plan y.me y.rid y.g z y.mem = some a) fun _ h => h).bind fun a q => .pure ?_)
    simp only [linkProve] at q
    split at q
    swap
    · cases q
    cases q
    refine ⟨_, _, rfl, grows_enterList .., fun _ => L.there (by simp [hy]), ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨⟩; exact L.early z hy
    · rintro _ ⟨⟩; exact L.weights z hy
    · intro _ _ l' b c; obtain rfl := one hl b; omega
    · rintro _ ⟨⟩ _ _ _; rfl
  rename_i n3
  have idle := L.idle fun l hl t => n3 ⟨l, hl, t⟩
  split
  · rename_i t
    obtain ⟨l, hl, t⟩ := t
    refine .need ⟨L.coin z hy l hl t, L.complete h hy hl (by omega), M.rows h hl A (by omega) t.ge⟩ (.pure ?_)
    refine ⟨_, _, rfl, grows_linkRows (link_ok h hl) z, fun _ => L.there (by simp [hy]), ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨⟩; exact L.early z hy
    · rintro _ ⟨⟩; exact L.weights z hy
    · rintro _ ⟨⟩ _ _ _; rfl
    · intro _ _ l' b c; obtain rfl := one hl b; omega
  · exact .pure ⟨y.mem, y.link, rfl, .refl .., idle⟩
/-- The public vectors of lines that stand by now hold no lanes, and the given ones are there. -/
def Served (x : Member) : Prop := ∀ L ∈ x.plan.lines.val, ∀ u ∈ L.public, (shown x.plan u.val).ready.val ≤ x.done →
  ((shown x.plan u.val).given → (x.mem.publics u.val).There) ∧ ∀ l, x.mem.publics u.val ≠ .lanes l
theorem dealt_publics {P me f} (h : ∀ m d, (f m d).publics = m.publics) (m : Mem) : (asDealer P me f m).publics = m.publics :=
  List.foldlRecOn (motive := fun a : Mem => a.publics = m.publics) _ _ rfl fun a e d _ => (h a d).trans e
theorem link_publics {a} (e : y.linkStep = .ok a) : a.2.mem.publics = y.mem.publics := by
  unfold Party.linkStep at e
  split at e
  · cases e; rfl
  split at e
  · obtain rfl := halts_pure.1 (need_bind.1 e).2
    split
    · rename_i z _ _ _ m q
      unfold linkSums at q
      split at q <;> cases q
      exact dealt_publics (f := enterK y.plan z) (fun m d => List.foldlRecOn (motive := fun a : Mem => a.publics = m.publics) _ _ rfl
        fun _ e _ _ => e) _
    · rfl
  split at e
  · obtain ⟨b, q, e⟩ := draws_bind.1 (need_bind.1 e).2
    obtain rfl := halts_pure.1 e
    simp only [linkProve] at q
    split at q <;> cases q
    exact dealt_publics (f := enterList _ _ _ _) (fun _ _ => rfl) _
  split at e
  · obtain rfl := halts_pure.1 (need_bind.1 e).2
    simp only [linkRows]
    rename_i z _ _ _ _
    cases z.coin <;> rfl
  · cases e; rfl
theorem engine_fine (C : Core y) (G : y.stage = .Ready → Mems y.plan y.me y.mem y.done y.done y.done ∧
      Waits y.plan y.me y.mem y.waiting y.done y.done ∧ Links y.plan y.link y.done y.done) :
    Fine y.prepare fun a => ∃ m w o st, a.2 = { y with mem := m, waiting := w, link := o, stage := st } ∧ (a.1 = .ok () → y.stage = .Ready ∧
      (Grows y.plan y.done y.mem m ∧ m.publics = y.mem.publics) ∧ Mems y.plan y.me m y.done (y.done + 1) y.done ∧ Waits y.plan y.me m w y.done (y.done + 1) ∧
      Links y.plan o y.done (y.done + 1)) := by
  obtain ⟨h, p, -, cl, co⟩ := C
  unfold Party.prepare
  split
  · exact .pure ⟨_, _, _, _, rfl, nofun⟩
  rename_i s
  obtain ⟨M, A, L⟩ := G (not_not.1 s)
  obtain ⟨g, A⟩ := form_at (σ := y.done) h M.shaped A
  have fp := form_publics y
  obtain ⟨m, w, e⟩ : ∃ m w, y.form = { y with mem := m, waiting := w } := ⟨_, _, rfl⟩
  rw [e] at g A fp ⊢
  dsimp only at g A fp ⊢
  split
  · exact .pure ⟨_, _, _, _, rfl, nofun⟩
  rename_i em
  replace A := A.close (not_not.1 em)
  rw [if_pos (by exact p)]
  have K := linkStep_fine (y := { y with mem := m, waiting := w }) h (M.grows g) A L
  refine Fine.bind (Q := fun a => _ ∧ a.2.mem.publics = m.publics) ⟨K.1, fun a e => ⟨K.2 a e, link_publics e⟩⟩ ?_
  rintro ⟨e, z⟩ ⟨⟨m', o, rfl, g', L'⟩, lp⟩
  dsimp only at g' L' lp ⊢
  split
  · rename_i n; exact .pure ⟨_, _, _, _, rfl, fun t => absurd t n⟩
  split
  · exact .pure ⟨_, _, _, _, rfl, nofun⟩
  rename_i c
  have M' := Mems.close (y := { y with mem := m', waiting := w, link := o }) p (M.grows (g.trans g')) (not_not.1 c)
  refine fine_branch (Q := fun z => z = { y with mem := m', waiting := w, link := o }) ?_ ?_
  · split
    · simp only [Party.weighRows, co]; exact .pure rfl
    · exact .pure rfl
  rintro _ rfl
  refine .need (fun n => absurd cl n) (.pure ⟨m', w, o, .Prepared, by simp [cl], fun _ => ⟨not_not.1 s, ⟨g.trans g', lp.trans fp⟩, M', A.grows g', L'⟩⟩)

/-! ## New claims -/
def Lex (u v : ℕ × ℕ) : Prop := u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)
/-- The claims before ring i of check c are formed. -/
def Upto (x : Member) (c i : ℕ) (z : Member) : Prop := ∃ l, z = { x with works := l } ∧
  Works x.plan l x.done fun z => Open x.plan x.done x.done z ∨ (testAt x.plan z.1 z.2).weighed.val = x.done ∧ Lex z (c, i)
theorem range_cut {n : ℕ} {u v : List ℕ} {b : ℕ} (e : List.range n = u ++ b :: v) : b = u.length ∧ b < n := by
  have h : u.length < (List.range n).length := by simp [e]
  have := List.getElem_range h
  simp only [e, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at this
  exact ⟨this, this ▸ by simpa using h⟩
section
variable (h : FirmOk x.plan) (M : Mems x.plan x.me x.mem x.done (x.done + 1) x.done)
  (A : Waits x.plan x.me x.mem x.waiting x.done (x.done + 1))
include h M A
theorem weigh_fine {c i z} (r : IsRing x.plan (c, i)) (U : Upto x c i z) : Soft (Served x) (z.weigh c i) (Upto x c (i + 1)) := by
  obtain ⟨l, rfl, D⟩ := U
  unfold Member.weigh
  dsimp only
  split
  swap
  · rename_i n
    refine .pure ⟨l, rfl, D.congr fun u _ => or_congr_right (and_congr_right fun e => ?_)⟩
    have : u.1 ≠ c ∨ u.2 ≠ i := by by_contra q; exact n (by rwa [show u.1 = c by omega, show u.2 = i by omega] at e)
    unfold Lex; omega
  rename_i e
  refine .need (fun S => ⟨rows_there M A h r e S, D.short h⟩)
    (.of ((fine_any _).bind fun σ _ => .pure ⟨_, rfl, ?_, fun u => ?_, fun a ha => ?_⟩))
  · rw [List.map_append]
    refine List.Nodup.append D.nodup (List.nodup_singleton _) fun u hu q => ?_
    obtain rfl : u = (c, i) := List.mem_singleton.1 q
    simpa [Open, Lex, e] using ((D.keys _).1 hu).2
  · rw [List.map_append, List.mem_append, D.keys]
    by_cases n : u = (c, i)
    · subst n; simp [key, Lex, e, r]
    · have : u.1 ≠ c ∨ u.2 ≠ i := by by_contra q; exact n (Prod.ext (by omega) (by omega))
      have : Lex u (c, i) ↔ Lex u (c, i + 1) := by unfold Lex; omega
      simp [key, n, this]
  · refine (List.mem_append.1 ha).elim (D.level a) fun t => ?_
    simp [List.mem_singleton.1 t, levelAt, key, e]
theorem weighs_fine (D : Works x.plan x.works x.done (Open x.plan x.done x.done)) :
    Soft (Served x) ((List.range (tallies x.plan).length).foldlM (init := x) fun u c =>
      (List.range (ringsOf x.plan c).length).foldlM (init := u) fun v i => v.weigh c i) fun z =>
      ∃ l, z = { x with works := l } ∧ Works x.plan l x.done (Open x.plan (x.done + 1) x.done) := by
  refine (soft_loop _ _ (fun u => Upto x u.length 0) _ ⟨_, rfl, D.congr fun z _ => by simp [Lex]⟩ ?_).mono ?_
  · intro u c v e z U
    obtain ⟨rfl, hc⟩ := range_cut e
    refine (soft_loop _ _ (fun w => Upto x u.length w.length) _ U ?_).mono ?_
    · intro w i _ e z U
      obtain ⟨rfl, hi⟩ := range_cut e
      simpa using weigh_fine h M A ⟨hc, hi⟩ U
    · rintro _ ⟨l, rfl, D⟩
      refine ⟨l, rfl, D.congr fun z hz => or_congr_right (and_congr_right fun _ => ?_)⟩
      have := hz.2
      simp only [Lex, List.length_range, List.length_append, List.length_singleton]
      constructor
      · omega
      · rintro (q | q)
        · by_cases e : z.1 = u.length
          · exact .inr ⟨e, e ▸ this⟩
          · omega
        · omega
  · rintro _ ⟨l, rfl, D⟩
    refine ⟨l, rfl, D.congr fun z hz => ?_⟩
    have := (hz.test h).weighed.1
    have := hz.1
    simp only [Open, Lex, List.length_range]
    omega
theorem handIn_fine (D : Works x.plan x.works x.done (Open x.plan (x.done + 1) x.done)) :
    Fine (x.works.foldlM x.handIn x.mem) (Grows x.plan x.done x.mem) := by
  refine fine_loop _ _ (fun _ m => Grows x.plan x.done x.mem m) x.mem (.refl ..) ?_
  intro u c v e m g
  have mem : c ∈ x.works := by simp [e]
  obtain ⟨z, w, -⟩ := D.has mem
  have lv := D.level c mem
  have T := z.test h
  have cnt := (test_facts T).2.1
  simp only [key, levelAt] at w lv T cnt
  unfold Member.handIn
  refine .need (Nat.le_of_lt_succ w) ?_
  extract_lets rest
  have last (m) (g : Grows x.plan x.done x.mem m) : Fine (rest m) (Grows x.plan x.done x.mem) := by
    refine fine_loop _ _ (fun _ m => Grows x.plan x.done x.mem m) m g fun u a v e m g => ?_
    have := (T.lasts a (by simp [e])).2.1
    split
    · refine .need (by omega) (.pure (g.trans (grows_handed ?_)))
      unfold Spread.left
      split <;> simp [Vec.There]
    · exact .pure g
  split
  · refine .need ⟨by omega, groups_there (M.grows g) (A.grows g) h z (Nat.le_of_lt_succ w) _⟩ (last _ (g.trans (grows_handed ?_)))
    unfold Spread.values
    split <;> simp [Vec.There]
  · exact last _ g
end

/-- z has the plan, the round and the phase of x. -/
def Along (x z : Member) : Prop := Core z.toParty ∧ z.plan = x.plan ∧ z.done = x.done ∧ z.phase = x.phase
theorem prepare_fine (C : Core x.toParty) (G : x.stage = .Ready → At x x.done x.done) :
    Soft (Served x) x.prepare fun a => Along x a.2 ∧ (a.1 = .ok () → At a.2 (x.done + 1) x.done) := by
  unfold Member.prepare
  refine (Soft.of (engine_fine C fun s => ⟨(G s).mems, (G s).waits, (G s).links⟩)).bind ?_
  rintro ⟨e, _⟩ ⟨m, w, o, st, rfl, q⟩
  dsimp only at q ⊢
  split
  · rename_i n; exact .pure ⟨⟨C, rfl, rfl, rfl⟩, fun t => absurd t n⟩
  rename_i n
  obtain ⟨s, ⟨g, same⟩, M, A, L⟩ := q (not_not.1 n)
  refine ((weighs_fine (x := { x with mem := m, waiting := w, link := o, stage := st }) C.1 M A (G s).works).weaken
    fun S L hL u hu a => same ▸ S L hL u hu a).bind ?_
  rintro _ ⟨l, rfl, D⟩
  refine .of ((handIn_fine (x := { x with mem := m, waiting := w, link := o, stage := st, works := l }) C.1 M A D).bind fun m' g' => ?_)
  exact .pure ⟨⟨C, rfl, rfl, rfl⟩, fun _ => ⟨M.grows g', A.grows g', L, D, (G s).names, fun b t => g'.handed _ (g.handed _ ((G s).lock b t))⟩⟩

end Refine.SeedEngineFirm.Proof.Safe
