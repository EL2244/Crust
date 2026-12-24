import MoulinTables.Proof.Two.Wire.Locks.Dead.Early

/-! # Bodies with no answer: a new cell makes the last term uniform -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Dead
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (coupled_binds coupled_seq coupled_maps coupled_left coupled_right coupled_unif)
open MoulinCores.Wire.Locks (Reads)
open MoulinTables.Wire.Locks (keeps_drawn reads_couple reads_off reads_mono each_fresh Both)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ω : Kept R} {α β : Type} {j : p.Party} {v : View p} {J : Job R} {B : Board R} {S : Side R}
  {K K' : Cells R} {x : (l : Label p) → p.Party → l.Msg R} {ε : ℝ}

variable (C') in
/-- The cells that are not read again. -/
def Gone (B : Board R) : Slot R → Prop
  | .terms v i k => Apart C' v.list.signers k ∧ k ∈ B.who (.step v) ∧ Shut B v i
  | _ => False
variable (C') in
/-- The same, with those of the message of `j` under the label `l`. -/
def Going (B : Board R) (j : p.Party) (l : Label p) (J : Job R) (c : Slot R) : Prop :=
  Gone C' B c ∨ ∃ v, ∃ i : Fin 16, l = .step v ∧ c = .terms v i j ∧ Apart C' v.list.signers j ∧ Void J v i
def Off (G : Slot R → Prop) (K K' : Cells R) : Prop := ∀ c, ¬ G c → K c = K' c
structure Same (B : Board R) (x : (l : Label p) → p.Party → l.Msg R) : Prop where
  commit : ∀ a, x (.commit a) = B.sent (.commit a)
  list : ∀ l, x (.list l) = B.sent (.list l)
  step : ∀ v k, (x (.step v) k).1 = (B.sent (.step v) k).1 ∧ ∀ i : Fin 16, ¬ Shut B v i → (x (.step v) k).2 i = (B.sent (.step v) k).2 i
variable (C C') in
def Fresh (B : Board R) (S : Side R) (K : Cells R) : Prop := ∀ v (i : Fin 16) g, Apart C' v.list.signers g → K (.terms v i g) ≠ none →
  v.list.signers \ C ⊆ B.who (.step v) ∨ chainKeys R C' v i g ⊆ S.opened ∨ ∃ J, B.jobs (.step v) = some J ∧ J.Live v i
variable (C C') in
def Late (s t : (Board R × Side R) × Cells R) : Prop :=
  ∃ x, t.1 = (rebase s.1.1 x, s.1.2) ∧ Inv C s.1.1 s.1.2 ∧ Same s.1.1 x ∧ Off (Gone C' s.1.1) s.2 t.2 ∧ Fresh C C' s.1.1 s.1.2 s.2

theorem off_run {G A : Slot R → Prop} {q : Code R α} (h : Reads A q) (n : ∀ c, A c → ¬ G c) (e : Off G K K') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Off G r.2 r'.2 ∧ ∀ c, ¬ A c → r.2 c = K c) 1 0 (run q K) (run q K') :=
  (reads_couple h fun c hc => e c (n c hc)).mono (fun r r' z => ⟨z.1, fun c hc => by
    by_cases a : A c
    exacts [z.2.1 c a, ((z.2.2 c a).1.trans (e c hc)).trans (z.2.2 c a).2.symm], fun c a => (z.2.2 c a).1⟩) le_rfl le_rfl
theorem not_gone {c : Slot R} (h : NoTerms c) : ¬ Gone C' B c := by cases c <;> first | exact h.elim | exact id
theorem not_going {l} {c : Slot R} (h : NoTerms c) : ¬ Going C' B j l J c := fun z =>
  z.elim (not_gone h) fun ⟨_, _, _, e, _⟩ => by rw [e] at h; exact h
theorem couple_parts {n : ℕ} {f : Fin n → Code R α} {f' : Fin n → Code R β} {Rel : Cells R → Cells R → Prop} {P : Fin n → α → β → Prop}
    (h : ∀ i K K', Rel K K' → Coupled (fun r r' => P i r.1 r'.1 ∧ Rel r.2 r'.2) 1 0 (run (f i) K) (run (f' i) K')) (e : Rel K K') :
    Coupled (fun r r' => (∀ i, P i (r.1 i) (r'.1 i)) ∧ Rel r.2 r'.2) 1 0 (run (each n f) K) (run (each n f') K') := by
  induction n generalizing K K' with
  | zero => exact Coupled.pure ⟨fun i => i.elim0, e⟩
  | succ n ih =>
    rw [each_succ, each_succ, run, run, lawWith_seq, lawWith_seq]
    refine coupled_seq (h 0 K K' e) fun a a' ⟨p₀, e₀⟩ => ?_
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (ih (P := fun i => P i.succ) (fun i => h i.succ) e₀) fun b b' ⟨p₁, e₁⟩ => Coupled.pure ⟨fun i => ?_, e₁⟩
    cases i using Fin.cases; exacts [p₀, p₁ _]

/-- What a call with no message reads. -/
theorem idle_reads (h : Inv C B S) {y : Post R} (i : Idle C B y) (g : Stage) :
    Reads (fun c => NoTerms c ∨ ∃ v i k, c = .terms v i k ∧ chainKeys R C' v i k ⊆ S.opened) (full C C' ω g y (B, S)) := by
  by_cases a : B.Allows C y ∧ ¬ B.broken
  swap; · rw [full_refuse a]; trivial
  cases y with
  | send j l J => exact (i.elim (· a) fun n => n j l J rfl).elim
  | «show» j b k => rw [full_show a]; trivial
  | hash z =>
    rw [full_hash a.2]
    cases B.set z with
    | some y => trivial
    | none =>
      refine Reads.map _ ?_
      unfold hashC
      refine reads_ite (fun c => ?_) fun _ => Reads.map _ (reads_cell (.inl trivial))
      split
      · exact Reads.map _ (reads_cell (.inl trivial))
      · rename_i e
        refine Reads.map _ (reads_ite (fun _ => Reads.map _ ?_) fun _ => reads_cell (.inl trivial))
        cases z with
        | body v n k s =>
          refine (reads_cell (.inr ⟨v, n, k, rfl, fun u hu => ?_⟩)).bind fun _ => (reads_cell (.inl trivial)).bind fun _ => trivial
          obtain ⟨g, m, rfl⟩ := (guesses_keys c.2 u).2 hu
          simpa using List.find?_eq_none.1 e g m
        | _ => exact reads_cell (.inl trivial)
theorem open_not_gone (h : Inv C B S) {i : Fin 16} {k} (o : chainKeys R C' v i k ⊆ S.opened) : ¬ Gone C' B (.terms v i k) :=
  fun ⟨_, w, _, e, d⟩ => d.2 (h.of_chain (.inl ⟨w, e⟩) d.1.2.le o).2

/-- The two tails. -/
theorem late_tail (h : Inv C B S) {l} (a : B.Allows C (.send j l J)) (n : Same B x) (f : Fresh C C' B S K) {T T' : Cells R}
    (e : Off (Going C' B j l J) T T')
    (t : ∀ v (i : Fin 16) g, Apart C' v.list.signers g → T (.terms v i g) ≠ none → K (.terms v i g) ≠ none ∨
      l = .step v ∧ (Dead.Last C B.toNotes j v ∨ J.Live v i)) {m m' z out out'} (eo : out' = out)
    (here : match l, m, m' with
      | .step v, m, m' => m'.1 = m.1 ∧ ∀ i : Fin 16, ¬ Void J v i → m'.2 i = m.2 i | _, m, m' => m' = m) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Late C C' (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (run (tailC C C' ω j l J B (S.naming J l) out (noted (opening C J B.toNotes j l) j l m z)) T)
      (run (tailC C C' ω j l J (rebase B x) (S.naming J l) out' (noted (opening C J (resent B.toNotes x) j l) j l m' z)) T') := by
  rw [eo, noted_resent _ x l m, tail_resent, run, run, lawWith_map, ← PMF.map_id (lawWith _ _ T)]
  refine Coupled.map ((coupled_left_and (off_run (noTerms_tail C C' ω ..) (fun _ => not_going) e) (tail_post h a m z out T)).mono ?_ le_rfl le_rfl)
  rintro r r' ⟨⟨e₁, e₂, e₃⟩, -, i, o, w, jb, s⟩
  have sub (u) : B.who u ⊆ r.1.2.1.who u := by
    rw [w]; by_cases c : u = l
    · subst c; rw [update_self]; exact subset_insert _ _
    · rw [update_of_ne c]
  have keep (u I) (d : B.jobs u = some I) : r.1.2.1.jobs u = some I := by
    rw [jb]; by_cases c : u = l
    · subst c; rw [update_self]; exact (a.2.2.1.resolve_left (by rw [d]; nofun)).symm.trans d
    · rwa [update_of_ne c]
  have shut (u) (i : ℕ) : Shut B u i → Shut r.1.2.1 u i := fun ⟨I, d, d'⟩ => ⟨I, keep _ _ d, d'⟩
  refine ⟨(congrArg Prod.fst e₁ :), update x l (update (x l) j m'), by rw [← e₁]; rfl, i, ⟨fun b => ?_, fun b => ?_, fun u k => ?_⟩, fun c hc => e₂ c fun z => hc ?_, fun u i g hg d => ?_⟩
  · show _ = r.1.2.1.sent _
    rw [s]; by_cases c : Label.commit b = l
    · subst c; rw [update_self, update_self, n.commit, show m' = m from here]
    · rw [update_of_ne c, update_of_ne c, n.commit]
  · show _ = r.1.2.1.sent _
    rw [s]; by_cases c : Label.list b = l
    · subst c; rw [update_self, update_self, n.list, show m' = m from here]
    · rw [update_of_ne c, update_of_ne c, n.list]
  · show _ = (r.1.2.1.sent (.step u) k).1 ∧ ∀ i : Fin 16, ¬ Shut r.1.2.1 u i → _ = (r.1.2.1.sent (.step u) k).2 i
    rw [s]; by_cases c : Label.step u = l
    · subst c; rw [update_self, update_self]
      by_cases d : k = j
      · subst d; rw [update_self, update_self]
        exact ⟨here.1, fun i hi => here.2 i fun z => hi ⟨J, jb ▸ update_self .., z⟩⟩
      · rw [update_of_ne d, update_of_ne d]; exact ⟨(n.step u k).1, fun i hi => (n.step u k).2 i fun z => hi (shut _ _ z)⟩
    · rw [update_of_ne c, update_of_ne c]; exact ⟨(n.step u k).1, fun i hi => (n.step u k).2 i fun z => hi (shut _ _ z)⟩
  · rcases z with z | ⟨u, i, rfl, rfl, z, z'⟩
    · cases c <;> first | exact z.elim | exact ⟨z.1, sub _ z.2.1, shut _ _ z.2.2⟩
    · exact ⟨z, w ▸ by rw [update_self]; exact mem_insert_self _ _, J, jb ▸ update_self .., z'⟩
  · rcases t u i g hg (by rwa [← e₃ _ id]) with z | ⟨rfl, z | z⟩
    · exact (f u i g hg z).imp (·.trans (sub _)) (Or.imp (·.trans o) fun ⟨I, z, z'⟩ => ⟨I, keep _ _ z, z'⟩)
    · exact .inl (w ▸ by rw [update_self]; exact subset_insert_iff.2 z)
    · exact .inr (.inr ⟨J, jb ▸ update_self .., z⟩)

theorem late_fresh {g : p.Party} (hg : Apart C' v.list.signers g) (d : ∀ i : Fin 16, Void J v i → K (.terms v i g) = none) :
    Coupled (fun r t => r.1 = t ∧ ∀ c, (∀ i : Fin 16, ¬ (Void J v i ∧ c = .terms v i g)) → r.2 c = K c) 1 0
      (run (lateC C' J j v) K) (unif (Fin 16 → Body R)) := by
  rw [unif_pi]
  refine (each_fresh (ν := Slot.law) _ (unif (Body R)) (fun i c => Void J v i ∧ c = .terms v i g) (fun _ _ _ => True) (fun i T e => ?_)
    (fun i k c a b => by have := a.2.symm.trans b.2; cases this; rfl) (fun _ _ _ _ _ _ => trivial) K
    fun i c z => z.2 ▸ d i z.1).2.mono (fun _ _ z => ⟨z.1, z.2.2⟩) le_rfl le_rfl
  rw [← PMF.map_id (unif (Body R))]
  split_ifs with c
  · rw [lead_eq C' hg, show lawWith _ _ T = _ from run_cell _ T, ro_none _ (e _ ⟨c, rfl⟩)]
    exact Both.maps _ fun y => ⟨rfl, trivial, fun z hz => update_of_ne (fun q => hz ⟨c, q⟩) ..⟩
  · rw [lawWith_sample, PMF.map_id, ← PMF.map_id (unif (Body R)), PMF.map_comp]
    exact Both.maps (unif (Body R)) (f := id) (g := fun y => (y, T)) fun y => ⟨rfl, trivial, fun _ _ => rfl⟩

/-- The streams on the two sides. -/
theorem late_streams (h : Inv C B S) (a : B.Allows C (.send j (.step v) J)) (e : Off (Going C' B j (.step v) J) K K') :
    Coupled (fun r r' => r'.1.2 = r.1.2 ∧ (∃ q : Fin 16 → Body R, r'.1.1 = r.1.1 + bodies j v q ∧ ∀ i : Fin 16, ¬ Void J v i → q i = 0) ∧
        Off (Going C' B j (.step v) J) r.2 r'.2 ∧ ∀ u (i : Fin 16) g, Apart C' u.list.signers g → r.2 (.terms u i g) ≠ none →
          K (.terms u i g) ≠ none ∨ u = v ∧ J.Live v i) 1 0
      (run (if Apart C' v.list.signers j then wrap j v <$> each 16 (shortOne false J j v) else streamsC C C' ω J (S.naming J (.step v)) j v) K)
      (run (streamsC C C' ω J (S.naming J (.step v)) j v) K') := by
  have own (i : Fin 16) (c : ¬ (Apart C' v.list.signers j ∧ Void J v i)) : ¬ Going C' B j (.step v) J (.terms v i j) :=
    fun z => z.elim (fun z => a.2.1 z.2.1) fun ⟨_, _, x, y, z⟩ => by cases x; cases y; exact c z
  split_ifs with ap
  swap
  · refine (off_run (reads_streams C C' ω ..) (fun c hc => hc.elim not_going fun ⟨i, z⟩ => z ▸ own i fun d => ap d.1) e).mono
      (fun r r' z => ⟨by rw [z.1], ⟨0, ?_, fun _ _ => rfl⟩, z.2.1, fun u i g hg d => .inl ?_⟩) le_rfl le_rfl
    · rw [z.1, show bodies j v (0 : Fin 16 → Body R) = 0 from msg_ext (bodies_fst _) fun i => map_zero (cut v i), add_zero]
    · rwa [z.2.2 _ fun y => y.elim id fun ⟨_, y⟩ => by cases y; exact ap hg] at d
  rw [streams_whole h a (mem_sdiff.1 ap.1).2, run, run, lawWith_map, lawWith_map]
  have rd : Reads (fun c => NoTerms c ∨ ∃ i : Fin 16, c = .terms v i j ∧ J.Live v i) (each 16 (shortOne (R := R) false J j v)) := reads_each fun i => by
    unfold shortOne
    exact reads_ite (fun _ => (reads_ite (fun l => reads_cell (.inr ⟨i, rfl, l⟩)) fun _ => by trivial).bind fun _ =>
      (reads_cell (.inl trivial)).bind fun _ => by trivial) fun _ => by trivial
  refine Coupled.map ((coupled_left_and (couple_parts (Rel := Off (Going C' B j (.step v) J))
    (P := fun (i : Fin 16) b b' => b'.2 = b.2 ∧ b.1 = if Void J v i then 0 else b'.1) (fun i T T' e => ?_) e)
    (P := fun r => ∀ c, ¬ _ → r.2 c = K c) fun r hr c => reads_off rd hr).mono (fun r r' ⟨⟨z, e'⟩, o⟩ => ?_) le_rfl le_rfl)
  · unfold shortOne whole
    by_cases rel : Released v i
    swap; · rw [if_neg rel, if_neg rel]; exact Coupled.pure ⟨⟨rfl, (ite_self _).symm⟩, e⟩
    rw [if_pos rel, if_pos rel]
    by_cases lv : J.Live v i
    · rw [if_pos lv]
      exact (off_run (q := spotC (.body v i j)) (A := fun c => NoTerms c ∨ c = .terms v i j)
        ((reads_cell (.inr rfl)).bind fun _ => (reads_cell (.inl trivial)).bind fun _ => trivial)
        (fun c hc => hc.elim not_going fun z => z ▸ own i fun d => d.2.2 lv) e).mono
        (fun r r' z => ⟨⟨by rw [z.1], by rw [z.1, if_neg fun d => d.2 lv]⟩, z.2.1⟩) le_rfl le_rfl
    · rw [if_neg lv, if_neg Bool.false_ne_true, pure_bind, spotC, run, run, lawWith_seq _ (cell (.terms v i j))]
      refine coupled_right _ fun t ht => ?_
      have e₁ : Off (Going C' B j (.step v) J) T t.2 := fun c hc => (e c hc).trans
        (reads_off (A := (· = .terms v i j)) (reads_cell rfl) ht fun q => hc (.inr ⟨v, i, rfl, q, ap, rel, lv⟩)).symm
      rw [lawWith_seq, lawWith_seq]
      exact coupled_seq (off_run (A := NoTerms) (reads_cell trivial) (fun _ => not_going) e₁) fun y y' z =>
        Coupled.pure ⟨⟨z.1.symm, (if_pos ⟨rel, lv⟩).symm⟩, z.2.1⟩
  · refine ⟨Prod.ext (funext fun i => (z i).1) rfl, ⟨fun i => if Void J v i then (r'.1 i).1 else 0, msg_ext ?_ fun i => ?_, fun i c => if_neg c⟩, e',
      fun u i g hg d => ?_⟩
    · simp only [wrap, Prod.fst_add, bodies_fst, add_zero]
    · simp only [wrap, Prod.snd_add, Pi.add_apply, bodies_snd, (z i).2]
      split_ifs <;> simp only [map_zero, zero_add, add_zero]
    · by_contra q
      rw [not_or, not_not] at q
      exact d ((o _ fun y => y.elim id fun ⟨_, y, l⟩ => by cases y; exact q.2 ⟨rfl, l⟩).trans q.1)

theorem late_step (F : Fine (R := R) C C' ε) (h : Inv C B S) (a : B.Allows C (.send j (.step v) J)) (n : Same B x) (e : Off (Gone C' B) K K')
    (fr : Fresh C C' B S K) : Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Late C C' (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (run (stepC C C' ω false j v J B S) K) (run (sendC C C' ω after' j (.step v) J (rebase B x) S) K') := by
  obtain ⟨f, hj, -⟩ := h.formed a
  obtain ⟨g, hg⟩ := F.signer f
  have gS : g ∈ v.list.signers \ C := mem_sdiff.2 ⟨(mem_sdiff.1 hg.1).1, fun d => (mem_sdiff.1 hg.1).2 (F.sub d)⟩
  have void {i : ℕ} (z : Shut B v i) : Void J v i := by
    obtain ⟨I, z, z'⟩ := z
    exact Option.some.inj ((a.2.2.1.resolve_left (by rw [z]; nofun)).symm.trans z) ▸ z'
  rw [send_step]
  simp only [stepC, law_pull, law_drop]
  refine coupled_right _ fun w hw => ?_
  rw [(mem_lawWith_sample.1 hw).2]
  refine coupled_seq (off_run (G := Going C' B j (.step v) J) (noTerms_points C C' ω ..) (fun _ => not_going) fun c hc => e c fun z => hc (.inl z)) ?_
  rintro ⟨z, K₁⟩ ⟨_, K₁'⟩ ⟨rfl, e₁, o₁⟩
  refine coupled_seq (late_streams h a e₁) ?_
  rintro ⟨b, K₂⟩ ⟨b', K₂'⟩ ⟨b₂, ⟨q, b₁, hq⟩, e₂, o₂⟩
  dsimp only at b₂ b₁ e₁ o₁ e₂ o₂ ⊢
  have tr (u) (i : Fin 16) (k) (hk : Apart C' u.list.signers k) (d : K₂ (.terms u i k) ≠ none) : K (.terms u i k) ≠ none ∨ u = v ∧ J.Live v i :=
    (o₂ u i k hk d).imp_left fun y => by rwa [o₁ _ id] at y
  by_cases L : Dead.Last C B.toNotes j v
  · have at' : At C B g v J := by
      by_cases c : g = j
      exacts [c ▸ .inr a, h.same_job a (L (mem_erase.2 ⟨c, gS⟩))]
    have new (i : Fin 16) (c : Void J v i) : K₂ (.terms v i g) = none := by_contra fun d => by
      rcases tr v i g hg d with y | y
      · rcases fr v i g hg y with y | y | ⟨I, y, y'⟩
        exacts [a.2.1 (y hj), c.2 (h.of_chain at' c.1.2.le y).2,
          c.2 (Option.some.inj ((a.2.2.1.resolve_left (by rw [y]; nofun)).symm.trans y) ▸ y')]
      · exact c.2 y.2
    let c (i : Fin 16) : Body R := (goal C C' ω J v).2 i - ∑ k ∈ (v.list.signers \ C).erase j, (B.sent (.step v) k).2 i - q i
    rw [if_pos L, run_sample _ _ K₂', show uniform (R := R) (.step v) = unif ((p.Party → R.K) × (Fin 16 → Body R)) from rfl, unif_prod, PMF.bind_bind]
    refine coupled_right _ fun u₁ _ => ?_
    rw [PMF.bind_map, ← unif_map_equiv (Equiv.addRight c), PMF.bind_map]
    refine coupled_seq (late_fresh hg new) ?_
    rintro ⟨t, K₃⟩ _ ⟨rfl, o₃⟩
    rw [run_sample]
    refine coupled_left _ fun u _ => ?_
    have going (y : Slot R) (i : Fin 16) (d : Void J v i ∧ y = .terms v i g) : Going C' B j (.step v) J y := by
      rw [d.2]
      by_cases c : g = j
      · exact .inr ⟨v, i, rfl, by rw [c], c ▸ hg, d.1⟩
      · have w := L (mem_erase.2 ⟨c, gS⟩)
        exact .inl ⟨hg, w, J, job_of h a g w, d.1⟩
    have m₁ : (terms C C' ω after' J (opening C J (resent B.toNotes x) j (.step v)) j (.step v) (u₁, t + c)).1 =
        (terms C C' ω before' J (opening C J B.toNotes j (.step v)) j (.step v) u + bodies j v fun i => if Void J v i then t i else 0).1 := by
      rw [after_fst, add_fst, bodies_fst, before_fst, add_zero]
      erw [if_pos L, if_pos L]
      exact congrArg (fun y => front v (_ - y)) (sum_congr rfl fun k _ => (n.step v k).1)
    have m₂ (i : Fin 16) : (terms C C' ω after' J (opening C J (resent B.toNotes x) j (.step v)) j (.step v) (u₁, t + c)).2 i + cut v i (q i) =
        (terms C C' ω before' J (opening C J B.toNotes j (.step v)) j (.step v) u + bodies j v fun i => if Void J v i then t i else 0).2 i := by
      rw [after_snd, add_snd, bodies_snd, before_snd]
      by_cases r : Released v i
      swap; · simp only [cut_off r]
      erw [if_pos L]
      by_cases lv : J.Live v i
      · have nv : ¬ Void J v i := fun d => d.2 lv
        rw [if_pos ⟨L, lv⟩, if_neg nv, hq i nv]
        exact congrArg (fun y => cut v i (_ - y) + _) (sum_congr rfl fun k _ => (n.step v k).2 i fun d => nv (void d))
      · rw [if_neg fun d => lv d.2, if_pos ⟨r, lv⟩, ← map_add, ← map_add]
        refine congrArg _ ?_
        show t i + c i + q i = _
        simp only [c]; rw [add_assoc, sub_add_cancel, add_comm]; rfl
    refine late_tail h a n fr (T := K₃) (T' := K₂') (fun y hy => (o₃ y fun i d => hy (going y i d)).trans (e₂ y hy))
      (fun u i k hk d => ?_) (Prod.ext (msg_ext ?_ fun i => ?_) (congrArg (z + ·) b₂)) ⟨m₁, fun i d => ?_⟩
    · by_cases y : u = v
      · exact .inr ⟨by rw [y], .inl (y ▸ L)⟩
      · exact .inl ((tr u i k hk (by rwa [← o₃ _ fun _ s => y (by cases s.2; rfl)])).resolve_right fun s => y s.1)
    · show _ + b'.1.1 = _ + b.1.1
      erw [m₁]; rw [b₁]; simp only [Prod.fst_add, bodies_fst, add_zero]
    · show _ + b'.1.2 i = _ + b.1.2 i
      erw [← m₂ i]; rw [b₁, add_snd, bodies_snd, add_assoc, add_comm (b.1.2 i)]; rfl
    · erw [← m₂ i]; rw [hq i d, map_zero, add_zero]; rfl
  · rw [if_neg L, run_pure, run_sample, run_sample]
    refine coupled_seq (coupled_unif (Equiv.subRight ((0, q) : (Label.step v).Msg R))) ?_
    rintro u _ rfl
    have m₁ : (terms C C' ω after' J (opening C J (resent B.toNotes x) j (.step v)) j (.step v) (u - (0, q))).1 =
        (terms C C' ω before' J (opening C J B.toNotes j (.step v)) j (.step v) u +
          bodies j v fun i => if Void J v i then (0 : Fin 16 → Body R) i else 0).1 := by
      rw [after_fst, bodies_zero, add_zero, before_fst]
      erw [if_neg L, if_neg L]
      exact congrArg _ (sub_zero _)
    have m₂ (i : Fin 16) : (terms C C' ω after' J (opening C J (resent B.toNotes x) j (.step v)) j (.step v) (u - (0, q))).2 i + cut v i (q i) =
        (terms C C' ω before' J (opening C J B.toNotes j (.step v)) j (.step v) u +
          bodies j v fun i => if Void J v i then (0 : Fin 16 → Body R) i else 0).2 i := by
      rw [after_snd, bodies_zero, add_zero, before_snd, if_neg fun d => L d.1, ← map_add]
      erw [if_neg L]
      exact congrArg _ (sub_add_cancel _ _)
    refine late_tail h a n fr (T := K₂) (T' := K₂') e₂ (fun u i k hk d => (tr u i k hk d).imp_right fun s : u = v ∧ J.Live v i => ⟨by rw [s.1], .inr (s.1 ▸ s.2)⟩)
      (Prod.ext (msg_ext ?_ fun i => ?_) (congrArg (z + ·) b₂)) ⟨m₁, fun i d => ?_⟩
    · show _ + b'.1.1 = _ + b.1.1
      erw [m₁]; rw [b₁]; simp only [Prod.fst_add, bodies_fst, add_zero]
    · show _ + b'.1.2 i = _ + b.1.2 i
      erw [← m₂ i]; rw [b₁, add_snd, bodies_snd, add_assoc, add_comm (b.1.2 i)]; rfl
    · erw [← m₂ i]; rw [hq i d, map_zero, add_zero]; rfl

theorem terms_resent {l : Label p} {M : Notes R} (e : x l = M.sent l) (u) :
    terms C C' ω after' J (opening C J (resent M x) j l) j l u = terms C C' ω after' J (opening C J M j l) j l u := by
  have s : (opening C J (resent M x) j l).sent l = (opening C J M j l).sent l := by cases l <;> exact e
  simp only [terms, s]
  cases l <;> rfl
theorem late_le (F : Fine (R := R) C C' ε) : (mid C C' ω false).Le C' ω (rig C C' ω after') := by
  refine Rig.le_of_sim (Rel := Late C C') (sim_under ?_) ⟨fun _ _ => 0, rfl, Inv.start, ⟨fun _ => rfl, fun _ => rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩,
    fun _ _ => rfl, fun _ _ _ _ d => absurd rfl d⟩ ?_
  swap
  · rintro s ⟨_, _⟩ ⟨x, rfl, -⟩; exact ⟨id, rfl⟩
  rintro y ⟨B, S⟩ K _ K' ⟨x, rfl, h, n, e, fr⟩
  dsimp only at h n e fr ⊢
  by_cases i : Idle C B y
  · obtain ⟨q, l⟩ := idle_rebase (C' := C') (ω := ω) i true true S x
    rw [mid_idle (.inl i), q, run, run, lawWith_map, ← PMF.map_id (lawWith _ _ K)]
    refine Coupled.map ((coupled_left_and (coupled_left_and (off_run (idle_reads h i after')
      (fun c hc => hc.elim not_gone fun ⟨_, _, _, z, o⟩ => z ▸ open_not_gone h o) e) (lawWith_leaves l K)) (lawWith_leaves (h.full ω _ y) K)).mono
      ?_ le_rfl le_rfl)
    rintro r r' ⟨⟨⟨e₁, e₂, e₃⟩, w, jb, s⟩, i', o⟩
    refine ⟨(congrArg Prod.fst e₁ :), x, by rw [← e₁]; rfl, i', ⟨s ▸ n.commit, s ▸ n.list, fun u k => ?_⟩, fun c hc => e₂ c fun z => hc ?_, fun u k g hg d => ?_⟩
    · have := n.step u k
      simp only [Shut, id, jb, s] at this ⊢; exact this
    · cases c <;> first | exact z.elim | (simp only [Gone, Shut, id, w, jb] at z ⊢; exact z)
    · simp only [id, w, jb]
      by_cases z : chainKeys R C' u k g ⊆ S.opened
      · exact .inr (.inl (z.trans o))
      · exact (fr u k g hg (by rwa [← e₃ _ fun c => c.elim id fun ⟨_, _, _, c, c'⟩ => by cases c; exact z c'])).imp_right (Or.imp_left (·.trans o))
  simp only [Idle, not_or, not_not, not_forall] at i
  obtain ⟨a, j, l, J, rfl⟩ := i
  have a' : (rebase B x).Allows C (.send j l J) ∧ ¬ (rebase B x).broken := ⟨(allows_rebase C B x _).2 a.1, a.2⟩
  rw [full_send a']
  have e' : Off (Going C' B j l J) K K' := fun c hc => e c fun z => hc (.inl z)
  cases l with
  | step v => rw [midRun, if_pos a]; exact late_step F h a.1 n e fr
  | commit b =>
    rw [mid_idle (.inr fun _ _ _ e => by cases e), full_send a, send_tail, send_tail, run_sample, run_sample]
    refine coupled_binds _ fun u _ => ?_
    rw [run_sample, run_sample]
    refine coupled_binds _ fun w _ => ?_
    have m := terms_resent (C := C) (C' := C') (ω := ω) (j := j) (J := J) (M := B.toNotes) (n.commit b) u
    simp only [rebase_notes]
    rw [m]
    rw [run, run, lawWith_seq, lawWith_seq]
    refine coupled_seq (off_run (noTerms_commit C C' ω ..) (fun _ => not_going) e') ?_
    rintro ⟨r, T⟩ ⟨_, T'⟩ ⟨rfl, e₁, o⟩
    exact late_tail h a.1 n fr e₁ (fun u i g _ d => .inl (by rwa [← o _ id])) rfl rfl
  | list b =>
    rw [mid_idle (.inr fun _ _ _ e => by cases e), full_send a, send_tail, send_tail, run_sample, run_sample]
    refine coupled_binds _ fun u _ => ?_
    rw [run_sample, run_sample]
    refine coupled_binds _ fun w _ => ?_
    have m := terms_resent (C := C) (C' := C') (ω := ω) (j := j) (J := J) (M := B.toNotes) (n.list b) u
    exact late_tail (ω := ω) h a.1 n fr e' (fun u i g _ d => .inl d) (congrArg (·, 0) m) m

/-- Bodies with no answer are uniform. -/
theorem moves_dead : Moves ⟨true, false, false⟩ ⟨true, true, false⟩ :=
  moves_of fun _ _ C C' _ ω F => (early_le F).trans ((mid_le C C' ω).trans (late_le F))

end MoulinTables.Two.Wire.Locks.Dead
