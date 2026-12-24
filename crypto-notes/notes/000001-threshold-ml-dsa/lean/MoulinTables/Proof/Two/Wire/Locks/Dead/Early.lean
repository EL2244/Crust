import MoulinTables.Proof.Two.Wire.Locks.Dead.Tools

/-! # Bodies with no answer: the first signer outside `C⁺` keeps its message in place of its term -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Dead
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (coupled_binds coupled_seq coupled_maps coupled_left coupled_right coupled_unif)
open MoulinTables.Wire.Locks (keeps_drawn each_leaves)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ω : Kept R} {α β : Type} {j : p.Party} {v : View p} {J : Job R} {B : Board R} {S : Side R}
  {K : Cells R} {x : (l : Label p) → p.Party → l.Msg R} {ε : ℝ}

theorem coupled_left_and {Rel : α → β → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') {P : α → Prop} (h : ∀ a ∈ μ.support, P a) :
    Coupled (fun a b => Rel a b ∧ P a) 1 0 μ μ' := fun F F' h1 hF => by
  rw [show mean μ F = mean μ fun a => if P a then F a else 0 from mean_congr μ fun a ha => (if_pos (h a ha)).symm]
  refine c _ F' (fun a => by split_ifs; exacts [h1 a, zero_le]) fun a b r => ?_
  split_ifs with x; exacts [hF a b ⟨r, x⟩, zero_le]
/-- One law, and a map of it. -/
theorem coupled_self {Rel : α → β → Prop} (μ : PMF α) (f : α → β) (h : ∀ a ∈ μ.support, Rel a (f a)) : Coupled Rel 1 0 μ (μ.map f) := by
  have := coupled_maps (Rel := Rel) μ (f := id) (g := f) h; rwa [PMF.map_id] at this

/-- The position has a job under which it is sent and is not live. -/
def Shut (B : Board R) (v : View p) (i : ℕ) : Prop := ∃ J, B.jobs (.step v) = some J ∧ Void J v i
theorem shut_iff (e : B.jobs (.step v) = some J) (i) : Shut B v i ↔ Void J v i := ⟨fun ⟨_, a, b⟩ => Option.some.inj (e.symm.trans a) ▸ b, fun h => ⟨J, e, h⟩⟩
def Tied (c : Prop) (o : Option (Body R)) (y : Body R) : Prop := (c → o = some y) ∧ (¬ c → y = 0)
theorem Tied.grow {c c' : Prop} {i k y} (h : Tied c (K (.terms v i k)) y) {K' : Cells R} (g : ∀ c y, K c = some y → K' c = some y) (e : c' ↔ c) :
    Tied c' (K' (.terms v i k)) y := ⟨fun z => g _ _ (h.1 (e.1 z)), fun z => h.2 fun d => z (e.2 d)⟩
variable (C C') in
structure Near (B : Board R) (K : Cells R) (x : (l : Label p) → p.Party → l.Msg R) : Prop where
  commit : ∀ a k, (x (.commit a) k).1 = (B.sent (.commit a) k).1 ∧ (x (.commit a) k).2.1 = (B.sent (.commit a) k).2.1
  list : ∀ l k, x (.list l) k = B.sent (.list l) k
  step : ∀ v, ¬ v.list.signers \ C ⊆ B.who (.step v) → ∀ k ∈ B.who (.step v), ∃ y : Fin 16 → Body R, x (.step v) k = B.sent (.step v) k + bodies k v y ∧
    ∀ i : Fin 16, Tied (Apart C' v.list.signers k ∧ Shut B v i) (K (.terms v i k)) (y i)
variable (C C') in
def Early (s t : (Board R × Side R) × Cells R) : Prop :=
  ∃ x, t = ((rebase s.1.1 x, s.1.2), s.2) ∧ Inv C s.1.1 s.1.2 ∧ Near C C' s.1.1 s.2 x
theorem Near.grow (h : Near C C' B K x) {K' : Cells R} (g : ∀ c y, K c = some y → K' c = some y) {B' : Board R} (w : B'.who = B.who)
    (e : B'.jobs = B.jobs) (s : B'.sent = B.sent) : Near C C' B' K' x := by
  refine ⟨s ▸ h.commit, s ▸ h.list, fun v n k hk => ?_⟩
  obtain ⟨y, a, b⟩ := h.step v (w ▸ n) k (w ▸ hk)
  exact ⟨y, s ▸ a, fun i => (b i).grow g (by simp only [Shut, e])⟩
/-- After a message under the label `l`. -/
theorem Near.after (h : Near C C' B K x) {K' : Cells R} (g : ∀ c y, K c = some y → K' c = some y) {B' : Board R} {l m m'}
    (w : B'.who = update B.who l (insert j (B.who l))) (e : B'.jobs = update B.jobs l (some J)) (s : B'.sent = update B.sent l (update (B.sent l) j m))
    (job : ∀ k ∈ B.who l, B.jobs l = some J)
    (here : match l, m, m' with
      | .commit _, m, m' => m'.1 = m.1 ∧ m'.2.1 = m.2.1 | .list _, m, m' => m' = m
      | .step v, m, m' => Dead.Last C B.toNotes j v ∨ ∃ y : Fin 16 → Body R, m' = m + bodies j v y ∧
          ∀ i : Fin 16, Tied (Apart C' v.list.signers j ∧ Void J v i) (K' (.terms v i j)) (y i)) :
    Near C C' B' K' (update x l (update (x l) j m')) := by
  refine ⟨fun a k => ?_, fun a k => ?_, fun u n k hk => ?_⟩
  · rw [s]
    by_cases c : Label.commit a = l
    · subst c; rw [update_self, update_self]
      by_cases d : k = j
      · subst d; rw [update_self, update_self]; exact here
      · rw [update_of_ne d, update_of_ne d]; exact h.commit a k
    · rw [update_of_ne c, update_of_ne c]; exact h.commit a k
  · rw [s]
    by_cases c : Label.list a = l
    · subst c; rw [update_self, update_self]
      by_cases d : k = j
      · subst d; rw [update_self, update_self]; exact here
      · rw [update_of_ne d, update_of_ne d]; exact h.list a k
    · rw [update_of_ne c, update_of_ne c]; exact h.list a k
  · rw [s]; rw [w] at n hk
    by_cases c : Label.step u = l
    · subst c
      rw [update_self] at n hk
      have e' : B'.jobs (.step u) = some J := e ▸ update_self ..
      simp only [update_self, shut_iff e']
      by_cases d : k = j
      · subst d; rw [update_self, update_self]
        exact here.resolve_left fun a => n (subset_insert_iff.2 a)
      · rw [update_of_ne d, update_of_ne d]
        have hk' := (mem_insert.1 hk).resolve_left d
        obtain ⟨y, a, b⟩ := h.step u (fun z => n (z.trans (subset_insert _ _))) k hk'
        exact ⟨y, a, fun i => (b i).grow g (by rw [shut_iff (job k hk')])⟩
    · rw [update_of_ne c] at n hk
      rw [update_of_ne c, update_of_ne c]
      obtain ⟨y, a, b⟩ := h.step u n k hk
      exact ⟨y, a, fun i => (b i).grow g (by simp only [Shut, e, update_of_ne c])⟩
theorem job_of (h : Inv C B S) {l} (a : B.Allows C (.send j l J)) : ∀ k ∈ B.who l, B.jobs l = some J := fun k hk =>
  a.2.2.1.resolve_left fun z => by obtain ⟨-, _, e⟩ := h.had k l hk; rw [z] at e; cases e
/-- The two tails. -/
theorem early_tail (h : Inv C B S) {l} (a : B.Allows C (.send j l J)) (n : Near C C' B K x) {K' : Cells R} (g : ∀ c y, K c = some y → K' c = some y)
    {m m' z out out'} (eo : out' = out)
    (here : match l, m, m' with
      | .commit _, m, m' => m'.1 = m.1 ∧ m'.2.1 = m.2.1 | .list _, m, m' => m' = m
      | .step v, m, m' => Dead.Last C B.toNotes j v ∨ ∃ y : Fin 16 → Body R, m' = m + bodies j v y ∧
          ∀ i : Fin 16, Tied (Apart C' v.list.signers j ∧ Void J v i) (K' (.terms v i j)) (y i)) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Early C C' (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (run (tailC C C' ω j l J B (S.naming J l) out (noted (opening C J B.toNotes j l) j l m z)) K')
      (run (tailC C C' ω j l J (rebase B x) (S.naming J l) out' (noted (opening C J (resent B.toNotes x) j l) j l m' z)) K') := by
  rw [eo, noted_resent _ x l m, tail_resent, run, run, lawWith_map]
  refine coupled_self _ _ fun r hr => ⟨rfl, _, rfl, ?_⟩
  obtain ⟨-, i, -, w, e, s⟩ := tail_post h a m z out K' r hr
  refine ⟨i, n.after (fun c y d => keeps_drawn hr (g c y d)) w e s (job_of h a) ?_⟩
  cases l with
  | commit | list => exact here
  | step v => exact here.imp_right fun ⟨y, a, b⟩ => ⟨y, a, fun i => (b i).grow (fun _ _ => keeps_drawn hr) Iff.rfl⟩

/-- The stream of a signer at a position. -/
def whole (j : p.Party) (v : View p) (i : Fin 16) : Code R (Body R × Vec 5 Fq) := if Released v i then spotC (.body v i j) else pure 0
theorem streams_whole (h : Inv C B S) (a : B.Allows C (.send j (.step v) J)) (hj : j ∉ C') :
    streamsC C C' ω J (S.naming J (.step v)) j v = wrap j v <$> each 16 (whole j v) := by
  rw [streams_out C C' ω hj]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  unfold whole; split_ifs with r; exacts [if_pos (h.ready a r j).1, rfl]
theorem short_whole (J : Job R) (j v) : each 16 (shortOne true J j v) =
    (fun b (i : Fin 16) => (if J.Live v i then (b i).1 else 0, (b i).2)) <$> each 16 (whole (R := R) j v) := by
  rw [← each_map _ fun (i : Fin 16) (b : Body R × Vec 5 Fq) => (if J.Live v i then b.1 else 0, b.2)]
  refine congrArg _ (funext fun i => ?_)
  unfold shortOne whole
  split_ifs <;> first | rfl | contradiction
theorem whole_leaves (K : Cells R) : ∀ r ∈ (run (each 16 (whole j v)) K).support, ∀ i : Fin 16, Released v i → r.2 (.terms v i j) = some (r.1 i).1 :=
  fun r hr => each_leaves (P := fun (i : Fin 16) (b : Body R × Vec 5 Fq) K => Released v i → K (.terms v i j) = some b.1) (fun i K r hr rel => by
    rw [whole, if_pos rel] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    cases mem_lawWith_pure.1 hr
    refine keeps_drawn hb ?_
    rw [show lawWith _ _ K = _ from run_cell _ K] at ha; rw [(mem_ro _ ha).1, update_self]) (fun _ _ _ _ g e rel => g _ _ (e rel)) hr
theorem late_drawn {g : p.Party} (hg : Apart C' v.list.signers g) {y : Fin 16 → Body R} (d : ∀ i : Fin 16, Void J v i → K (.terms v i g) = some (y i)) :
    ∀ r ∈ (run (lateC C' J j v) K).support, r.2 = K ∧ ∀ i : Fin 16, Void J v i → r.1 i = y i :=
  each_fixed (P := fun (i : Fin 16) b => Void J v i → b = y i) fun i r hr => by
    split_ifs at hr with c
    · rw [lead_eq C' hg, run_cell, ro_some _ (d i c)] at hr
      cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨(mem_lawWith_sample.1 hr).2, fun z => absurd z c⟩
theorem bodies_zero : bodies j v (fun i => if Void J v i then (0 : Fin 16 → Body R) i else 0) = 0 :=
  msg_ext (bodies_fst _) fun i => by rw [bodies_snd, Pi.zero_apply, ite_self, map_zero]; rfl
theorem last_iff (M : Notes R) (x) : Dead.Last C (opening C J (resent M x) j (.step v)) j v ↔ Dead.Last C M j v := Iff.rfl

theorem early_step (F : Fine (R := R) C C' ε) (h : Inv C B S) (a : B.Allows C (.send j (.step v) J)) (n : Near C C' B K x) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Early C C' (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (run (sendC C C' ω before' j (.step v) J B S) K) (run (stepC C C' ω true j v J (rebase B x) S) K) := by
  obtain ⟨f, hj, -⟩ := h.formed a
  obtain ⟨g, hg⟩ := F.signer f
  have hx : ∀ k ∈ B.who (.step v), ∃ y : Fin 16 → Body R, x (.step v) k = B.sent (.step v) k + bodies k v y ∧
      ∀ i : Fin 16, Tied (Apart C' v.list.signers k ∧ Void J v i) (K (.terms v i k)) (y i) := fun k hk => by
    simpa only [shut_iff (job_of h a k hk)] using n.step v (fun z => a.2.1 (z hj)) k hk
  choose! y hy hK using hx
  -- The sums over the other signers.
  have s₁ (L : Dead.Last C B.toNotes j v) : ∑ k ∈ (v.list.signers \ C).erase j, (x (.step v) k).1 =
      ∑ k ∈ (v.list.signers \ C).erase j, (B.sent (.step v) k).1 := sum_congr rfl fun k hk => by rw [hy k (L hk), add_fst, bodies_fst, add_zero]
  have s₂ (L : Dead.Last C B.toNotes j v) (i : Fin 16) : ∑ k ∈ (v.list.signers \ C).erase j, (x (.step v) k).2 i =
      ∑ k ∈ (v.list.signers \ C).erase j, (B.sent (.step v) k).2 i + if g ≠ j ∧ Void J v i then cut v i (y g i) else 0 := by
    rw [sum_congr rfl fun k hk => (by rw [hy k (L hk), add_snd, bodies_snd] : (x (.step v) k).2 i = (B.sent (.step v) k).2 i + cut v i (y k i)),
      sum_add_distrib]
    congr 1
    have z (k) (hk : k ∈ (v.list.signers \ C).erase j) (c : ¬ (k = g ∧ Void J v i)) : cut v i (y k i) = 0 := by
      rw [(hK k (L hk) i).2 fun d => c ⟨apart_unique C' d.1 hg, d.2⟩, map_zero]
    split_ifs with c
    · exact sum_eq_single_of_mem g (mem_erase.2 ⟨c.1, mem_sdiff.2 ⟨(mem_sdiff.1 hg.1).1, fun d => (mem_sdiff.1 hg.1).2 (F.sub d)⟩⟩)
        fun k hk ne => z k hk fun d => ne d.1
    · exact sum_eq_zero fun k hk => z k hk fun d => c ⟨d.1 ▸ (mem_erase.1 hk).1, d.2⟩
  rw [send_step]
  simp only [stepC, law_pull, law_drop]
  refine coupled_left _ fun w hw => ?_
  rw [(mem_lawWith_sample.1 hw).2]
  refine coupled_binds _ fun z hz => ?_
  have g₁ (c y) (d : K c = some y) : z.2 c = some y := keeps_drawn hz d
  by_cases ap : Apart C' v.list.signers j
  · obtain rfl := apart_unique C' hg ap
    rw [if_pos ap, streams_whole h a (mem_sdiff.1 ap.1).2, short_whole, Functor.map_map, run, run, lawWith_map, lawWith_map, PMF.bind_map, PMF.bind_map]
    refine coupled_binds _ fun b hb => ?_
    have g₂ (c y) (d : K c = some y) : b.2 c = some y := keeps_drawn hb (g₁ c y d)
    have d := whole_leaves _ b hb
    dsimp only [comp_def]
    by_cases L : Dead.Last C B.toNotes g v
    · rw [if_pos (show Dead.Last C (rebase B x).toNotes g v from L)]
      refine coupled_right _ fun t ht => ?_
      obtain ⟨e, e'⟩ := late_drawn ap (fun i c => d i c.1) t ht
      rw [e, run_sample, run_sample]
      refine coupled_binds _ fun u _ => ?_
      have : (terms C C' ω before' J (opening C J (rebase B x).toNotes g (.step v)) g (.step v) u + bodies g v fun i => if Void J v i then t.1 i else 0, z.1) +
          wrap g v (fun i : Fin 16 => (if J.Live v i then (b.1 i).1 else 0, (b.1 i).2)) =
          (terms C C' ω before' J (opening C J B.toNotes g (.step v)) g (.step v) u, z.1) + wrap g v b.1 := by
        refine Prod.ext (msg_ext ?_ fun i => ?_) rfl
        · simp only [wrap, Prod.fst_add, add_fst, bodies_fst, before_fst, add_zero]
          erw [if_pos L, if_pos L, s₁ L]; rfl
        · simp only [wrap, Prod.fst_add, Prod.snd_add, Pi.add_apply, bodies_snd, before_snd]
          erw [if_pos L, if_pos L, s₂ L i]
          rw [if_neg fun c => c.1 rfl, add_zero, add_assoc, ← map_add]
          by_cases r : Released v i
          swap; · simp only [cut_off r]
          by_cases lv : J.Live v i
          · rw [if_neg fun c => c.2 lv, if_pos lv, zero_add]; rfl
          · rw [if_pos ⟨r, lv⟩, if_neg lv, add_zero, e' i ⟨r, lv⟩]; rfl
      exact early_tail h a n g₂ this (.inl L)
    · rw [if_neg (show ¬ Dead.Last C (rebase B x).toNotes g v from L), run_pure, run_sample, run_sample]
      let s : (Label.step v).Msg R := (0, fun i => if Void J v i then (b.1 i).1 else 0)
      refine coupled_seq (coupled_unif (Equiv.addRight s)) ?_
      rintro u _ rfl
      have m : terms C C' ω before' J (opening C J (rebase B x).toNotes g (.step v)) g (.step v) (Equiv.addRight s u) +
          bodies g v (fun i => if Void J v i then (0 : Fin 16 → Body R) i else 0) =
          terms C C' ω before' J (opening C J B.toNotes g (.step v)) g (.step v) u + bodies g v s.2 := by
        rw [bodies_zero, add_zero]
        refine msg_ext ?_ fun i => ?_
        · rw [add_fst, bodies_fst, before_fst, before_fst, add_zero]; erw [if_neg L, if_neg L]; exact congrArg _ (add_zero _)
        · rw [add_snd, bodies_snd, before_snd, before_snd, ← map_add]; erw [if_neg L, if_neg L]; rfl
      have : (terms C C' ω before' J (opening C J B.toNotes g (.step v)) g (.step v) u + bodies g v s.2, z.1) +
          wrap g v (fun i : Fin 16 => (if J.Live v i then (b.1 i).1 else 0, (b.1 i).2)) =
          (terms C C' ω before' J (opening C J B.toNotes g (.step v)) g (.step v) u, z.1) + wrap g v b.1 := by
        refine Prod.ext (msg_ext ?_ fun i => ?_) rfl
        · simp only [wrap, Prod.fst_add, add_fst, bodies_fst, add_zero]
        · simp only [wrap, Prod.fst_add, Prod.snd_add, Pi.add_apply, bodies_snd, s]
          rw [add_assoc, ← map_add]
          by_cases r : Released v i
          swap; · simp only [cut_off r]
          by_cases lv : J.Live v i
          · rw [if_neg fun c => c.2 lv, if_pos lv, zero_add]
          · rw [if_pos ⟨r, lv⟩, if_neg lv, add_zero]
      refine early_tail h a n g₂ (m ▸ this) (.inr ⟨s.2, m, fun i => ?_⟩)
      exact ⟨fun c => by simp only [s, if_pos c.2]; exact d i c.2.1, fun c => if_neg fun z => c ⟨ap, z⟩⟩
  · rw [if_neg ap]
    refine coupled_binds _ fun b hb => ?_
    have g₂ (c y) (d : K c = some y) : b.2 c = some y := keeps_drawn hb (g₁ c y d)
    have ne : g ≠ j := fun e => ap (e ▸ hg)
    by_cases L : Dead.Last C B.toNotes j v
    · rw [if_pos (show Dead.Last C (rebase B x).toNotes j v from L)]
      have gw : g ∈ B.who (.step v) := L (mem_erase.2 ⟨ne, mem_sdiff.2 ⟨(mem_sdiff.1 hg.1).1, fun d => (mem_sdiff.1 hg.1).2 (F.sub d)⟩⟩)
      refine coupled_right _ fun t ht => ?_
      obtain ⟨e, e'⟩ := late_drawn hg (y := y g) (fun i c => g₂ _ _ ((hK g gw i).1 ⟨hg, c⟩)) t ht
      rw [e, run_sample, run_sample]
      refine coupled_binds _ fun u _ => ?_
      have : terms C C' ω before' J (opening C J (rebase B x).toNotes j (.step v)) j (.step v) u + bodies j v (fun i => if Void J v i then t.1 i else 0) =
          terms C C' ω before' J (opening C J B.toNotes j (.step v)) j (.step v) u := by
        refine msg_ext ?_ fun i => ?_
        · rw [add_fst, bodies_fst, before_fst, before_fst, add_zero]; erw [if_pos L, if_pos L, s₁ L]; rfl
        · rw [add_snd, bodies_snd, before_snd, before_snd]; erw [if_pos L, if_pos L, s₂ L i]
          by_cases c : Void J v i
          · rw [if_pos ⟨ne, c⟩, if_pos c, e' i c, ← sub_sub, map_sub _ _ (cut v i _), cut_cut, sub_add_cancel]; rfl
          · rw [if_neg fun z => c z.2, if_neg c, map_zero, add_zero, add_zero]; rfl
      exact early_tail h a n g₂ (congrArg (fun m => (m, z.1) + b.1) this) (.inl L)
    · rw [if_neg (show ¬ Dead.Last C (rebase B x).toNotes j v from L), run_pure, run_sample, run_sample]
      refine coupled_binds _ fun u _ => ?_
      have : terms C C' ω before' J (opening C J (rebase B x).toNotes j (.step v)) j (.step v) u +
          bodies j v (fun i => if Void J v i then (0 : Fin 16 → Body R) i else 0) = terms C C' ω before' J (opening C J B.toNotes j (.step v)) j (.step v) u := by
        rw [bodies_zero, add_zero]
        refine msg_ext ?_ fun i => ?_
        · rw [before_fst, before_fst]; erw [if_neg L, if_neg L]
        · rw [before_snd, before_snd]; erw [if_neg L, if_neg L]
      exact early_tail h a n g₂ (congrArg (fun m => (m, z.1) + b.1) this) (.inr ⟨0, this.trans (by
        rw [show bodies j v (0 : Fin 16 → Body R) = 0 from msg_ext (bodies_fst _) fun i => map_zero (cut v i), add_zero]),
        fun i => ⟨fun z => absurd z.1 ap, fun _ => rfl⟩⟩)

theorem early_le (F : Fine (R := R) C C' ε) : (rig C C' ω before').Le C' ω (mid C C' ω true) := by
  refine Rig.le_of_sim (Rel := Early C C') (sim_under ?_) ⟨fun _ _ => 0, rfl, Inv.start, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ => nofun⟩ ?_
  swap
  · rintro s _ ⟨x, rfl, -⟩; exact ⟨id, rfl⟩
  rintro y ⟨B, S⟩ K _ _ ⟨x, ⟨⟩, h, n⟩
  dsimp only at h n ⊢
  by_cases i : Idle C B y
  · obtain ⟨e, l⟩ := idle_rebase (C' := C') (ω := ω) i false true S x
    rw [mid_idle (.inl (i.imp_left fun z c => z ⟨(allows_rebase C B x y).1 c.1, c.2⟩)), e, run, run, lawWith_map]
    refine coupled_self _ _ fun r hr => ⟨rfl, x, rfl, (lawWith_leaves (h.full ω _ y) K r hr).1, ?_⟩
    obtain ⟨a, b, c⟩ := lawWith_leaves l K r hr
    exact n.grow (fun _ _ => keeps_drawn hr) a b c
  simp only [Idle, not_or, not_not, not_forall] at i
  obtain ⟨a, j, l, J, rfl⟩ := i
  have a' : (rebase B x).Allows C (.send j l J) ∧ ¬ (rebase B x).broken := ⟨(allows_rebase C B x _).2 a.1, a.2⟩
  rw [full_send a]
  cases l with
  | step v => rw [midRun, if_pos a']; exact early_step F h a.1 n
  | commit b =>
    rw [mid_idle (.inr fun _ _ _ e => by cases e), full_send a', send_tail, send_tail, run_sample, run_sample]
    refine coupled_binds _ fun u _ => ?_
    rw [run_sample, run_sample]
    refine coupled_binds _ fun w _ => ?_
    have m := commit_terms (C := C) (C' := C') (ω := ω) (j := j) (J := J) (M := B.toNotes) (n.commit b) u
    simp only [rebase_notes]
    rw [dress_commit false true m]
    rw [run, run, lawWith_seq, lawWith_seq]
    exact coupled_binds _ fun r hr => early_tail h a.1 n (fun _ _ => keeps_drawn hr) rfl m
  | list b =>
    rw [mid_idle (.inr fun _ _ _ e => by cases e), full_send a', send_tail, send_tail, run_sample, run_sample]
    refine coupled_binds _ fun u _ => ?_
    rw [run_sample, run_sample]
    refine coupled_binds _ fun w _ => ?_
    have m := list_terms (C := C) (C' := C') (ω := ω) (j := j) (J := J) (M := B.toNotes) (n.list b) u
    exact early_tail (ω := ω) h a.1 n (fun _ _ => id) (congrArg (·, 0) m) m

end MoulinTables.Two.Wire.Locks.Dead
