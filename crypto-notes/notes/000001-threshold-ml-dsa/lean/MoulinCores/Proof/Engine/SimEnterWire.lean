import MoulinCores.Proof.Engine.SimEnterWireActs

/-! # The calls of one entry, for all attempts of a batch -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over Enter
namespace EnterWire
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {key : Key}
  {W : Desk F.rings} {V : Vault p} {y : Name → p.Party → Vec 5 Fq} {T : Tab (ZV F C C')} {n : ℕ} {r : MoulinCores.Request p} {k : Public}

theorem new_block (hp : r.program = .attempts) {a : ℕ} (ha : a < r.size) (b) : r.New n (.block ((n, a), b)) ↔ r.carried a b = none := by
  simp only [Request.New, hp]
  exact ⟨fun ⟨_, _, _, h, e⟩ => by cases e; exact h, fun h => ⟨a, ha, b, h, rfl⟩⟩
theorem new_iff (hp : r.program = .attempts) (x : Item p) : r.New n x ↔ ∃ a < r.size, ∃ b, r.carried a b = none ∧ x = .block ((n, a), b) := by
  simp only [Request.New, hp]

/-! ## Blocks -/
theorem blocks_no (hk : W.book.key = some k) (hr : W.book.requests[n]? = some r) {a v}
    (h : ∀ b, ¬ (r.New n (.block ((n, a), b)) ∧ .block ((n, a), b) ∉ W.book.made)) : ∀ l : List p.Slot,
    run (C := C) (C' := C') N key (l.forM fun b => do let _ ← ideal' (.act n (.block a b v))) (W, V, y) T = .pure (((), W, V, y), T)
  | [] => rfl
  | b :: l => by
    refine (run_bind (do let _ ← ideal' (.act n (.block a b v))) (fun _ => l.forM fun b => do let _ ← ideal' (.act n (.block a b v))) _ _).trans ?_
    rw [run_bind, block_no hk hr (h b), PMF.pure_bind, run_pure, PMF.pure_bind]
    exact blocks_no hk hr h l
theorem blocks_ok (hk : W.book.key = some k) (hr : W.book.requests[n]? = some r) (hp : r.program = .attempts) {a v} (ha : a < r.size)
    (on' : ∀ l ∈ p.signers r.crew \ C, W.book.status l n ≠ .idle) (h : ∀ b, .block ((n, a), b) ∉ W.book.made) :
    Coupled (fun c z => z.2 = T ∧ ∃ M K, z.1.2 = ({ W with book := { W.book with made := M } }, { V with cores := K }, y) ∧
        (∀ x, x ∈ M ↔ x ∈ W.book.made ∨ ∃ b, r.carried a b = none ∧ x = .block ((n, a), b)) ∧
        ∀ β, K β = if β.1 = (n, a) ∧ r.carried a β.2 = none then c β.2 else V.cores β) 1 0
      (each p.slots fun b => if r.carried a b = none then coreDraw v else pure ⟨default, 0, default⟩)
      (run (C' := C') N key ((List.finRange p.slots).forM fun b => do let _ ← ideal' (.act n (.block a b v))) (W, V, y) T) := by
  have := each_steps (N := N) (key := key) (T := T) (fun b : p.Slot => do let _ ← ideal' (.act n (.block a b v)))
    (fun b => if r.carried a b = none then coreDraw v else pure ⟨default, 0, default⟩) (fun _ _ => ())
    (fun s => ∃ M K, s = ({ W with book := { W.book with made := M } }, { V with cores := K }, y) ∧
      (∀ x, (∀ b, x ≠ .block ((n, a), b)) → (x ∈ M ↔ x ∈ W.book.made)) ∧ ∀ β, β.1 ≠ (n, a) → K β = V.cores β)
    (fun b s => .block ((n, a), b) ∉ s.1.book.made ∧ s.2.1.cores ((n, a), b) = V.cores ((n, a), b))
    (fun b c s => (.block ((n, a), b) ∈ s.1.book.made ↔ r.carried a b = none) ∧
      s.2.1.cores ((n, a), b) = if r.carried a b = none then c else V.cores ((n, a), b)) ?_ (W, V, y)
    ⟨_, _, rfl, fun _ _ => Iff.rfl, fun _ _ => rfl⟩ fun b => ⟨h b, rfl⟩
  · rw [forM_each, run, serveWire_map, law_map, ← PMF.map_id (each _ _)]
    refine Coupled.map (this.mono ?_ le_rfl le_rfl)
    rintro c ⟨⟨u, s⟩, T'⟩ ⟨-, rfl, ⟨M, K, rfl, hM, hK⟩, post⟩
    refine ⟨rfl, M, K, rfl, fun x => ?_, fun β => ?_⟩
    · by_cases e : ∃ b, x = .block ((n, a), b)
      · obtain ⟨b, rfl⟩ := e
        refine (post b).1.trans ⟨fun e => .inr ⟨b, e, rfl⟩, fun e => e.elim (fun e => (h b e).elim) ?_⟩
        rintro ⟨_, e, e'⟩; cases e'; exact e
      · rw [hM x fun b e' => e ⟨b, e'⟩]
        exact ⟨.inl, fun e' => e'.elim id fun ⟨b, _, e'⟩ => (e ⟨b, e'⟩).elim⟩
    · obtain ⟨m, b⟩ := β
      by_cases e : m = (n, a)
      · subst e; simpa using (post b).2
      · rw [hK _ e, if_neg fun e' => e e'.1]
  · rintro b _ ⟨M, K, rfl, hM, hK⟩ ⟨h₁, h₂⟩
    rw [run_bind]
    by_cases e : r.carried a b = none
    · rw [if_pos e, block_ok (W := { W with book := { W.book with made := M } }) (r := r) (k := k) hk hr ⟨on', (new_block hp ha b).2 e, h₁⟩, PMF.bind_map, ← PMF.bind_pure (coreDraw v), PMF.bind_bind]
      refine coupled_binds _ fun c _ => ?_
      rw [PMF.pure_bind]
      refine Coupled.pure ⟨rfl, rfl, ⟨_, _, rfl, fun x hx => ?_, fun β hβ => ?_⟩, ⟨by simp [e], by simp [e]⟩, fun b' hb => ?_⟩
      · rw [Set.mem_insert_iff, or_iff_right (hx b)]; exact hM x hx
      · rw [update_of_ne (by rintro rfl; exact hβ rfl)]; exact hK β hβ
      · have n₁ : (Item.block ((n, a), b') : Item p) ≠ .block ((n, a), b) := fun e => hb (by cases e; rfl)
        have n₂ : (((n, a), b') : Block p) ≠ ((n, a), b) := fun e => hb (by cases e; rfl)
        simp only [Set.mem_insert_iff, n₁, false_or, update_of_ne n₂]
        exact ⟨id, fun _ => id⟩
    · rw [if_neg e, block_no (W := { W with book := { W.book with made := M } }) (r := r) (k := k) hk hr fun e' => e ((new_block hp ha b).1 e'.1), PMF.pure_bind]
      exact Coupled.pure ⟨rfl, rfl, ⟨M, K, rfl, hM, hK⟩, ⟨iff_of_false h₁ e, by rw [if_neg e]; exact h₂⟩, fun _ _ => ⟨id, fun _ => id⟩⟩

/-! ## What a step keeps -/
variable (n r) (fresh : Prop) (w s s' : Wire.State (R := F.rings))
/-- All that belongs to attempt `a`. -/
def cell (a : ℕ) : (p.Slot → Prop) × Prop × Finset p.Party × (p.Slot → Core p) × Try p × (p.Party → Vec 5 Fq) :=
  (fun b => .block ((n, a), b) ∈ s.1.book.made, (n, a) ∈ s.1.book.started, s.1.book.entered (n, a), fun b => s.2.1.cores ((n, a), b),
    s.2.1.tries (n, a), s.2.2 (n, a))
/-- The state `s` differs from `w` at the attempts in `S` alone. -/
structure Off (S : ℕ → Prop) : Prop where
  book : s.1.book = graft w.1.book s.1.book ∧ s.1.book.splits = w.1.book.splits
  desk : s.1.named = w.1.named ∧ s.1.marks = w.1.marks ∧ s.1.lead = w.1.lead ∧ s.1.tested = w.1.tested
  vault : s.2.1.nonces = w.2.1.nonces ∧ s.2.1.kits = w.2.1.kits
  made : ∀ x, (∀ a b, S a → x ≠ .block ((n, a), b)) → (x ∈ s.1.book.made ↔ x ∈ w.1.book.made)
  cores : ∀ β, ¬ (β.1.1 = n ∧ S β.1.2) → s.2.1.cores β = w.2.1.cores β
  rest : ∀ a, ¬ (a.1 = n ∧ S a.2) → (a ∈ s.1.book.started ↔ a ∈ w.1.book.started) ∧ s.1.book.entered a = w.1.book.entered a ∧
    s.2.1.tries a = w.2.1.tries a ∧ s.2.2 a = w.2.2 a
/-- The count of started attempts. -/
def Counted : Prop := (fresh → s.1.book.tries = s.1.book.started.ncard ∧ s.1.book.started.Finite) ∧
  (¬ fresh → s.1.book.tries = w.1.book.tries ∧ s.1.book.started = w.1.book.started)
variable {n r fresh w s s'}
theorem Off.refl (S) : Off n w w S := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => ⟨Iff.rfl, rfl, rfl, rfl⟩⟩
theorem Off.trans {S : ℕ → Prop} {a : ℕ} (h : Off n w s S) (h' : Off n s s' (· = a)) (ha : S a) : Off n w s' S where
  book := ⟨h'.book.1.trans (by rw [h.book.1]; rfl), h'.book.2.trans h.book.2⟩
  desk := ⟨h'.desk.1.trans h.desk.1, h'.desk.2.1.trans h.desk.2.1, h'.desk.2.2.1.trans h.desk.2.2.1, h'.desk.2.2.2.trans h.desk.2.2.2⟩
  vault := ⟨h'.vault.1.trans h.vault.1, h'.vault.2.trans h.vault.2⟩
  made x hx := (h'.made x fun _ b e => hx _ b (e ▸ ha)).trans (h.made x hx)
  cores β hβ := (h'.cores β fun e => hβ ⟨e.1, e.2 ▸ ha⟩).trans (h.cores β hβ)
  rest c hc := let u := h'.rest c fun e => hc ⟨e.1, e.2 ▸ ha⟩; let v := h.rest c hc
    ⟨u.1.trans v.1, u.2.1.trans v.2.1, u.2.2.1.trans v.2.2.1, u.2.2.2.trans v.2.2.2⟩
theorem Off.cell {a b : ℕ} (h : Off n s s' (· = a)) (hb : b ≠ a) : cell n s' b = cell n s b := by
  have u := h.rest (n, b) fun e => hb e.2
  refine Prod.ext (funext fun c => propext (h.made _ fun _ _ e e' => hb (by cases e'; exact e))) (Prod.ext (propext u.1) (Prod.ext u.2.1
    (Prod.ext (funext fun c => h.cores _ fun e => hb e.2) (Prod.ext u.2.2.1 u.2.2.2))))
theorem off_entered (a j z d) : Off n (W, V, y) (entered W V y (n, a) j z d) (· = a) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ => Iff.rfl, fun _ _ => rfl, fun c hc =>
    have e : c ≠ (n, a) := fun e => hc (e ▸ ⟨rfl, rfl⟩)
    ⟨Iff.rfl, update_of_ne e .., update_of_ne e .., update_of_ne e ..⟩⟩

variable (C key n r fresh w) in
/-- The cell of attempt `a` after its calls. -/
def target (j : p.Party) (R : Vec 6 Fq) (a : ℕ) (x : Draw p) :
    (p.Slot → Prop) × Prop × Finset p.Party × (p.Slot → Core p) × Try p × (p.Party → Vec 5 Fq) :=
  let t := before C n r fresh w a x
  (fun b => .block ((n, a), b) ∈ w.1.book.made ∨ r.carried a b = none, True, insert j (w.1.book.entered (n, a)),
    fun b => coreAt n r fresh w a x ((n, a), b),
    { t with entered := insert j t.entered, noise := t.noise + x.2.1, terms := t.terms + termOf C key n j r fresh w R a x },
    update (w.2.2 (n, a)) j (modq x.2.1.1))

/-- The entry, once the attempt stands as `before` and `coreAt` say. -/
theorem entry {j R a} {c : (p.Slot → Core p) × Dither} (hw : Ready C N n j r fresh w) (ha : a < r.size) (hk : W.book.key = some k)
    (hr : W.book.requests[n]? = some r) (hj : W.book.status j n ≠ .idle) (hn : V.nonces = w.2.1.nonces)
    (made : ∀ b, .block ((n, a), b) ∈ W.book.made ↔ .block ((n, a), b) ∈ w.1.book.made ∨ r.carried a b = none)
    (started : (n, a) ∈ W.book.started) (ent : W.book.entered (n, a) = w.1.book.entered (n, a)) (hy : y (n, a) = w.2.2 (n, a))
    (try' : V.tries (n, a) = before C n r fresh w a (c, 0, 0))
    (cores : ∀ β, β.1.1 ≠ n ∨ β.1 = (n, a) → V.cores β = coreAt n r fresh w a (c, 0, 0) β) :
    Coupled (fun x z => z.1.1 = termOf C key n j r fresh w R a x ∧ z.2 = T ∧ cell n z.1.2 a = target C key n r fresh w j R a x ∧
        ∃ u d, z.1.2 = entered W V y (n, a) j u d) 1 0
      ((Draws.law p ((planOf C n r w a).split.share (w.2.1.nonces (r.nonce a)).x j)).bind fun z => (unif (Vec 6 Fq)).bind fun u => .pure (c, z, u))
      (run (C' := C') N key ((·.getD 0) <$> ideal' (.act n (.enter a j R 0))) (W, V, y) T) := by
  have plan : (V.tries (n, a)).plan = planOf C n r w a := by
    rw [try', before]; split_ifs with f
    exacts [rfl, (hw.old f a ha).2.2.1]
  have res (i) : V.cores ((V.tries (n, a)).plan.block i) = coreAt n r fresh w a (c, 0, 0) ((V.tries (n, a)).plan.block i) := by
    refine cores _ ?_
    rw [plan]
    show ((r.carried a (p.slot i)).getD (n, a)).1 ≠ n ∨ (r.carried a (p.slot i)).getD (n, a) = (n, a)
    rcases e : r.carried a (p.slot i) with _ | z
    exacts [.inr rfl, .inl (hw.carried a ha _ z e).1]
  have law' := enter_ok (C := C) (C' := C') (N := N) (key := key) (V := V) (y := y) (T := T) (R := R) hk hr
    ⟨hj, started, ent ▸ (hw.unentered a ha).1⟩
  simp only [run] at law'
  rw [run, serveWire_map, law_map, law', PMF.map_bind, ← hn, show r.nonce a = (V.tries (n, a)).plan.nonce by rw [plan]; rfl, ← plan]
  refine coupled_binds _ fun z _ => ?_
  have fin (u d : Vec 6 Fq) (e : d = termOf C key n j r fresh w R a (c, z, u)) :
      cell n (entered W V y (n, a) j z d) a = target C key n r fresh w j R a (c, z, u) := by
    refine Prod.ext (funext fun b => propext (made b)) (Prod.ext (propext (iff_true_intro started)) (Prod.ext ?_
      (Prod.ext (funext fun b => cores _ (.inr rfl)) (Prod.ext ?_ ?_))))
    · simp [cell, entered, target, ent]
    · simp only [cell, entered, target, update_self, try', e]; rfl
    · simp [cell, entered, target, hy, (hw.unentered a ha).2]
  have term (u : Vec 6 Fq) : termOf C key n j r fresh w R a (c, z, u) = if insert j (V.tries (n, a)).entered = (V.tries (n, a)).plan.honest then
      image key.1.2 ((V.tries (n, a)).noise + z) + (fun i => ((V.tries (n, a)).dither.modq i -
        (V.cores ((V.tries (n, a)).plan.block i)).residue i) * 16⁻¹) + R - (V.tries (n, a)).terms else u := by
    simp only [res]; rw [try']; rfl
  rw [PMF.map_comp]
  split_ifs with last
  · rw [PMF.pure_map]
    refine coupled_left _ fun u _ => Coupled.pure ⟨?_, rfl, fin u _ ?_, _, _, rfl⟩ <;> rw [term, if_pos last]
    rfl
  · refine coupled_binds _ fun u _ => Coupled.pure ⟨?_, rfl, fin u _ ?_, _, _, rfl⟩ <;> rw [term, if_neg last]
    rfl

/-- The calls for one attempt. -/
theorem one {j} {v : F.Index → p.Named} {R : F.Index → Vec 6 Fq} {a : F.Index} (hw : Ready C N n j r fresh w) (ha : a.val < r.size)
    (g : Off n w s (· < r.size)) (ct : Counted fresh w s) (pre : cell n s a = cell n w a) :
    Coupled (fun x z => z.1.1 = termOf C key n j r fresh w (R a) a x ∧ z.2 = T ∧ cell n z.1.2 a = target C key n r fresh w j (R a) a x ∧
        Off n s z.1.2 (· = a) ∧ Counted fresh w z.1.2) 1 0 (drawOf C n j r fresh w (v a) a) (run (C' := C') N key (calls n j v R a) s T) := by
  obtain ⟨W, V, y⟩ := s
  obtain ⟨k, hk⟩ := hw.key
  have hk : W.book.key = some k := by have := g.book.1; dsimp only at this; rw [this]; exact hk
  have hr : W.book.requests[n]? = some r := by have := g.book.1; dsimp only at this; rw [this]; exact hw.request
  have st : W.book.status = w.1.book.status := by have := g.book.1; dsimp only at this; rw [this]; rfl
  have sp : W.book.splits = w.1.book.splits := g.book.2
  simp only [cell, Prod.mk.injEq] at pre
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := pre
  have c₁ (b) : .block ((n, a), b) ∈ W.book.made ↔ .block ((n, a), b) ∈ w.1.book.made := (congrFun c₁ b).to_iff
  have far (β : Block p) (h : β.1.1 ≠ n ∨ β.1 = (n, a.val)) : V.cores β = w.2.1.cores β := by
    rcases h with h | h
    · exact g.cores β fun e => h e.1
    · obtain ⟨_, b⟩ := β; cases h; exact congrFun c₄ b
  have hj : W.book.status j n ≠ .idle := st ▸ hw.going j hw.mem
  rw [calls, drawOf, run_bind]
  by_cases f : fresh
  · obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hw.new f
    obtain ⟨t₁, t₂⟩ := ct.1 f
    simp only [if_pos f, bind, pure, PMF.bind_bind, PMF.pure_bind]
    refine coupled_seq (blocks_ok hk hr hw.program ha (st ▸ hw.going) fun b e => n₁ a b ((c₁ b).1 e)) ?_
    rintro c ⟨⟨u, _⟩, T'⟩ ⟨rfl, M, K, rfl, hM, hK⟩
    have ns : (n, a.val) ∉ W.book.started := fun e => (n₂ a).1 (c₂ ▸ e)
    have cap : W.book.tries < N.tries := by
      have sub : insert (n, a.val) W.book.started ⊆ w.1.book.started ∪ (fun i => (n, i)) '' ((range r.size : Finset ℕ) : Set ℕ) := by
        rintro ⟨m, i⟩ e
        by_cases z : m = n ∧ i < r.size
        · exact .inr ⟨i, by simpa using z.2, by rw [z.1]⟩
        · rcases e with e | e
          · cases e; exact (z ⟨rfl, ha⟩).elim
          · exact .inl ((g.rest (m, i) z).1.1 e)
      have l₁ := Set.ncard_le_ncard sub (n₄.union ((finite_toSet _).image _))
      have l₂ := Set.ncard_union_le w.1.book.started ((fun i => (n, i)) '' ((range r.size : Finset ℕ) : Set ℕ))
      have l₃ : ((fun i => (n, i)) '' ((range r.size : Finset ℕ) : Set ℕ)).ncard ≤ r.size :=
        (Set.ncard_image_le (s := ((range r.size : Finset ℕ) : Set ℕ)) (finite_toSet _)).trans (by rw [Set.ncard_coe_finset, card_range])
      rw [Set.ncard_insert_of_notMem ns t₂] at l₁
      dsimp only at t₁; omega
    have all (b) : Item.block (r.blockAt n a b) ∈ M := by
      rw [hM, Request.blockAt]
      rcases e : r.carried a b with _ | z
      · exact .inr ⟨b, e, rfl⟩
      · have := hw.carried a ha b z e
        exact .inl ((g.made _ fun _ _ _ e' => this.1 (by cases e'; rfl)).2 this.2)
    have law' := start_ok (C := C) (C' := C') (key := key) (W := { W with book := { W.book with made := M } }) (V := { V with cores := K }) (y := y)
      (T := T') hk hr ⟨st ▸ hw.going, hw.program, ha, ns, cap, all⟩
    refine (congrArg (Coupled _ 1 0 _) ((run_bind (ideal' (.act n (.start a))) _ _ _).trans (by rw [law', PMF.bind_map]))).mpr ?_
    refine coupled_binds _ fun U _ => (entry (C' := C') (key := key) (T := T') (R := R a) (c := (c, U)) (k := k)
      (W := { W with book := { W.book with made := M, started := insert (n, a.val) W.book.started, tries := W.book.tries + 1 } })
      (V := { V with cores := K, tries := update V.tries (n, a) { plan := planOf C n r (W, V, y) a, dither := U } }) (y := y)
      hw ha hk hr hj g.vault.1 (fun b => ?_) (Set.mem_insert ..) c₃ c₆ ?_
      fun β hβ => ?_).mono ?_ le_rfl le_rfl
    · refine (hM _).trans (or_congr (c₁ b) ⟨?_, fun e => ⟨b, e, rfl⟩⟩)
      rintro ⟨_, e, e'⟩; cases e'; exact e
    · simp only [update_self, before, if_pos f, planOf, sp]
    · simp only [coreAt, f, true_and, hK, far β hβ]
    · rintro x ⟨⟨d, _⟩, T''⟩ ⟨e₁, e₂, e₃, z, d', rfl⟩
      refine ⟨e₁, e₂, e₃, Off.trans (s := (_, _, _)) ?_ (off_entered _ _ _ _) rfl, fun _ => ⟨?_, t₂.insert _⟩, fun e => (e f).elim⟩
      · refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, fun x hx => (hM x).trans (or_iff_left fun ⟨b, _, e⟩ => hx _ b rfl e),
          fun β hβ => (hK β).trans (if_neg fun e => hβ (by rw [e.1]; exact ⟨rfl, rfl⟩)), fun c hc => ?_⟩
        have e : c ≠ (n, a.val) := fun e => hc (e ▸ ⟨rfl, rfl⟩)
        exact ⟨by simp [e], rfl, update_of_ne e .., rfl⟩
      · exact (congrArg (· + 1) t₁).trans (Set.ncard_insert_of_notMem ns t₂).symm
  · obtain ⟨o₁, o₂, -, -⟩ := hw.old f a ha
    have o₂ : (n, a.val) ∈ W.book.started := c₂ ▸ o₂
    simp only [if_neg f, bind, pure, PMF.pure_bind]
    erw [blocks_no hk hr fun b e => e.2 ((c₁ b).2 (o₁ b ((new_block hw.program ha b).1 e.1))), PMF.pure_bind, run_bind, start_no hk hr o₂,
      PMF.pure_bind]
    refine (entry (c := (fun _ => ⟨default, 0, default⟩, 0)) (k := k) hw ha hk hr hj g.vault.1
      (fun b => (c₁ b).trans ⟨.inl, fun e => e.elim id (o₁ b)⟩) o₂ c₃ c₆ ?_ fun β hβ => ?_).mono ?_ le_rfl le_rfl
    · rw [before, if_neg f]; exact c₅
    · rw [coreAt, if_neg fun e => f e.1]; exact far β hβ
    · rintro x ⟨⟨d, _⟩, T''⟩ ⟨e₁, e₂, e₃, z, d', rfl⟩
      exact ⟨e₁, e₂, e₃, off_entered _ _ _ _, fun e => (f e).elim, ct.2⟩
end EnterWire
open EnterWire

theorem enterWire : EnterWire := by
  intro p F C C' N key n j r fresh w o v R T hw ho
  refine (each_steps (N := N) (key := key) (T := T) (fun a => if a.val < o.size then calls n j v R a else pure 0) _
    (fun a x => if a.val < r.size then termOf C key n j r fresh w (R a) a x else 0)
    (fun s => Off n w s (· < r.size) ∧ Counted fresh w s) (fun a s => cell n s a = cell n w a)
    (fun a x s => a.val < r.size → cell n s a = target C key n r fresh w j (R a) a x) (fun a s g pre => ?_) w
    ⟨.refl _, fun f => ⟨(hw.new f).2.2.1, (hw.new f).2.2.2.1⟩, fun _ => ⟨rfl, rfl⟩⟩ fun _ => rfl).mono ?_ le_rfl le_rfl
  · rw [ho]
    split_ifs with ha
    · refine (one hw ha g.1 g.2 pre).mono (fun x z ⟨e₁, e₂, e₃, e₄, e₅⟩ => ⟨e₁, e₂, ⟨g.1.trans e₄ ha, e₅⟩, fun _ => e₃, fun b hb => ?_⟩) le_rfl le_rfl
      rw [e₄.cell (Fin.val_injective.ne hb)]
      exact ⟨id, fun _ => id⟩
    · exact Coupled.pure ⟨rfl, rfl, g, fun e => (ha e).elim, fun _ _ => ⟨id, fun _ => id⟩⟩
  · rintro x ⟨⟨d, s⟩, T'⟩ ⟨e₁, e₂, ⟨g, ct⟩, post⟩
    have post (a : ℕ) (ha : a < r.size) := post ⟨a, ha.trans_le hw.size⟩ ha
    simp only [cell, target, Prod.mk.injEq] at post
    refine ⟨e₁, ⟨g.book, g.desk, fun z => ?_, fun ⟨m, a⟩ => ?_, fun ⟨m, a⟩ l => ?_, fun e => ?_, g.vault,
      ⟨fun β hβ => g.cores β fun e => hβ e.1, fun a b ha => congrFun (post a ha).2.2.2.1 b⟩, fun a ha => (g.rest a fun e => ha e.1).2.2.1,
      fun a ha => (post a ha).2.2.2.2.1, fun ⟨m, a⟩ l => ?_⟩, e₂⟩
    · rw [new_iff hw.program]
      by_cases e : ∃ a < r.size, ∃ b, z = .block ((n, a), b)
      · obtain ⟨a, ha, b, rfl⟩ := e
        refine (congrFun (post a ha).1 b).to_iff.trans (or_congr_right ⟨fun e => ⟨rfl, a, ha, b, e, rfl⟩, ?_⟩)
        rintro ⟨-, _, -, _, e, e'⟩; cases e'; exact e
      · rw [g.made z fun a b ha e' => e ⟨a, ha, b, e'⟩]
        exact (or_iff_left fun ⟨_, a, ha, b, _, e'⟩ => e ⟨a, ha, b, e'⟩).symm
    · by_cases e : m = n ∧ a < r.size
      · obtain ⟨rfl, ha⟩ := e
        exact iff_of_true (of_eq_true (post a ha).2.1) (.inr ⟨rfl, ha⟩)
      · exact (g.rest (m, a) e).1.trans (or_iff_left e).symm
    · by_cases e : m = n ∧ a < r.size
      · obtain ⟨rfl, ha⟩ := e
        rw [(post a ha).2.2.1]; simp [ha, or_comm]
      · rw [(g.rest (m, a) e).2.1]; exact (or_iff_left fun e' => e ⟨e'.1, e'.2.1⟩).symm
    · by_cases f : fresh
      · exact (ct.1 f).1
      · rw [(ct.2 f).1, (ct.2 f).2]; exact e
    · by_cases e : m = n ∧ a < r.size
      · obtain ⟨rfl, ha⟩ := e
        rw [(post a ha).2.2.2.2.2]
        by_cases hl : l = j
        · subst hl; rw [update_self, dif_pos ⟨rfl, ha, ha.trans_le hw.size, rfl⟩]
        · rw [update_of_ne hl, dif_neg fun e => hl e.2.2.2]
      · rw [(g.rest (m, a) e).2.2.2, dif_neg fun e' => e ⟨e'.1, e'.2.1⟩]

end MoulinCores.Run
