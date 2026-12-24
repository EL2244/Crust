import Refine.SeedEngine.Proof.Run.SafeTake
/-! # send finds what it reads, and keeps the invariant -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {x : Party} {aes : Cipher} {k : keys.Keys} {P : Plan} {me : ℕ} {m m' : Mem}

theorem At.grows {c} (C : Core x) (h : At x c) (g : Grows x.plan x.me c x.mem m) : At { x with mem := m } c :=
  ⟨h.1.grows C.1.plain g, h.2.1.more g.toMore, g.known h.2.2.1, h.2.2.2⟩
theorem form_at (C : Core x) (h : At x x.done) : At x.form x.done := by
  obtain ⟨M, wa, kn, r⟩ := h
  have lt : x.done < x.waiting.length := by rw [wa.1]; have := C.2.2.2; omega
  obtain ⟨g, h1, -, h3⟩ := form_pass (me := x.me) (σ := x.done) C.1.plain x.waiting[x.done]! (wa.2.1 _ (bang_mem lt)) x.mem [] M.bits
  refine ⟨M.grows C.1.plain.toFramed g, ⟨by simpa [Party.form] using wa.1, fun l hl w hw => ?_, fun w a b c d => ?_⟩, g.known kn, r⟩
  · rcases List.mem_or_eq_of_mem_set hl with hl | rfl
    · exact wa.2.1 l hl w hw
    · exact wa.2.1 _ (bang_mem lt) w ((h1 w hw).resolve_left (by simp))
  · rcases wa.2.2 w a b c d with t | t
    · by_cases e : (node x.plan w).ready.val = x.done
      · rw [e] at t
        refine (h3 w t).imp_left fun t => ?_
        show w ∈ (x.waiting.set x.done _)[(node x.plan w).ready.val]!
        rw [e, bang (by simpa using lt), List.getElem_set_self]; exact t
      · refine .inl ?_
        show w ∈ (x.waiting.set x.done _)[(node x.plan w).ready.val]!
        rwa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getElem!_eq_getElem?_getD]
    · exact .inr ⟨g.points w t.1, fun k => g.values w (t.2 k)⟩
theorem settle_good (G : Good x) : Good x.settle.2 := by
  unfold Party.settle
  split
  · rename_i s
    obtain ⟨C, G⟩ := G
    refine good_ends C fun _ _ => ⟨C, ?_⟩
    rw [show x.form.stage = .Ready from s]; rw [s] at G
    exact form_at C G
  · exact good_ends G.1 (by simp)

theorem Mems.close {d wait} (hp : Framed P) (h : Mems P me m d d d d) (wa : Waits P me m wait d) (e : wait[d]! = []) (hd : d ≤ rounds P)
    (co : ∀ w ∈ givens P, (node P w).ready.val = d → ((preparers P).testBit me → (m.points w).There) ∧ (Knows P w me → (m.values w).There)) :
    Mems P me m d (d + 1) d d := by
  have key (w) (f : Free P w) (du : Due P (d + 1) d w) :
      Due P d d w ∨ (((preparers P).testBit me → (m.points w).There) ∧ (Knows P w me → (m.values w).There)) := by
    rcases du with du | du
    swap
    · exact .inl (.inr du)
    by_cases r : (node P w).ready.val = d
    swap
    · exact .inl (.inl (by omega))
    by_cases lo : Local (node P w).op
    · have := (wa.2.2 w f.1 lo r.ge (r ▸ hd)).resolve_left (by rw [r, e]; simp)
      exact .inr ⟨fun _ => this.1, this.2⟩
    · cases o : (node P w).op <;> rw [o] at lo <;> simp only [Local, not_true] at lo
      all_goals first
        | exact .inl (.inr (.inr ⟨_, _, .inl o⟩)) | exact .inl (.inr (.inr ⟨_, _, .inr o⟩)) | exact .inl (.inr (.inl ⟨o, r.le⟩))
        | exact .inr (co w (by simp [givens, f.1, o]) r)
  refine ⟨fun t w f du la => (key w f du).elim (fun du => h.points t w f du la) fun a => a.1 t,
    fun w f du kn => (key w f du).elim (fun du => h.values w f du kn) fun a => a.2 kn, fun p lt a ha t u => ?_, h.publics, h.bits,
    h.stars, h.few, h.also⟩
  by_cases c : IsDrawn P a.val ∨ (node P a.val).ready.val < d
  · exact h.masks p lt a ha t c
  have r : (node P a.val).ready.val = d := by rcases u with u | u; exacts [absurd (.inl u) c, by have := fun t => c (.inr t); omega]
  obtain ⟨w, ⟨⟨b, o⟩, k⟩⟩ : _ ∧ _ := (mask_kind hp lt ha).imp_right (·.resolve_left fun t => c (.inl t))
  have := (wa.2.2 _ w.1 (by rw [o]; trivial) r.ge (r ▸ hd)).resolve_left (by rw [r, e]; simp)
  exact ⟨k ▸ h.bits.points _ (w.2.1.trans k) this.1, this.2⟩
theorem Waits.next {wait c} (h : Waits P me m wait c) : Waits P me m wait (c + 1) :=
  ⟨h.1, h.2.1, fun w a b t => h.2.2 w a b (by omega)⟩
theorem Links.idle {o d} (h : Links P me o d d)
    (t : (preparers P).testBit me → ∀ y ∈ o, ∀ l ∈ P.link, d ≠ l.after.val + 1 ∧ d ≠ l.after.val + 3) : Links P me o d (d + 1) :=
  ⟨h.there, h.early, h.weights, fun y a l b c => h.before y a l b (by omega), fun p y a l b c => by have := t p y a l b; omega,
    fun p y a l b c => h.complete p y a l b (by have := t p y a l b; omega)⟩

theorem linkStep_fine (W : Words64) (C : Core x) (h : At x x.done) (p : x.Prepares) : Fine x.linkStep fun a =>
    ∃ m o, a.2 = { x with mem := m, link := o } ∧ Grows x.plan x.me x.done x.mem m ∧ (a.1 = .ok () → Links x.plan x.me o x.done (x.done + 1)) := by
  obtain ⟨M, -, -, L, -⟩ := h
  obtain ⟨R, F, -⟩ := id C
  have one {l l' : Link} (a : l ∈ x.plan.link) (b : l' ∈ x.plan.link) : l' = l := Option.mem_unique b a
  unfold Party.linkStep
  split
  · rename_i hy
    exact .pure ⟨x.mem, x.link, rfl, .refl .., fun _ => L.idle (by simp [hy])⟩
  rename_i y hy
  split
  · rename_i t
    obtain ⟨l, hl, t⟩ := t
    refine .need (M.sums F hl (by omega)) (.pure ?_)
    unfold linkSums
    by_cases c : Complete x.plan y
    · rw [if_pos c]
      refine ⟨_, x.link, rfl, grows_enterK F y, fun _ => ⟨L.there, L.early, L.weights, fun y a l b c => L.before y a l b (by omega),
        fun _ _ _ l' b c => ?_, fun _ y' a _ _ _ => ?_⟩⟩
      · obtain rfl := one hl b; omega
      · rw [hy] at a; cases a; exact c
    · rw [if_neg c]
      exact ⟨x.mem, x.link, rfl, .refl .., by simp⟩
  rename_i n1
  split
  · rename_i t
    obtain ⟨l, hl, t⟩ := t
    have co := L.complete p y hy l hl (by omega)
    refine .need ⟨co, M.prove R F hl (by omega) t⟩ ((Fine.draws (Q := fun a => linkProve x.plan x.me x.rid x.g y x.mem = some a)
      fun _ h => h).bind fun a h => .pure ?_)
    simp only [linkProve] at h
    split at h
    swap
    · cases h
    cases h
    refine ⟨_, _, rfl, grows_enterList F .., fun _ => ⟨by simpa [hy] using L.there, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rintro _ ⟨⟩; exact L.early y hy
    · rintro _ ⟨⟩; exact L.weights y hy
    · intro _ _ l' b c; obtain rfl := one hl b; omega
    · rintro _ _ ⟨⟩ _ _ _; rfl
    · rintro _ _ ⟨⟩ _ _ _; exact co
  rename_i n3
  split
  · rename_i t
    obtain ⟨l, hl, t⟩ := t
    have co := L.complete p y hy l hl (by omega)
    refine .need ⟨L.coin p y hy l hl t, co, M.rows R F hl W p (by omega) t.ge t.le⟩ (.pure ?_)
    refine ⟨_, _, rfl, grows_linkRows (link_ok R hl) y, fun _ => ⟨by simpa [hy] using L.there, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rintro _ ⟨⟩; exact L.early y hy
    · rintro _ ⟨⟩; exact L.weights y hy
    · rintro _ ⟨⟩ _ _ _; rfl
    · intro _ _ _ l' b c; obtain rfl := one hl b; omega
    · rintro _ _ ⟨⟩ _ _ _; exact co
  · exact .pure ⟨x.mem, x.link, rfl, .refl .., fun _ => L.idle fun _ _ _ l hl => ⟨fun t => n1 ⟨l, hl, t⟩, fun t => n3 ⟨l, hl, t⟩⟩⟩

theorem foldlM_length' {β γ δ : Type} (f : List β × γ → δ → Option (List β × γ))
    (hf : ∀ a c b, f a c = some b → b.1.length = a.1.length + 1) (l : List δ) (a b) (h : l.foldlM f a = some b) :
    b.1.length = a.1.length + l.length := by
  induction l generalizing a with
  | nil => cases h; rfl
  | cons c l ih =>
    obtain ⟨a', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [ih a' h2, hf a c a' h1, List.length_cons]; omega
theorem weighRows_fine (C : Core x) (M : Mems x.plan x.me x.mem x.done (x.done + 1) x.done x.done)
    (K : Checks x.plan x.me x.claims.length x.coins.isSome x.done x.done) (p : x.Prepares) (e : x.done = x.plan.weighed.val) :
    Fine x.weighRows fun z => ∃ l c, z = { x with claims := l, coins := c } ∧ Checks x.plan x.me l.length c.isSome x.done (x.done + 1) := by
  unfold Party.weighRows
  split
  · rename_i n
    have := K.coins (e ▸ C.2.1.weighed.1)
    simp [n] at this
  refine .need ⟨?_, fun f hf => M.lines C.1 C.2.1 p hf (by omega) e.ge e.le⟩ ((Fine.draws
    (Q := fun a => a.1.length = x.plan.folds.val.length) fun a h => ?_).bind
    fun a h => .pure ⟨_, _, rfl, fun _ => ⟨p, by omega⟩, fun _ _ => h, fun _ => rfl⟩)
  · by_contra n
    have := (K.some (by simpa using n)).2
    omega
  · rw [foldlM_length' _ _ _ _ _ h]
    · simp
    · intro a c b h
      obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp

theorem Fine.branch {α β : Type} {Q : α → Prop} {R : β → Prop} {c : Prop} [Decidable c] {a b : Halts α} {f : α → Halts β}
    (h : Fine (if c then a else b) Q) (hf : ∀ r, Q r → Fine (f r) R) : Fine (if c then a >>= f else b >>= f) R := by
  split <;> rename_i t
  · exact (if_pos t ▸ h).bind hf
  · exact (if_neg t ▸ h).bind hf
/-- What holds after the engine's own steps. -/
def Set (x : Party) : Prop := Mems x.plan x.me x.mem x.done (x.done + 1) x.done x.done ∧ Waits x.plan x.me x.mem x.waiting (x.done + 1) ∧
  Known x.plan x.me x.mem ∧ Links x.plan x.me x.link x.done (x.done + 1) ∧
  Checks x.plan x.me x.claims.length x.coins.isSome x.done (x.done + 1)
def Along (x y : Party) : Prop := y.plan = x.plan ∧ y.me = x.me ∧ y.done = x.done
theorem Along.core {y : Party} (h : Along x y) (C : Core x) : Core y := by
  unfold Core; rw [h.1, h.2.1, h.2.2]; exact C

theorem prepare_fine (W : Words64) (G : Good x) : Fine x.prepare fun a => Along x a.2 ∧ (a.1 = .ok () → Set a.2) := by
  obtain ⟨C, G⟩ := G
  unfold Party.prepare
  split
  · exact .pure ⟨⟨rfl, rfl, rfl⟩, by simp⟩
  rename_i s
  rw [not_not.1 s] at G
  have A := form_at C G
  have C' : Core x.form := C
  have al : Along x x.form := ⟨rfl, rfl, rfl⟩
  replace A : At x.form x.form.done := A
  generalize x.form = y at *
  dsimp only
  split
  · exact .pure ⟨al, by simp⟩
  rename_i em
  have big : y.done ≤ Usize.max := by have := rounds_lt W C'.1.plain; have := C'.2.2.2; omega
  refine Fine.branch (Q := fun a : Move Unit => ∃ m o, a.2 = { y with mem := m, link := o } ∧ Grows y.plan y.me y.done y.mem m ∧
    (a.1 = .ok () → Links y.plan y.me o y.done (y.done + 1))) ?_ ?_
  · split
    · exact linkStep_fine W C' A ‹_›
    · rename_i p
      exact .pure ⟨y.mem, y.link, rfl, .refl .., fun _ => A.2.2.2.1.idle fun t => absurd t p⟩
  rintro ⟨e, z⟩ ⟨m, o, rfl, g, L⟩
  dsimp only at L ⊢
  split
  · rename_i n; exact .pure ⟨al, fun t => absurd t n⟩
  rename_i ok
  replace L := L (not_not.1 ok)
  split
  · exact .pure ⟨al, by simp⟩
  rename_i co
  obtain ⟨M, wa, kn, -, K⟩ := A.grows C' g
  have M' := M.close C'.1.plain wa (not_not.1 em) C'.2.2.2 (not_not.1 co)
  refine Fine.branch (Q := fun z : Party => ∃ l c, z = { y with mem := m, link := o, claims := l, coins := c } ∧
    Checks y.plan y.me l.length c.isSome y.done (y.done + 1)) ?_ ?_
  · split
    · rename_i t
      exact weighRows_fine (x := { y with mem := m, link := o }) C' M' K t.1 t.2
    · rename_i t
      refine .pure ⟨y.claims, y.coins, rfl, fun n => ⟨(K.some n).1, (K.some n).2.trans (Nat.lt_succ_self _)⟩, fun p w => K.all p ?_, K.coins⟩
      have : y.done ≠ y.plan.weighed.val := fun e => t ⟨p, e⟩
      show y.plan.weighed.val < y.done
      omega
  rintro _ ⟨l, c, rfl, K'⟩
  refine .need (fun ne => ?_) (.pure ⟨al, fun _ => ?_⟩)
  · obtain ⟨p, w⟩ := K'.some (by simpa using ne)
    exact ⟨Nat.le_of_lt_succ w, fun f hf => M'.groups C'.1 C'.2.1 p hf w (by show y.done ≤ y.plan.weighed.val + (y.done - y.plan.weighed.val) + 1; omega) big⟩
  · exact ⟨M'.grows C'.1.plain (grows_handed _), wa.next.more (grows_handed (P := y.plan) (me := y.me) (σ := 0) _).toMore, kn, L, K'⟩

/-- The memory after the drop that follows message d. -/
def dropped (P : Plan) (d : ℕ) (m : Mem) : Mem := { m with points := fun w => if w ∈ dropsAt P d then .none else m.points w }
theorem dropped_at {d w : ℕ} (h : d < lastRead P w) : (dropped P d m).points w = m.points w :=
  if_neg fun t => by simp [dropsAt] at t; omega
theorem Mems.drop {d c s : ℕ} (hd : d < Usize.max) (h : Mems P me m d c d s) : Mems P me (dropped P d m) d c (d + 1) s := by
  refine ⟨fun t w f du la => by rw [dropped_at la]; exact h.points t w f du (by omega), h.values, fun p hp a ha t => ?_, h.publics,
    ⟨fun w r t => ?_, h.bits.values, h.bits.publics⟩, fun a ha => (h.stars a ha).keep le_rfl fun w f ⟨n, z⟩ _ =>
      dropped_at (hd.trans_le (read_other f.1 (by simp [z]))), h.few, fun p hp a ha t => by
        rw [dropped_at (hd.trans_le (read_also (step_mem hp) ha))]; exact h.also p hp a ha t⟩
  · rw [dropped_at (hd.trans_le (read_mask (step_mem hp) ha))]; exact h.masks p hp a ha t
  · by_cases c : w ∈ dropsAt P d
    · simp [dropped, c, Vec.There] at t
    · simp only [dropped, if_neg c] at t ⊢; exact h.bits.points w r t
theorem Waits.drop {d wait} (h : Waits P me m wait (d + 1)) : Waits P me (dropped P d m) wait (d + 1) :=
  ⟨h.1, h.2.1, fun w a b c e => (h.2.2 w a b c e).imp_right fun t =>
    ⟨by rw [dropped_at (lt_of_lt_of_le c (read_ready a))]; exact t.1, t.2⟩⟩
theorem Lasts.drop {d : ℕ} (hd : d < Usize.max) (h : Lasts P me m d) : Lasts P me (dropped P d m) d := by
  refine ⟨fun t w a f du r => ?_, h.values, h.publics, h.known⟩
  have := read_own f.1
  rw [if_neg (by rintro ⟨a, b⟩; rcases r with r | r <;> simp_all)] at this
  rw [dropped_at (hd.trans_le this)]; exact h.points t w a f du r

theorem flat_le {α β : Type} (l : List α) (f : α → List β) (n : ℕ) (h : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun b hb => h b (by simp [hb])
    have := h a (by simp)
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega
theorem star_le (x s) : (keptStar x s).length ≤ 1 := by unfold keptStar; split <;> simp
theorem sent_succ (hp : Framed P) {d : ℕ} (hd : d < rounds P) : sentSteps P (d + 1) = sentSteps P d + (places P (d + 1)).length := by
  rw [hp.rounds (d + 1) (by omega) hd, sentSteps, sentSteps]
  induction List.range P.steps.val.length with
  | nil => rfl
  | cons p l ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs <;> (try simp only [List.length_cons]) <;> omega
theorem round_fine (C : Core x) (S : Set x) (hd : x.done < rounds x.plan) : Fine (x.round k) fun b => ∃ h l st,
    b.2 = { x with mem := { x.mem with handed := h, stars := st }, lists := l } ∧
      ∀ u, b.1 = .ok u → Mems x.plan x.me { x.mem with handed := h, stars := st } x.done (x.done + 1) x.done (x.done + 1) := by
  obtain ⟨R, F, -⟩ := id C
  obtain ⟨M, -⟩ := S
  have mem {p : ℕ} := R.plain.mem_places (r := x.done + 1) (by omega) hd (p := p)
  unfold Party.round
  have read {p} (hp : p ∈ places x.plan (x.done + 1)) {f} (hf : f ∈ (step x.plan p).form) {w}
      (hw : w ∈ reads f ++ dotWires (step x.plan p) ++ nats (step x.plan p).parts.val) :
      Free x.plan w ∧ (node x.plan w).ready.val < x.done + 1 ∧ x.done ≤ lastRead x.plan w := by
    obtain ⟨hp, ro⟩ := mem.1 hp
    obtain ⟨le, L, hL, rfl, e1, e2, e3⟩ := F.forms _ (step_mem hp) f hf
    have hw' : w ∈ reads L.form ++ nats (beside L) := by
      simp only [dotWires, e3, ← e1, ← e2, nats, List.mem_append, List.mem_flatMap, List.mem_map, Option.elim] at hw ⊢
      rcases hw with (hw | ⟨d, hd, hw⟩) | ⟨a, ha, rfl⟩
      · exact .inl hw
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact .inr ⟨_, .inr ⟨d, hd, by simp⟩, rfl⟩
        · exact .inr ⟨d.right.wire, .inr ⟨d, hd, by simp⟩, (List.mem_singleton.1 hw).symm⟩
      · exact .inr ⟨a, .inl (.inr ha), rfl⟩
    have ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, pa⟩, _, _, _, _, S, _⟩ := R.plain.steps p hp
    have := read_form hL (S _ hf).1.1 hw'
    refine ⟨free_of ((F.lines L hL).1 w hw'), ro ▸ (List.mem_append.1 hw).elim ((S _ hf).2.2 w) fun t => ?_, by omega⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 t
    exact (pa a ha).2.2.2.2.2
  have kept {p} (hp : p ∈ places x.plan (x.done + 1)) : ∀ a ∈ keptStar x.mem.points (step x.plan p), StarAt x.plan (x.done + 1) x.mem.points a := by
    unfold keptStar
    split
    swap
    · simp
    rename_i n a r e
    obtain ⟨f, hf, e⟩ := Option.bind_eq_some_iff.1 e
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, S, _⟩ := R.plain.steps p (mem.1 hp).1
    have ok := (S _ hf).1.1 a e
    simp only [List.mem_singleton, forall_eq]
    refine ⟨n, _, r ▸ ok, fun w hw => ?_, by rw [r]⟩
    have := read hp hf (w := w) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simpa [starWires, e] using hw))))
    exact ⟨this.1, ⟨n, (star_wires ok w hw).2.1.trans r⟩, this.2.1⟩
  refine .need ⟨fun p hp se f hf w hw => ?_, ?_⟩ ?_
  · obtain ⟨a, b, c⟩ := read hp hf hw
    exact M.points (R.plain.sender_prepares (mem.1 hp).1 se) w a (.inl b) c
  · have := M.few
    have : sentSteps x.plan x.done ≤ x.plan.steps.val.length := (List.length_filter_le ..).trans (by simp)
    have := cap_eq ▸ R.plain.lengths.2.1
    omega
  dsimp only
  split
  · exact .pure ⟨x.mem.handed, x.lists, x.mem.stars, rfl, by simp⟩
  rename_i ow
  refine (Fine.draws (Q := fun _ => True) fun _ _ => trivial).bind fun _ _ => ?_
  split
  swap
  · exact .dry
  refine .pure ⟨_, _, _, rfl, fun _ _ => ⟨M.points, fun w f du kn => ?_, M.masks, M.publics, ⟨M.bits.points, M.bits.values, M.bits.publics⟩,
    fun a ha => ?_, ?_, M.also⟩⟩
  rotate_left
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map, packedStars] at ha
    rcases ha with (ha | ⟨_, ⟨p, hp, rfl⟩, ha⟩) | ⟨b, -, s, -, p, hp, ha⟩
    · exact (M.stars a ha).keep (Nat.le_succ _) fun _ _ _ _ => rfl
    · exact kept (List.mem_of_mem_filter hp) a ha
    · exact kept (List.mem_of_mem_filter hp) a ha
  · have a := flat_le (x.mine.map (step x.plan)) (keptStar x.mem.points) 1 fun s _ => star_le _ s
    have b : x.mine.length ≤ _ := List.length_filter_le ..
    have c : (packedStars x.plan x.mem (x.done + 1)).length ≤ 16 * (places x.plan (x.done + 1)).length * 42 := by
      refine (flat_le _ _ (16 * (places x.plan (x.done + 1)).length) fun b _ => ?_).trans (Nat.mul_le_mul_left _ ?_)
      · refine (flat_le _ _ (places x.plan (x.done + 1)).length fun s _ => ?_).trans ?_
        · exact (flat_le _ _ 1 fun p _ => star_le ..).trans (by simpa [packedIn] using List.length_filter_le ..)
        · rw [List.length_range, Nat.mul_comm]; exact Nat.mul_le_mul_right _ R.plain.slots_bounds.2
      · simpa [ringBundles] using (List.length_filter_le ..).trans (show (List.range 42).reverse.length ≤ 42 by simp)
    have := M.few
    simp only [List.length_append, List.length_map] at a ⊢
    rw [sent_succ R.plain hd]
    omega
  by_cases c : (node x.plan w).op = .Shown ∧ (node x.plan w).ready.val = x.done + 1
  swap
  · refine M.values w f ?_ kn
    rcases du with du | du | du
    · exact .inl du
    · exact .inr (.inl ⟨du.1, by have := du.2; have : _ ≠ _ := fun t => c ⟨du.1, t⟩; omega⟩)
    · exact .inr (.inr du)
  obtain ⟨p, hp, o, ho, rfl, kn'⟩ := shown_gained F f.1 c.1
  obtain ⟨i, ki, ei⟩ := kn' _ (me_lt C) kn
  have ho' : (step x.plan p).out = some o := (List.mem_append.1 ho).elim (fun t => by simpa using t) fun t => by
    obtain ⟨a, ha, -⟩ := List.mem_map.1 t
    have := (also_facts R.plain hp ha).1
    rw [ki] at this; cases this
  have S := R.plain.steps p hp
  have pl : p ∈ places x.plan (x.done + 1) := mem.2 ⟨hp, by rw [← (out_facts S ho').2.2.2]; exact c.2⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, pk, -, S⟩ := S
  rw [ki] at S
  have := (not_not.1 fun t => ow ⟨p, pl, t⟩).2 (List.mem_filter.2 ⟨pl, by
    refine decide_eq_true ⟨by rw [Sends, S.2.1, ei]; simp, Option.eq_none_iff_forall_not_mem.2 fun a ha => ?_⟩
    have := (pk a ha).2.2.2.2.2
    simp [ki] at this⟩)
  simp only [ki] at this
  exact this o (by simp [ho'])

theorem verdict_fine (W : Words64) (C : Core x) (S : Set x) (hk : k.me.val = x.me) (hd : x.done = rounds x.plan) :
    Fine (x.verdict aes k) fun b => Along x b.2 ∧ Lasts x.plan x.me b.2.mem x.done := by
  obtain ⟨R, F, -⟩ := id C
  obtain ⟨M, -, kn, L, K⟩ := S
  have big := rounds_lt W R.plain
  have la := M.lasts kn (by omega)
  unfold Party.verdict
  by_cases p : x.Prepares
  swap
  · simp only [if_neg p]
    exact .need (fun t => absurd t p) ((Fine.draws (Q := fun _ => True) fun _ _ => trivial).bind fun _ _ =>
      (Fine.draws (Q := fun _ => True) fun _ _ => trivial).bind fun _ _ => .pure ⟨⟨rfl, rfl, rfl⟩,
        la.more ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ kn⟩)
  simp only [if_pos p]
  have g := drawn_more (P := x.plan) (m := x.mem) aes k .Blind x.rid
  have w := F.weighed.2
  refine .need (fun _ => ⟨K.all p (by omega), fun y hy => ?_, L.there, fun f hf => ?_⟩)
    ((Fine.draws (Q := fun _ => True) fun _ _ => trivial).bind fun _ _ =>
      (Fine.draws (Q := fun _ => True) fun _ _ => trivial).bind fun _ _ => .pure ⟨⟨rfl, rfl, rfl⟩, la.more ⟨g.points, g.values, g.publics⟩ ?_⟩)
  · obtain ⟨l, hl⟩ : ∃ l, x.plan.link = some l := Option.isSome_iff_exists.1 (by rw [← L.there, show x.link = some y from hy]; rfl)
    have := (F.link l hl).1
    obtain ⟨a, b⟩ := M.gap R F hl p (by omega) (by omega) (by omega)
    refine ⟨L.weights y hy l hl (by omega), fun D hD u hu => ⟨g.points _ (a D hD u hu).1, ?_⟩, fun i hi w hw => g.points _ (b i hi w hw)⟩
    exact (a D hD u hu).2
  · obtain ⟨a, b⟩ := M.opened R hf hd.ge w
    exact ⟨a, b, fun u hu => (drawn_point aes k x.rid ((F.folds f hf).2 u hu)).there⟩
  · exact hk ▸ drawn_known F aes .Blind x.rid (hk ▸ me_lt C) (hk ▸ kn)

theorem sealed_fine (C : Core x) (S : Set x) (hd : x.done < rounds x.plan) : Fine (x.sealedRound k) fun b => ∃ h l st t,
    b.2 = { x with mem := { x.mem with handed := h, stars := st }, lists := l, sum := t } ∧
      ∀ u, b.1 = .ok u → Mems x.plan x.me { x.mem with handed := h, stars := st } x.done (x.done + 1) x.done (x.done + 1) := by
  refine .map ((round_fine C S hd).mono ?_)
  rintro ⟨e, z⟩ ⟨h, l, st, rfl, M⟩
  cases e
  · exact ⟨h, l, st, _, rfl, M⟩
  · simp only [Party.seal]
    split <;> exact ⟨h, l, st, _, rfl, fun _ _ => M _ rfl⟩
theorem send_fine (W : Words64) (G : Good x) : Fine (x.send aes k) fun a => Good a.2 := by
  have big := rounds_lt W G.1.1.plain
  have le := G.1.2.2.2
  unfold Party.send
  refine .map (Fine.mono (Q := fun a => Core a.2 ∧ ∀ u, a.1 = .ok u → Good a.2) ?_ fun a t => good_ends t.1 t.2)
  unfold Party.message
  split
  · exact .pure ⟨G.1, by simp⟩
  rename_i hk
  replace hk := (not_not.1 hk).1
  rw [if_neg fun s : x.stage = .Prepared => by have := G.2; rw [s] at this; exact this]
  refine (prepare_fine W G).bind ?_
  rintro ⟨e, y⟩ ⟨al, S⟩
  have C := al.core G.1
  obtain ⟨e1, e2, e3⟩ := al
  dsimp only at e1 e2 e3 S C ⊢
  cases e with
  | error e => exact .pure ⟨C, by simp⟩
  | ok u =>
    replace S := S rfl
    rw [← e3, ← e1] at le
    rw [← e1] at big
    rw [← e1, ← e3]
    dsimp only
    by_cases d : y.done = rounds y.plan
    · simp only [if_pos d]
      refine (verdict_fine W C S (hk.trans e2.symm) d).bind fun b ⟨al, la⟩ => .pure ⟨al.core C, fun _ _ => ⟨al.core C, ?_⟩⟩
      show Lasts b.2.plan b.2.me (dropped y.plan y.done b.2.mem) b.2.done
      rw [al.1, al.2.1, al.2.2]; exact la.drop (by omega)
    · simp only [if_neg d]
      refine (sealed_fine C S (by omega)).bind ?_
      rintro ⟨e, z⟩ ⟨h, l, st, t, rfl, M⟩
      refine .pure ⟨C, fun u t => ⟨C, lt_of_le_of_ne le d, ?_⟩⟩
      exact ⟨(M u t).drop (by omega), (S.2.1.more (m' := { y.mem with handed := h, stars := st })
        ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩).drop, S.2.2.1, S.2.2.2⟩

end Refine.SeedEngine.Batch.Proof.Safe
