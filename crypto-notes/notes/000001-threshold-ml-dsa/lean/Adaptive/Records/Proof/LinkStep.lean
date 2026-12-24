import Adaptive.Records.Proof.LinkAux
/-! # One call, in the game on tables and under the relay -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function Tables Net Link
open scoped ENNReal
variable {G I α K S T β γ : Type} {RG : G → Type} {N : Net G RG I α} [Fintype T] [Nonempty T] {L : Link N K S T} {E : Env G RG}

/-! ## The two stacks of hosts -/
abbrev Point (L : Link N K S T) := (Fin 1 → L.E ⊕ K) × L.CT × N.Cell S T
abbrev Marks (L : Link N K S T) := Tab fun _ : Point L => L.Y
abbrev Rest (L : Link N K S T) := Tab fun _ : K × L.CT × N.Cell S T => L.Y
def side (L : Link N K S T) (E : Env G RG) : (x : L.Side) → L.Γ.Book L.n × E.σ → PMF (Side.Reply L x × L.Γ.Book L.n × E.σ) :=
  (L.Γ.beside L.n True E).answer
def boxed (L : Link N K S T) : (c : L.box.Call L.Side) → L.box.State →
    Prog (L.Side ⊕ Point L) (Two (Side.Reply L) fun _ => L.Y) (c.Reply L.box (Side.Reply L) × L.box.State) :=
  Box.host Box.State.entry (fun b c s => .ret (Box.decaps b c s)) fun y => call (Sum.inl y)
/-- The mean of F at the end of q in the game on tables. -/
def evG (E : Env G RG) (q : L.Code β) (m : L.box.State) (Y : Marks L) (u : L.Γ.Book L.n × E.σ)
    (F : β → L.box.State → Marks L → L.Γ.Book L.n × E.σ → ℝ≥0∞) : ℝ≥0∞ :=
  ev (side L E) (fun _ => unif L.Y) (q.serve (boxed L) m) Y u fun r => F r.1 r.2
variable {m : L.box.State} {Y : Marks L} {b : L.Γ.Book L.n} {e : E.σ} {u : L.Γ.Book L.n × E.σ}
theorem evG_pure (a : β) (F) : evG E (pure a) m Y u F = F a m Y u := ev_pure ..
theorem evG_bind (q : L.Code β) (f : β → L.Code γ) (F) :
    evG E (q >>= f) m Y u F = evG E q m Y u fun a m Y u => evG E (f a) m Y u F := by simp only [evG, serve_seq, ev_bind]
theorem evG_map (q : L.Code β) (f : β → γ) (F) : evG E (f <$> q) m Y u F = evG E q m Y u fun a => F (f a) := by
  simp only [evG, serve_map, ev_map]
theorem evG_sample (p : PMF β) (F) : evG E (sample p) m Y u F = mean p fun a => F a m Y u := by
  simp only [evG, serve_sample, ev_map, ev_sample]
theorem evG_other (x : L.Side) (F) :
    evG E (call (Box.Call.other x)) m Y u F = mean (side L E x u) fun r => F r.1 m Y r.2 := by
  simp only [evG, serve_call, boxed, Box.host, ev_map]; exact ev_up x _
theorem evG_machine (p : Prog G RG β) (F) :
    evG E (machine p) m Y (b, e) F = mean (lawWith E.answer p e) fun r => F r.1 m Y (b, r.2) := by
  induction p using Prog.induction_do generalizing e with
  | hp a => rw [mean_lawWith_pure]; exact evG_pure ..
  | hs β l k ih => simp only [machine, via_bind, via_sample, evG_bind, evG_sample, mean_lawWith_sample_seq] at *; simp only [ih]
  | hc x k ih =>
    simp only [machine, via_bind, via_call, evG_bind, mean_lawWith_call_seq] at *
    exact (evG_other (.inl x) _).trans ((mean_map ..).trans (mean_congr _ fun r _ => ih r.1))
theorem evG_keys (p : Setting L β) (F) :
    evG E (keys p) m Y (b, e) F = mean (lawWith ownLaw p (m, b)) fun r => F r.1 r.2.1 Y (r.2.2, e) := by
  induction p using Prog.induction_do generalizing m b with
  | hp a => rw [mean_lawWith_pure]; exact evG_pure ..
  | hs β l k ih => simp only [keys, via_bind, via_sample, evG_bind, evG_sample, mean_lawWith_sample_seq] at *; simp only [ih]
  | hc x k ih =>
    simp only [keys, via_bind, via_call, evG_bind, mean_lawWith_call_seq] at *
    rcases x with x | x | x
    · refine (evG_other (.inr x) _).trans ((mean_map ..).trans ?_)
      have := mean_own E.answer (.sig x) (m, b) e fun r => mean (lawWith ownLaw (k r.1.1) r.1.2) fun r' => F r'.1 r'.2.1 Y (r'.2.2, r.2)
      rw [← this, own, mean_lawWith_map]
      refine mean_congr _ fun r a => ?_
      have : r.2 = e := by
        rcases x with _ | _ | _ | _
        case sign => obtain ⟨z, a', rfl⟩ := mem_lawWith_map.1 a; exact (mem_lawWith_sample.1 a').2
        all_goals rw [mem_lawWith_pure.1 a]
      rw [this]; exact ih _
    all_goals
      simp only [ownLaw, mean_pure]
      exact (show evG E (call _) m Y (b, e) _ = _ by simp only [evG, serve_call, boxed, Box.host, ev_ret, id]).trans (ih _)
theorem evG_read {p : L.box.Place} {ct z} (al : m.Allows (fun _ => p) (ct, z)) (F) : evG E (read p ct z) m Y u F =
    ev (side L E) (fun _ => unif L.Y) (cell (fun _ => m.symbol (ct, z) 0 p, ct, z)) Y u fun y => F (L.cut z y) m := by
  have : m.entry (fun _ => p) (ct, z) = (fun _ => m.symbol (ct, z) 0 p, ct, z) :=
    Prod.ext (funext fun j => by rw [Subsingleton.elim j 0]; rfl) rfl
  simp only [Link.read, evG, serve_map, serve_call, boxed, Box.host, if_pos al, ev_map]
  exact (ev_bind (cell _) (fun y => pure (some y, m)) _).trans (by simp only [ev_pure, Option.getD_some]; rw [this])

abbrev Deep (N : Net G RG I α) (S T : Type) (E : Env G RG) := (N.St × N.Tally S) × Table N S T × E.σ
abbrev evL (E : Env G RG) (q : L.Relay β) := ev (under (under E.answer (keeps Cell.law)) records) (fun _ => unif L.Y) q
variable {σ : N.St} {us : N.Tally S} {P : Rest L} {C : Table N S T} {s : L.Held}
theorem evL_up (x : N.Real S T) (F) : evL (L := L) E (up x) P ((σ, us), C, e) F =
    evR E (records x (σ, us)) C e fun y C e => F y.1 P (y.2, C, e) := by
  refine (ev_up (g := under (under E.answer (keeps Cell.law)) records) x F).trans ?_
  rw [under, mean_map]; rfl
theorem evL_step (x : N.Real S T) (F) : evL E (s.step x) P ((σ, us), C, e) F =
    evR E (records x (σ, us)) C e fun y C e => F (y.1, { s with seen := N.shown y.2.1 }) P (y.2, C, e) := by
  simp only [evL, Held.step, ev_bind, ev_pure]
  refine (evL_up x _).trans (congrArg _ ?_)
  funext y C e
  refine (evL_up (σ := y.2.1) (us := y.2.2) _ _).trans ?_
  simp only [evR, records, ev_map, ev_left, pub, mean_lawWith_pure]
theorem evL_run (p : Setting L β) (t : Deep N S T E) (F) : evL E (s.run p) P t F =
    mean (lawWith ownLaw p (s.box, s.book)) fun y => F (y.1, ⟨s.seen, y.2.1, y.2.2⟩) P t := by
  simp only [evL, Held.run, ev_map]
  exact mean_served ..

/-! ## The relation -/
theorem put_self {Z : Type} {V : Z → Type} {_ : DecidableEq Z} (f : (z : Z) → V z) (a : Z) (v : V a) : update f a v a = v := update_self ..
theorem put_ne {Z : Type} {V : Z → Type} {_ : DecidableEq Z} {a a' : Z} (h : a ≠ a') (v : V a') (f : (z : Z) → V z) :
    update f a' v a = f a := update_of_ne h v f
structure Tied (pub : L.box.Public) (Y : Marks L) (P : Rest L) (C : Table N S T) : Prop where
  cells : ∀ e z, L.Joins e z.slot → (Y (fun _ => .inl e, pub.2 e, z)).map (L.cut z) = C z
  rest : ∀ k ct z, Y (fun _ => .inr k, ct, z) = P (k, ct, z)
variable {pub : L.box.Public}
theorem read_cell (h : Tied pub Y P C) {x : L.E} {z : N.Cell S T} (j : L.Joins x z.slot) {F F'}
    (H : ∀ v Y' C', Tied pub Y' P C' → F v Y' u = F' (L.cut z v) C' e) :
    ev (side L E) (fun _ => unif L.Y) (cell (fun _ => .inl x, pub.2 x, z)) Y u F = evR E (cell z) C e F' := by
  have c := h.cells x z j
  rcases n : Y (fun _ => .inl x, pub.2 x, z) with _ | v <;> rw [n] at c
  · rw [ev_none n, evR, ev_none c.symm, ← L.cut_law, mean_map]
    refine mean_congr _ fun v _ => H v _ _ ⟨fun x' z' j' => ?_, fun k ct z' => ?_⟩
    · by_cases q : z' = z
      · subst q
        obtain rfl := L.apart _ _ (j.symm.trans j')
        rw [put_self, put_self]; rfl
      · rw [put_ne (fun a => q (congrArg (·.2.2) a)), put_ne q, h.cells x' z' j']
    · rw [put_ne (fun a => by cases congrFun (congrArg Prod.fst a) 0), h.rest]
  · rw [ev_some n, evR, ev_some c.symm]; exact H v _ _ h
theorem allows {fell} {x : L.E} {y} {z : N.Cell S T} (same : m.pub = pub) (j : L.Joins x z.slot) (p : Proper fell pub x y) :
    m.Allows (fun _ => y.2) (y.1, z) := by
  rintro _ x' a
  rcases p with ⟨c, p | p⟩ | ⟨-, k, p⟩ <;> rw [p] at a <;> rcases a with a | a <;> cases a <;> exact ⟨same ▸ c, j⟩
/-- A read under the pair's own secret is a read of the cell. -/
theorem read_own (h : Tied pub Y P C) (same : m.pub = pub) {x : L.E} {y : L.CT × L.box.Place} {z : N.Cell S T}
    (j : L.Joins x z.slot) (p : y.1 = pub.2 x ∧ (y.2 = .sent x ∨ y.2 = .got x)) {F F'}
    (H : ∀ v Y' C', Tied pub Y' P C' → F v m Y' u = F' v C' e) : evG E (read y.2 y.1 z) m Y u F = evR E (cell z) C e F' := by
  rw [evG_read (allows (fell := fun _ => True) same j (.inl p))]
  have : m.symbol (y.1, z) 0 y.2 = .inl x := by rcases p.2 with a | a <;> rw [a] <;> rfl
  rw [this, p.1]; exact read_cell h j fun v _ _ h => H _ _ _ h
theorem read_step' (h : Tied pub Y P C) (safe : Safe (N.fell σ) pub (s.box, s.book)) {p ct} {z : N.Cell S T}
    (al : s.box.Allows (fun _ => p) (ct, z)) (bare : (∃ k, p = .str k) ∨ z.slot.Bare (N.fell σ)) {F F'}
    (H : ∀ v Y' P' C', Tied pub Y' P' C' → F v s.box Y' (b, e) = F' v P' ((σ, us), C', e)) :
    evG E (read p ct z) s.box Y (b, e) F = evL E (s.read p ct z) P ((σ, us), C, e) F' := by
  rw [evG_read al, Held.read]
  rcases q : s.box.symbol (ct, z) 0 p with x | k
  · have a : (ct = s.box.pub.2 x ∧ L.Joins x z.slot) ∧ z.slot.Bare (N.fell σ) := by
      rcases p with x' | x' | k
      · cases q; exact ⟨al 0 _ (.inl rfl), bare.resolve_left (by simp)⟩
      · cases q; exact ⟨al 0 _ (.inr rfl), bare.resolve_left (by simp)⟩
      · simp only [Box.State.symbol] at q
        generalize w : Box.pickOne _ = o at q
        rcases o with _ | x'
        · cases q
        · cases q
          have := pick_some (show pick _ = _ from w)
          exact ⟨this.2.1, (bare_iff this.2.1.2).2 (safe.seen _ this.1)⟩
    have same : s.box.pub = pub := safe.same
    simp only [evL, ev_map]
    rw [show ev _ _ (up _) _ _ _ = _ from evL_up _ _, a.1.1, same]
    simp only [records, if_pos a.2, evR, ev_map]
    exact read_cell h a.1.2 fun v _ _ h => H _ _ _ _ h
  · simp only [evL, ev_map]
    have c := h.rest k ct z
    rcases n : P (k, ct, z) with _ | v <;> rw [n] at c
    · rw [ev_none c, ev_none n]
      refine mean_congr _ fun v _ => H _ _ _ _ ⟨fun x z' j => ?_, fun k' ct' z' => ?_⟩
      · rw [put_ne (fun a => by cases congrFun (congrArg Prod.fst a) 0), h.cells x z' j]
      · by_cases q : (k', ct', z') = (k, ct, z)
        · cases q; rw [put_self, put_self]
        · rw [put_ne q, put_ne, h.rest]
          intro a
          obtain ⟨a₁, a₂⟩ := Prod.mk.inj a
          exact q (by rw [Sum.inr.inj (congrFun a₁ 0), a₂])
    · rw [ev_some c, ev_some n]; exact H _ _ _ _ h

structure Linked (pub : L.box.Public) (σ : N.St) (s : L.Held) (Y : Marks L) (P : Rest L) (C : Table N S T) : Prop where
  seen : s.seen = N.shown σ
  safe : Safe (N.fell σ) pub (s.box, s.book)
  tied : Tied pub Y P C
theorem Linked.later {σ'} (h : Linked pub σ s Y P C) (l : N.Later σ σ') : Linked pub σ' { s with seen := N.shown σ' } Y P C :=
  ⟨rfl, h.safe.mono l.2, h.tied⟩
theorem link_step (hg : N.Grows) (x : L.Call) (h : Linked pub σ s Y P C) {F F'}
    (H : ∀ y σ' us' s' Y' P' C' e', Linked pub σ' s' Y' P' C' →
      F (y, σ', us') s'.box Y' (s'.book, e') = F' (y, s') P' ((σ', us'), C', e')) :
    evG E (code pub x (σ, us)) s.box Y (s.book, e) F = evL E (Held.host x s) P ((σ, us), C, e) F' := by
  have same : s.box.pub = pub := h.safe.same
  rcases x with x | ⟨k, ct, z⟩ | x | ⟨x, w, i, k⟩ | ⟨x, w, p, k, t, c⟩
  · have move : evG E (code pub (.pub x) (σ, us)) s.box Y (s.book, e) F =
        evL E (s.step (.pub x)) P ((σ, us), C, e) F' := by
      rw [evL_step]
      simp only [code, records, evG_map, evG_machine, evR, ev_map, ev_left]
      exact mean_congr _ fun y a => H _ _ _ _ _ _ _ _ (h.later (later_pub hg x y a))
    rcases x with y | a | ⟨p, q, m⟩ | _
    · simp only [code, Held.host, evG_map, evG_machine, evL, ev_map]
      rw [show ev _ _ (up _) _ _ _ = _ from evL_up _ _]
      simp only [records, evR, ev_map, ev_left, Net.pub, mean_lawWith_map]
      exact mean_congr _ fun y _ => H _ _ _ _ _ _ _ _ h
    all_goals exact move
  · simp only [code, Held.host, evG_map, evL, ev_map]
    exact read_step' h.tied h.safe (by rintro _ _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)) (.inl ⟨k, rfl⟩) fun v _ _ _ t => H v _ _ _ _ _ _ _ ⟨h.seen, h.safe, t⟩
  · simp only [code, Held.host, evG_map, evG_keys, evL_run, h.seen, same]
    exact mean_congr _ fun y a => H _ _ _ ⟨_, _, _⟩ _ _ _ _ ⟨rfl, h.safe.admin x y a, h.tied⟩
  · simp only [code, Held.host]
    split
    · next g =>
      have j := joins_of (.inl g)
      simp only [evG_bind, evG_keys, evL, ev_bind, h.seen, same]
      rw [show ev _ _ (s.run _) _ _ _ = _ from evL_run _ _ _]
      refine mean_congr _ ?_
      rintro ⟨o, m', b'⟩ a
      obtain ⟨safe, pr⟩ := h.safe.accept x w _ a
      have h' {Y P C} (t : Tied pub Y P C) : Linked pub σ ⟨s.seen, m', b'⟩ Y P C := ⟨h.seen, safe, t⟩
      have stay : F (none, σ, us) m' Y (b', e) = F' (none, ⟨s.seen, m', b'⟩) P ((σ, us), C, e) := H _ _ _ _ _ _ _ _ (h' h.tied)
      rcases o with _ | y
      · exact (evG_pure ..).trans (stay.trans (ev_pure ..).symm)
      have pr := (pr y rfl).1
      have al (z : N.Cell S T) (e : z.slot = k) : m'.Allows (fun _ => y.2) (y.1, z) := allows safe.same (e ▸ j) pr
      simp only [Option.elim]
      by_cases bare : k.Bare (N.fell σ)
      · rw [if_pos (show k.Bare (N.shown σ).fell from bare)]
        have iff (b) : ((N.shown σ).heads[i]? = some (k.src, k.dst, k.hd) ∧ (N.shown σ).body i = some ⟨k.hd, b⟩) ↔ At σ k i b := by
          rw [at_iff_head]
          refine ⟨fun ⟨⟨b', a⟩, q⟩ => ?_, fun a => ⟨⟨b, a⟩, ?_⟩⟩
          · unfold At at a; simp only [Net.shown, a, Option.bind_some] at q
            rw [if_pos (show _ ∨ _ from bare)] at q
            obtain rfl : b' = b := by simpa using q
            exact a
          · unfold At at a; simp only [Net.shown, a, Option.bind_some]; exact if_pos bare
        simp only [iff, At]
        generalize pick _ = o
        rcases o with _ | b
        · exact (evG_pure ..).trans (stay.trans (ev_pure ..).symm)
        · simp only [if_pos bare, evG_map, ev_map, sealBy, evG_bind, ev_bind, evG_pure, ev_pure]
          exact read_step' (s := ⟨s.seen, m', b'⟩) h.tied safe (al (.tag k b) rfl) (.inr bare) fun t _ _ _ q =>
            read_step' (s := ⟨s.seen, m', b'⟩) q safe (al (.pad k t) rfl) (.inr bare) fun _ _ _ _ q => H _ _ _ _ _ _ _ _ (h' q)
      · rw [if_neg (show ¬ k.Bare (N.shown σ).fell from bare), ev_map, show ev _ _ (up _) _ _ _ = _ from evL_up _ _]
        have own := pr.resolve_right fun a => bare ((bare_iff j).2 a.1)
        simp only [records]
        generalize pick _ = o
        rcases o with _ | b
        · simp only [evG_pure, evR, ev_pure]; exact stay
        · simp only [evG_map, evR, ev_map, sealBy, evG_bind, ev_bind, evG_pure, ev_pure]
          exact read_own h.tied safe.same (z := .tag k b) j own fun t _ _ q =>
            read_own q safe.same (z := .pad k t) j own fun _ _ _ q => H _ _ _ _ _ _ _ _ (h' q)
    · exact (evG_pure ..).trans ((H _ _ _ _ _ _ _ _ h).trans (ev_pure ..).symm)
  · simp only [code, Held.host, h.seen]
    by_cases g : k.dst = w.mine x ∧ k.src = w.peer x ∧ N.owner σ p = some k.dst
    · have j := joins_of (.inr ⟨g.1, g.2.1⟩)
      rw [if_pos g, if_pos (show _ ∧ _ ∧ (N.shown σ).owner p = _ from g)]
      simp only [evG_bind, evG_keys, evL, ev_bind, same]
      rw [show ev _ _ (s.run _) _ _ _ = _ from evL_run _ _ _]
      refine mean_congr _ ?_
      rintro ⟨o, m', b'⟩ a
      obtain ⟨safe, pr⟩ := h.safe.accept x w _ a
      have h' {Y P C} (t : Tied pub Y P C) : Linked pub σ ⟨s.seen, m', b'⟩ Y P C := ⟨h.seen, safe, t⟩
      rcases o with _ | y
      · exact (evG_pure ..).trans ((H _ _ _ _ _ _ _ _ (h' h.tied)).trans (ev_pure ..).symm)
      have pr := (pr y rfl).1
      have al (z : N.Cell S T) (e : z.slot = k) : m'.Allows (fun _ => y.2) (y.1, z) := allows safe.same (e ▸ j) pr
      simp only [Option.elim]
      by_cases bare : k.Bare (N.fell σ)
      · rw [if_pos (show k.Bare (N.shown σ).fell from bare)]
        simp only [openBy, evG_bind, ev_bind, evG_pure, ev_pure]
        refine read_step' (s := ⟨s.seen, m', b'⟩) h.tied safe (al (.pad k t) rfl) (.inr bare) fun v _ _ _ q =>
          read_step' (s := ⟨s.seen, m', b'⟩) q safe (al (.tag k (c - v)) rfl) (.inr bare) fun t' _ _ _ q => ?_
        by_cases tt : t' = t
        · simp only [if_pos tt, evG_map, evG_machine]
          rw [show ev _ _ (Held.step _ _) _ _ _ = _ from evL_step _ _]
          simp only [records, evR, ev_map, ev_left, Net.pub]
          rw [if_pos ⟨k.dst, g.2.2, bare⟩, mean_lawWith_map]
          exact mean_congr _ fun y a => H _ _ _ _ _ _ _ _ ((h' q).later (later_take hg _ _ _ y a))
        · simp only [if_neg tt]
          exact (evG_pure ..).trans ((H _ _ _ _ _ _ _ _ (h' q)).trans (ev_pure ..).symm)
      · rw [if_neg (show ¬ k.Bare (N.shown σ).fell from bare), show ev _ _ (Held.step _ _) _ _ _ = _ from evL_step _ _]
        have own := pr.resolve_right fun a => bare ((bare_iff j).2 a.1)
        simp only [records, if_pos g.2.2, openBy, evR, evG_bind, ev_bind, evG_pure, ev_pure]
        refine read_own h.tied safe.same (z := .pad k t) j own fun v _ _ q =>
          read_own q safe.same (z := .tag k (c - v)) j own fun t' _ _ q => ?_
        by_cases tt : t' = t
        · simp only [if_pos tt, evG_map, evG_machine, ev_map, ev_left]
          exact mean_congr _ fun y a => H _ _ _ _ _ _ _ _ ((h' q).later (later_take hg _ _ _ y a))
        · simp only [if_neg tt, evG_pure, ev_pure]
          exact H _ _ _ _ _ _ _ _ ((h' q).later (later_refl σ))
    · rw [if_neg g, if_neg (show ¬ (_ ∧ _ ∧ (N.shown σ).owner p = _) from g)]
      exact (evG_pure ..).trans ((H _ _ _ _ _ _ _ _ h).trans (ev_pure ..).symm)
end Adaptive.Records
