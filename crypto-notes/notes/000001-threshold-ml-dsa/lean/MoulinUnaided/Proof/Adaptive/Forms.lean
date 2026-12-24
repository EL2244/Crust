import MoulinUnaided.Proof.Adaptive.Known
/-! # The forms of a real move -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
variable {Q : Caps} {g : Table} {bad : ℕ → Prop} {b : Board} {s : Pair}

/-- What a step of party `i` in the run `run` can do. -/
inductive Form (bad : ℕ → Prop) (i run : ℕ) (b : Board) (x : Command τ' ⊕ In) : List (Note τ') × Board → Prop
  | idle {ns} : (∀ k, .key k ∉ ns) → Form bad i run b x (ns, b)
  | send {ns p G} : (∀ k, .key k ∉ ns) → (∀ r, p = .one r → ∃ y h, b.batch r.sid = some y ∧ b.hold y.old = some h ∧
      x = .inl (.sign (reqOf h y.S r)) ∧ .token () ∈ ns) → Form bad i run b x (ns, { b with sent := insert (i, p) b.sent, begun := G })
  | count {C} : Form bad i run b x ([], { b with counted := C })
  | agree {t : Told} {new A V} : x = .inl (t.cmd new) → (A = b.agreed ∨ A = insert (i, t) b.agreed ∧ new = false ∧ ∀ o ∈ t.old, (i, o.1) ∈ b.stored) →
      (V = b.waits ∨ V = update b.waits i (update (b.waits i) run t) ∧ t.cmd new = t.cmd true) →
      Form bad i run b x ([], { b with agreed := A, waits := V })
  | store {t : Told} {z y} : b.waits i run = some t → i ∈ t.c.parties → b.keyed t.sid = some z → b.Fits t z → b.kept t.sid = some y →
      Form bad i run b x ([.key y.1], { b with stored := insert (i, t.sid) b.stored })
  | pass {p L K} {ws : Weights} : (i, p) ∈ b.sent →
      (L = b.listed ∨ ∃ t, b.listed t = none ∧ L = update b.listed t (some (ws, (b.parties t).filter bad))) →
      (K = b.kept ∨ ∃ t z y, b.kept t = none ∧ b.keyed t = some z ∧ K = update b.kept t (some y) ∧
        ∀ o, z.old = some o → ∃ y₀, b.kept o = some y₀ ∧ y₀.1 = y.1) →
      Form bad i run b x ([], { b with passed := insert (i, p) b.passed, listed := L, kept := K })
theorem form_send {i run : ℕ} {x : Command τ' ⊕ In} (p : Place) (f : Prop → List (Note τ')) (hf : ∀ ok k, .key k ∉ f ok) (one : ∀ r, p = .one r →
    ∃ y h, b.batch r.sid = some y ∧ b.hold y.old = some h ∧ x = .inl (.sign (reqOf h y.S r)) ∧ .token () ∈ f True) :
    Form bad i run b x (f (b.send bad Q i p).1, (b.send bad Q i p).2) := by
  rcases send_eq (Q := Q) (bad := bad) (b := b) i p with ⟨e, -⟩ | ⟨ok, -, e⟩
  · rw [e]; exact .idle (hf _)
  · rw [e, eq_true ok]; exact .send (hf _) one
theorem form_agree {i run} (t : Told) (new : Bool) : Form bad i run b (.inl (t.cmd new)) ([], b.agree bad i run t new) := by
  unfold Board.agree
  split
  · exact .idle (by simp)
  · split
    · rename_i c; exact .agree (A := b.agreed) rfl (.inl rfl) (.inr ⟨rfl, by rw [c]⟩)
    · split
      · rename_i c ok
        refine .agree rfl (.inr ⟨rfl, by simpa using c, fun o ho => (ok o ho).1⟩) ?_
        split
        · rename_i e; exact .inr ⟨rfl, by simp [Told.cmd, e]⟩
        · exact .inl rfl
      · exact .idle (by simp)
theorem act_form (i run : ℕ) (x : Command τ' ⊕ In) : Form bad i run b x (act Q g bad i run b x) := by
  have idle : Form bad i run b x ([], b) := .idle (by simp)
  have quiet (p : Place) (h : ∀ r, p ≠ .one r) : Form bad i run b x ([], (b.send bad Q i p).2) :=
    form_send p (fun _ => []) (by simp) fun r e => absurd e (h r)
  rcases x with (⟨c, a⟩ | ⟨h, c, a⟩ | ⟨h, S, msg, a⟩ | _ | a) | x
  · cases a with
    | keygen sid => exact form_agree ⟨sid, none, c.parties, plain c⟩ false
    | _ => exact idle
  · cases a with
    | reshare sid old S new => exact form_agree ⟨sid, some (old, ⟨h.key, plain h.com⟩), S, plain c⟩ new
    | _ => exact idle
  · cases a with
    | attempt sid a D dw =>
      simp only [act]; split
      · rename_i ok
        refine form_send _ (fun ok => if ok then [.token ()] else []) (fun ok k => by split <;> simp) fun r e => ?_
        cases e
        obtain ⟨z, hz, h1, h2⟩ := ok
        unfold Board.info at hz
        rcases hx : b.batch sid with _ | y
        · simp [hx] at hz
        · rcases hh : b.hold y.old with _ | h' <;> simp [hx, hh] at hz
          subst hz
          simp only at h1 h2
          exact ⟨y, h', rfl, hh, by rw [h1, h2]; rfl, by simp⟩
      · exact idle
    | _ => exact idle
  · exact idle
  · cases a with
    | batch sid old S k => simp only [act]; split; exacts [quiet _ (by simp), idle]
    | _ => exact idle
  · cases x with
    | W r W =>
      simp only [act]
      cases b.info r.sid with
      | none => exact idle
      | some y => simp only [Option.elim]; split; exacts [quiet _ (by simp), idle]
    | sum r W p v σ => exact form_send _ (fun ok => if ok then [.release p.ct] else []) (fun ok k => by split <;> simp) (by simp)
    | sigma p σ => simp only [act, Board.countAt]; split; exacts [.count, idle]
    | go p =>
      rcases tested_eq (b := b) (bad := bad) i p (weightsOf g p) with e | ⟨h, L, K, e, hL, hK⟩ <;> simp only [act, e]
      exacts [idle, .pass h hL hK]
    | store =>
      simp only [act, Board.store]
      split
      · split
        · rename_i t e ok
          obtain ⟨-, m, ⟨z, hz, f⟩, k⟩ := ok
          obtain ⟨y, k⟩ := Option.isSome_iff_exists.1 k
          simp only [k, Option.map_some, Option.toList_some, List.map]
          exact .store e m hz f k
        · exact idle
      · exact idle
    | _ => exact quiet _ (by simp)

theorem Form.grows {i run x r} (F : Form bad i run b x r) : Grows bad b r.2 := by
  have G := Grows.refl (bad := bad) b
  cases F with
  | idle => exact G
  | send => exact { G with sent := Set.subset_insert .. }
  | count => exact { G with }
  | agree _ hA => exact { G with agreed := by rcases hA with rfl | ⟨rfl, -⟩; exacts [subset_rfl, Set.subset_insert ..] }
  | store => exact { G with stored := Set.subset_insert .. }
  | pass _ hL hK =>
    refine { G with kept := fun t y e => ?_, listed := fun t y e => ?_, opens := fun t y e e' => ?_ }
    · rcases hK with rfl | ⟨t', _, _, new, -, rfl, -⟩
      · exact e
      · have c : t ≠ t' := by rintro rfl; simp [new] at e
        simpa only [update_of_ne c] using e
    · rcases hL with rfl | ⟨t', new, rfl⟩
      · exact e
      · have c : t ≠ t' := by rintro rfl; simp [new] at e
        simpa only [update_of_ne c] using e
    · rcases hL with rfl | ⟨t', new, rfl⟩
      · simp [e] at e'
      · by_cases c : t = t'
        · subst c; simp only [update_self, Option.some.injEq] at e'; rw [← e']
        · simp [update_of_ne c, e] at e'
theorem Known.form {w : Log (scheme Q)} (K : Known w b) {i run : ℕ} {x : Command τ' ⊕ In} {r : List (Note τ') × Board}
    (ok : x.isLeft → ∀ t, ¬ w.Started i run t) (F : Form w.Corrupt i run b x r) : Known (w.add (.step i run x () r.1)) r.2 := by
  have L := later_add w (.step i run x () r.1)
  have once : ∀ j rn t t', (w.add (.step i run x () r.1)).Started j rn t → (w.add (.step i run x () r.1)).Started j rn t' → t = t' := by
    rintro j rn t t' ⟨o, ns, h⟩ ⟨o', ns', h'⟩
    rcases List.mem_cons.1 h with a | a <;> rcases List.mem_cons.1 h' with a' | a'
    · cases a; cases a'; rfl
    · cases a; exact absurd ⟨o', ns', a'⟩ (ok rfl t')
    · cases a'; exact absurd ⟨o, ns, a⟩ (ok rfl t)
    · exact K.once j rn t t' ⟨o, ns, a⟩ ⟨o', ns', a'⟩
  have noted {j rn y} (h : (w.add (.step i run x () r.1)).Noted j rn y) : w.Noted j rn y ∨ j = i ∧ rn = run ∧ y ∈ r.1 := by
    obtain ⟨x', o, ns, h, c⟩ := h
    rcases List.mem_cons.1 h with a | a
    · cases a; exact .inr ⟨rfl, rfl, c⟩
    · exact .inl ⟨x', o, ns, a, c⟩
  have here {t} (e : x = .inl t) : (w.add (.step i run x () r.1)).Started i run t := ⟨(), r.1, e ▸ List.mem_cons_self⟩
  have nokey (h : ∀ k, Note.key k ∉ r.1) (j rn k) (c : (w.add (.step i run x () r.1)).Noted j rn (.key k)) : w.Noted j rn (.key k) :=
    (noted c).elim id fun c => absurd c.2.2 (h k)
  have base := K.step L F.grows (fun j c => L _ c) once
  cases F with
  | idle h =>
    exact base (fun _ _ _ => .inl) (fun _ _ => .inl) (fun _ _ => .inl) (fun j rn k c => .inl (nokey h j rn k c))
      (fun _ _ => .inl) (fun _ _ => .inl) (fun _ => .inl) fun _ _ => .inl
  | send h one =>
    refine base (fun _ _ _ => .inl) (fun _ _ => .inl) (fun _ _ => .inl) (fun j rn k c => .inl (nokey h j rn k c))
      (fun _ _ => .inl) (fun _ _ => .inl) (fun _ => .inl) ?_
    rintro j q (e | e)
    · cases e
      obtain ⟨y, h', a1, a2, a3, a4⟩ := one q rfl
      exact .inr ⟨y, h', run, a1, a2, here a3, x, (), _, List.mem_cons_self, a4⟩
    · exact .inl e
  | count =>
    exact base (fun _ _ _ => .inl) (fun _ _ => .inl) (fun _ _ => .inl) (fun j rn k c => .inl (nokey (by simp) j rn k c))
      (fun _ _ => .inl) (fun _ _ => .inl) (fun _ => .inl) fun _ _ => .inl
  | agree e hA hV =>
    refine base (fun j rn t h => ?_) (fun j t h => ?_) (fun _ _ => .inl) (fun j rn k c => .inl (nokey (by simp) j rn k c))
      (fun _ _ => .inl) (fun _ _ => .inl) (fun _ => .inl) fun _ _ => .inl
    · rcases hV with rfl | ⟨rfl, c⟩
      · exact .inl h
      · by_cases z : j = i ∧ rn = run
        · obtain ⟨rfl, rfl⟩ := z
          simp only [update_self, Option.some.injEq] at h
          subst h; exact .inr (here (c ▸ e))
        · left
          by_cases ej : j = i
          · subst ej; simpa only [update_self, update_of_ne fun y => z ⟨rfl, y⟩] using h
          · simpa only [update_of_ne ej] using h
    · rcases hA with rfl | ⟨rfl, rfl, c⟩
      · exact .inl h
      · rcases h with h | h
        · cases h; exact .inr ⟨⟨run, here e⟩, c⟩
        · exact .inl h
  | store a1 a2 a3 a4 a5 =>
    refine base (fun _ _ _ => .inl) (fun _ _ => .inl) ?_ (fun j rn k c => ?_) (fun _ _ => .inl) (fun _ _ => .inl) (fun _ => .inl)
      fun _ _ => .inl
    · rintro j sid (e | e)
      · cases e; exact .inr ⟨run, _, _, _, rfl, a1, ⟨x, (), _, List.mem_cons_self, List.mem_cons_self⟩, a2, a3, a4, a5⟩
      · exact .inl e
    · rcases noted c with c' | ⟨rfl, rfl, c'⟩
      · exact .inl c'
      · exact .inr ⟨_, _, _, a1, a3, a4, a5, (Note.key.inj (List.mem_singleton.1 c')).symm⟩
  | pass h hL hK =>
    refine base (fun _ _ _ => .inl) (fun _ _ => .inl) (fun _ _ => .inl) (fun j rn k c => .inl (nokey (by simp) j rn k c))
      (fun _ _ => .inl) (fun t y e => ?_) ?_ fun _ _ => .inl
    · rcases hK with rfl | ⟨t', z, y', new, ez, rfl, a⟩
      · exact .inl e
      · by_cases c : t = t'
        · subst c; simp only [update_self, Option.some.injEq] at e; exact .inr ⟨z, ez, e ▸ a⟩
        · exact .inl (by simpa only [update_of_ne c] using e)
    · rintro z (e | e)
      · exact .inr (e ▸ h)
      · exact .inl e

/-- What a call of the adversary can do to the real board. -/
theorem ask_form {c : Option ℕ} (hc : ∀ i ∈ c, bad i) (x : Ask) : ∀ r ∈ (fixed g (answer Q truth bad c x (b, s))).support, r.2.2 = s ∧
    (r.2.1 = b ∨ (∃ t z, b.KeyStarts bad Q t ∧ z.old = t.old.map (·.1) ∧ z.S = t.S ∧ z.c = t.c ∧ r.2.1 = b.keyStart t.sid z) ∨
      ∃ sid z, b.batch sid = none ∧ r.2.1 = b.start sid z) := by
  intro r hr
  have same {α : Type} {a : α} {r : α × Board × Pair} (h : r ∈ (fixed g (pure (a, b, s))).support) : r.2.2 = s ∧ (r.2.1 = b ∨
      (∃ t z, b.KeyStarts bad Q t ∧ z.old = t.old.map (·.1) ∧ z.S = t.S ∧ z.c = t.c ∧ r.2.1 = b.keyStart t.sid z) ∨
      ∃ sid z, b.batch sid = none ∧ r.2.1 = b.start sid z) := by
    cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, .inl rfl⟩
  cases x with
  | keying t shares N =>
    simp only [answer] at hr
    split at hr
    · rename_i ok
      rw [Hop.fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨z, hz, rfl⟩ := hr
      obtain ⟨a1, a2, a3, a4⟩ := real_keying z hz
      exact ⟨a4, .inr (.inl ⟨t, z.1, ok, a1, a2, a3, rfl⟩)⟩
    · exact same hr
  | batch sid old S k shares pads pub =>
    simp only [answer] at hr
    split at hr
    · split at hr
      · rename_i ok
        rw [Hop.fixed_map, PMF.mem_support_map_iff] at hr
        obtain ⟨z, hz, rfl⟩ := hr
        refine ⟨?_, .inr (.inr ⟨sid, z.1, ok.1, rfl⟩)⟩
        exact fixed_leaves (P := fun z : Session × Pair => z.2 = s) (p := truth.batch b sid old _ S _ k shares pads pub s)
          (fun _ _ _ => rfl) z hz
      · exact same hr
    · exact same hr
  | read p => simp only [answer] at hr; split at hr <;> exact same hr
  | test p ws =>
    rw [real_test] at hr
    have e : tested b bad c p ws = b := by
      cases c with
      | none => unfold tested; split <;> rfl
      | some i => exact (idle_acts (Q := Q) (hc i rfl) b).2.2.2.2 p ws
    rw [e] at hr; exact same hr
  | list | mine | info => exact same hr
  | _ =>
    cases c with
    | none => exact same hr
    | some i =>
      have e := idle_acts (Q := Q) (hc i rfl) b
      simp only [answer, Option.elim, e.1, e.2.1, e.2.2.1, e.2.2.2.1] at hr
      exact same hr
theorem grows_keyStart {t : ℕ} (new : b.keyed t = none) (z : Keyed) : Grows bad b (b.keyStart t z) :=
  { Grows.refl b with
    keyed := fun o x e => by rwa [show (b.keyStart t z).keyed o = b.keyed o from update_of_ne (by rintro rfl; simp [new] at e) ..]
    count := by simp only [Board.keyStart]; split <;> simp }
theorem grows_start {t : ℕ} (new : b.batch t = none) (z : Session) : Grows bad b (b.start t z) :=
  { Grows.refl b with
    batch := fun o x e => by rwa [show (b.start t z).batch o = b.batch o from update_of_ne (by rintro rfl; simp [new] at e) ..] }
theorem Known.keyStart {w : Log (scheme Q)} (K : Known w b) {t : Told} {z : Keyed} (st : b.KeyStarts w.Corrupt Q t)
    (h1 : z.old = t.old.map (·.1)) (h2 : z.S = t.S) (h3 : z.c = t.c) : Known w (b.keyStart t.sid z) := by
  refine K.step (fun _ => id) (grows_keyStart st.1 z) (fun _ => id) K.once (fun _ _ _ => .inl) (fun _ _ => .inl) (fun _ _ => .inl)
    (fun _ _ _ => .inl) (fun sid x e => ?_) (fun _ _ => .inl) (fun _ => .inl) fun _ _ => .inl
  by_cases c : sid = t.sid
  · subst c
    simp only [Board.keyStart, update_self, Option.some.injEq] at e
    subst e
    have last := st.2.2.2.2
    refine .inr ⟨st.1, rfl, h3 ▸ st.2.2.1.trans (min_le_left ..), fun eo => ?_, fun o x' e => ?_, t, rfl, ⟨h1, h2, h3, fun o ho => ?_⟩, st.2.2.2.1, fun o ho => ?_⟩
    · rcases e : t.old with _ | o
      · rw [e] at last; exact ⟨last.2, by simp [Board.keyStart, eo]⟩
      · simp [h1, e] at eo
    · by_cases c : o = t.sid
      · exact .inl c
      · exact .inr (by simpa only [Board.keyStart, update_of_ne c] using e)
    · rw [show t.old = _ from ho] at last; exact last.1
    · rw [show t.old = _ from ho] at last; exact last.2.1
  · exact .inl (by simpa only [Board.keyStart, update_of_ne c] using e)
end MoulinUnaided.Adaptive
