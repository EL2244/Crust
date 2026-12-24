import Refine.Freshet.Proof.Game.Steps
import Refine.Freshet.Proof.Card
import Refine.Freshet.Proof.Holding
/-! # Oracles, dealing, members, tables, marks and other strings -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
open scoped ENNReal
variable [Lock] {Y : Setting}

open Refine.Nilas.Code (coupled_each)
variable {C : Calls Y} {g : Y.Table} {a : Rho × Mat} {k : Pairs Y} {x : setting.Setting}
theorem follows_point (z) : Follows C g a k x (.point z) := fun s t m r => by
  cases z <;> exact Coupled.pure (.inr ⟨rfl, r⟩)

theorem follows_key (κ ρ o) : Follows C g a k x (.key κ ρ o) := fun s t m r => by
  unfold host; dsimp only
  rw [relay, dealer, fixed_over, below_map, serve_ask, Views.step, Views.step, r.dealing.1]
  split
  · next c =>
    simp only [fixed_then, fixed_draw, fixed_now, PMF.map_bind, PMF.pure_map]
    refine coupled_each _ fun sh => coupled_each _ fun coins => Coupled.pure (.inr ⟨rfl, ?_⟩)
    exact { r with
      shaped := ⟨r.shaped.locks, r.shaped.nonces⟩
      dealing := ⟨rfl, r.dealing.2⟩
      keys := funext fun j => by
        show update t.keys κ _ j = (update m.keys κ _ j).map _
        by_cases e : j = κ
        · subst e; rw [update_self, update_self]; rfl
        · rw [update_of_ne e, update_of_ne e, r.keys]
      held := fun i => (r.tied i).keep ⟨r.shaped.locks, r.shaped.nonces⟩
        (fun T h => absurd (h.ready.1 κ c.1).1 (by simp [c.2])) rfl rfl rfl }
  · simp only [fixed_now, PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, r⟩)

theorem follows_nonces (κ ρ) : Follows C g a k x (.nonces κ ρ) := fun s t m r => by
  have pos : 0 < Y.S.cap := Nat.pos_of_ne_zero fun e => by
    have := r.ok.2.2.2.2
    rw [keyCount, if_pos (.inr (.inl e))] at this
    cases this
  unfold host; dsimp only
  rw [relay, dealer, fixed_over, below_map, serve_ask, Views.step, Views.step, r.dealing.1, r.dealing.2.1]
  split
  · next c =>
    simp only [fixed_then, fixed_draw, fixed_now, PMF.map_bind, PMF.pure_map]
    refine coupled_each _ fun ys => coupled_each _ fun coins => Coupled.pure (.inr ⟨rfl, ?_⟩)
    have sh : ∀ ns : ℕ → Option (Views.Nonce Y.St), (∀ n < Y.S.cap, (ns n).isSome) →
        Shaped { m with nonces := update m.nonces κ ns } := fun ns h => ⟨r.shaped.locks, fun j => by
      show (update m.nonces κ ns j 0).isSome → ∀ n < _, (update m.nonces κ ns j n).isSome
      by_cases e : j = κ
      · subst e; rw [update_self]; exact fun _ => h
      · rw [update_of_ne e]; exact r.shaped.nonces j⟩
    exact { r with
      shaped := sh _ fun n hn => by rw [dif_pos hn]; rfl
      dealing := ⟨rfl, rfl, r.dealing.2.2⟩
      shown := fun j => by
        show update t.shown κ True j ↔ (update m.nonces κ _ j 0).isSome
        by_cases e : j = κ
        · subst e; rw [update_self, update_self, dif_pos pos]; exact iff_of_true trivial rfl
        · rw [update_of_ne e, update_of_ne e]; exact r.shown j
      held := fun i => (r.tied i).keep (sh _ fun n hn => by rw [dif_pos hn]; rfl) (fun T h => ⟨rfl, fun j hj =>
        update_of_ne (fun e => absurd (h.ready.1 j hj).2 (by simp [e, c.2])) _ _, fun _ _ => id⟩) rfl rfl rfl }
  · simp only [fixed_now, PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, r⟩)

theorem follows_deal (v ψ) : Follows C g a k x (.deal v ψ) := fun s t m r => by
  have sh := r.shaped.step r.ok g a (.deal v ψ)
  rw [Views.step] at sh
  unfold host; dsimp only
  rw [relay, dealer, fixed_over, below_map, serve_ask, Views.step, Views.step, r.dealing.2.2]
  have dealt : ∀ l : ℕ → Option (Fin 4 → F → F → F), (l v).isSome → (∀ p ≠ v, l p = m.locks p) →
      ∀ p, update t.dealt v True p ↔ (l p).isSome := fun l h1 h2 p => by
    by_cases e : p = v
    · subst e; rw [update_self]; exact iff_of_true trivial h1
    · rw [update_of_ne e, h2 p e]; exact r.dealt p
  split
  · next c =>
    simp only [if_pos c, fixed_then, fixed_draw, fixed_now, PMF.map_bind, PMF.pure_map] at sh ⊢
    refine coupled_each _ fun φ => Coupled.pure (.inr ⟨rfl, ?_⟩)
    have sh := sh _ ((PMF.mem_support_bind_iff ..).2 ⟨φ, PMF.mem_support_uniformOfFintype φ, (PMF.mem_support_pure_iff ..).2 rfl⟩)
    exact { r with
      shaped := sh
      dealing := ⟨r.dealing.1, r.dealing.2.1, rfl⟩
      dealt := dealt _ (by simp only [update_self, Option.isSome_some]) fun p e => update_of_ne e _ _
      held := fun i => (r.tied i).keep sh (fun T h => ⟨rfl, fun _ _ => rfl, fun p Φ e =>
        (update_of_ne (fun d => by rw [d, c] at e; cases e) _ _).trans e⟩) rfl rfl rfl }
  · next c =>
    simp only [fixed_now, PMF.pure_map]
    exact Coupled.pure (.inr ⟨rfl, { r with dealt := dealt _ (Option.isSome_iff_ne_none.2 c) fun _ _ => rfl }⟩)

theorem follows_other (i b) : Follows C g a k x (.other i b) := fun s t m r => by
  unfold host; dsimp only
  rw [relay]
  by_cases c : i ∉ Y.C ∧ ¬ Reserved i b
  · rw [if_pos c, if_pos ⟨r.running, c⟩, fixed_over, below_askSign]
    refine coupled_maps _ fun σ => .inr ⟨rfl, { r with signed := fun j b' hm hr => ?_ }⟩
    rcases List.mem_cons.1 hm with e | e
    · cases e; exact (c.2 hr).elim
    · exact r.signed j b' e hr
  · rw [if_neg c, if_neg fun d => c d.2]; exact Coupled.pure (.inr ⟨rfl, r⟩)

theorem follows_enrol (hw : Wide) (hx : SettingIs x Y.s) (keys) : Follows C g a k x (.enrol keys) := fun s t m r => by
  have hm : s.members = none ↔ t.members = none := by rw [← r.members, Option.map_eq_none_iff]
  unfold host; dsimp only
  rw [relay]
  by_cases c : s.members = none ∧ ∀ i ∉ Y.C, keyAt (bytes keys.val) i = (k i).1
  swap
  · rw [if_neg c, if_neg fun d => c ⟨hm.2 d.2.1, d.2.2⟩]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  obtain ⟨res, er, post⟩ := spec_imp_exists ((@lists (C.O g a) Y.s (C.X (C.O g a)) x ⟨hw, C.runs g a, hx⟩).1
    (arr 61#usize Y.frame) keys)
  have e : newMembers C.base Y.s (.ofFn Y.frame) (bytes keys.val) = newMembers (C.O g a) Y.s (.ofFn Y.frame) (bytes keys.val) := by
    simp only [newMembers, bytesG, C.apart g a "freshet/members" (by simp)]
  rw [show bytes (arr 61#usize Y.frame).val = .ofFn Y.frame from bytes_arr 61#usize _] at post
  rw [if_pos c, if_pos ⟨r.running, hm.1 c.1, c.2⟩, e]
  cases res with
  | Err z => rw [step_err er, show newMembers .. = _ from post]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  | Ok l =>
    have f := post.1
    rw [step_ok er, f]
    rw [newMembers] at f
    split_ifs at f with h1 h2
    exact Coupled.pure (.inr ⟨rfl, { r with
      members := rfl
      listed := fun l' hl => by
        cases hl; rw [← Except.ok.inj f]; exact ⟨rfl, List.length_ofFn, not_not.1 h1, c.2⟩
      signed := fun i b h1 h2 => by
        obtain ⟨l, hl, -⟩ := r.signed i b h1 h2
        rw [hm.1 c.1] at hl; cases hl }⟩)

/-! ## Marks of plain votes -/
theorem holds_pass (m : Views.State Y.St) (i o T marks) (final : Bool) (view : ℕ) :
    (if final then (holds m i o T marks).passFinal T view else (holds m i o T marks).pass T view) =
      match T.terms.place view with
      | .error _ => .ok (holds m i o T marks)
      | .ok p => (mark (marks final) p plain).map fun l => holds m i o T (update marks final l) := by
  have hon : (holds m i o T marks).on T = .ok () := if_pos rfl
  cases final
  · rw [if_neg Bool.false_ne_true, Holding.pass, hon]
    cases T.terms.place view with
    | error _ => rfl
    | ok p => show (mark (marks false) p plain >>= _) = Except.map _ _; cases mark (marks false) p plain <;> rfl
  · rw [if_pos rfl, Holding.passFinal, hon]
    cases T.terms.place view with
    | error _ => rfl
    | ok p => show (mark (marks true) p plain >>= _) = Except.map _ _; cases mark (marks true) p plain <;> rfl
omit [Lock] in
/-- The mark of a plain vote clears no mark and keeps the other plain marks. -/
theorem mark_plain {l l' : List Bytes} {p : ℕ} (e : mark l p plain = .ok l') (hp : p < l.length) (q : ℕ) :
    l'[q]! = if p = q then plain else l[q]! := by
  rw [mark] at e
  split_ifs at e
  cases e
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_set, if_pos hp, List.getElem!_eq_getElem?_getD]
  split_ifs <;> rfl
theorem HeldRel.marks_length {m : Views.State Y.St} {i T h n} (hr : HeldRel C g a m i T h n) (final : Bool) :
    (n.marks final).length = n.T.terms.views := by
  rw [← hr.table]
  cases final
  · rw [← hr.own.first, ← show _ = n.marks false from congrArg Holding.first hr.holding]; exact List.length_map _
  · rw [← hr.own.second, ← show _ = n.marks true from congrArg Holding.second hr.holding]; exact List.length_map _
/-- The relation after party i has set the marks of plain votes. -/
theorem Rel.remark {s t m} (r : Rel C g a k s t m) {i T h n y marks P} (e : t.held i = some n) (hr : HeldRel C g a m i T h n)
    (hy : holdingOf y = holds m i n.o n.T marks) (own : Own T y)
    (hm : ∀ final (p : ℕ), (marks final)[p]! = plain ∨ (marks final)[p]! = (n.marks final)[p]!)
    (hP : ∀ j final p, (j, final, p) ∈ P → (j, final, p) ∈ s.plains ∨ j = i ∧ n.sent final p = none ∧ (marks final)[p]! = plain) :
    Rel C g a k { s with held := update s.held i (some (T, y)), plains := P }
      { t with held := update t.held i (some { n with marks }) } m :=
  have tab : y.tab = T.tab := tab_of_holds (hr.table ▸ hy)
  { r with
    held := r.held_keep (x := (T, y)) rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) { hr with
      own := own tab, tab, holding := hy
      marked := fun f p u c => ⟨(hr.marked f p u c).1, fun d => (hr.marked f p u c).2 ((hm f p).elim
        (fun z => absurd (z.symm.trans d) (by decide)) fun z => z.symm.trans d)⟩ }
    signed := fun j b h1 h2 => by
      obtain ⟨l, hl, w⟩ := r.signed j b h1 h2
      exact ⟨l, hl, noted_keep (fun z hz => by cases e.symm.trans hz; exact id) w⟩
    sent := fun j f M c => noted_keep (fun z hz => by cases e.symm.trans hz; exact id) (r.sent j f M c)
    plains := fun j f p c => by
      rcases hP j f p c with d | ⟨rfl, d⟩
      · exact noted_keep (fun z hz w => by cases e.symm.trans hz; exact ⟨w.1, (hm f p).elim id (·.trans w.2)⟩) (r.plains j f p d)
      · exact ⟨_, update_self .., d⟩ }

theorem follows_pass (hw : Wide) (i final view) : Follows C g a k x (.pass i final view) := fun s t m r => by
  have h := r.tied i
  unfold host; dsimp only
  rw [relay]
  rcases e1 : s.held i with _ | ⟨T, y⟩ <;> rcases e2 : t.held i with _ | n <;> rw [e1, e2] at h <;> try exact h.elim
  · exact Coupled.pure (.inr ⟨rfl, r⟩)
  replace h : HeldRel C g a m i T y n := h
  obtain ⟨-, -, V⟩ := votes (C.O g a)
  replace V := ((@V (C.X (C.O g a)) T hw (C.runs g a) h.good).2 y fun _ => h.own).1 view
  have W : (if final then y.pass_final T view else y.pass T view) ⦃ u z => Changes holdingOf (Own T) y u z
      (if final then (holdingOf y).passFinal (tableOf T) view.val else (holdingOf y).pass (tableOf T) view.val) ⦄ := by
    cases final
    · exact V.1
    · exact V.2
  rw [h.holding, h.table, holds_pass] at W
  obtain ⟨⟨res, z⟩, er, post⟩ := spec_imp_exists W
  dsimp only
  rw [show (Y.terms []).place view.val = n.T.terms.place view.val by rw [h.laid.terms]; rfl]
  revert post
  rcases ep : n.T.terms.place view.val with _ | p
  · cases res with
    | Err _ => exact fun post => nomatch post.1
    | Ok _ =>
      intro post
      have := r.remark (P := s.plains) e2 h (Prod.ext_iff.1 (Except.ok.inj post.1)).2.symm post.2 (fun _ _ => .inr rfl) fun _ _ _ => .inl
      rw [show update t.held i (some { n with marks := n.marks }) = t.held by rw [← e2, update_eq_self]] at this
      rw [stepOn_ok er]; exact Coupled.pure (.inr ⟨rfl, this⟩)
  dsimp only
  rcases em : mark (n.marks final) p plain with e | l
  · cases res with
    | Ok _ => exact fun post => nomatch post.1
    | Err _ =>
      rintro ⟨p1, p2⟩
      cases p1; cases p2
      rw [stepOn_err er e1]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  dsimp only
  by_cases unsent : (n.sent final p).isSome
  · rw [if_pos unsent]
    exact fun _ => Coupled.of_forall _ fun v hv _ => by rw [(PMF.mem_support_pure_iff _ _).1 hv]; exact .inl (.inr trivial)
  rw [if_neg unsent]
  have hp : p < (n.marks final).length := by
    rw [h.marks_length]
    unfold Terms.place at ep
    split at ep <;> cases ep
    omega
  cases res with
  | Err _ => exact fun post => nomatch post.1
  | Ok _ =>
    intro post
    rw [stepOn_ok er]
    refine Coupled.pure (.inr ⟨rfl, r.remark (P := (i, final, p) :: s.plains) e2 h (Prod.ext_iff.1 (Except.ok.inj post.1)).2.symm
      post.2 (fun f q => ?_) fun j f q c => ?_⟩)
    · by_cases c : f = final
      · subst c; rw [update_self, mark_plain em hp]; split <;> simp
      · rw [update_of_ne c]; exact .inr rfl
    · rcases List.mem_cons.1 c with c | c
      · cases c; exact .inr ⟨rfl, Option.not_isSome_iff_eq_none.1 unsent, by rw [update_self, mark_plain em hp, if_pos rfl]⟩
      · exact .inl c

/-! ## Tables and holdings -/
omit [Lock] in
theorem readTable_other (O O' : Oracles) (s : Spec.Setting) (b : Bytes) : readTable O' s b =
    (readTable O s b).map fun T => { T with tab := bytesG O' "freshet/table" (le 1 s.n ++ b) 64 } := by
  unfold readTable
  rcases readTerms s b 64 with _ | ⟨τ, e⟩
  · rfl
  · simp only [Bind.bind, Except.bind]
    split_ifs <;> rfl
/-- The model's party takes the table, key by key. -/
theorem serve_entries {i : Party Y} (hi : i ∉ Y.C) (b : Bytes) (ents) {n : ℕ} (f : Fin n → ℕ) (hf : Injective f) (m : Views.State Y.St)
    (h : ∀ j, (m.nonces (f j) 0).isSome ∧ m.tabs i (f j) = none ∧ Views.Rising (St := Y.St) (ents (f j))) :
    ∃ v τ, Common.fixed g ((each n fun j => (ask (.entry i (f j) b ents) : Below Y Bool)).serve (under a k) m) =
      PMF.pure (v, { m with tabs := update m.tabs i τ }) ∧ (∀ j, τ (f j) = some (g (.g (.table b ents)), ents (f j))) ∧
      ∀ κ, (∀ j, f j ≠ κ) → τ κ = m.tabs i κ := by
  induction n generalizing m with
  | zero => exact ⟨Fin.elim0, m.tabs i, by rw [update_eq_self]; rfl, nofun, fun _ _ => rfl⟩
  | succ n ih =>
    have ne : ∀ j : Fin n, f j.succ ≠ f 0 := fun j c => Fin.succ_ne_zero j (hf c)
    obtain ⟨v, τ, e, h1, h2⟩ := ih (fun j => f j.succ) (hf.comp (Fin.succ_injective n))
      { m with tabs := update m.tabs i (update (m.tabs i) (f 0) (some (g (.g (.table b ents)), ents (f 0)))) } fun j =>
        ⟨(h j.succ).1, by simpa only [update_self, update_of_ne (ne j)] using (h j.succ).2.1, (h j.succ).2.2⟩
    have e0 : Common.fixed g ((ask (.entry i (f 0) b ents) : Below Y Bool).serve (under a k) m) = PMF.pure (true,
        { m with tabs := update m.tabs i (update (m.tabs i) (f 0) (some (g (.g (.table b ents)), ents (f 0)))) }) := by
      refine (congrArg _ (serve_ask a k _ m)).trans ?_
      rw [Views.step, if_pos ⟨hi, h 0⟩]; rfl
    refine ⟨Fin.cons true v, τ, ?_, fun j => ?_, fun κ c => ?_⟩
    · rw [each_succ, serve_seq, fixed_then, e0, PMF.pure_bind, serve_seq, fixed_then, e, PMF.pure_bind]
      simp only [update_idem]; rfl
    · exact Fin.cases (by simpa only [update_self] using h2 _ ne) h1 j
    · simpa only [update_self, update_of_ne (c 0).symm] using h2 κ fun j => c j.succ

theorem follows_hold (hw : Wide) (hx : SettingIs x Y.s) (i b o) : Follows C g a k x (.hold i b o) := fun s t m r => by
  have et := r.members.symm
  unfold host; dsimp only
  rw [relay, r.dealing.1, r.dealing.2.1, r.dealing.2.2]
  rcases em : s.members with _ | l <;> rw [em] at et <;> rw [et]
  · exact Coupled.pure (.inr ⟨rfl, r⟩)
  dsimp only [Option.map_some]
  have tied := r.tied i
  have free : s.held i = none ↔ t.held i = none := by
    revert tied; cases s.held i <;> cases t.held i <;> simp [Alike]
  have ready : Ready (Y := Y) (fun κ => (m.keys κ).isSome) (fun κ => (m.nonces κ 0).isSome) (fun p => (m.locks p).isSome) ↔
      Ready (Y := Y) (fun κ => (t.keys κ).isSome) t.shown t.dealt := by
    simp only [Ready, r.keys, r.shown, r.dealt, Option.isSome_map]
  split
  swap
  · next c => rw [if_neg fun d => c ⟨d.2.1, free.2 d.2.2.1, d.2.2.2.1, ready.2 d.2.2.2.2⟩]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  next c =>
  rw [if_pos ⟨r.running, c.1, free.1 c.2.1, c.2.2.1, ready.1 c.2.2.2⟩, readTable_other (C.O g a)]
  rw [c.2.1, free.1 c.2.1] at tied
  obtain ⟨res, er, post⟩ := spec_imp_exists (table_decode_spec (X := C.X (C.O g a)) ⟨hw, C.runs g a, hx⟩ b c.2.2.1)
  rcases res with T | z
  swap
  · rw [step_err er, show readTable .. = _ from post]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  rw [step_ok er, post.1]
  dsimp only [Except.map]
  split
  swap
  · next d => rw [if_neg fun e => d (by rw [← r.keys]; exact e)]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  next d =>
  rw [if_pos (show (tableOf T).terms = _ by rw [r.keys]; exact d)]
  obtain ⟨k1, k2, k3, k4, k5, -⟩ := read_entries r.ok post.1 d
  have laid : Laid a m (tableOf T) := ⟨r.ok, k1, k2, by simp [tableOf], r.shaped, c.2.2.2, d, k4⟩
  have tab : List.ofFn (g (.g (.table (tableOf T).bytes (Y.entries (tableOf T).bytes)))) = (tableOf T).tab := by
    rw [← C.tables g a (.g (.table _ _)) rfl, ans, k5, k3]; exact ofFn_fix _ _ List.length_ofFn
  have ed : dealt s.model i o (tableOf T) = dealt m i o (tableOf T) :=
    dealt_congr (fun κ _ => by rw [r.dealing.1, r.dealing.2.1]; exact ⟨rfl, rfl⟩) (fun p _ => by rw [r.dealing.2.2]) r.ok
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (vec_spec (dealt m i o (tableOf T)) (by
    have := (laid.load (i := i) (o := o)).1; scalar_tac))
  obtain ⟨-, -, V⟩ := votes (C.O g a)
  obtain ⟨res, eh, ph⟩ := spec_imp_exists ((@V (C.X (C.O g a)) T hw (C.runs g a) post.2.1).1 ⟨v⟩)
  rw [show bytes (zeroize.Zeroizing.mk v).val.val = _ from hv, laid.load.2] at ph
  rcases res with h | z
  swap
  · cases ph
  have len : T.terms.note.val.length + T.terms.keys.val.length < 2 ^ 16 := by
    have := (k1.1.sizes (k2 ▸ r.ok.1)).2.2.2.2.2.1
    have h1 : (bytes T.terms.note.val).length ≤ 255 := k1.1.2.1
    have h2 : (bytes T.terms.keys.val).length = _ := k1.1.2.2.2
    rw [bytes_length] at h1 h2; omega
  obtain ⟨body, eb, pb, lb⟩ := spec_imp_exists (vouch_body_spec hw l T.tab T.terms (by omega))
  obtain ⟨w, τ, eτ, hτ, -⟩ := serve_entries (g := g) (a := a) (k := k) c.1 (tableOf T).bytes (Y.entries (tableOf T).bytes)
    (Fin.val (n := Y.count)) Fin.val_injective m fun κ => ⟨(c.2.2.2.1 κ κ.isLt).2, tied.1 κ, laid.rising κ⟩
  rw [ed, step_ok (y := h) (by rw [ev, bind_tc_ok]; exact eh), step_ok (y := body) (by rw [eb]; exact map_pure ..), fixed_signs r.ok hw _ _ _ _ _ (by omega),
    pb, below_bind, serve_askG, PMF.pure_bind, below_bind, eτ, PMF.pure_bind, below_askSign, tab]
  have held : HeldRel C g a { m with tabs := update m.tabs i τ } i T h
      ⟨tableOf T, o, fun _ => .replicate Y.views (zeros 64), fun _ _ => none⟩ :=
    ⟨c.1, post.2.1, ph.2, tab_of_holds (Except.ok.inj ph.1).symm, rfl,
      laid.keep ⟨r.shaped.locks, r.shaped.nonces⟩ rfl (fun _ _ => rfl) fun _ _ => id, (Except.ok.inj ph.1).symm,
      fun κ hκ => by simpa only [update_self, ← tab, fix_ofFn] using hτ ⟨κ, hκ⟩, tied.2.1, tied.2.2, nofun⟩
  refine coupled_maps _ fun σ => .inr ⟨rfl, { r with
    shaped := held.laid.shaped
    members := rfl
    listed := fun l' hl => r.listed l' (et.trans hl)
    held := r.held_keep (x := (T, h)) rfl rfl rfl (fun j e => ⟨update_of_ne e _ _, rfl, rfl⟩) held
    signed := fun j b' hm hr => ?_
    sent := fun j f M e => noted_keep (fun z hz => nomatch (free.1 c.2.1).symm.trans hz) (r.sent j f M e)
    plains := fun j f p e => noted_keep (fun z hz => nomatch (free.1 c.2.1).symm.trans hz) (r.plains j f p e) }⟩
  rcases List.mem_cons.1 hm with e | e
  · cases e; exact ⟨_, rfl, _, update_self .., .inl rfl⟩
  · obtain ⟨l', hl, w⟩ := r.signed j b' e hr
    exact ⟨l', et.symm.trans hl, noted_keep (fun z hz => nomatch (free.1 c.2.1).symm.trans hz) w⟩

end Refine.Freshet.Code
