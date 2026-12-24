import LedgerRules.CoverageEventsStamps
/-! Coverage: what matched forms, jobs, presses and reveals show lies in the alignment. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
def sl (g : AllowedLeakage.Act → D) (p : Plan) (i : Nat) : D := match p.acts[i]? with | some a => g a | none => .n (i - p.acts.length)
def mine (p : Plan) : List AllowedLeakage.Act := (p.ord.filterMap (p.acts[·]?)).filter fun a => own p a.r
def isC : D → Bool | .cons .. => true | _ => false
theorem listed_eq {on} (S : Std on) {p : Plan} (o : p.ord ≠ []) (g : AllowedLeakage.Act → D) :
    listed on p (p.acts.map g) = .list ((p.ord.map (sl g p)).filter (· != .nil)) := by
  simp only [listed, S.t .ord (by decide), Bool.true_and, bne_iff_ne, ne_eq, o, not_false_eq_true, if_true]
  congr 3; funext i; simp only [sl, List.getD_eq_getElem?_getD, List.getElem?_map, List.length_map]; cases p.acts[i]? <;> rfl
theorem mine_eq {p : Plan} {g : AllowedLeakage.Act → D} (h : ∀ a, isC (g a) = own p a.r) :
    ((p.ord.map (sl g p)).filter (· != .nil)).filter isC = (mine p).map g := by
  rw [List.filter_filter, show (fun a : D => isC a && a != .nil) = isC by funext a; cases a <;> simp [isC]]
  unfold mine; induction p.ord with
  | nil => rfl
  | cons i l ih => cases e : p.acts[i]? <;> simp [List.filter_cons, sl, e, h] <;> (try split) <;> simp_all [isC]
theorem dm_isC {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {a b} (h : DM R a b) : isC a = isC b := by cases h <;> rfl
theorem slots {on R} (S : Std on) {p p' : Plan} (o : p.ord ≠ []) (o' : p'.ord ≠ []) {g g' : AllowedLeakage.Act → D} (n : ∀ a, g a ≠ .nil) (n' : ∀ a, g' a ≠ .nil)
    (h : DM R (listed on p (p.acts.map g)) (listed on p' (p'.acts.map g'))) : All2 (fun i j => DM R (sl g p i) (sl g' p' j)) p.ord p'.ord := by
  have k : ∀ {g : AllowedLeakage.Act → D} {p : Plan}, (∀ a, g a ≠ .nil) → (p.ord.map (sl g p)).filter (· != .nil) = p.ord.map (sl g p) := fun {g p} n =>
    List.filter_eq_self.2 fun x m => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 m; unfold sl; split <;> simp [n]
  rw [listed_eq S o, listed_eq S o', k n, k n'] at h; exact MoveVerdicts.unmap (dm_list h)
theorem pair_eq {on} (S : Std on) (a : AllowedLeakage.Act) (e : Nat) : pair on a e = [.w (0, n0 a e), .w (0, n1 a e)] := by
  unfold pair n0 n1 nfn; rw [nfc_std S]; split <;> rfl
def SS (C : List LedgerRules.Role) (T : List LEv) (s : Stamp) : Prop := ∃ x, Sh C T x ∧ ((∃ t, x = .send t s) ∨ ∃ b p e ss, x = .block b p e ss ∧ s ∈ ss)
theorem sh_notes {C T x n} (h : Sh C T x) (m : n ∈ notesOf x) : n ∈ notes T := by
  obtain ⟨z, a, _, b⟩ := h; simp only [notes, List.mem_eraseDups, List.mem_flatMap]; exact ⟨x, ⟨z, a, b⟩, m⟩
/-- a body that is shown -/
def FS (C : List LedgerRules.Role) (T : List LEv) (f : Form) : Prop := (∃ s, SS C T s ∧ f ∈ s.forms) ∨ ∃ fs, Sh C T (.held fs) ∧ f ∈ fs
theorem sh_fees {C T x p} (h : Sh C T x) (m : p ∈ plans x) : (p.f, p.chg) ∈ fees T := by
  obtain ⟨z, a, _, b⟩ := h; simp only [fees, List.mem_map, List.mem_flatMap]; exact ⟨p, ⟨x, ⟨z, a, b⟩, m⟩, rfl⟩
theorem fs_notes {C T f} (h : FS C T f) : f.chg ∈ notes T ∧ (∀ a ∈ f.p.acts, a.n ∈ notes T) ∧ (f.p.f, f.p.chg) ∈ fees T := by
  obtain ⟨x, h, this⟩ : ∃ x, Sh C T x ∧ f ∈ forms x ∧ plans x = (forms x).map (·.p) := by
    rcases h with ⟨s, ⟨x, h, ⟨t, rfl⟩ | ⟨b, p, e, ss, rfl, k⟩⟩, m⟩ | ⟨fs, h, m⟩
    · exact ⟨_, h, m, rfl⟩
    · exact ⟨_, h, List.mem_flatMap.2 ⟨s, k, m⟩, rfl⟩
    · exact ⟨_, h, m, rfl⟩
  refine ⟨sh_notes h ?_, fun a q => sh_notes h ?_, sh_fees h (this.2 ▸ List.mem_map_of_mem this.1)⟩ <;>
    simp only [notesOf, List.mem_append, this.2, List.mem_flatMap, List.mem_map, Plan.notes, List.mem_cons]
  · exact .inl (.inr ⟨f, this.1, rfl⟩)
  · exact .inr ⟨_, ⟨f, this.1, rfl⟩, .inr ⟨a, q, rfl⟩⟩
/-- every action is listed -/
def Full (p : Plan) : Prop := p.ord ≠ [] → ∀ i, i < p.acts.length → i ∈ p.ord
theorem listed_tot {on R} (S : Std on) {p p' : Plan} (u : Full p) {g g' : AllowedLeakage.Act → D}
    (h : DM R (listed on p (p.acts.map g)) (listed on p' (p'.acts.map g'))) {a} (m : a ∈ p.acts) (n : g a ≠ .nil) (n' : ∀ k, g a ≠ .n k) :
    ∃ b ∈ p'.acts, DM R (g a) (g' b) := by
  have bg : ∀ {p : Plan} {l}, p.ord = [] → listed on p l = .bag (l.filter (· != .nil)) := fun e => by simp [listed, e]
  have ls : ∀ {l : List D} {d}, ¬DM R (.list l) (.set d) ∧ ¬DM R (.set d) (.list l) := fun {l d} => by cases l <;> simp [Doc.list]
  by_cases o : p.ord = [] <;> by_cases o' : p'.ord = []
  · rw [bg o, bg o'] at h
    obtain ⟨y, s, k⟩ := dm_bag h (g a) (List.mem_filter.2 ⟨List.mem_map_of_mem m, by simp [n]⟩)
    obtain ⟨b, z, rfl⟩ := List.mem_map.1 (List.mem_filter.1 s).1; exact ⟨b, z, k⟩
  · rw [bg o, listed_eq S o'] at h; exact absurd h ls.2
  · rw [bg o', listed_eq S o] at h; exact absurd h ls.1
  · rw [listed_eq S o, listed_eq S o'] at h
    obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m
    obtain ⟨y, s, k⟩ := MoveVerdicts.mem (dm_list h) (g p.acts[i]) (List.mem_filter.2 ⟨List.mem_map.2 ⟨i, u o i l, by simp [sl, l]⟩, by simp [n]⟩)
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 (List.mem_filter.1 s).1
    unfold sl at k; split at k
    · exact ⟨_, List.mem_of_getElem? ‹_›, k⟩
    · generalize g _ = z at k n'; cases k; exact absurd rfl (n' _)
theorem sh_paks {C T a} (h : Sh C T (.pak a) ∨ ∃ p, Opn C T true p ∧ a ∈ inKeys p) : a ∈ paks C T := by
  simp only [paks, List.mem_eraseDups, List.mem_flatMap, List.mem_filter]
  rcases h with ⟨z, p, q, r⟩ | ⟨_, ⟨t, f, b, ⟨z, p, q, r⟩, rfl⟩, m⟩
  · exact ⟨_, ⟨z, ⟨p, q⟩, r⟩, by simp⟩
  · exact ⟨_, ⟨z, ⟨p, q⟩, r⟩, m⟩
/-- The world carries the plans of the events. -/
structure Cx.FitShape (c : Cx) : Prop where
  form : ∀ f, FS c.C c.T f → f.e + 1 < 2 ^ 64 ∧ Full f.p ∧ (c.X.hf f.p.f = true → f.skip.contains f.p.f = false →
    c.X.run f.p.f ∧ f.chg = c.X.cf f.p.f f.fee ∧ f.fee ≤ (c.X.pl f.p.f).cap)
  opn : ∀ j p, Opn c.C c.T j p → Full p ∧ c.X.run p.me ∧ (p.ord ≠ [] → c.acts p.me = mine p) ∧
    (∀ a, a ∈ c.acts p.me ↔ a ∈ p.acts ∧ a.r = p.me) ∧ (c.X.hf p.me = true → p.f = p.me ∧ p.chg = (c.X.pl p.me).chg)
def Loc (c : Cx) (a : AllowedLeakage.Act) (t : Nat) : Prop := c.X.run a.r ∧ t < c.X.n a.r ∧ c.orig a.r t = a
/-- two actions at equal places of two bodies -/
def AM (c : Cx) (f f' : Form) (x y : AllowedLeakage.Act) : Prop := c.ds x y ∧ f.skip.contains x.r = f'.skip.contains y.r ∧
  ∀ t t', Loc c x t → Loc c.symm y t' → f.skip.contains x.r = false → c.al.pr x.r t y.r t' f.e
def SlotM (P : AllowedLeakage.Act → AllowedLeakage.Act → Prop) (p p' : Plan) (i j : Nat) : Prop := match p.acts[i]?, p'.acts[j]? with
  | some a, some b => P a b | none, none => (i : Int) - p.acts.length = j - p'.acts.length | _, _ => False
theorem list_cov {on R P} (S : Std on) {p p' : Plan} (u : Full p) {g g' : AllowedLeakage.Act → D} (n : ∀ a, g a ≠ .nil ∧ ∀ k, g a ≠ .n k)
    (n' : ∀ a, g' a ≠ .nil ∧ ∀ k, g' a ≠ .n k) (h : DM R (listed on p (p.acts.map g)) (listed on p' (p'.acts.map g')))
    (k : ∀ x ∈ p.acts, ∀ y ∈ p'.acts, DM R (g x) (g' y) → P x y) :
    (∀ x ∈ p.acts, ∃ y ∈ p'.acts, P x y) ∧ (p.ord ≠ [] → p'.ord ≠ [] → All2 (SlotM P p p') p.ord p'.ord) := by
  refine ⟨fun x m => ?_, fun o o' => MoveVerdicts.imp (slots S o o' (fun a => (n a).1) (fun a => (n' a).1) h) fun i _ j _ h => ?_⟩
  · obtain ⟨y, s, q⟩ := listed_tot S u h m (n x).1 (n x).2; exact ⟨y, s, k x m y s q⟩
  · unfold sl at h; unfold SlotM
    cases a : p.acts[i]? <;> cases b : p'.acts[j]? <;> simp only [a, b, dm_n] at h ⊢
    · exact h
    · have := (n' ‹_›).2; generalize g' _ = z at h this; cases h; exact this _ rfl
    · have := (n ‹_›).2; generalize g _ = z at h this; cases h; exact this _ rfl
    · exact k _ (List.mem_of_getElem? a) _ (List.mem_of_getElem? b) h
variable {c : Cx} (S : Std c.on) (d : DL c.on c.C c.T c.T' c.R c.π)
include d
theorem am_of {a b t t'} (h : c.ds a b) (l : Loc c a t) (l' : Loc c.symm b t') : c.al.am a.r t b.r t' :=
  ⟨⟨l.1, l.2.1, by rw [l.2.2, l'.2.2]; exact h⟩, l'.1, l'.2.1, by show c.ds (c.orig _ _) (c.symm.orig _ _); rw [l.2.2, l'.2.2]; exact h⟩
theorem cov_memo {z p p'} (n : z ≠ 3) (h : DM c.Rb (memoD z p) (memoD z p')) : p.len = p'.len ∧
    ∀ i, i < p.len → c.al.atm (6 * p.memo + 1, i) (6 * p'.memo + 1, i) := by
  have h := MoveVerdicts.unmap (MoveVerdicts.unmap (dm_list h))
  have l : p.len = p'.len := by simpa using MoveVerdicts.len h
  refine ⟨l, fun i k => ?_⟩
  have := MoveVerdicts.get h 0 0 i (by simpa using k)
  simp [List.getD_eq_getElem?_getD, k, ← l] at this
  have := d.pi _ _ this.1 n n
  exact ⟨.inl ⟨_, _, _, _, rfl, rfl, this⟩, .inl ⟨_, _, _, _, rfl, rfl, this⟩⟩
include S
theorem cov_form (G : c.FitShape) (G' : c.symm.FitShape) {f f'} (a : FS c.C c.T f) (a' : FS c.C c.T' f') (ee : f.e = f'.e)
    (h : DM c.Rb (form c.on f) (form c.on f')) :
    (f.p.pub = f'.p.pub ∧ f.fee = f'.fee ∧ f.p.ext = f'.p.ext ∧ DM c.Rb (memoD 0 f.p) (memoD 0 f'.p)) ∧
    c.Rb (0, .feW f.p.f) (0, .feW f'.p.f) ∧ f.skip.contains f.p.f = f'.skip.contains f'.p.f ∧
    (c.X.hf f.p.f = true → c.Y.hf f'.p.f = true → f.skip.contains f.p.f = false → c.al.ff f.p.f f'.p.f f.fee) ∧
    (∀ x ∈ f.p.acts, ∃ y ∈ f'.p.acts, AM c f f' x y) ∧
    (f.p.ord ≠ [] → f'.p.ord ≠ [] → All2 (SlotM (AM c f f') f.p f'.p) f.p.ord f'.p.ord) := by
  obtain ⟨b, o, k⟩ := G.form f a; obtain ⟨b', o', k'⟩ := G'.form f' a'
  simp only [form, S.t .pub (by decide), S.t .fee (by decide), S.t .ext (by decide), S.t .len (by decide), S.t .pairing (by decide), S.f,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, Bool.and_true, Bool.or_true, Bool.false_and, Doc.tup, Doc.list, dm_cons, dm_n, dm_w,
    num, extD, Int.natCast_inj, pair_eq S, ← ee] at h
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, _⟩ := h
  have sk : f.skip.contains f.p.f = f'.skip.contains f'.p.f := by
    cases p : f.skip.contains f.p.f <;> cases q : f'.skip.contains f'.p.f <;> simp only [p, q] at h7 <;> simp at h7 ⊢
  have cv := d.pi _ _ h5.1 (by simp) (by simp)
  refine ⟨⟨h1, h2, ?_, h4⟩, h5, sk, fun p q r => ?_, list_cov S o (by simp) (by simp) h6 fun x p y q h => ?_⟩
  · cases e : f.p.ext; cases e' : f'.p.ext; simp [e, e'] at h3 ⊢; exact h3
  · have k := k p r; have k' := k' q (sk ▸ r); simp only [Cx.symm, ← h2] at k'
    simp only [← sk, r, Bool.false_eq_true, if_false, dm_w, k.2.1, k'.2.1] at h7
    exact ⟨⟨k.1, p, cv, k.2.2, k.2.1 ▸ (fs_notes a).1, h7⟩, k'.1, q, cv, k'.2.2, by have := (fs_notes a').1; rwa [k'.2.1] at this, Cx.rb_symm h7⟩
  · simp only [dm_n, dm_cons, dm_w] at h
    have ds : c.ds x y := d.pi _ _ h.2.1.1.1 (by simp) (by simp)
    have u := dm_bag h.2.2.1; have v := dm_bag (Cx.dm_symm h.2.2.1)
    have sk : f.skip.contains x.r = f'.skip.contains y.r := by
      cases p : f.skip.contains x.r <;> cases q : f'.skip.contains y.r <;> simp only [p, q, Bool.false_eq_true, if_false, if_true] at u v
      · rfl
      · obtain ⟨_, m, _⟩ := u _ (List.mem_cons_self ..); cases m
      · obtain ⟨_, m, _⟩ := v _ (List.mem_cons_self ..); cases m
      · rfl
    refine ⟨ds, sk, fun t t' l l' z => ?_⟩
    simp only [← sk, z] at u v; simp at u v
    have am := am_of d ds l l'
    have nx := (fs_notes a).2.1 x p; have ny := (fs_notes a').2.1 y q
    rw [← l.2.2] at nx u v; rw [← l'.2.2] at ny u v
    refine ⟨⟨am.1, b, nx, ?_⟩, am.2, b, ny, ?_⟩
    · rintro _ (rfl | rfl); exact u.1; exact u.2
    · rintro _ (rfl | rfl); exact v.1; exact v.2
end LedgerRules.Priv.TallyMatch
