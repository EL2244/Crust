import LedgerRules.LeakToRecursiveViews
import LedgerRules.PassiveSkeleton
/-! The design's leak: its document taken apart. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
theorem MoveVerdicts.unsnoc {S : α → β → Prop} {a b} : ∀ {l m}, l.length = m.length → All2 S (l ++ [a]) (m ++ [b]) → All2 S l m ∧ S a b
  | [], [], _, h => by cases h with | cons p _ => exact ⟨.nil, p⟩
  | _ :: _, _ :: _, e, h => by cases h with | cons p q => have := MoveVerdicts.unsnoc (by simpa using e) q; exact ⟨.cons p this.1, this.2⟩
theorem MoveVerdicts.and {S S' : α → β → Prop} {l m} (h : All2 S l m) : All2 S' l m → All2 (fun a b => S a b ∧ S' a b) l m := by
  induction h with
  | nil => exact fun _ => .nil
  | cons p _ ih => intro k; cases k with | cons q k => exact .cons ⟨p, q⟩ (ih k)
theorem rename_words (f : AllowedLeakage.Wd → Option Nm) : ∀ (d : D) (k : Nat), (∀ x ∈ d.words, ∀ a, f x = some a → a ∈ (rename f d k).1.words) ∧
    ∀ a ∈ (rename f d k).1.words, (∃ x ∈ d.words, f x = some a) ∨ ∃ j, a = .fresh j
  | .w x, k => by cases e : f x <;> simp [rename, e, Doc.words]
  | .n _, _ | .nil, _ => by simp [rename, Doc.words]
  | .set d, k => rename_words f d k
  | .cons a b, k => by
    have p := rename_words f a k; have q := rename_words f b (rename f a k).2
    show (∀ x ∈ a.words ++ b.words, ∀ y, f x = some y → y ∈ (rename f a k).1.words ++ (rename f b (rename f a k).2).1.words) ∧
      ∀ y ∈ (rename f a k).1.words ++ (rename f b (rename f a k).2).1.words, (∃ x ∈ a.words ++ b.words, f x = some y) ∨ _
    simp only [List.mem_append]
    refine ⟨fun x m y e => m.imp (p.1 x · y e) (q.1 x · y e), fun y m => ?_⟩
    rcases m with m | m
    · exact (p.2 y m).imp (fun ⟨x, u, v⟩ => ⟨x, .inl u, v⟩) id
    · exact (q.2 y m).imp (fun ⟨x, u, v⟩ => ⟨x, .inr u, v⟩) id
/-- a name in the rows, other than a commitment, is a word of the leak -/
theorem vis_words {on C T a} (S : Std on) (n : ∀ i, a ≠ .cm i) (m : a ∈ vis on C T) : a ∈ (leakN on C T).words := by
  simp only [vis, List.mem_eraseDups, List.mem_map] at m; obtain ⟨⟨z, a⟩, m, rfl⟩ := m
  rw [leakN_eq C T S]
  refine (rename_words _ _ 0).1 _ (List.mem_append_left _ m) _ ?_
  by_cases e : z = 3
  · subst e; have := S.t .kE (by decide); have := S.t .nfLL (by decide); unfold keep; dsimp only; split <;> simp_all
  · exact keep_std S _ e
theorem vis_snoc {on C T a ns} : a ∈ vis on C (T ++ [.notes ns]) ↔ a ∈ vis on C T ∨ ∃ n ∈ ns, ∃ z, (z, a) ∈ (opening n).words := by
  simp only [vis, body, es, List.foldl_append, List.foldl_cons, List.foldl_nil, stepE, seen, ev, Doc.tup, Doc.bag, Doc.list, Doc.words, List.mem_eraseDups,
    List.mem_map, List.mem_append, mem_words_list, List.append_nil, List.mem_singleton, Bool.not_true, Bool.false_eq_true, if_false, Prod.exists, exists_eq_right]
  constructor
  · rintro ⟨z, d, m | rfl, w⟩
    · exact .inl ⟨z, d, m, w⟩
    · simp only [Doc.words, List.nil_append, List.append_nil, mem_words_list, List.mem_map] at w
      obtain ⟨_, ⟨n, m, rfl⟩, w⟩ := w; exact .inr ⟨n, m, z, w⟩
  · rintro (⟨z, d, m, w⟩ | ⟨n, m, z, w⟩)
    · exact ⟨z, d, .inl m, w⟩
    · exact ⟨z, _, .inr rfl, by simp only [Doc.words, List.nil_append, List.append_nil, mem_words_list, List.mem_map]; exact ⟨_, ⟨n, m, rfl⟩, w⟩⟩
theorem flat_words {on C} : ∀ {z x a}, x ∈ flat z → a ∈ (ev on C x).words → a ∈ (ev on C z).words := by
  intro z; induction z with
  | both p q u v => intro x a m w; simp only [flat, List.mem_append] at m; simp only [ev, Doc.words, List.mem_append]; exact m.imp (u · w) (v · w)
  | _ => intro x a m w; simp only [flat, List.mem_singleton] at m; exact m ▸ w
theorem sh_vis {on C T x a} (h : Sh C T x) (w : a ∈ (ev on C x).words) : a.2 ∈ vis on C T := by
  obtain ⟨z, m, s, f⟩ := h
  obtain ⟨ds, e, p⟩ := es_spec (on := on) (C := C) T []
  obtain ⟨d, u, k⟩ := MoveVerdicts.mem p z m
  simp only [vis, body, es, e, List.nil_append, Doc.list, Doc.words, List.mem_eraseDups, List.mem_map, List.mem_append, mem_words_list]
  refine ⟨a, ⟨d, u, ?_⟩, rfl⟩
  rcases k with ⟨k, _⟩ | ⟨_, rfl | ⟨_, rfl⟩⟩
  · simp [k] at s
  · exact flat_words f w
  · exact List.mem_append_left _ (flat_words f w)
theorem paks_vis {on C T a} (S : Std on) (h : a ∈ paks C T) : .key a.1 a.2 ∈ vis on C T := by
  simp only [paks, List.mem_eraseDups, List.mem_flatMap, List.mem_filter] at h
  obtain ⟨x, ⟨z, ⟨p, q⟩, r⟩, m⟩ := h
  refine sh_vis (a := (2, _)) ⟨z, p, q, r⟩ ?_
  split at m
  · simp at m; subst m; simp [ev, Doc.tup, Doc.list, Doc.words, keyD]
  · simp only [ev, S.t .job (by decide), Doc.tup, Doc.list, Doc.bag, Doc.words, Bool.not_true, Bool.false_eq_true, if_false, List.mem_append, mem_words_list, List.mem_map]
    exact .inr (.inr (.inr (.inr (.inl ⟨_, ⟨a, m, rfl⟩, by simp [keyD, Doc.words]⟩))))
  · cases m

variable (g : CoreLeakView.Dial) (s : CoreLeakView.S) (C : List LedgerRules.Role)
structure DOk : Prop where
  leaf : g.leaf = false
  ord : g.ord = true
  has : ∀ i, g.has i = true
def zs : List (LEv × CoreLeakView.Ex) := (s.t.out.zip s.ex).reverse
def exS (y : LEv × CoreLeakView.Ex) : CoreLeakView.Ex := if seen C y.1 then y.2 else .nil
def vK : List Nm := (leakN (CoreLeakView.on g) C (CoreLeakView.lower g s C)).words
def aus : List Nat := ((zs s).map (exS C)).filterMap fun
  | .host p => some p | .opened k r => if CoreLeakView.spends s r && k = .plan then some (s.t.plan r).p else none | _ => none
def Au (p : Nat) : Bool := (aus s C).contains p || (vK g s C).contains (.party p)
def exD : CoreLeakView.Ex → Doc Nm
  | .nil => .nil | .why k => .n k | .host p => .cons (.n 1) (.w (.party p))
  | .ask b lo hi e c => .list ([b.toNat, lo, hi, e, c].map fun k : Nat => .n k)
  | .opened k r => let x := s.t.plan r
    .list [.n (if k = .press then 0 else if k = .plan then 1 else 2), .n (s.aux.getD r default).cap, .n (if g.win = 0 ∨ (s.aux.getD r default).pub then 0 else (s.aux.getD r default).xp + 1 : Nat), .n x.q.ext.coin,
      if CoreLeakView.spends s r && k != .job && Au g s C x.p then .w (.party x.p) else .nil, if x.q.ext.coin = 0 then .w (.plnW x.q.me 0) else .nil, .nil]
def sdK : List (Note × Nat) := (s.seeds.filter fun y => (vK g s C).contains (.rcm (4 * y.2)) && (vK g s C).contains (.clW y.1.cls)).eraseDups
variable {g}
theorem std_K (D : DOk g) : Std (CoreLeakView.on g) ∧ CoreLeakView.on g .kOfee = true ∧ CoreLeakView.on g .rel = true ∧ CoreLeakView.on g .parent = true := by
  have : CoreLeakView.on g = fun j => onCore j || j = .ancBlock || j = .ord := by funext j; simp [CoreLeakView.on, D.ord]
  rw [this]; exact ⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩
theorem extras_eq (D : DOk g) : CoreLeakView.extras g s C (vK g s C) =
    .cons (.bag ((sdK g s C).map fun y => .ws [.clW y.1.cls, .rcm (4 * y.2)])) (.list (((zs s).map (exS C)).map (exD g s C))) := by
  simp only [CoreLeakView.extras, D.has, D.leaf, if_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, if_false, decide_eq_true_eq]
  congr 2
variable {s C}
/-- Equal design leaks: the rows match (DL), and so do the items beside each event and the seeds. -/
theorem dk_of_iso (D : DOk g) {x y : List Ev} (h : Obs.Iso ((leakK g C x).toObs .word) ((leakK g C y).toObs .word)) :
    let s := CoreLeakView.run g x; let s' := CoreLeakView.run g y; let C := .chain :: C
    ∃ R π π0, DL (CoreLeakView.on g) C (CoreLeakView.lower g s C) (CoreLeakView.lower g s' C) R π ∧ Bij π0 ∧ (∀ a b, π a b → π0 a b) ∧
      DM π0 (CoreLeakView.extras g s C (vK g s C)) (CoreLeakView.extras g s' C (vK g s' C)) := by
  obtain ⟨π0, B, m⟩ := dm_number h
  obtain ⟨p, q⟩ := dm_cons.1 m
  obtain ⟨R, π, d, k⟩ := dl_of_dm (std_K D).1 B p
  exact ⟨R, π, π0, d, B, k, q⟩
end LedgerRules.Priv.TallyMatch
