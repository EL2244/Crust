import MoulinMajority.Counted.Proof.Programs.RelayLawFix
import MoulinMajority.Proof.LinkDeferBase
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Relay
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority
open Common
open MoulinMajority.Linking.Guess (put put_self put_ne)
open MoulinMajority.Linking.Defer (dp lookup_one lookup_points input_label joint)
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {L : Look} {s : HiddenStore G} {t : Shelf G}

abbrev Step (s : HiddenStore G) (t : Shelf G) (p : Sh (α × HiddenStore G)) (p' : Sp (α × Shelf G)) := Both Cell.law ν' (Tabs (look s) t) p p'
  fun a a' T T' => a.1 = a'.1 ∧ View a.2 a'.2 ∧ Tabs (look a.2) a'.2 T T'
def Plain (s : HiddenStore G) (t : Shelf G) (a : α × HiddenStore G) (a' : α × Shelf G) : Prop :=
  a.1 = a'.1 ∧ View a.2 a'.2 ∧ a.2.fixed = s.fixed ∧ a'.2.told = t.told ∧ a'.2.held = t.held
theorem Plain.tabs {a : α × HiddenStore G} {a' T T'} (h : Plain s t a a') (g : Tabs (look s) t T T') :
    a.1 = a'.1 ∧ View a.2 a'.2 ∧ Tabs (look a.2) a'.2 T T' :=
  ⟨h.1, h.2.1, by unfold look; rw [h.2.2.1]; exact g.same h.2.2.2.1 h.2.2.2.2⟩
theorem Step.ret {a : α × HiddenStore G} {a'} (h : Plain s t a a') : Step s t (pure a) (pure a') := Both.ret fun _ _ => h.tabs
theorem Step.read {u : Sh β} {u'} {f : β → α × HiddenStore G} {f'} (r : Reads (look s) t u u') (h : ∀ b, Plain s t (f b) (f' b)) :
    Step s t (f <$> u) (f' <$> u') := Both.map r fun _ _ _ _ g => by obtain ⟨rfl, g⟩ := g; exact (h _).tabs g
theorem Both.assume {Z Z' α α' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
    {pre : Tab V → Tab V' → Prop} {p : Prog Z V α} {p' : Prog Z' V' α'} {post}
    (h : ∀ T T', pre T T' → Both ν ν' pre p p' post) : Both ν ν' pre p p' post := fun T T' K K' e => h T T' e T T' K K' e
theorem Step.left {f : β → α × HiddenStore G} {p : Sh β} {p'} (h : Both Cell.law ν' (Tabs (look s) t) p p' fun b a' T T' =>
    (f b).1 = a'.1 ∧ View (f b).2 a'.2 ∧ Tabs (look (f b).2) a'.2 T T') : Step s t (f <$> p) p' := fun T T' K K' e F H =>
  (val_bind p _).trans (h T T' _ K' e (fun b => fills_val F _) fun b a' U U' g => (val_ret _).trans (H _ _ U U' g))
theorem reads_map (q : PMF α) (f : α → β) : Reads L t (sample (q.map f)) (f <$> sample q) := fun T T' K K' e _ H => by
  refine (val_draw _ _).trans (Eq.trans ?_ (val_draw _ _).symm)
  rw [_root_.Cost.avg_map]; exact congrArg _ (funext fun b => (val_ret _).trans ((H _ _ T T' ⟨rfl, e⟩).trans (val_ret _).symm))
theorem reads_fresh (n : ℕ) : Reads L t (fresh n) (fresh n) := (Both.draw _).map fun _ _ _ _ g => ⟨by rw [g.1], g.2⟩
variable (V : View s t)
include V
theorem Plain.same (a : α) : Plain s t (a, s) (a, t) := ⟨rfl, V, rfl, rfl, rfl⟩
theorem late_step (c : ℕ) (y : Bytes) (h : Bool) : let x : Place := (1, c, label "pad", y)
    Step s t (s.draws x h) ((t.told x).elim ((fun v => (v, t.tell x v)) <$> sample (HiddenStore.flat h)) fun v => pure (v, t)) := by
  intro x
  refine Both.assume fun T T' g => ?_
  cases l : s.fixed.lookup x with
  | none =>
    simp only [HiddenStore.draws, l, (g.empty x l).1, Option.elim_none]
    rw [if_neg fun e => absurd e.1 (by decide : ¬ (1 : Fin 3) = 2)]
    refine (Both.draw _).map fun v _ U U' e => ?_
    obtain ⟨rfl, e⟩ := e
    refine ⟨rfl, V.fixed (t' := t.tell x v) rfl _, ?_⟩
    rw [← look_append, plus_one l]
    exact e.add_draws (fun d => absurd d.1 (by decide : ¬ (1 : Fin 3) = 2)) rfl (fun _ _ => rfl)
      fun d => absurd d (by decide : ¬ (1 : Fin 3) = 2)
  | some e =>
    obtain ⟨m, v, rfl, a, -⟩ | ⟨_, _, _, _, _, -, a, -⟩ := g.entry x e l
    · simp only [HiddenStore.draws, l, a]; exact Step.ret (.same V _)
    · exact absurd a.1 (by decide : ¬ (1 : Fin 3) = 2)
theorem draws_step (c : ℕ) (x : StreamId) {y} (i : x.input = some y) : let p : Key := (c, label y.1, encode y.2)
    Step s t (s.draws (2, p) x.2.1) ((t.told (2, p)).elim (if t.shown c = none then
      sample (HiddenStore.flat x.2.1) >>= fun v => (v, ·) <$> t.fix c (.draws x v) else t.drawn x.2.1 (t.own p)) fun v => pure (v, t)) := by
  intro p
  refine Both.assume fun T T' g => ?_
  cases l : s.fixed.lookup (2, p) with
  | none =>
    simp only [HiddenStore.draws, l, (g.empty _ l).1, Option.elim_none, V.unshown, true_and]
    split_ifs with e
    · exact Step.read (reads_held p) fun _ => .same V _
    · refine (Both.draw _).bind fun v _ => .pull fun e => ?_
      subst e
      refine Both.right (fix_step c (.draws x v)) fun t' => .ret fun U U' e => ⟨rfl, V.fixed e.1 _, ?_⟩
      have := e.2
      simp only [Disclosure.points, i, Option.toList_some, List.map_cons, List.map_nil, look_append] at this
      exact this
  | some e =>
    obtain ⟨m, v, rfl, a, -⟩ | ⟨_, _, _, _, _, -, a, -⟩ := g.entry _ e l
    · simp only [HiddenStore.draws, l, a]; exact Step.ret (.same V _)
    · exact absurd a.2 (input_label i).1
theorem dith_step (c : ℕ) (y : List Bytes) (r : Row) (l : s.fixed.lookup (dp c (encode y) 0) = none) :
    Step s t ((fun d => (d, { s with fixed := s.fixed ++ (Disclosure.dither y r d).points c })) <$>
        sample ((unif (Fin 8 → Stream)).map fun v => ditherOf r (nth v)))
      ((fun v => (ditherOf r (nth v), t.holdAll c y v)) <$> sample (unif (Fin 8 → Stream))) := by
  intro T T' K K' h F H
  refine (val_draw _ _).trans (Eq.trans ?_ (val_draw _ _).symm)
  refine Eq.trans ?_ ((joint (unif (Fin 8 → Stream)) (fun v => ditherOf r (nth v)) fun d w => K (d, { s with fixed := s.fixed ++ (Disclosure.dither y r d).points c })
    (put T (.dither (c, encode y) r d) w)).symm.trans ?_)
  · exact congrArg _ (funext fun d => (val_ret _).trans (F _ T (.dither (c, encode y) r d) (h.dith _ _ _ _ l)).symm)
  · refine congrArg _ (funext fun w => (H _ _ _ _ ⟨rfl, V.fixed (t' := t.holdAll c y w) ?_ _, ?_⟩).trans (val_ret _).symm)
    · rw [Same, (holdAll_spec t c y w).1]
    · rw [← look_append]; exact h.add_dith r _ l w
theorem show_step (c : ℕ) (l : List Disclosure) :
    Step s t ((fun x => (x, { s with disclosed := s.disclosed ++ [(c, x)], fixed := s.fixed ++ l.flatMap (·.points c) })) <$>
        (s.disclosed.lookup c).elim (fresh 64) pure)
      ((t.shown c).elim (fresh 64) pure >>= fun x => (x, ·) <$> l.foldlM (fun s => s.fix c) (t.show c x)) := by
  have name : Both Cell.law ν' (Tabs (look s) t) ((s.disclosed.lookup c).elim (fresh 64) pure) ((t.shown c).elim (fresh 64) pure)
      fun a a' T T' => (a = a' ∧ a.length = 64) ∧ Tabs (look s) t T T' := by
    rw [V.shown]
    cases e : s.disclosed.lookup c with
    | none => exact (Both.draw _).map fun _ _ _ _ g => ⟨⟨by rw [g.1], List.length_ofFn⟩, g.2⟩
    | some x =>
      obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 e
      exact .ret fun _ _ g => ⟨⟨rfl, V.long (c, x) (by simp [e])⟩, g⟩
  refine name.bind fun x _ => .pull fun ⟨e, long⟩ => ?_
  subst e
  refine Both.right ((fix_all c l (t := t.show c x)).weaken fun _ _ g => g.same rfl rfl) fun t' => .ret fun U U' e =>
    ⟨rfl, (V.show c x long).fixed e.1 _, ?_⟩
  have := e.2; rwa [look_append] at this
theorem View.kemAt (n) : t.kems n = s.kems[n]? := congrFun V.kems.2 n
theorem View.pairAt (n) : t.pairs n = s.pairs[n]? := congrFun V.pairs.2 n
theorem View.nameAt (n) : t.names n = s.names[n]? := congrFun V.names.2 n
theorem answer_step (k : Kit G) : ∀ x : SecretCall G, Step s t (s.answer k x) (t.answer k x)
  | .ask f => Step.read (reads_ask V f) fun _ => .same V _
  | .hash y => Step.read (reads_pub _) fun _ => .same V _
  | .hedge .. | .source => Step.ret (.same V _)
  | .nonce => Step.read (reads_fresh 64) fun _ => .same V _
  | .seed => Step.ret ⟨V.names.1.symm, V.names.1 ▸ V.name _, rfl, rfl, rfl⟩
  | .enc (.inr key) => Step.read (Both.draw _) fun m => ⟨by simp only [V.kems.1], V.kem _, rfl, rfl, rfl⟩
  | .enc (.inl h) => by
    simp only [HiddenStore.answer, Shelf.answer, V.ncts, V.seeds]
    split_ifs
    · exact Step.read (Both.draw _) fun m => ⟨by simp only [V.kems.1],
        { V.kem (.inl s.cts.length) with ncts := by simp, cts := fun y => V.ncts ▸ V.ct _ y }, rfl, rfl, rfl⟩
    · exact Step.ret (.same V _)
  | .pair h ct n x y => by
    simp only [HiddenStore.answer, Shelf.answer, V.dec, V.kemAt, List.getD_eq_getElem?_getD, V.pairs.1]
    generalize s.dec k h ct = b
    cases s.kems[n]?.getD (.inr []) with
    | inl a =>
      refine Step.ret ?_
      have : (b.elim (fun c => t.edges ((c, encode y), .inl a, encode x)) fun _ => false) = true ↔
          ∃ c, b = .inl c ∧ ((c, encode y), .inl a, encode x) ∈ s.edges := by cases b <;> simp [V.edges]
      simp only [this]
      split_ifs
      · exact ⟨rfl, V.pair _, rfl, rfl, rfl⟩
      · exact ⟨rfl, { V.pair (.inl a) with edges := snoc_mem V.edges _ }, rfl, rfl, rfl⟩
    | inr a =>
      refine Step.left (Both.bind (reads_prf 0 (.inr a) "pair" x) fun u _ => .pull fun e => ?_)
      subst e
      refine Both.map (reads_prf 0 b "pair" y) fun v _ _ _ g => ?_
      obtain ⟨rfl, g⟩ := g
      exact ⟨rfl, V.pair _, g.same rfl rfl⟩
  | .outside h ct y => by
    simp only [HiddenStore.answer, Shelf.answer, V.dec]; exact Step.read (reads_prf _ _ _ _) fun _ => .same V _
  | .run n y => by
    simp only [HiddenStore.answer, Shelf.answer, V.pairAt, List.getD_eq_getElem?_getD, V.names.1]
    cases s.pairs[n]?.getD (.inr []) with
    | inl c =>
      refine Step.ret ⟨rfl, ?_, rfl, rfl, rfl⟩
      have e := snoc_lookup (d := inferInstance) _ V.made (c, encode y) ((t.made (c, encode y)).getD s.names.length)
      rw [← V.made]
      exact { V.name (.inl ((t.made (c, encode y)).getD s.names.length)) with
        made := fun z => Eq.trans (by cases t.made (c, encode y) <;> rfl) (e z) }
    | inr b => exact Step.read (reads_pub _) fun u => ⟨rfl, V.name _, rfl, rfl, rfl⟩
  | .tag n y => by
    simp only [HiddenStore.answer, Shelf.answer, V.pairAt, List.getD_eq_getElem?_getD]
    refine Step.read (reads_prf _ _ _ _) fun _ => ⟨rfl, ?_, rfl, rfl, rfl⟩
    cases s.pairs[n]?.getD (.inr []) with
    | inl c => exact { V with tagged := snoc_mem V.tagged _ }
    | inr b => exact { V with tagged := by simpa using V.tagged }
  | .check n y τ => by
    simp only [HiddenStore.answer, Shelf.answer, V.pairAt, List.getD_eq_getElem?_getD]
    generalize s.pairs[n]?.getD (.inr []) = e
    have : (e.elim (fun c => t.tagged (c, encode y)) fun _ => true) = true ↔ ¬ ∃ c, e = .inl c ∧ (c, encode y) ∉ s.tagged := by
      cases e <;> simp [V.tagged]
    simp only [this, ite_not]
    split_ifs
    · exact Step.ret (.same V _)
    · exact Step.read (reads_prf _ _ _ _) fun _ => .same V _
  | .commitHash n key y => by
    simp only [HiddenStore.answer, Shelf.answer, V.nameAt, List.getD_eq_getElem?_getD]
    exact Step.read (reads_g V _ _ _) fun _ => .same V _
  | .onlinePad n y h => by
    simp only [HiddenStore.answer, Shelf.answer, V.pairAt, List.getD_eq_getElem?_getD]
    cases s.pairs[n]?.getD (.inr []) with
    | inl c => exact late_step V c _ h
    | inr b => exact Step.read (reads_pub _) fun _ => .same V _
  | .draws n x => by
    simp only [HiddenStore.answer, Shelf.answer, V.nameAt, List.getD_eq_getElem?_getD]
    cases i : x.input with
    | none => exact Step.ret (.same V _)
    | some y =>
      cases s.names[n]?.getD (.inr []) with
      | inl c => exact draws_step V c x i
      | inr b => exact Step.read (reads_g V (.inr b) _ _) fun _ => .same V _
  | .dither n y r => by
    simp only [HiddenStore.answer, Shelf.answer, V.nameAt, List.getD_eq_getElem?_getD]
    generalize s.names[n]?.getD (.inr []) = e
    refine Both.assume fun T T' g => ?_
    have : (e.elim (fun c => t.shown c = none ∧ t.held (Shelf.dither c y 0) = none) fun _ => False) ↔ ∃ c, e = .inl c ∧
        c ∉ s.disclosed.map (·.1) ∧ s.fixed.lookup (2, c, label "dither", encode (y ++ [le 2 0])) = none := by
      cases e with
      | inl c => simp only [Sum.elim_inl, V.unshown, g.held_none, Sum.inl.injEq, exists_eq_left']; rfl
      | inr b => simp
    simp only [this]
    split_ifs with a
    · obtain ⟨c, rfl, -, a⟩ := a
      exact dith_step V c y r (dither_eq c y 0 ▸ a)
    · exact Step.read (Both.each fun j => reads_g V _ _ _) fun _ => .same V _
  | .wideMask => by
    have := Step.read (f := (·, s)) (f' := (·, t)) (reads_map (unif (Fin 4 → Stream)) wideOf) fun _ => .same V _
    exact this
  | .disclose n l => by
    simp only [HiddenStore.answer, Shelf.answer, V.nameAt, List.getD_eq_getElem?_getD]
    cases s.names[n]?.getD (.inr []) with
    | inl c => exact show_step V c l
    | inr b => exact Step.ret (.same V _)
  | .refused n (.inl x) => by
    simp only [HiddenStore.answer, Shelf.answer, V.nameAt, List.getD_eq_getElem?_getD]
    cases x.input with
    | none => exact Step.ret (.same V _)
    | some y =>
      cases s.names[n]?.getD (.inr []) with
      | inl c => exact Step.read (reads_prf 2 (.inl c) _ _) fun _ => .same V _
      | inr b => exact Step.read (reads_g V (.inr b) _ _) fun _ => .same V _
  | .refused n (.inr (y, h)) => by
    simp only [HiddenStore.answer, Shelf.answer, V.pairAt, List.getD_eq_getElem?_getD]
    exact Step.read (reads_prf _ _ _ _) fun _ => .same V _
end MoulinMajority.Counted.Programs.Relay
