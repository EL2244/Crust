import Graupel.Keygen.Joins.Proof.Many.Guess
import Graupel.Keygen.Joins.Proof.Many.Gone
import Graupel.Keygen.Joins.Proof.Engine.Lacking
/-! # A store in a session in which an honest party did not go on

A second reduction passes the moves of one session on and runs all else itself, the later game too. It follows the game until all
honest parties have gone on in that session or a party stores there. -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Many
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins _root_.Graupel.Keygen.Links.Many
open Common.Channels (Cp)
open Program (every everyChance)
open Joins.Split (owner)
open Whole.Joins (lacking)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type} {F : After Λ.Hist α} {Q g : ℕ}

theorem cp_right {β γ : Type} {Rel : β → γ → Prop} (p : PMF β) {q : PMF γ} (h : ∀ b ∈ q.support, ∀ a, Rel a b) : Cp Rel p q :=
  fun f f' _ r => by
    rw [one_mul, add_zero]
    exact mean_le _ fun a _ => (mean_const q (f a)).ge.trans (mean_mono _ fun b hb => r a b (h b hb a))
theorem run_either {X β σ τ : Type} {R : X → Type} {h : (x : X) → σ → PMF (R x × σ)} {h' : (x : X) → τ → PMF (R x × τ)} {Bad : σ → Prop}
    {Won : τ → Prop} {I : σ → τ → Prop} (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (stays' : ∀ x t, Won t → ∀ r ∈ (h' x t).support, Won r.2)
    (step : ∀ x s t, I s t → Cp (fun r r' => Bad r.2 ∨ Won r'.2 ∨ r.1 = r'.1 ∧ I r.2 r'.2) (h x s) (h' x t)) (p : Prog X R β) {s t} (i : I s t) :
    Cp (fun r r' => Bad r.2 ∨ Won r'.2 ∨ r.1 = r'.1 ∧ I r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inr (.inr ⟨rfl, i⟩))
  | draw p f ih => exact Channels.Cp.same p fun b => ih b i
  | ask x f ih =>
    refine (step x s t i).bind fun a b e => ?_
    rcases e with e | e | e
    · exact Links.Split.cp_left _ fun r hr _ => .inl (lawWith_inv stays _ e r hr)
    · exact cp_right _ fun r hr _ => .inr (.inl (lawWith_inv stays' _ e r hr))
    · exact e.1 ▸ ih a.1 e.2

/-! ## The reduction -/
variable (Λ F) in
abbrev Desk := (Λ.Name × Option Λ.Name × F.S) × List (Λ.Name × Option (Sitting Λ))
/-- A call of one session, as a call of the game with the other later game. -/
def resent : Call Λ F → Call Λ (lacking N C F) := id
def reply : (x : Call Λ F) → (resent (N := N) (C := C) x).Ans → x.Ans
  | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr _)) => id
variable (T N C loads F Q g) in
def watching : (x : Among Λ F ⊕ Names) → Desk Λ F → Single Λ (lacking N C F) (Tamper.Named (Among.Ans Λ F) Names x × Desk Λ F)
  | .inr σ, u => if ¬ (u.2.length < Q ∧ u.2.lookup u.1.1 = none) then pure ((), u)
    else if u.2.length = g then .ask (.inl (.inr σ)) fun _ => .ret ((), u.1, u.2 ++ [(u.1.1, none)]) else
      (fun d => ((), u.1, u.2 ++ [(u.1.1, some ((Sitting.first Λ).enter (handed N C σ d.whole)))])) <$> sample Whole.Drawn.law
  | .inl (.pub z), u => (·, u) <$> outside Λ _ (.inl z)
  | .inl (.name s), u => pure ((), (s, u.1.2), u.2)
  | .inl (.later x), u => (fun r => (r.1, (u.1.1, u.1.2.1, r.2), u.2)) <$>
      ((F.answer x u.1.2.2).via fun z => (.ask (.inl (.inl (.inl z))) .ret : Base Λ _)).via (outside Λ _)
  | .inl (.within s x), u => if ¬ x.Fits s then pure (none, u) else match u.2.lookup s with
    | some (some y) => (fun r => (some r.1, (u.1.1, owner s u.1.2 r.2), u.2.map fun z => if z.1 = s then (s, some r.2.1) else z)) <$>
        (sit Λ T N C loads F x y u.1.2.2).via (outside Λ _)
    | some none => .ask (.inl (.inl (resent x))) fun r => .ret (some (reply x r), u)
    | none => pure (none, u)
variable (g) in
def second (A : (many Λ T N C loads F Q).Adversary) : Adversary Λ T N C loads (lacking N C F) := fun _ =>
  aside (Tools.Secret.dist Λ) (Prod.fst <$> (A ()).serve (watching T N C loads F Q g) ((default, none, F.init), []))
theorem recall_fits {n} {x : Call Λ F} (f : x.Fits n) : (resent (N := N) (C := C) x).Fits n := by
  rcases x with x | z | x | ⟨i, _ | _⟩ <;> exact f
theorem visit_recall {n} {x : Call Λ F} (f : x.Fits n) (y) : (fun r => (reply x r.1, r.2)) <$> visit T N C loads (resent (N := N) (C := C) x) y =
    visit T N C loads x y := by
  rcases x with x | z | x | ⟨i, o⟩
  · exact f.elim
  all_goals exact id_map _

/-! ## The two ends -/
variable (N C g) in
/-- All honest parties have gone on in session number g. -/
def Closed (u : All Λ F) : Prop := ∃ n, (u.2.map (·.1))[g]? = some n ∧ ∀ z ∈ u.2, z.1 = n → ∀ i ∈ honest N C, Gone (z.2.1.1 i)
variable (N C g) in
/-- A party has stored in session number g, and an honest party has not gone on there. -/
def Hasty (u : All Λ F) : Prop := ∃ z ∈ u.2, (u.2.map (·.1))[g]? = some z.1 ∧ Done z.2 ∧ ∃ i ∈ honest N C, ¬ Gone (z.2.1.1 i)
theorem closed_stays (x) (u : All Λ F) (h : Closed N C g u) :
    Only (fun _ => True) (fun r => Closed N C g r.2) (every (many Λ T N C loads F Q) N C x u) := by
  rcases x with (z | m | ⟨m, x⟩ | x) | σ
  · exact ⟨trivial, fun _ => h⟩
  · exact h
  · show Only _ _ ((many Λ T N C loads F Q).answer (.within m x) u)
    rw [within_eq]
    rcases e : u.2.lookup m with _ | y
    · exact h
    refine Only.ite (fun f => ?_) fun _ => h
    rw [sit_visit f, Functor.map_map]
    obtain ⟨n, is, all⟩ := h
    refine (visit_moved x y f).map fun r v => ⟨n, (names_map ..).symm ▸ is, fun z hz c i hi => ?_⟩
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    split_ifs at c ⊢
    exacts [v.gone i (all _ (lookup_mem e) c i hi), all _ hz' c i hi]
  · exact Only.map (asks_all _) fun _ _ => h
  · intro d
    show Closed N C g (if _ then _ else _)
    split_ifs with c
    swap; · exact h
    obtain ⟨n, is, all⟩ := h
    refine ⟨n, ?_, fun z hz e => (List.mem_append.1 hz).elim (all z · e) fun q => ?_⟩
    · rw [List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 is).1]; exact is
    · exact (lookup_none c.2 (by rw [List.mem_singleton.1 q] at e; exact e ▸ List.mem_of_getElem? is)).elim
/-- The shares are named, a party has stored, and the record lacked a share. -/
def Won (y : Bool × St Λ T N C loads (lacking N C F)) : Prop := y.1 = true ∧ Done (part y.2) ∧ y.2.1.2.2
theorem won_answer (x) (y : Bool × St Λ T N C loads (lacking N C F)) (h : Won y) :
    Only (fun _ => True) (fun r => Won r.2) ((wire Λ T N C loads (lacking N C F)).ideal N C x y) := by
  obtain ⟨b, ⟨s, f, p⟩, w⟩ := y
  obtain ⟨rfl, d, k⟩ := h
  rcases x with x | σ
  swap; · exact ⟨rfl, d, k⟩
  refine Only.map (P := fun r => Won (true, r.2)) ?_ fun _ => id
  have fits (n) (e : x.Fits n) : Only (fun _ => True) (fun r => Won (true, r.2))
      ((wire Λ T N C loads (lacking N C F)).answer x (join ((s, f), w) p)) := by
    rw [answer_visit e]
    refine (visit_moved x _ e).map fun r v => ⟨rfl, v.stays d, ?_⟩
    show handOn r.2.2 p
    rcases r.2.2 with _ | z
    exacts [k, .inl k]
  rcases x with x | z | x | ⟨i, ⟨n, _⟩ | _⟩
  · refine Only.map (Only.serve (ok := fun _ => True) (P := fun r : _ × Floor Λ (lacking N C F) => r.2 = (s, f, p)) ?_
      (fun _ _ _ => asks_all _) w) fun r e => ⟨rfl, ?_, ?_⟩
    · exact Only.map (Only.via (ok := fun _ => True) (P := fun r => r.2 = p) (Only.map (asks_all _) fun _ _ => rfl) fun _ _ => asks_all _)
        fun r e => by rw [e]
    · simp only [part, e]; exact d
    · simp only [e]; exact k
  exacts [fits default trivial, fits default trivial, fits n rfl, fits default trivial]
theorem won_single (x) (u : Own Λ × (Bool × St Λ T N C loads (lacking N C F)) × Whole Λ) (h : Won u.2.1) :
    ∀ r ∈ (single T N C loads (lacking N C F) x u).support, Won r.2.2.1 := by
  obtain ⟨s, t⟩ := u
  rcases x with x | z <;> intro r hr
  · rw [single] at hr; erw [keeps_left] at hr
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    exact only_support (won_answer x _ h) _ b hb
  · rw [single] at hr; erw [keeps_right] at hr
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact h

/-! ## The two games -/
variable (Λ T N C loads F) in
abbrev Watched := Desk Λ F × Own Λ × (Bool × St Λ T N C loads (lacking N C F)) × Whole Λ
variable (g) in
/-- The game with one session holds session number g, where no party has stored, and the reduction holds the rest. -/
structure Near (a : Left Λ F) (b : Watched Λ T N C loads F) : Prop where
  head : a.1.1 = b.1.1
  list : a.1.2 = b.1.2.map fun z => (z.1, z.2.getD (part b.2.2.1.2))
  which : ∀ z ∈ b.1.2, z.2 = none ↔ (b.1.2.map (·.1))[g]? = some z.1
  flag : (b.1.2.map (·.1))[g]? = none → b.2.2.1.1 = false ∧ part b.2.2.1.2 = .first Λ
  named : (b.1.2.map (·.1))[g]? ≠ none → b.2.2.1.1 = true
  seats : ∀ z ∈ a.1.2, Seated z.1 z.2
  idle : ¬ Done (part b.2.2.1.2)
  formed : ∀ i, (part b.2.2.1.2).1.2 i ≠ none → Gone ((part b.2.2.1.2).1.1 i)
  tabs : Tabs (b.1.2.map (·.1))[g]? (b.1.2.map (·.1)) a.2 b.2.1 b.2.2.2
variable (g) in
def Ends {β : Type} (r : (β × All Λ F) × Whole Λ)
    (r' : (β × Desk Λ F) × Own Λ × (Bool × St Λ T N C loads (lacking N C F)) × Whole Λ) : Prop :=
  Closed N C g r.1.2 ∨ Won r'.2.2.1 ∨ r.1.1 = r'.1.1 ∧ Near g (r.1.2, r.2) (r'.1.2, r'.2)
variable (Q g) in
def Turn (x : Among Λ F ⊕ Names) (a : Left Λ F) (b : Watched Λ T N C loads F) : Prop := Coupled (Ends g) 1 0
    (lawWith (ro laws) (every (many Λ T N C loads F Q) N C x a.1) a.2)
    (lawWith (single T N C loads (lacking N C F)) (watching T N C loads F Q g x b.1) b.2)
variable {a : Left Λ F} {b : Watched Λ T N C loads F}
theorem turn_pub (z) (h : Near g a b) : Turn Q g (.inl (.pub z)) a b := by
  obtain ⟨u', s, ⟨b, y⟩, t'⟩ := b
  unfold Turn watching; rw [lawWith_map, single_left, PMF.map_comp]
  exact coupled_map (h.tabs.left z) fun _ _ r => .inr (.inr ⟨r.1, { h with tabs := r.2.2 }⟩)
theorem turn_name (n) (h : Near g a b) : Turn Q g (.inl (.name n)) a b :=
  Coupled.pure (.inr (.inr ⟨rfl, { h with head := congrArg (fun u => (n, u.2)) h.head }⟩))
theorem turn_later (x) (h : Near g a b) : Turn Q g (.inl (.later x)) a b := by
  obtain ⟨⟨u, l⟩, t⟩ := a; obtain ⟨⟨_, l'⟩, s, y, t'⟩ := b
  obtain rfl := h.head
  have run : Links.Many.Asks (·.isLeft) ((F.answer x u.2.2).via fun z => (.ask (.inl (.inl (.inl z))) .ret : Base Λ _)) :=
    (asks_all _).via fun _ _ => ⟨rfl, fun _ => trivial⟩
  refine coupled_of (lawWith_map ..) ((lawWith_map ..).trans (congrArg _ (lawWith_via ..))) <|
    coupled_map (run.run (h := ro laws) (I := fun t (v : Own Λ × _ × Whole Λ) => v.2.1 = y ∧ Tabs (l'.map (·.1))[g]? (l'.map (·.1)) t v.1 v.2.2)
      (fun z t v c e => ?_) ⟨rfl, h.tabs⟩) fun r r' ⟨e, _, w, w'⟩ => .inr (.inr ⟨congrArg (·.1) e, ?_⟩)
  · obtain ⟨s, ⟨b, y⟩, t'⟩ := v; obtain ⟨rfl, e⟩ := e
    rcases z with z | z
    swap; · exact nomatch c
    rw [← PMF.map_id (ro laws _ t), single_left]
    exact coupled_map (e.left z) fun _ _ r => ⟨r.1, trivial, rfl, r.2.2⟩
  · obtain ⟨a', s', y', t''⟩ := r'
    subst w
    exact { h with head := congrArg (fun v => (u.1, u.2.1, v.2)) e, tabs := w' }
theorem turn_within (n x) (h : Near g a b) : Turn Q g (.inl (.within n x)) a b := by
  obtain ⟨⟨u, l⟩, t⟩ := a; obtain ⟨⟨_, l'⟩, s, ⟨b, y⟩, t'⟩ := b
  have ⟨e, e', which, flag, named, seats, idle, formed, tabs⟩ := h
  dsimp only at e e' which flag named seats idle formed tabs; subst e e'
  have look := lookup_map (·.getD (part y)) l' n
  have left : every (many Λ T N C loads F Q) N C (.inl (.within n x)) (u, l'.map fun z => (z.1, z.2.getD (part y))) = _ := within_eq ..
  unfold Turn
  rw [left]
  by_cases f : x.Fits n <;> rcases e : l'.lookup n with _ | _ | y' <;> simp only [watching, look, e, f, Option.map_some,
    Option.map_none, Option.getD_some, Option.getD_none, not_true, not_false_eq_true, if_true, if_false, Option.elim]
  rotate_left 3; iterate 4 exact Coupled.pure (.inr (.inr ⟨rfl, h⟩))
  all_goals
    have mem := lookup_mem e; have here : n ∈ l'.map (·.1) := List.mem_map_of_mem mem
    have run := Only.and (under_visit (T := T) (N := N) (C := C) (loads := loads) x _ f (seats _ (List.mem_map_of_mem mem))) (visit_moved x _ f)
    rw [sit_visit f, Functor.map_map]
  · have is := (which _ mem).1 rfl
    have right : lawWith (single T N C loads (lacking N C F)) (.ask (.inl (.inl (resent x))) fun r => .ret (some (reply x r), u, l')) (s, (b, y), t') =
        (lawWith (ro laws) (visit T N C loads x (part y)) t').map fun r =>
          ((some r.1.1, u, l'), s, (b, join r.1.2.1 (handOn (F := lacking N C F) r.1.2.2 y.1.2.2)), r.2) := by
      rw [← visit_recall f, lawWith_map, PMF.map_comp]
      exact (congrArg (PMF.map _) ((single_pass ..).trans (congrArg _
        ((congrArg (lawWith _ · _) (answer_visit (recall_fits f) (part y) y.1.2.2)).trans (lawWith_map ..))))).trans
        ((congrArg _ (PMF.map_comp ..)).trans (PMF.map_comp ..))
    refine coupled_of (lawWith_map ..) right <| coupled_map (run.run (Tabs.both is here) tabs) fun r r' ⟨q, ⟨⟨v, _⟩, m⟩, w⟩ => ?_
    dsimp only at m
    have names : ((l'.map fun z => (z.1, z.2.getD (part y))).map fun z => if z.1 = n then (n, r.1.2.1) else z).map (·.1) = l'.map (·.1) :=
      (names_map ..).trans (List.map_map ..)
    by_cases all : ∀ i ∈ honest N C, Gone (r.1.2.1.1.1 i)
    · refine .inl ⟨n, names.symm ▸ is, fun z hz c => ?_⟩
      obtain ⟨z', -, rfl⟩ := List.mem_map.1 hz
      split_ifs at c ⊢ with k
      exacts [all, (k c).elim]
    rcases st : r.1.2.2 with _ | z
    swap
    · refine .inr (.inl ⟨named (by rw [is]; nofun), q ▸ m.stores (by rw [st]; rfl), ?_⟩)
      show handOn (F := lacking N C F) r'.1.2.2 y.1.2.2
      rw [← q, st]
      push_neg at all
      obtain ⟨i, hi, no⟩ := all
      exact .inr ⟨i, hi, by_contra fun c => no (m.gone i (formed i (m.record z st ▸ c)))⟩
    have calm : ¬ Done r.1.2.1 := fun c => (m.only c).elim idle fun c => by rw [st] at c; cases c
    refine .inr (.inr ⟨congrArg (fun r => some r.1) q, ?_, ?_, which, fun c => (by cases is.symm.trans c), named, seated_map seats v, ?_, ?_, w⟩) <;>
      dsimp only [comp] <;> try rw [← q]
    · exact congrArg (u.1, ·) (if_neg fun c => calm c.2)
    · rw [List.map_map]; refine List.map_congr_left fun ⟨k, z⟩ c => ?_
      have := which _ c; dsimp only [comp] at this ⊢; rw [is] at this
      by_cases q : k = n
      · rw [if_pos q, this.2 (congrArg some q.symm), q]; rfl
      · rw [if_neg q]
        cases z; exacts [(q (Option.some.inj (this.1 rfl)).symm).elim, rfl]
    · exact calm
    · exact fun i c => (m.formed i c).elim (fun c => m.gone i (formed i c)) id
  · have ne : (l'.map (·.1))[g]? ≠ some n := fun c => by simpa using (which _ mem).2 c
    rw [via_map, Functor.map_map]
    refine coupled_of (lawWith_map ..) ((lawWith_map ..).trans (congrArg _ (lawWith_via ..))) <|
      coupled_map (run.run (tabs_apart ne here (b, y)) ⟨rfl, tabs⟩) fun r r' ⟨q, v, w, w'⟩ =>
        .inr (.inr ⟨congrArg (fun r => some r.1) q, ?_, ?_, ?_, ?_, ?_, seated_map seats v.1.1, ?_, ?_, ?_⟩) <;> dsimp only
    · rw [q]
    · rw [List.map_map, List.map_map, w, q]; refine List.map_congr_left fun z _ => ?_
      dsimp only [comp]; split_ifs <;> rfl
    · rw [names_map]; simp only [List.forall_mem_map]; intro z c; split_ifs; exacts [by simpa using ne, which z c]
    · rwa [names_map, w]
    · rwa [names_map, w]
    · rwa [w]
    · rwa [w]
    · rwa [names_map]
theorem turn_enter (σ) (h : Near g a b) : Turn Q g (.inr σ) a b := by
  obtain ⟨⟨⟨m, o⟩, l⟩, t⟩ := a; obtain ⟨⟨_, l'⟩, s, ⟨b, y⟩, t'⟩ := b
  have ⟨e, e', which, flag, named, seats, idle, formed, tabs⟩ := h
  dsimp only at e e' which flag named seats idle formed tabs; subst e e'
  let entered (d : Whole.Drawn) := (Sitting.first Λ).enter (handed N C σ d.whole)
  have same : ((l'.map fun z => (z.1, z.2.getD (part y))).length < Q ∧ (l'.map fun z => (z.1, z.2.getD (part y))).lookup m = none) ↔
      (l'.length < Q ∧ l'.lookup m = none) := by rw [lookup_map (·.getD (part y)) l' m, List.length_map, Option.map_eq_none_iff]
  by_cases c : l'.length < Q ∧ l'.lookup m = none
  swap
  · simp only [Turn, every, watching, if_neg (mt same.1 c), if_pos c]
    exact coupled_of (PMF.bind_const ..) rfl (Coupled.pure (.inr (.inr ⟨rfl, h⟩)))
  have new := lookup_none c.2
  have seats' (d) : ∀ z ∈ (l'.map fun z => (z.1, z.2.getD (part y))) ++ [(m, entered d)], Seated z.1 z.2 :=
    List.forall_mem_append.2 ⟨seats, List.forall_mem_singleton.2 fun _ => ⟨fun l : 23 ≤ 22 => absurd l (by decide), fun l : 24 ≤ 22 => absurd l (by decide)⟩⟩
  simp only [Turn, every, watching, if_pos (same.2 c), if_neg (not_not_intro c)]
  split_ifs with e
  · have no : (l'.map (·.1))[g]? = none := by simp [e]
    have is : ((l' ++ [(m, none)]).map Prod.fst)[g]? = some m := by simp [← e]
    obtain ⟨rfl, first⟩ := flag no; rw [no] at which tabs
    refine coupled_of (q := Whole.Drawn.law.map fun d => (((), (m, o), _ ++ [(m, entered d)]), t)) rfl
      ((congrArg (PMF.map _) (single_enter _ _ _ _ first)).trans (PMF.map_comp ..)) <| coupled_map (Coupled.refl _) fun d _ u => u ▸
      .inr (.inr ⟨rfl, rfl, ?_, ?_, fun c => (by cases is.symm.trans c), fun _ => rfl, seats' d, fun ⟨_, c⟩ => absurd c (show 22 ≠ 32 by decide),
        fun _ c => (c rfl).elim, ?_⟩) <;> dsimp only [comp]
    · rw [List.map_append]; refine congrArg (· ++ _) (List.map_congr_left fun ⟨k, z⟩ u => ?_)
      cases z; exacts [(nomatch (which _ u).1 rfl), rfl]
    · rw [is]; refine List.forall_mem_append.2 ⟨fun z u => iff_of_false (by simpa using (which z u).1) fun v => ?_, by simp⟩
      exact new (Option.some.inj v ▸ List.mem_map_of_mem u)
    · rw [is]
      refine ⟨tabs.pub, fun z u => ?_, fun z _ => tabs.own z nofun, fun z u => tabs.new z fun v => u (by simp [v])⟩
      have := tabs.new z (Option.some.inj u ▸ new); rw [tabs.own z nofun, this.1, this.2]
  · have keep (z) : ((l' ++ [(m, z)]).map Prod.fst)[g]? = (l'.map (·.1))[g]? := by
      rw [List.map_append]; rcases Nat.lt_or_gt_of_ne e with u | u
      · rw [List.getElem?_eq_none (by simpa using u), List.getElem?_eq_none (by simpa using u.le)]
      · exact List.getElem?_append_left (by simpa using u)
    refine coupled_of (q := Whole.Drawn.law.map fun d => (((), (m, o), _ ++ [(m, entered d)]), t)) rfl
      (q' := Whole.Drawn.law.map fun d => (((), (m, o), l' ++ [(m, some (entered d))]), s, (b, y), t')) rfl <|
      coupled_map (Coupled.refl _) fun d _ u => u ▸ .inr (.inr ⟨rfl, rfl, by simp, ?_, fun c => flag (keep _ ▸ c), fun c => named (keep _ ▸ c),
        seats' d, idle, formed, ?_⟩) <;> dsimp only <;> rw [keep]
    · exact List.forall_mem_append.2 ⟨which, List.forall_mem_singleton.2 (iff_of_false nofun fun v => new (List.mem_of_getElem? v))⟩
    · exact { tabs with new := fun z u => tabs.new z fun v => u (by simp [v]) }
end Graupel.Keygen.Links.Joins.Many
