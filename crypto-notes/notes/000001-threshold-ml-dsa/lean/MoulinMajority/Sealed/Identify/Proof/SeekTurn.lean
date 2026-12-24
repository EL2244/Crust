import MoulinMajority.Sealed.Identify.Proof.SeekPlan
import MoulinMajority.Sealed.Proof.SealsBase
import MoulinMajority.Sealed.Proof.NodesLog
/-! # One tag of each sum follows from a uniform sum -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Seek
open Classical Finset Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open Common hiding put put_self
open MoulinMajority.Sessions (pairOf)
open MoulinMajority.Sealed.Seal (Sim xor_back)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α : Type}

abbrev Tb (G : Setup) := Tab (Below G)
abbrev Agreed (G : Setup) := Dig → Option (Label × Finset (Party G))
def isMark : Cell G ⊕ Ora → Bool | .inl (.mark ..) => true | _ => false
/-- The tag from a for b, if the table holds it. -/
def heldIn (K : Keys G) (T : Tb G) (l : Label) (a b : Party G) (v : Dig) : Option Mark :=
  if a ∈ G.corrupt ∨ b ∈ G.corrupt then T (.inl (.base (.keyed (K.1 (pairOf a b)) (.mark l a b v)))) else T (.inl (.mark l a b v))
def Turned (ag : Agreed G) (l : Label) (j i : Party G) (v : Dig) : Prop := ∃ S, ag v = some (l, S) ∧ i ∉ G.corrupt ∧ pivot S i = some j
structure Rel (K : Keys G) (ag : Agreed G) (T T' : Tb G) : Prop where
  plain : ∀ z, isMark z = false → T z = T' z
  marks : ∀ l j i v, j ≠ i → ¬ Turned ag l j i v → T (.inl (.mark l j i v)) = T' (.inl (.mark l j i v))
  unread : ∀ l j i v, ag v = none → T (.inl (.mark l j i v)) = none ∧ T' (.inl (.mark l i i v)) = none
  turned : ∀ l j i v S, ag v = some (l, S) → i ∉ G.corrupt → pivot S i = some j →
    T (.inl (.mark l j i v)) = none ∧ T' (.inl (.mark l i i v)) = none ∨ ∃ (u : Mark) (f : Party G → Mark), T' (.inl (.mark l i i v)) = some u ∧
      (∀ k ∈ (others S i).erase j, heldIn K T' l k i v = some (f k)) ∧ T (.inl (.mark l j i v)) = some (total (u :: ((others S i).erase j).map f))
variable {K : Keys G} {ag : Agreed G} {T T' : Tb G}
def Grows' (T U : Tb G) : Prop := ∀ z y, T z = some y → U z = some y
theorem put_at (T : Tb G) (z y) : put T z y z = some y := put_self ..
theorem put_off (T : Tb G) {z z'} (y) (h : z' ≠ z) : put T z y z' = T z' := put_ne T y h
theorem grows_put {z} (y) (h : T z = none) : Grows' T (put T z y) := fun z' y' e => by
  by_cases c : z' = z
  · subst c; rw [h] at e; cases e
  · rw [put_off _ _ c]; exact e
theorem Grows'.held (h : Grows' T T') {l a b v y} (e : heldIn K T l a b v = some y) : heldIn K T' l a b v = some y := by
  unfold heldIn at e ⊢; split_ifs at e ⊢ <;> exact h _ _ e
theorem pivot_spec {S : Finset (Party G)} {i j} (h : pivot S i = some j) : j ≠ i ∧ j ∉ G.corrupt :=
  ⟨(mem_erase.1 ((mem_sort _).1 (List.mem_of_find?_eq_some h))).1, by simpa using List.find?_some h⟩
/-- A cell that both sides read alike. -/
def Even (ag : Agreed G) : Cell G ⊕ Ora → Prop | .inl (.mark l j i v) => j ≠ i ∧ ¬ Turned ag l j i v ∧ ag v ≠ none | _ => True
theorem Rel.same (r : Rel K ag T T') {z} (h : Even ag z) : T z = T' z := by
  by_cases m : isMark z = false
  · exact r.plain z m
  rcases z with (_ | _ | ⟨l, j, i, v⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | exact (m rfl).elim | exact r.marks _ _ _ _ h.1 h.2.1
theorem Rel.set (r : Rel K ag T T') {z} (h : Even ag z) (e : T z = none) (y) : Rel K ag (put T z y) (put T' z y) := by
  have e' : T' z = none := r.same h ▸ e
  have both (z') (u : T z' = T' z') : put T z y z' = put T' z y z' := by
    by_cases c : z' = z
    · subst c; rw [put_at, put_at]
    · rw [put_off _ _ c, put_off _ _ c, u]
  have self (l i v) : (Sum.inl (.mark l i i v) : Cell G ⊕ Ora) ≠ z := fun c => by subst c; exact h.1 rfl
  refine ⟨fun z' m => both z' (r.plain z' m), fun l j i v a b => both _ (r.marks l j i v a b), fun l j i v a => ?_, fun l j i v S a b c => ?_⟩
  · rw [put_off _ _ (self _ _ _), put_off _ _ fun c => by subst c; exact h.2.2 a]; exact r.unread l j i v a
  · rw [put_off _ _ (self _ _ _), put_off _ _ fun u => by subst u; exact h.2.1 ⟨S, a, b, c⟩]
    exact (r.turned l j i v S a b c).imp_right fun ⟨u, f, p, q, w⟩ => ⟨u, f, p, fun k m => (grows_put y e').held (q k m), w⟩
theorem Rel.agree (r : Rel K ag T T') {v} (h : ag v = none) (l S) : Rel K (update ag v (some (l, S))) T T' := by
  have old {v'} (c : v' ≠ v) : update ag v (some (l, S)) v' = ag v' := update_of_ne c ..
  refine ⟨r.plain, fun l' j i v' a b => r.marks l' j i v' a fun ⟨S', p, q⟩ => b ⟨S', ?_, q⟩, fun l' j i v' a => ?_, fun l' j i v' S' a b c => ?_⟩
  · rw [old fun c => by subst c; rw [h] at p; cases p]; exact p
  · by_cases c : v' = v
    · subst c; rw [update_self] at a; cases a
    · exact r.unread l' j i v' (old c ▸ a)
  · by_cases u : v' = v
    · subst u; exact .inl (r.unread l' j i v' h)
    · exact r.turned l' j i v' S' (old u ▸ a) b c

abbrev Sm {β β' : Type} (p : Low G β) (T : Tb G) (p' : Low G β') (T' : Tb G) (P : β → Tb G → β' → Tb G → Prop) := Sim (belowLaw G) (belowLaw G) p T p' T' P
theorem read_both (r : Rel K ag T T') {z} (h : Even ag z) {β β'} {k : Below G z → Low G β} {k' : Below G z → Low G β'} {P}
    (u : ∀ y T T', Rel K ag T T' → Sm (k y) T (k' y) T' P) : Sm (.ask z k) T (.ask z k') T' P := by
  rcases e : T z with _ | y
  · exact Sim.ask id (PMF.map_id _) (by rw [Option.map_id]; exact r.same h) fun y => u y _ _ (r.set h e y)
  · exact .knownL e (.knownR (r.same h ▸ e) (u y _ _ r))
theorem read_right (r : Rel K ag T T') {z} (h : Even ag z) :
    Sm (pure ()) T (.ask z .ret) T' fun _ U y U' => Rel K ag U U' ∧ Grows' T' U' ∧ U' z = some y := by
  rcases e : T z with _ | y
  · exact Sim.askR id (PMF.map_id _) (by rw [Option.map_id]; exact (r.same h).symm) fun y =>
      .pure ⟨r.set h e y, grows_put y (r.same h ▸ e), put_at ..⟩
  · exact .knownR (r.same h ▸ e) (.pure ⟨r, fun _ _ u => u, r.same h ▸ e⟩)
/-- Code that reads no tag of an honest pair. -/
theorem plain_sim {p : Low G α} (h : Law.Calls isMark p 0) (r : Rel K ag T T') : Sm p T p T' fun a U a' U' => a = a' ∧ Rel K ag U U' := by
  induction p generalizing T T' with
  | ret a => exact .pure ⟨rfl, r⟩
  | draw q k ih =>
    exact fun W W' w => (lazy_drawn q _ T).trans_le (le_of_le_of_eq (avg_le_avg fun b m => ih b (h b m) r W W' w) (lazy_drawn q _ T').symm)
  | ask z k ih =>
    have m : isMark z = false := by simpa using h.1
    refine read_both r ?_ fun y _ _ r => ih y (by simpa [m] using h.2 y) r
    rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> trivial
variable {s s' : Mid G}
theorem mark_right (r : Rel s.keys ag T T') {l k i v} (h : Even ag (.inl (.mark l k i v))) :
    Sm (pure ()) T (s.mark l k i v) T' fun _ U y U' => Rel s.keys ag U U' ∧ Grows' T' U' ∧ heldIn s.keys U' l k i v = some y := by
  unfold Mid.mark heldIn; split_ifs
  · exact read_right r (z := .inl (.base _)) trivial
  · exact read_right r h
theorem sum_law (rest : List Mark) : (unif Mark).map (fun u => total (u :: rest)) = unif Mark :=
  unif_map_equiv (Involutive.toPerm (fun u : Mark => total (u :: rest)) fun _ => funext fun _ => xor_back ..)
theorem tag_sim (e : s'.keys = s.keys) (r : Rel s.keys ag T T') {l S j i v} (a : ag v = some (l, S)) (ne : j ≠ i) :
    Sm (s.mark l j i v) T (tag s' S l j i v) T' fun y U y' U' => y = y' ∧ Rel s.keys ag U U' := by
  have mk (k) : s'.mark l k i v = s.mark l k i v := by unfold Mid.mark; rw [e]
  have even {k} (c : k ≠ i) (d : ¬ (i ∉ G.corrupt ∧ pivot S i = some k)) : Even ag (.inl (.mark l k i v)) :=
    ⟨c, fun ⟨S', p, q⟩ => by rw [a] at p; cases p; exact d q, by rw [a]; nofun⟩
  unfold tag; simp only [mk]; split_ifs with c
  swap
  · unfold Mid.mark; split_ifs
    exacts [read_both r (z := .inl (.base _)) trivial fun _ _ _ r => .pure ⟨rfl, r⟩, read_both r (even ne c) fun _ _ _ r => .pure ⟨rfl, r⟩]
  have nd : (others S i).Nodup := sort_nodup _ _
  refine Sim.right (Sim.mapR (fun pre u U U' => Rel s.keys ag U U' ∧ List.Forall₂ (fun k y => heldIn s.keys U' l k i v = some y) pre u) _ ⟨r, .nil⟩
    fun k m pre u U U' x => (mark_right x.1 (even (mem_erase.1 ((mem_sort _).1 (List.mem_of_mem_erase m))).1 fun w => ?_)).mono fun _ _ _ _ y =>
      ⟨y.1, List.rel_append (x.2.imp fun _ _ q => y.2.1.held q) (.cons y.2.2 .nil)⟩) fun U rest U' x => ?_
  · rw [c.2] at w; cases w.2; exact (nd.mem_erase_iff.1 m).1 rfl
  obtain ⟨r, known⟩ := x
  rw [Mid.mark, if_neg (not_or.2 ⟨(pivot_spec c.2).2, c.1⟩)]
  rcases r.turned l j i v S a c.1 c.2 with ⟨p, q⟩ | ⟨u, f, p, q, w⟩
  · refine Sim.ask' (ν := belowLaw G) (ν' := belowLaw G) (z := Sum.inl (.mark l j i v)) (z' := Sum.inl (.mark l i i v)) (fun u => total (u :: rest)) (sum_law rest) (by rw [p, q]; rfl) fun u => .pure ⟨rfl, ?_⟩
    have off {l' j' i' v'} (h : (l', i', v') ≠ (l, i, v) ∨ j' ≠ j) : (Sum.inl (.mark l' j' i' v') : Cell G ⊕ Ora) ≠ .inl (.mark l j i v) := fun c => by
      cases c; simp at h
    have off' {l' j' i' v'} (h : (l', i', v') ≠ (l, i, v) ∨ j' ≠ i') : (Sum.inl (.mark l' j' i' v') : Cell G ⊕ Ora) ≠ .inl (.mark l i i v) := fun c => by
      cases c; simp at h
    refine ⟨fun z m => ?_, fun l' j' i' v' x y => ?_, fun l' j' i' v' x => ?_, fun l' j' i' v' S' x y z => ?_⟩
    · have n (a b) : z ≠ .inl (.mark l a b v) := fun c => by subst c; cases m
      rw [put_off _ _ (n _ _), put_off _ _ (n _ _)]; exact r.plain z m
    · rw [put_off _ _ (off' (.inr x)), put_off _ _ fun w => by cases w; exact y ⟨S, a, c⟩]; exact r.marks _ _ _ _ x y
    · have : (l', i', v') ≠ (l, i, v) := fun w => by cases w; rw [a] at x; cases x
      rw [put_off _ _ (off (.inl this)), put_off _ _ (off' (.inl this))]; exact r.unread _ _ _ _ x
    · by_cases w : (l', i', v') = (l, i, v)
      · cases w; rw [a] at x; cases x; rw [c.2] at z; cases z
        obtain ⟨f, hf, e⟩ : ∃ f : Party G → Mark, (∀ k ∈ (others S i).erase j, heldIn s.keys U' l k i v = some (f k)) ∧ rest = ((others S i).erase j).map f := by
          refine ⟨fun k => (heldIn s.keys U' l k i v).getD 0, ?_, ?_⟩ <;> generalize (others S i).erase j = L at known <;> induction known with
          | nil => simp
          | cons h _ ih => simp [h]; try exact ih
        exact .inr ⟨u, f, put_at .., fun k m => (grows_put u q).held (hf k m), e ▸ put_at ..⟩
      · rw [put_off _ _ (off (.inl w)), put_off _ _ (off' (.inl w))]
        exact (r.turned _ _ _ _ _ x y z).imp_right fun ⟨u', f, p', q', w'⟩ => ⟨u', f, p', fun k m => (grows_put u q).held (q' k m), w'⟩
  · have : rest = ((others S i).erase j).map f := by
      generalize (others S i).erase j = L at known q
      induction known with
      | nil => rfl
      | cons h _ ih => rw [List.map_cons, ← ih fun k m => q k (.tail _ m), Option.some.inj (h.symm.trans (q _ (.head _)))]
    exact .knownL w (.knownR p (.pure ⟨by rw [this], r⟩))
theorem same_mapM {A β : Type} {f f' : A → Low G β} (l : List A) (r : Rel K ag T T')
    (h : ∀ j ∈ l, ∀ U U', Rel K ag U U' → Sm (f j) U (f' j) U' fun y U y' U' => y = y' ∧ Rel K ag U U') :
    Sm (l.mapM f) T (l.mapM f') T' fun y U y' U' => y = y' ∧ Rel K ag U U' :=
  Sim.mapM (fun _ u U u' U' => u = u' ∧ Rel K ag U U') l [] [] T [] T' ⟨rfl, r⟩ fun j m _ _ U _ U' x =>
    (h j m U U' x.2).mono fun _ _ _ _ y => ⟨by rw [x.1, y.1], y.2⟩

theorem one' {β γ γ' : Type} {p : Low G β} (h : Law.Calls isMark p 0) (r : Rel K ag T T') {f : β → γ} {f' : β → γ'} {P}
    (u : ∀ b U U', Rel K ag U U' → P (f b) U (f' b) U') : Sm (p >>= fun b => pure (f b)) T (p >>= fun b => pure (f' b)) T' P :=
  (plain_sim h r).bind fun _ _ _ _ y => .pure (y.1 ▸ u _ _ _ y.2)
theorem calls_none {Q : Type} {R : Q → Type} (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
/-- The states, with the label and set that were agreed on each hash. -/
structure Match (s : Mid G) (T : Tb G) (s' : Mid G) (T' : Tb G) : Prop where
  (keys : s'.keys = s.keys) (made : s'.made = s.made) (seen : s'.seen = s.seen) (formed : s'.formed = s.formed) (held : s.held = [])
  tabs : ∃ ag : Agreed G, Rel s.keys ag T T' ∧ (∀ y ∈ s.formed, ag y.1.2.1 = some (y.1.1, y.2)) ∧ ∀ v, ag v ≠ none → ∃ y ∈ s.formed, y.1.2.1 = v
theorem not_mark {c : Cell G} (h : isMark (.inl c) = false) : Law.Calls isMark (look c) 0 := ⟨by simp [h], fun _ => trivial⟩
theorem not_marks {A β : Type} {f : A → Low G β} (h : ∀ a, Law.Calls isMark (f a) 0) (l : List A) : Law.Calls isMark (l.mapM f) 0 := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact calls_add (m := 0) (h a) fun _ => calls_add (m := 0) ih fun _ => trivial
theorem lookup_in {k S} (h : s.formed.lookup k = some S) : (k, S) ∈ s.formed := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
  rw [e]; simp
theorem step_sim (x : Svc G) (m : Match s T s' T') : Sm (mid true false x s) T (pivoted x s') T' fun r U r' U' => r.1 = r'.1 ∧ Match r.2 U r'.2 U' := by
  obtain ⟨ek, em, es, ef, eh, ag, r, a₁, a₂⟩ := m
  have keep {U U'} (r : Rel s.keys ag U U') : Match s U s' U' := ⟨ek, em, es, ef, eh, ag, r, a₁, a₂⟩
  have one {β γ} {p : Low G β} (h : Law.Calls isMark p 0) {f f' : β → γ × Mid G} (u : ∀ b U U', Rel s.keys ag U U' → (f b).1 = (f' b).1 ∧ Match (f b).2 U (f' b).2 U') :
      Sm (f <$> p) T (f' <$> p) T' fun r U r' U' => r.1 = r'.1 ∧ Match r.2 U r'.2 U' :=
    Sim.map ((plain_sim h r).mono fun _ _ _ _ y => y.1 ▸ u _ _ _ y.2)
  have echo (a b v e) : s'.echo a b v e = s.echo a b v e ∧ Law.Calls isMark (s.echo a b v e) 0 := by
    unfold Mid.echo; rw [ek]; exact ⟨rfl, by split_ifs <;> exact not_mark rfl⟩
  cases x with
  | ora z | side z => exact read_both r (z := .inr z) trivial fun _ _ _ r => .pure ⟨rfl, keep r⟩
  | ask x => show Sm (_ <$> _) _ (_ <$> _) _ _; rw [ask_plain, ask_plain]; exact one (not_mark rfl) fun _ _ _ r => ⟨rfl, keep r⟩
  | key p | hedge p => exact .pure ⟨by show ite _ _ _ = ite _ _ _; rw [ek], keep r⟩
  | want i x =>
    cases x with
    | ora z => exact read_both r (z := .inr z) trivial fun _ _ _ r => .pure ⟨rfl, keep r⟩
    | hash | nonce => exact one (not_mark rfl) fun _ _ _ r => ⟨rfl, ek, em, congrArg (List.cons _) es, ef, eh, ag, r, a₁, a₂⟩
    | pub x => show Sm (_ <$> _) _ (_ <$> _) _ _; rw [ask_plain, ask_plain]; exact one (not_mark rfl) fun _ _ _ r => ⟨rfl, keep r⟩
    | seeds => exact one (not_mark rfl) fun _ _ _ r => ⟨rfl, keep r⟩
    | runKey =>
      show Sm (_ <$> _) _ (_ <$> _) _ _; rw [ek]
      exact one (by split_ifs <;> exact not_mark rfl) fun _ _ _ r => ⟨rfl, keep r⟩
    | tag =>
      show Sm (_ <$> _) _ (_ <$> _) _ _; rw [(echo ..).1]
      exact one (echo ..).2 fun _ _ _ r => ⟨rfl, ek, congrArg (List.cons _) em, es, ef, eh, ag, r, a₁, a₂⟩
    | check =>
      show Sm (ite _ _ _) _ (ite _ _ _) _ _; rw [em, (echo ..).1]; split_ifs
      exacts [one (echo ..).2 fun _ _ _ r => ⟨rfl, keep r⟩, .pure ⟨rfl, keep r⟩]
    | due v S y =>
      simp only [mid, Mid.want, pivoted, ef, true_and, Bool.false_eq_true, false_and, or_false]
      split_ifs with c
      · exact .pure ⟨rfl, keep r⟩
      exact Sim.map ((same_mapM _ r fun j m _ _ r => tag_sim ek r (a₁ _ (lookup_in (not_not.1 c))) (mem_erase.1 ((mem_sort _).1 m)).1).mono
        fun _ _ _ _ y => ⟨by rw [y.1], keep y.2⟩)
    | expects v j y =>
      simp only [mid, Mid.want, pivoted, ef, true_and, Bool.false_eq_true, false_and, or_false]
      generalize e : s.formed.lookup (.view, v, i) = o
      rcases o with _ | S
      · rw [if_pos (by simp)]; exact .pure ⟨rfl, keep r⟩
      dsimp only
      by_cases c : j ∈ S.erase i
      · rw [if_neg (not_not.2 ⟨S, rfl, c⟩), if_pos c]
        exact Sim.map ((tag_sim ek r (a₁ _ (lookup_in e)) (mem_erase.1 c).1).mono fun _ _ _ _ y => ⟨by rw [y.1], keep y.2⟩)
      · rw [if_pos fun ⟨_, p, q⟩ => by cases p; exact c q, if_neg c]; exact .pure ⟨rfl, keep r⟩
    | close l v S last b =>
      have ga : s'.Gave l v i ↔ s.Gave l v i := by unfold Mid.Gave; rw [ef]
      have ags : s'.Agrees l v S ↔ s.Agrees l v S := by unfold Mid.Agrees; rw [ef]
      simp only [mid, Mid.want, pivoted, true_and, ags, ga]
      by_cases c : s.Agrees l v S
      swap; · rw [if_pos c, if_pos c]; exact .pure ⟨rfl, keep r⟩
      rw [if_neg (not_not.2 c), if_neg (not_not.2 c)]
      obtain ⟨ag', r', a, b₁, b₂⟩ : ∃ ag' : Agreed G, Rel s.keys ag' T T' ∧ ag' v = some (l, S) ∧ (∀ y ∈ s.formed, ag' y.1.2.1 = some (y.1.1, y.2)) ∧
          ∀ v', ag' v' ≠ none → v' = v ∨ ∃ y ∈ s.formed, y.1.2.1 = v' := by
        by_cases u : ag v = none
        · refine ⟨_, r.agree u l S, update_self .., fun y m => ?_, fun v' w => or_iff_not_imp_left.2 fun e => a₂ v' (by rwa [update_of_ne e] at w)⟩
          rw [update_of_ne fun e => by have := a₁ y m; rw [e, u] at this; cases this]; exact a₁ y m
        · obtain ⟨y, m, e⟩ := a₂ v u
          exact ⟨ag, r, by rw [← e, a₁ y m, (c y m e).1, (c y m e).2], a₁, fun v' w => .inr (a₂ v' w)⟩
      unfold Mid.close
      refine (same_mapM _ r' fun j m _ _ r => tag_sim ek r a (mem_erase.1 ((mem_sort _).1 m)).1.symm).bind fun give _ _ _ ⟨e, r'⟩ => ?_
      subst e
      refine (same_mapM _ r' fun j m _ _ r => tag_sim ek r a (mem_erase.1 ((mem_sort _).1 m)).1).bind fun due U _ U' ⟨e, r'⟩ => ?_
      subst e
      have tail {t t' : Mid G} (h : t.held = []) (u : ∀ U U', Rel s.keys ag' U U' → Match t U t' U') :
          Sm (do
            let hashes ← if last then ((others S i).zip due).mapM fun y => look (.base (.markHash v y.1 i y.2)) else pure []
            let pad ← (t.held.lookup (l, v, i)).elim (look (.base (.cover l (total due) v i))) (pure ·.2)
            pure ((give, hashes, under pad (List.replicate 48 0 ++ b)), t)) U (do
            let hashes ← if last then ((others S i).zip due).mapM fun y => look (.base (.markHash v y.1 i y.2)) else pure []
            let pad ← look (.base (.cover l (total due) v i))
            pure ((give, hashes, under pad (List.replicate 48 0 ++ b)), t')) U' fun r U r' U' => r.1 = r'.1 ∧ Match r.2 U r'.2 U' := by
        rw [h]
        have fin (hs : List Dig) {U U'} (r : Rel s.keys ag' U U') := one' (not_mark (c := .base (.cover l (total due) v i)) rfl) r
          (f := fun pad => ((give, hs, under pad (List.replicate 48 0 ++ b)), t)) (f' := fun pad => ((give, hs, under pad (List.replicate 48 0 ++ b)), t'))
          (P := fun r U r' U' => r.1 = r'.1 ∧ Match r.2 U r'.2 U') fun _ U U' r => ⟨rfl, u U U' r⟩
        cases last
        · exact fin [] r'
        · refine (plain_sim (α := List Dig) (not_marks (fun y : Party G × Mark => not_mark (c := .base (.markHash v y.1 i y.2)) rfl) _) r').bind fun hs _ _ _ ⟨e, r⟩ => ?_
          subst e; exact fin hs r
      by_cases g : s.Gave l v i
      · simp only [g, if_true, pure_bind, Bool.false_eq_true, false_and, if_false]
        refine tail eh fun U U' r => ⟨ek, em, es, ef, eh, ag', r, b₁, fun v' w => (b₂ v' w).elim (fun e => ?_) id⟩
        obtain ⟨S', q⟩ := Option.isSome_iff_exists.1 g
        exact ⟨_, lookup_in q, e.symm⟩
      · simp only [g, if_false, pure_bind, Bool.false_eq_true, false_and]
        refine tail (t := { s with formed := _, fresh := _, held := [] ++ s.held }) eh fun U U' r => ⟨ek, em, es, congrArg (List.cons _) ef, eh, ag', r, fun y m => ?_, fun v' w => ?_⟩
        · exact (List.mem_cons.1 m).elim (fun e => e ▸ a) (b₁ y)
        · exact (b₂ v' w).elim (fun e => ⟨_, .head _, e.symm⟩) fun ⟨y, m, e⟩ => ⟨y, .tail _ m, e⟩
theorem turns : Turns := fun G B _ => by
  rw [guarded, staged, turned, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (lazy_drawn _ _ _).trans_le (le_of_le_of_eq (avg_le_avg fun K _ => ?_) (lazy_drawn _ _ _).symm)
  refine Sim.serve (fun _ => false) (fun _ => false) (fun _ => Match) (fun _ x _ _ _ _ _ m => step_sim x m) (B ()) 0 { keys := K } (fun _ => none)
    { keys := K } (fun _ => none) (calls_none _) (calls_none _) ⟨rfl, rfl, rfl, rfl, rfl, fun _ => none,
      ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩, nofun⟩, nofun, fun _ h => (h rfl).elim⟩ _ _ fun a _ a' _ ⟨e, _, m⟩ => ?_
  have : a.2.Apart ↔ a'.2.Apart := by unfold Mid.Apart; rw [m.seen]
  simp only [e, this, true_imp_iff]
  exact le_of_eq (by rw [lazy_pure, lazy_pure])
end MoulinMajority.Sealed.Identify.Seek
