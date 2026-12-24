import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SealsBox
/-! # Tags that nobody has read may be drawn at the first close -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions (put_same puts puts_off puts_at fill_all)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α β : Type}

theorem Sim.askRx {Z Z' α' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {T T' P} {p : Prog Z V α}
    {z z'} (c : V' z' → V z) (law : (ν' z').map c = ν z) (same : (T' z').map c = T z) {k' : V' z' → Prog Z' V' α'}
    (h : ∀ v, Common.Ext T (put T z (c v)) → Sim ν ν' p (put T z (c v)) (k' v) (put T' z' v) P) : Sim ν ν' p T (.ask z' k') T' P := by
  rcases u : T' z' with _ | v
  · rw [u] at same
    refine Sim.askR c law (by rw [u]; exact same) fun v => h v fun y w e => ?_
    rw [put_ne _ _ fun x => by subst x; rw [← same] at e; cases e]; exact e
  · rw [u] at same
    have := h v (by rewrite [put_same same.symm]; exact fun _ _ e => e)
    rw [put_same u, put_same same.symm] at this
    exact .knownR u this
/-- The tables agree, drawn tags stand in the left one, and this holds tags at the places ok alone. -/
structure Twin (ok : Label → Party G → Party G → Dig → Prop) (d : Picks G) (T : Tab (Below G)) (T' : Tab (Joint G)) : Prop where
  plain : ∀ z, Plain z → T z = T' (.inl z)
  mark : ∀ l j i v, T (.inl (.mark l j i v)) = (d (l, j, i, v)).or (T' (.inl (.inl (.mark l j i v))))
  cover : ∀ l y v i, T (.inl (.base (.cover l y v i))) = T' (.inr (.cover l y v i))
  hash : ∀ v j i y, T (.inl (.base (.markHash v j i y))) = (T' (.inr (.hash v j i y))).map head
  unread : ∀ l j i v, T (.inl (.mark l j i v)) ≠ none → ok l j i v
variable {ok ok' : Label → Party G → Party G → Dig → Prop} {d : Picks G} {T : Tab (Below G)} {T' : Tab (Joint G)} {s : Mid G}
theorem Twin.mono (h : Twin ok d T T') (u : ∀ l j i v, ok l j i v → ok' l j i v) : Twin ok' d T T' :=
  { h with unread := fun l j i v e => u _ _ _ _ (h.unread l j i v e) }
theorem Twin.put_plain (h : Twin ok d T T') {z} (y) (p : Plain z) : Twin ok d (put T z y) (put T' (.inl z) y) := by
  refine ⟨fun z' p' => ?_, fun l j i v => ?_, fun l y v i => ?_, fun v j i y => ?_, fun l j i v => ?_⟩
  · by_cases c : z' = z
    · cases c; rw [put_self, put_self]
    · rw [put_ne _ _ c, put_ne _ _ fun e => c (Sum.inl.inj e)]; exact h.plain z' p'
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ fun e => by cases e; exact p]; exact h.mark ..
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ (by nofun)]; exact h.cover ..
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ (by nofun)]; exact h.hash ..
  · rw [put_ne _ _ (by rintro rfl; exact p)]; exact h.unread _ _ _ _
theorem Twin.put_mark (h : Twin ok d T T') {l j i v} (y : Mark) (e : d (l, j, i, v) = none) (o : ok l j i v) :
    Twin ok d (put T (.inl (.mark l j i v)) y) (put T' (.inl (.inl (.mark l j i v))) y) := by
  refine ⟨fun z p => ?_, fun l' j' i' v' => ?_, fun l y v i => ?_, fun v j i y => ?_, fun l' j' i' v' => ?_⟩
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ fun e => by cases e; exact p]; exact h.plain z p
  · by_cases c : (l', j', i', v') = (l, j, i, v)
    · cases c; rw [put_self, put_self, e]; rfl
    · rw [put_ne _ _ fun e => c (by cases e; rfl), put_ne _ _ fun e => c (by cases e; rfl)]; exact h.mark ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.cover ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.hash ..
  · by_cases c : (l', j', i', v') = (l, j, i, v)
    · cases c; exact fun _ => o
    · rw [put_ne _ _ fun e => c (by cases e; rfl)]; exact h.unread _ _ _ _
theorem Twin.put_cover (h : Twin ok d T T') {l y v i} (w : Stream) :
    Twin ok d (put T (.inl (.base (.cover l y v i))) w) (put T' (.inr (.cover l y v i)) w) := by
  refine ⟨fun z p => ?_, fun l j i v => ?_, fun l' y' v' i' => ?_, fun v j i y => ?_, fun l j i v => ?_⟩
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ (by nofun)]; exact h.plain z p
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.mark ..
  · by_cases c : (l', y', v', i') = (l, y, v, i)
    · cases c; rw [put_self, put_self]
    · rw [put_ne _ _ fun e => c (by cases e; rfl), put_ne _ _ fun e => c (by cases e; rfl)]; exact h.cover ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.hash ..
  · rw [put_ne _ _ (by nofun)]; exact h.unread _ _ _ _
theorem Twin.put_hash (h : Twin ok d T T') {v j i y} (w : Stream) :
    Twin ok d (put T (.inl (.base (.markHash v j i y))) (head w)) (put T' (.inr (.hash v j i y)) w) := by
  refine ⟨fun z p => ?_, fun l j i v => ?_, fun l y v i => ?_, fun v' j' i' y' => ?_, fun l j i v => ?_⟩
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ (by nofun)]; exact h.plain z p
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.mark ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.cover ..
  · by_cases c : (v', j', i', y') = (v, j, i, y)
    · cases c; rw [put_self, put_self]; rfl
    · rw [put_ne _ _ fun e => c (by cases e; rfl), put_ne _ _ fun e => c (by cases e; rfl)]; exact h.hash ..
  · rw [put_ne _ _ (by nofun)]; exact h.unread _ _ _ _
abbrev Up (p : Low G α) (T : Tab (Below G)) (p' : High G β) (T' : Tab (Joint G)) := Sim (belowLaw G) (jointLaw G) p T p' T'
theorem cover_both (h : Twin ok d T T') (l y v i) : Up (look (.base (.cover l y v i))) T (spotUp (fun _ => none) (.cover l y v i)) T'
    fun a T a' T' => a = a' ∧ Twin ok d T T' :=
  Sim.ask (ν := belowLaw G) (ν' := jointLaw G) (z := .inl (.base (.cover l y v i))) (z' := .inr (.cover l y v i)) (fun w => w) (PMF.map_id _)
    (Option.map_id'.trans (h.cover ..)) fun w => .pure ⟨rfl, h.put_cover w⟩
theorem hash_both (h : Twin ok d T T') (v j i y) : Up (look (.base (.markHash v j i y))) T (head <$> spotUp (fun _ => none) (.hash v j i y)) T'
    fun a T a' T' => a = a' ∧ Twin ok d T T' :=
  Sim.ask' (ν := belowLaw G) (ν' := jointLaw G) (z := .inl (.base (.markHash v j i y))) (z' := .inr (.hash v j i y)) head head_law
    (h.hash ..).symm fun w => .pure ⟨rfl, h.put_hash w⟩
theorem plain_both (h : Twin ok d T T') {p : Low G α} (o : Only Plain p) : Up p T (lifted p) T' fun a T a' T' => a = a' ∧ Twin ok d T T' :=
  plain_up (I := Twin ok d) (fun _ _ z i => i.plain z) (fun _ _ _ y i => i.put_plain y) o T T' h
/-- The left table holds the tag y. -/
def Holds (T : Tab (Below G)) (l : Label) (i : Party G) (v : Dig) (j : Party G) (y : Mark) : Prop := T (.inl (.mark l j i v)) = some y
theorem Holds.ext {l i v j y} {U : Tab (Below G)} (h : Holds T l i v j y) (e : Common.Ext T U) : Holds U l i v j y := e _ _ h
theorem known_mark {l i v j y} (h : Holds T l i v j y) {f : Mark → Low G α} {q : High G β} {P} (u : Up (f y) T q T' P) : Up (s.mark l j i v >>= f) T q T' P :=
  Sim.knownL (ν := belowLaw G) (T := T) (z := .inl (.mark l j i v)) h u
theorem known_marks {l i v} {js : List (Party G)} {ys : List Mark} (h : List.Forall₂ (Holds T l i v) js ys) :
    ∀ {f : List Mark → Low G α} {q : High G β} {P}, Up (f ys) T q T' P → Up ((js.mapM fun j => s.mark l j i v) >>= f) T q T' P := by
  induction h with
  | nil => exact id
  | cons a _ ih =>
    intro f q P u
    rw [List.mapM_cons, then_assoc]
    refine known_mark a ?_
    rw [then_assoc]; exact ih u
theorem mark_right (h : Twin ok d T T') {l j i v} (o : ok l j i v) : Up (pure ()) T (markUp s d l j i v) T'
    fun _ U y T' => Twin ok d U T' ∧ Common.Ext T U ∧ Holds U l i v j y := by
  unfold markUp
  rcases e : d (l, j, i, v) with _ | y
  · exact Sim.askRx (ν := belowLaw G) (ν' := jointLaw G) (z := .inl (.mark l j i v)) (z' := .inl (.inl (.mark l j i v))) (fun y => y) (PMF.map_id _)
      (Option.map_id'.trans (by rw [h.mark, e]; rfl)) fun y x => .pure ⟨h.put_mark y e o, x, put_self ..⟩
  · exact .pure ⟨h, fun _ _ x => x, by unfold Holds; rw [h.mark, e]; rfl⟩
theorem mark_both (h : Twin ok d T T') {l j i v} (o : ok l j i v) : Up (s.mark l j i v) T (markUp s d l j i v) T'
    fun a T a' T' => a = a' ∧ Twin ok d T T' := by
  have := Sim.right (q := s.mark l j i v >>= pure) (f' := pure) (S := fun a T a' T' => a = a' ∧ Twin ok d T T') (mark_right (s := s) h o)
    fun U y T' x => known_mark x.2.2 (.pure ⟨rfl, x.1⟩)
  rwa [bind_pure, bind_pure] at this
/-- The places of tags that may have been read: one end has sealed or has fallen. -/
def Given (s : Mid G) (l : Label) (j i : Party G) (v : Dig) : Prop := (s.Gave l v j ∨ s.Gave l v i) ∨ j ∈ gone s ∨ i ∈ gone s
theorem ask_both (h : Twin (Given s) d T T') (x : Point G) : Up (@Mid.ask G s (now s) false x) T (askUp s d (fun _ => none) x) T'
    fun a T a' T' => a = a' ∧ Twin (Given s) d T T' := by
  unfold Mid.ask askUp
  refine ask_rel (Low G) (High G) s (fun _ p p' => Up p T p' T' fun a T a' T' => a = a' ∧ Twin (Given s) d T T') x (fun c p => ?_) (fun l a b v o => ?_) ?_
  · rw [cellUp_plain p]; exact plain_both h ⟨p, fun _ => trivial⟩
  · exact mark_both (s := s) h (.inr o)
  cases x with
  | cover l y v i => simp only [Bool.false_eq_true, false_and, if_false]; split <;> exact cover_both h _ _ _ _
  | markHash v j i y => simp only [Bool.false_eq_true, false_and, if_false]; split <;> exact hash_both h _ _ _ _
  | _ => exact plain_both h ⟨trivial, fun _ => trivial⟩
theorem list_both {A : Type} {f : A → Low G α} {f' : A → High G α} (h : Twin ok d T T') (js : List A)
    (u : ∀ j ∈ js, ∀ T T', Twin ok d T T' → Up (f j) T (f' j) T' fun a T a' T' => a = a' ∧ Twin ok d T T') :
    Up (js.mapM f) T (js.mapM f') T' fun a T a' T' => a = a' ∧ Twin ok d T T' :=
  Sim.mapM (fun _ a T a' T' => a = a' ∧ Twin ok d T T') js [] [] T [] T' ⟨rfl, h⟩
    fun j m _ _ T _ T' x => (u j m T T' x.2).mono fun _ _ _ _ y => ⟨by rw [x.1, y.1], y.2⟩
theorem due_fits {l i v} {ns : List (Party G)} {a : Party G → Mark} {js : List (Party G)} {olds : List Mark}
    (h : List.Forall₂ (fun j y => j ∉ ns → Holds T l i v j y) js olds) (u : ∀ j ∈ ns, Holds T l i v j (a j)) :
    List.Forall₂ (Holds T l i v) js (dueOf js ns olds a) := by
  induction h with
  | nil => exact .nil
  | @cons j y _ _ x _ ih =>
    refine .cons ?_ ih
    by_cases c : j ∈ ns
    · simp only [if_pos c]; exact u j c
    · simp only [if_neg c]; exact x c
/-- The places of tags that were read before the draw at a close of party i. -/
def Before (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (l' : Label) (a b : Party G) (v' : Dig) : Prop :=
  Given s l' a b v' ∨ l' = l ∧ v' = v ∧ (a = i ∨ b = i ∧ a ∉ news s l v S i)
theorem due_both {m ε n l v S i} (hi : i ∉ gone s) (h : Twin (Before s l v S i) d T T') (up : ∀ l' a b v', Before s l v S i l' a b v' → ok l' a b v')
    (o : ∀ j, ok l j i v) : Up ((others S i).mapM fun j => s.mark l j i v) T (dueUp false m ε s d i l v S (n, fun _ => none)) T'
      fun a T a' T' => a = a'.1.1 ∧ a'.2.2 = (fun _ => none) ∧ Twin ok a'.1.2 T T' := by
  unfold dueUp; dsimp only
  by_cases c : s.Gave l v i ∨ news s l v S i = []
  · rw [if_pos c, ← id_map (List.mapM _ _)]
    exact .map ((list_both (h.mono up) _ fun j _ T T' x => mark_both x (o j)).mono fun _ _ _ _ x => ⟨x.1, rfl, x.2⟩)
  rw [if_neg c]
  set ns := news s l v S i with hn
  refine Sim.right (Sim.mapR (fun pre u U T' => Twin (Before s l v S i) d U T' ∧ List.Forall₂ (fun j y => j ∉ ns → Holds U l i v j y) pre u) _
    ⟨h, .nil⟩ fun j _ pre u U T' x => ?_) fun U olds T' x => ?_
  · split_ifs with e
    · exact .pure ⟨x.1, List.rel_append x.2 (.cons (fun n => (n e).elim) .nil)⟩
    · exact (mark_right x.1 (.inr ⟨rfl, rfl, .inr ⟨rfl, e⟩⟩)).mono fun _ _ _ _ y =>
        ⟨y.1, List.rel_append (x.2.imp fun _ _ w n => (w n).ext y.2.1) (.cons (fun _ => y.2.2) .nil)⟩
  let e (j : Party G) : Cell G ⊕ Ora := .inl (.mark l j i v)
  have inj : Injective e := fun _ _ u => by cases u; rfl
  have free (j) (mj : j ∈ ns) : U (e j) = none := by
    by_contra w
    obtain ⟨mo, nj, ng⟩ := mem_news.1 mj
    rcases x.1.unread _ _ _ _ w with ((g | g) | g | g) | ⟨-, -, g | g⟩
    exacts [ng g, c (.inl g), nj g, hi g, (Finset.mem_erase.1 (mem_others.1 mo)).1 g, g.2 mj]
  let F (a : Party G → Mark) := puts (V := Below G) e (fun j a => a j) U a ns
  have fill (u : Low G Bool) : avg (unif (Party G → Mark)) (fun a => lazy (belowLaw G) u (F a) true) = lazy (belowLaw G) u U true :=
    fill_all (ν := belowLaw G) (X := Party G → Mark) (Y := Mark) inj (fun j a => a j) (fun j a y => update a j y) (fun _ y => y) (fun _ _ => rfl)
      (fun _ => PMF.map_id _) (fun _ _ _ => update_self ..) (fun _ _ _ => by simp) (fun _ _ _ _ u => update_of_ne u ..) u
      ((nodup_others S i).filter _) free
  have off (a z) (w : ∀ j ∈ ns, e j ≠ z) : F a z = U z := puts_off w
  have fin (a : Party G → Mark) (n' : ℕ) : Up ((others S i).mapM fun j => s.mark l j i v) (F a)
      (Prog.ret ((dueOf (others S i) ns olds a, drawnBy d l v i ns a), ((n', fun _ => none) : Written G))) T'
      fun a T a' T' => a = a'.1.1 ∧ a'.2.2 = (fun _ => none) ∧ Twin ok a'.1.2 T T' := by
    have ext : Common.Ext U (F a) := fun z w y => by rw [off a z fun j mj u => by subst u; rw [free j mj] at y; cases y]; exact y
    rw [← bind_pure (List.mapM _ _)]
    refine known_marks (due_fits (a := a) (x.2.imp fun _ _ w n => (w n).ext ext) fun j mj => ?_) (.pure ⟨rfl, rfl, ?_⟩)
    · exact puts_at inj mj
    refine ⟨fun z p => (off a z fun j _ u => by subst u; exact p).trans (x.1.plain z p), fun l' j i' v' => ?_,
      fun _ _ _ _ => (off a _ fun _ _ u => by cases u).trans (x.1.cover ..), fun _ _ _ _ => (off a _ fun _ _ u => by cases u).trans (x.1.hash ..), fun l' j i' v' w => ?_⟩
    · unfold drawnBy; dsimp only
      split_ifs with y
      · obtain ⟨rfl, mj, y⟩ := y; cases y; exact puts_at inj mj
      · rw [off a _ fun k mk u => y (by cases u; exact ⟨rfl, mk, rfl⟩)]; exact x.1.mark ..
    · by_cases y : ∃ k ∈ ns, e k = .inl (.mark l' j i' v')
      · obtain ⟨k, -, y⟩ := y; cases y; exact o _
      · rw [off a _ fun k mk u => y ⟨k, mk, u⟩] at w; exact up _ _ _ _ (x.1.unread _ _ _ _ w)
  simp only [Bool.false_eq_true, if_false]
  split_ifs
  · exact Sim.drawR _ (fun z => F z.2) (fun u => (avg_map ..).trans (fill u)) fun z _ =>
      Sim.drawR _ (fun _ => F z.2) (fun _ => avg_const ..) fun _ _ => fin z.2 _
  · exact Sim.drawR _ F fill fun a _ => fin a n
theorem close_real (h : s.held = []) (i l v S last msg) : @Mid.close G s (now s) false i l v S last msg =
    ((others S i).mapM fun j => s.mark l i j v) >>= fun give => ((others S i).mapM fun j => s.mark l j i v) >>= fun due =>
    (if last then ((others S i).zip due).mapM fun y => look (.base (.markHash v y.1 i y.2)) else pure []) >>= fun hashes =>
    look (.base (.cover l (total due) v i)) >>= fun pad =>
    pure ((give, hashes, under pad (List.replicate 48 0 ++ msg)), if s.Gave l v i then s else formedBy s l v S i []) := by
  unfold Mid.close
  refine congrArg _ (funext fun give => congrArg _ (funext fun due => ?_))
  by_cases c : s.Gave l v i <;> cases last <;> simp [c, h, formedBy, news]
def Twinned (s : Mid G) (T : Tab (Below G)) (t : (Mid G × Picks G) × Written G) (T' : Tab (Joint G)) : Prop :=
  t.1.1 = s ∧ t.2.2 = (fun _ => none) ∧ s.held = [] ∧ Twin (Given s) t.1.2 T T'
theorem drawing_step {m ε} (x : Svc G) {t} (r : Twinned s T t T') :
    Up (mid true false x s) T (jointHost false m ε x t) T' fun a T a' T' => a.1 = a'.1 ∧ Twinned a.2 T a'.2 T' := by
  obtain ⟨⟨s', d⟩, n, w⟩ := t
  obtain ⟨e₁, e₂, hh, h⟩ := r
  obtain rfl : s = s' := e₁.symm
  obtain rfl : w = fun _ => none := e₂
  by_cases f : flat x
  · rw [joint_flat _ f]
    have e : mid true false x s = _ := flat_eq f true false true false s s.formed s.fresh s.held
    have o := plain_both h (flat_only f true false s)
    generalize mid true false x s = p at e o
    have e' := (congrArg lifted e).trans (Hop.via_map ..)
    rw [e, ← e, e', Functor.map_map]
    nth_rewrite 1 [e]
    exact .map (o.mono fun _ _ _ _ y => ⟨by rw [y.1], by rw [y.1], rfl, hh, y.2.mono fun _ _ _ _ g => g.imp_right (.imp gone_after gone_after)⟩)
  have ask (x : Point G) : Up ((·, s) <$> @Mid.ask G s (now s) false x) T ((·, (s, d), n, fun _ => none) <$> askUp s d (fun _ => none) x) T'
      fun a T a' T' => a.1 = a'.1 ∧ Twinned a.2 T a'.2 T' := .map ((ask_both h x).mono fun _ _ _ _ y => ⟨y.1, rfl, rfl, hh, y.2⟩)
  rcases x with z | x | z | j | ⟨i, x⟩
  · exact (f rfl).elim
  · rw [joint_ask]; exact ask x
  · exact (f rfl).elim
  · exact (f rfl).elim
  rw [mid_want _ _ _ _ (eq_false_of_ne_true f)]
  by_cases hi : i ∈ gone s
  · rw [if_pos hi]
    cases x with
    | pub x => rw [joint_pub, if_pos hi]; exact .pure ⟨rfl, rfl, rfl, hh, h⟩
    | close => rw [joint_close, if_pos (.inl hi)]; exact .pure ⟨rfl, rfl, rfl, hh, h⟩
    | due => rw [joint_due, if_pos (.inl hi)]; exact .pure ⟨rfl, rfl, rfl, hh, h⟩
    | expects => rw [joint_expects, if_pos (.inl hi)]; exact .pure ⟨rfl, rfl, rfl, hh, h⟩
    | _ => exact (f rfl).elim
  rw [if_neg hi]
  cases x with
  | pub x => rw [joint_pub, if_neg hi]; exact ask x
  | close l v S last msg =>
    rw [joint_close]; simp only [Mid.want, true_and, hi, false_or]
    split_ifs
    swap; · exact .pure ⟨rfl, rfl, rfl, hh, h⟩
    rw [close_real hh]; unfold closeUp
    set s' := if s.Gave l v i then s else formedBy s l v S i [] with e
    have me : s'.Gave l v i := by rw [e]; split_ifs with c; exacts [c, gave_formedBy.2 (.inl rfl)]
    have up {l' v' a b} (g : Given s l' a b v') : Given s' l' a b v' := by
      rw [e]; split_ifs; exacts [g, g.imp_left (.imp (fun g => gave_formedBy.2 (.inr g)) fun g => gave_formedBy.2 (.inr g))]
    have hh' : s'.held = [] := by rw [e]; split_ifs; exacts [hh, hh]
    refine (list_both (ok := Before s l v S i) (h.mono fun _ _ _ _ => .inl) _ fun j _ T T' y => mark_both y (.inr ⟨rfl, rfl, .inl rfl⟩)).bind ?_
    rintro give T _ T' ⟨rfl, h⟩
    refine (due_both (ok := Given s') hi h ?_ fun _ => .inl (.inr me)).bind ?_
    · rintro l' a b v' (g | ⟨rfl, rfl, rfl | ⟨rfl, -⟩⟩)
      exacts [up g, .inl (.inl me), .inl (.inr me)]
    rintro _ T ⟨⟨due, d'⟩, n', _⟩ T' ⟨rfl, rfl, h⟩
    refine Sim.bind (P := fun a T a' T' => a = a' ∧ Twin (Given s') d' T T') ?_ ?_
    · cases last
      exacts [.pure ⟨rfl, h⟩, list_both h _ fun y _ T T' u => hash_both u _ _ _ _]
    rintro hashes T _ T' ⟨rfl, h⟩
    refine (cover_both h _ _ _ _).bind ?_
    rintro pad T _ T' ⟨rfl, h⟩
    exact .pure ⟨rfl, rfl, rfl, hh', h⟩
  | due v S y =>
    rw [joint_due]; simp only [Mid.want, true_and, Bool.false_eq_true, false_and, or_false, hi, false_or]
    split_ifs with c
    · exact .pure ⟨rfl, rfl, rfl, hh, h⟩
    · have g : s.Gave .view v i := by unfold Mid.Gave; rw [not_not.1 c]; rfl
      exact .map ((list_both h _ fun j _ T T' u => mark_both u (.inl (.inr g))).mono fun _ _ _ _ u => ⟨by rw [u.1], rfl, rfl, hh, u.2⟩)
  | expects v j y =>
    rw [joint_expects]; simp only [Mid.want, true_and, Bool.false_eq_true, false_and, or_false, hi, false_or]
    split_ifs with c
    · obtain ⟨S, e, -⟩ := c
      have g : s.Gave .view v i := by unfold Mid.Gave; rw [Option.mem_def.1 e]; rfl
      exact .map ((mark_both h (.inl (.inr g))).mono fun _ _ _ _ u => ⟨by rw [u.1], rfl, rfl, hh, u.2⟩)
    · exact .pure ⟨rfl, rfl, rfl, hh, h⟩
  | _ => exact (f rfl).elim
theorem drawing : Drawing := fun G B m ε => by
  rw [redraw_eq]
  refine le_of_eq_of_le (on_eq (mid true false) (fun K => { vault := { keys := K } }) (fun b s => b && decide (true → s.Apart)) B) (lazy_of_sim _ fun K => ?_)
  refine (Sim.serve (fun _ => false) (fun _ => false) (fun _ => Twinned) (fun _ x _ _ _ _ _ r => drawing_step x r) (B ()) 0 _ _ _ _ (calls_none _) (calls_none _)
    (by exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ e => (e rfl).elim⟩)).mono ?_
  rintro r _ r' _ ⟨e, -, u, -⟩
  simp [e, u]
end MoulinMajority.Adaptive.Sealed.OnBytes.Seal
