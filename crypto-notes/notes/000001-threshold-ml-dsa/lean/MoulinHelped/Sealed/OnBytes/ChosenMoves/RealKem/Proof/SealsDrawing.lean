import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SealsBox
/-! # Tags that nobody has read may be drawn at the first close -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Seal.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinHelped.Sealed.OnBytes.Seal
open Moulin.Proof.Box (Ora)
open scoped ENNReal
open MoulinMajority
open MoulinHelped.Sessions (put_same puts puts_off puts_at fill_all)
variable {G : Setup} {α β : Type}

abbrev Places (G : Setup) := Option (Handle G) → Label → Party G → Party G → Dig → Prop
/-- The tables agree, drawn tags stand in the left one, and this holds tags at the places ok alone. -/
structure Twin (ok : Places G) (d : Drawn G) (T : Tab (Below G)) (T' : Tab (Joint G)) : Prop where
  plain : ∀ z, Plain z → T z = T' (.inl z)
  mark : ∀ h n l j i v, T (.inl (.inr (.mark h l j i n v))) = (d ((h, n), l, j, i, v)).or (T' (.inl (.inl (.inr (.mark h l j i n v)))))
  cover : ∀ l y v i, T (.inl (.inl (.base (.cover l y v i)))) = T' (.inr (.cover l y v i))
  hash : ∀ v j i y, T (.inl (.inl (.base (.markHash v j i y)))) = (T' (.inr (.hash v j i y))).map Seal.head
  unread : ∀ h n l j i v, T (.inl (.inr (.mark h l j i n v))) ≠ none → ok h l j i v
variable {ok ok' : Places G} {d : Drawn G} {T : Tab (Below G)} {T' : Tab (Joint G)} {s : Mid G}
theorem Twin.mono (h : Twin ok d T T') (u : ∀ h l j i v, ok h l j i v → ok' h l j i v) : Twin ok' d T T' :=
  { h with unread := fun k n l j i v e => u _ _ _ _ _ (h.unread k n l j i v e) }
theorem Twin.put_plain (h : Twin ok d T T') {z} (y) (p : Plain z) : Twin ok d (put T z y) (put T' (.inl z) y) := by
  refine ⟨fun z' p' => ?_, fun k n l j i v => ?_, fun l y v i => ?_, fun v j i y => ?_, fun k n l j i v => ?_⟩
  · by_cases c : z' = z
    · cases c; rw [put_self, put_self]
    · rw [put_ne _ _ c, put_ne _ _ fun e => c (Sum.inl.inj e)]; exact h.plain z' p'
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ fun e => by cases e; exact p]; exact h.mark ..
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ (by nofun)]; exact h.cover ..
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ (by nofun)]; exact h.hash ..
  · rw [put_ne _ _ (by rintro rfl; exact p)]; exact h.unread _ _ _ _ _ _
theorem Twin.put_mark (h : Twin ok d T T') {k n l j i v} (y : Mark) (e : d ((k, n), l, j, i, v) = none) (o : ok k l j i v) :
    Twin ok d (put T (.inl (.inr (.mark k l j i n v))) y) (put T' (.inl (.inl (.inr (.mark k l j i n v)))) y) := by
  refine ⟨fun z p => ?_, fun k' n' l' j' i' v' => ?_, fun l y v i => ?_, fun v j i y => ?_, fun k' n' l' j' i' v' => ?_⟩
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ fun e => by cases e; exact p]; exact h.plain z p
  · by_cases c : (k', n', l', j', i', v') = (k, n, l, j, i, v)
    · cases c; rw [put_self, put_self, e]; rfl
    · rw [put_ne _ _ fun e => c (by cases e; rfl), put_ne _ _ fun e => c (by cases e; rfl)]; exact h.mark ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.cover ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.hash ..
  · by_cases c : (k', n', l', j', i', v') = (k, n, l, j, i, v)
    · cases c; exact fun _ => o
    · rw [put_ne _ _ fun e => c (by cases e; rfl)]; exact h.unread _ _ _ _ _ _
theorem Twin.put_cover (h : Twin ok d T T') {l y v i} (w : Stream) :
    Twin ok d (put T (.inl (.inl (.base (.cover l y v i)))) w) (put T' (.inr (.cover l y v i)) w) := by
  refine ⟨fun z p => ?_, fun k n l j i v => ?_, fun l' y' v' i' => ?_, fun v j i y => ?_, fun k n l j i v => ?_⟩
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ (by nofun)]; exact h.plain z p
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.mark ..
  · by_cases c : (l', y', v', i') = (l, y, v, i)
    · cases c; rw [put_self, put_self]
    · rw [put_ne _ _ fun e => c (by cases e; rfl), put_ne _ _ fun e => c (by cases e; rfl)]; exact h.cover ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.hash ..
  · rw [put_ne _ _ (by nofun)]; exact h.unread _ _ _ _ _ _
theorem Twin.put_hash (h : Twin ok d T T') {v j i y} (w : Stream) :
    Twin ok d (put T (.inl (.inl (.base (.markHash v j i y)))) (Seal.head w)) (put T' (.inr (.hash v j i y)) w) := by
  refine ⟨fun z p => ?_, fun k n l j i v => ?_, fun l y v i => ?_, fun v' j' i' y' => ?_, fun k n l j i v => ?_⟩
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ (by nofun)]; exact h.plain z p
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.mark ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.cover ..
  · by_cases c : (v', j', i', y') = (v, j, i, y)
    · cases c; rw [put_self, put_self]; rfl
    · rw [put_ne _ _ fun e => c (by cases e; rfl), put_ne _ _ fun e => c (by cases e; rfl)]; exact h.hash ..
  · rw [put_ne _ _ (by nofun)]; exact h.unread _ _ _ _ _ _
abbrev Up (p : Low G α) (T : Tab (Below G)) (p' : High G β) (T' : Tab (Joint G)) := Sim (RealKem.belowLaw G) (jointLaw G) p T p' T'
theorem cover_both (h : Twin ok d T T') (l y v i) : Up (look (.base (.cover l y v i))) T (spotUp (fun _ => none) (.cover l y v i)) T'
    fun a T a' T' => a = a' ∧ Twin ok d T T' :=
  Sim.ask (ν := RealKem.belowLaw G) (ν' := jointLaw G) (z := .inl (.inl (.base (.cover l y v i)))) (z' := .inr (.cover l y v i)) (fun w => w) (PMF.map_id _)
    (Option.map_id'.trans (h.cover ..)) fun w => .pure ⟨rfl, h.put_cover w⟩
theorem hash_both (h : Twin ok d T T') (v j i y) : Up (look (.base (.markHash v j i y))) T (Seal.head <$> spotUp (fun _ => none) (.hash v j i y)) T'
    fun a T a' T' => a = a' ∧ Twin ok d T T' :=
  Sim.ask' (ν := RealKem.belowLaw G) (ν' := jointLaw G) (z := .inl (.inl (.base (.markHash v j i y)))) (z' := .inr (.hash v j i y)) Seal.head head_law
    (h.hash ..).symm fun w => .pure ⟨rfl, h.put_hash w⟩
theorem plain_both {p : Low G α} (o : Only Plain p) : ∀ {T T'}, Twin ok d T T' → Up p T (lifted p) T' fun a T a' T' => a = a' ∧ Twin ok d T T' := by
  induction p with
  | ret a => exact fun i => .pure ⟨rfl, i⟩
  | draw q k ih => exact fun i => .draw q fun b _ => ih b (o b) i
  | ask z k ih =>
    exact fun i => Sim.ask (ν := RealKem.belowLaw G) (ν' := jointLaw G) (z := z) (z' := Sum.inl z) (fun y => y) (PMF.map_id _) (Option.map_id'.trans (i.plain z o.1))
      fun y => ih y (o.2 y) (i.put_plain y o.1)
theorem plain_right {p : Low G α} (o : Only Plain p) (n : NoDraw p) : ∀ {T T'}, Twin ok d T T' → Up (pure ()) T (lifted p) T'
    fun _ U y T' => Twin ok d U T' ∧ Common.Ext T U ∧ Gives U y p := by
  induction p with
  | ret a => exact fun i => .pure ⟨i, fun _ _ x => x, rfl⟩
  | draw q k ih => exact n.elim
  | ask z k ih =>
    exact fun i => Sim.askRx (ν := RealKem.belowLaw G) (ν' := jointLaw G) (z := z) (z' := Sum.inl z) (fun y => y) (PMF.map_id _)
      (Option.map_id'.trans (i.plain z o.1).symm) fun y e => (ih y (o.2 y) (n y) (i.put_plain y o.1)).mono
        fun _ _ _ _ x => ⟨x.1, fun a b c => x.2.1 a b (e a b c), y, x.2.1 _ _ (put_self ..), x.2.2⟩
theorem ask_both (h : Twin ok d T T') (x : Spot G) : Up (s.ask false x) T (askUp (fun _ => none) x) T' fun a T a' T' => a = a' ∧ Twin ok d T T' := by
  cases x with
  | cover l y v i =>
    have : s.ask false (.cover l y v i) = look (.base (.cover l y v i)) := by simp only [Mid.ask]; split <;> simp
    rw [this]; exact cover_both h _ _ _ _
  | markHash v j i y =>
    have : s.ask false (.markHash v j i y) = look (.base (.markHash v j i y)) := by simp only [Mid.ask]; split <;> simp
    rw [this]; exact hash_both h _ _ _ _
  | _ => refine plain_both (p := look (.base _)) ?_ h; exact ⟨trivial, fun _ => trivial⟩
theorem known_marks {f₀ : Party G → Low G Mark} {js : List (Party G)} {ys : List Mark} (h : List.Forall₂ (fun j y => Gives T y (f₀ j)) js ys) :
    ∀ {f : List Mark → Low G α} {q : High G β} {P}, Up (f ys) T q T' P → Up (js.mapM f₀ >>= f) T q T' P := by
  induction h with
  | nil => exact id
  | cons a _ ih =>
    intro f q P u
    rw [List.mapM_cons, then_assoc]
    refine a.left ?_
    rw [then_assoc]; exact ih u
theorem mark_right (h : Twin ok d T T') {i κ l j out v} (o : ok (κ j) l (ends i j out).1 (ends i j out).2 v) : Up (pure ()) T (markUp s d i κ l j out v) T'
    fun _ U y T' => Twin ok d U T' ∧ Common.Ext T U ∧ Gives U y (s.mark i κ l j out v) := by
  unfold markUp
  split_ifs with c
  · exact plain_right (mark_bad c).1 (mark_bad c).2 h
  · rcases e : d ((κ j, nums (κ j) κ.new (ends i j out).1 (ends i j out).2), l, (ends i j out).1, (ends i j out).2, v) with _ | y
    · simp only [gives_good c]; rw [mark_good c]
      exact Sim.askRx (ν := RealKem.belowLaw G) (ν' := jointLaw G) (z := .inl (.inr (.mark (κ j) l (ends i j out).1 (ends i j out).2 (nums (κ j) κ.new (ends i j out).1 (ends i j out).2) v)))
        (z' := .inl (.inl (.inr (.mark (κ j) l (ends i j out).1 (ends i j out).2 (nums (κ j) κ.new (ends i j out).1 (ends i j out).2) v)))) (fun y => y) (PMF.map_id _)
        (Option.map_id'.trans (by rw [h.mark, e]; rfl)) fun y x => .pure ⟨h.put_mark y e o, x, put_self ..⟩
    · exact .pure ⟨h, fun _ _ x => x, (gives_good c).2 (by rw [h.mark, e]; rfl)⟩
theorem mark_both (h : Twin ok d T T') {i κ l j out v} (o : ok (κ j) l (ends i j out).1 (ends i j out).2 v) :
    Up (s.mark i κ l j out v) T (markUp s d i κ l j out v) T' fun a T a' T' => a = a' ∧ Twin ok d T T' := by
  have := Sim.right (q := s.mark i κ l j out v >>= pure) (f' := pure) (S := fun a T a' T' => a = a' ∧ Twin ok d T T') (mark_right (s := s) h o)
    fun U y T' x => x.2.2.left (.pure ⟨rfl, x.1⟩)
  rwa [bind_pure, bind_pure] at this
theorem list_both {A : Type} {f : A → Low G α} {f' : A → High G α} (h : Twin ok d T T') (js : List A)
    (u : ∀ j ∈ js, ∀ T T', Twin ok d T T' → Up (f j) T (f' j) T' fun a T a' T' => a = a' ∧ Twin ok d T T') :
    Up (js.mapM f) T (js.mapM f') T' fun a T a' T' => a = a' ∧ Twin ok d T T' :=
  Sim.mapM (fun _ a T a' T' => a = a' ∧ Twin ok d T T') js [] [] T [] T' ⟨rfl, h⟩
    fun j m _ _ T _ T' x => (u j m T T' x.2).mono fun _ _ _ _ y => ⟨by rw [x.1, y.1], y.2⟩
theorem due_fits {Q : Party G → Mark → Prop} {ns : List (Party G)} {a : Party G → Mark} {js : List (Party G)} {olds : List Mark}
    (h : List.Forall₂ (fun j y => j ∉ ns → Q j y) js olds) (u : ∀ j ∈ ns, Q j (a j)) : List.Forall₂ Q js (dueOf js ns olds a) := by
  induction h with
  | nil => exact .nil
  | @cons j y _ _ x _ ih =>
    refine .cons ?_ ih
    by_cases c : j ∈ ns
    · simp only [if_pos c]; exact u j c
    · simp only [if_neg c]; exact x c
def Given (s : Mid G) : Places G := fun h l j i v => s.Met l v j i h ∨ s.Met l v i j h
/-- The places of tags that were read before the draw at a close of party i. -/
def Before (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) : Places G := fun h l' a b v' =>
  Given s h l' a b v' ∨ l' = l ∧ v' = v ∧ (a = i ∧ h = κ b ∨ b = i ∧ h = κ a ∧ a ∉ news s l v S i κ)
theorem due_both {m ε n l v S i κ} (h : Twin (Before s l v S i κ) d T T') (up : ∀ h l' a b v', Before s l v S i κ h l' a b v' → ok h l' a b v')
    (o : ∀ j, ok (κ j) l j i v) : Up ((others S i).mapM fun j => s.mark i κ l j false v) T (dueUp false m ε s d i κ l v S (n, fun _ => none)) T'
      fun a T a' T' => a = a'.1.1 ∧ a'.2.2 = (fun _ => none) ∧ Twin ok a'.1.2 T T' := by
  unfold dueUp; dsimp only
  by_cases c : s.Gave l v i ∨ news s l v S i κ = []
  · rw [if_pos c, ← id_map (List.mapM _ _)]
    exact .map ((list_both (h.mono up) _ fun j _ T T' x => mark_both x (o j)).mono fun _ _ _ _ x => ⟨x.1, rfl, x.2⟩)
  rw [if_neg c]
  set ns := news s l v S i κ with hn
  refine Sim.right (Sim.mapR (fun pre u U T' => Twin (Before s l v S i κ) d U T' ∧
    List.Forall₂ (fun j y => j ∉ ns → Gives U y (s.mark i κ l j false v)) pre u) _ ⟨h, .nil⟩ fun j _ pre u U T' x => ?_) fun U olds T' x => ?_
  · split_ifs with e
    · exact .pure ⟨x.1, List.rel_append x.2 (.cons (fun n => (n e).elim) .nil)⟩
    · exact (mark_right (i := i) (κ := κ) (j := j) (out := false) x.1 (.inr ⟨rfl, rfl, .inr ⟨rfl, rfl, e⟩⟩)).mono fun _ _ _ _ y =>
        ⟨y.1, List.rel_append (x.2.imp fun _ _ w n => (w n).ext y.2.1) (.cons (fun _ => y.2.2) .nil)⟩
  let e (j : Party G) : Spots G := .inl (.inr (.mark (κ j) l j i (nums (κ j) κ.new j i) v))
  have inj : Injective e := fun _ _ u => (Extra.mark.inj (Sum.inr.inj (Sum.inl.inj u))).2.2.1
  have free (j) (mj : j ∈ ns) : U (e j) = none := by
    by_contra w
    obtain ⟨mo, -, ng⟩ := mem_news.1 mj
    rcases x.1.unread _ _ _ _ _ _ w with (g | g) | ⟨-, -, g | g⟩
    exacts [ng g, c (.inl (Met.gave g)), (Finset.mem_erase.1 (mem_others.1 mo)).1 g.1, g.2.2 mj]
  let F (a : Party G → Mark) := puts (V := Below G) e (fun j a => a j) U a ns
  have fill (u : Low G Bool) : avg (unif (Party G → Mark)) (fun a => lazy (RealKem.belowLaw G) u (F a) true) = lazy (RealKem.belowLaw G) u U true :=
    fill_all (ν := RealKem.belowLaw G) (X := Party G → Mark) (Y := Mark) inj (fun j a => a j) (fun j a y => update a j y) (fun _ y => y) (fun _ _ => rfl)
      (fun _ => PMF.map_id _) (fun _ _ _ => update_self ..) (fun _ _ _ => by simp) (fun _ _ _ _ u => update_of_ne u ..) u
      ((nodup_others S i).filter _) free
  have off (a z) (w : ∀ j ∈ ns, e j ≠ z) : F a z = U z := puts_off w
  have fin (a : Party G → Mark) (n' : ℕ) : Up ((others S i).mapM fun j => s.mark i κ l j false v) (F a)
      (Prog.ret ((dueOf (others S i) ns olds a, drawnBy d l v i κ ns a), ((n', fun _ => none) : Written G))) T'
      fun a T a' T' => a = a'.1.1 ∧ a'.2.2 = (fun _ => none) ∧ Twin ok a'.1.2 T T' := by
    have ext : Common.Ext U (F a) := fun z w y => by rw [off a z fun j mj u => by subst u; rw [free j mj] at y; cases y]; exact y
    rw [← bind_pure (List.mapM _ _)]
    refine known_marks (due_fits (a := a) (x.2.imp fun _ _ w n => (w n).ext ext) fun j mj => ?_) (.pure ⟨rfl, rfl, ?_⟩)
    · exact (gives_good (mem_news.1 mj).2.1).2 (puts_at inj mj)
    refine ⟨fun z p => (off a z fun j _ u => by subst u; exact p).trans (x.1.plain z p), fun k n₀ l' j i' v' => ?_,
      fun _ _ _ _ => (off a _ fun _ _ u => by cases u).trans (x.1.cover ..), fun _ _ _ _ => (off a _ fun _ _ u => by cases u).trans (x.1.hash ..), fun k n₀ l' j i' v' w => ?_⟩
    · unfold drawnBy; dsimp only
      split_ifs with y
      · obtain ⟨rfl, mj, y, y'⟩ := y; cases y; cases y'; exact puts_at inj mj
      · rw [off a _ fun k mk u => y (by cases u; exact ⟨rfl, mk, rfl, rfl⟩)]; exact x.1.mark ..
    · by_cases y : ∃ n ∈ ns, e n = .inl (.inr (.mark k l' j i' n₀ v'))
      · obtain ⟨n, -, y⟩ := y; cases y; exact o _
      · rw [off a _ fun n mk u => y ⟨n, mk, u⟩] at w; exact up _ _ _ _ _ (x.1.unread _ _ _ _ _ _ w)
  simp only [Bool.false_eq_true, if_false]
  split_ifs
  · exact Sim.drawR _ (fun z => F z.2) (fun u => (avg_map ..).trans (fill u)) fun z _ =>
      Sim.drawR _ (fun _ => F z.2) (fun _ => avg_const ..) fun _ _ => fin z.2 _
  · exact Sim.drawR _ F fill fun a _ => fin a n
theorem close_real (h : s.held = []) (i κ l v S last msg) : s.close false i κ l v S last msg =
    ((others S i).mapM fun j => s.mark i κ l j true v) >>= fun give => ((others S i).mapM fun j => s.mark i κ l j false v) >>= fun due =>
    (if last then ((others S i).zip due).mapM fun y => look (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2)) else pure []) >>= fun hashes =>
    look (.base (.cover l (total due) v (number κ.new i))) >>= fun pad =>
    pure ((give, hashes, under pad (List.replicate 48 0 ++ msg)), if s.Gave l v i then s else formedBy s l v S i κ []) := by
  unfold Mid.close
  refine congrArg _ (funext fun give => congrArg _ (funext fun due => ?_))
  by_cases c : s.Gave l v i <;> cases last <;> simp [c, h, formedBy, news]
def Drawn.Rel (s : Mid G) (T : Tab (Below G)) (t : (Mid G × Drawn G) × Written G) (T' : Tab (Joint G)) : Prop :=
  t.1.1 = s ∧ t.2.2 = (fun _ => none) ∧ s.held = [] ∧ Twin (Given s) t.1.2 T T'
theorem drawing_step {m ε} (x : Svc G) {t} (r : Drawn.Rel s T t T') :
    Up (mid true true false false x s) T (jointHost false m ε x t) T' fun a T a' T' => a.1 = a'.1 ∧ Drawn.Rel a.2 T a'.2 T' := by
  obtain ⟨⟨s', d⟩, n, w⟩ := t
  obtain ⟨e₁, e₂, hh, h⟩ := r
  obtain rfl : s = s' := e₁.symm
  obtain rfl : w = fun _ => none := e₂
  by_cases f : flat x
  · rw [joint_flat _ f]
    have e : mid true true false false x s = _ := flat_eq f false false s s.formed s.fresh s.held
    have o := plain_both (flat_only f false s) h
    generalize mid true true false false x s = p at e o
    have e' := (congrArg lifted e).trans (Hop.via_map ..)
    rw [e, ← e, e', Functor.map_map]
    nth_rewrite 1 [e]
    exact .map (o.mono fun _ _ _ _ y => ⟨by rw [y.1], by rw [y.1], rfl, hh, y.2⟩)
  have ask (x : Spot G) : Up ((·, s) <$> s.ask false x) T ((·, (s, d), n, fun _ => none) <$> askUp (fun _ => none) x) T'
      fun a T a' T' => a.1 = a'.1 ∧ Drawn.Rel a.2 T a'.2 T' := .map ((ask_both h x).mono fun _ _ _ _ y => ⟨y.1, rfl, rfl, hh, y.2⟩)
  rcases not_flat f with ⟨x, rfl⟩ | ⟨i, κ, ⟨x, rfl⟩ | ⟨l, v, S, last, msg, rfl⟩ | ⟨v, S, y, rfl⟩ | ⟨v, j, y, rfl⟩⟩
  · rw [joint_ask]; exact ask x
  · rw [joint_pub]; exact .map ((ask_both h _).mono fun _ _ _ _ y => ⟨by rw [y.1], rfl, rfl, hh, y.2⟩)
  · rw [joint_close]; simp only [mid, Mid.wish, Mid.want, true_and]
    split_ifs with ag
    swap; · exact .pure ⟨rfl, rfl, rfl, hh, h⟩
    rw [close_real hh]; unfold closeUp
    set s' := if s.Gave l v i then s else formedBy s l v S i κ [] with e
    have me : s'.formed.lookup (l, v, i) = some (S, κ) := by rw [e]; split_ifs with c; exacts [own_set ag c, formed_new]
    have up {l' v' j k h} (g : s.Met l' v' j k h) : s'.Met l' v' j k h := by rw [e]; split_ifs with c; exacts [g, met_up c g]
    have hh' : s'.held = [] := by rw [e]; split_ifs; exacts [hh, hh]
    refine (list_both (ok := Before s l v S i κ) (h.mono fun _ _ _ _ _ => .inl) _ fun j _ T T' y => mark_both y (.inr ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩)).bind ?_
    rintro give T _ T' ⟨rfl, h⟩
    refine (due_both (ok := Given s') h ?_ fun _ => .inr (met_of me _)).bind ?_
    · rintro k l' a b v' (g | ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩⟩)
      exacts [g.imp up up, .inl (met_of me _), .inr (met_of me _)]
    rintro _ T ⟨⟨due, d'⟩, n', _⟩ T' ⟨rfl, rfl, h⟩
    refine Sim.bind (P := fun a T a' T' => a = a' ∧ Twin (Given s') d' T T') ?_ ?_
    · cases last
      exacts [.pure ⟨rfl, h⟩, list_both h _ fun y _ T T' u => hash_both u _ _ _ _]
    rintro hashes T _ T' ⟨rfl, h⟩
    refine (cover_both h _ _ _ _).bind ?_
    rintro pad T _ T' ⟨rfl, h⟩
    exact .pure ⟨rfl, rfl, rfl, hh', h⟩
  · rw [joint_due]; simp only [mid, Mid.wish, Mid.want, true_and, Bool.false_eq_true, false_and, or_false]
    split_ifs with c
    · exact .pure ⟨rfl, rfl, rfl, hh, h⟩
    · exact .map ((list_both h _ fun j _ T T' u => mark_both u (.inr (met_of (not_not.1 c) _))).mono fun _ _ _ _ u => ⟨by rw [u.1], rfl, rfl, hh, u.2⟩)
  · rw [joint_expects]; simp only [mid, Mid.wish, Mid.want, true_and, Bool.false_eq_true, false_and, or_false]
    split_ifs with c
    · obtain ⟨⟨S, _⟩, e, -, rfl⟩ := c
      exact .map ((mark_both h (.inr (met_of e _))).mono fun _ _ _ _ u => ⟨by rw [u.1], rfl, rfl, hh, u.2⟩)
    · exact .pure ⟨rfl, rfl, rfl, hh, h⟩
theorem drawing : Drawing := fun G B m ε c => by
  rw [redraw_eq]
  refine le_of_eq_of_le (on_eq (mid true true false false) (fun K => { keys := K, learnt := RealKem.known G }) (fun b s => b && decide (true → s.Apart)) B) (lazy_of_sim _ fun K => ?_)
  refine (Sim.serve bad (fun _ => false) (fun _ => Drawn.Rel) (fun _ x _ _ _ _ _ r => drawing_step x r) (B ()) 0 _ _ _ _ c (calls_none _)
    (by exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ e => (e rfl).elim⟩)).mono ?_
  rintro r _ r' _ ⟨e, -, u, -⟩
  simp [e, u]
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Seal.Wider
