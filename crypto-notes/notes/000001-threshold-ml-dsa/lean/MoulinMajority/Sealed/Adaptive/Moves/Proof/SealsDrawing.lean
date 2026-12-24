import MoulinMajority.Sealed.Adaptive.Moves.Proof.SealsBox
/-! # Tags that nobody has read may be drawn at the first close -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinMajority.Adaptive.Sealed.OnBytes.Seal
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
open MoulinMajority.Sessions (put_same puts puts_off puts_at fill_all)
variable {G : Setup} {α β : Type} {W : Gear G}

abbrev Places (G : Setup) := Option (Handle G) → Label → Party G → Party G → Dig → Prop
/-- The tables agree, drawn tags stand in the left one, and this holds tags at the places ok alone. -/
structure Twin (ok : Places G) (d : Picks G) (T : Tab (Below G)) (T' : Tab (Joint G)) : Prop where
  plain : ∀ z, Plain z → T z = T' (.inl z)
  mark : ∀ o n l j i v, T (tagCell o l j i n v) = (d ((o, n), l, j, i, v)).or (T' (.inl (tagCell o l j i n v)))
  cover : ∀ l y v i, T (.inl (.inl (.base (.cover l y v i)))) = T' (.inr (.cover l y v i))
  hash : ∀ v j i y, T (.inl (.inl (.base (.markHash v j i y)))) = (T' (.inr (.hash v j i y))).map head
  unread : ∀ o n l j i v, T (tagCell o l j i n v) ≠ none → ok o l j i v
variable {ok ok' : Places G} {d : Picks G} {T : Tab (Below G)} {T' : Tab (Joint G)} {s : Mid G}
theorem Twin.mono (h : Twin ok d T T') (u : ∀ o l j i v, ok o l j i v → ok' o l j i v) : Twin ok' d T T' :=
  { h with unread := fun o n l j i v e => u _ _ _ _ _ (h.unread o n l j i v e) }
theorem Twin.put_plain (h : Twin ok d T T') {z} (y) (p : Plain z) : Twin ok d (put T z y) (put T' (.inl z) y) := by
  refine ⟨fun z' p' => ?_, fun o n l j i v => ?_, fun l y v i => ?_, fun v j i y => ?_, fun o n l j i v => ?_⟩
  · by_cases c : z' = z
    · cases c; rw [put_self, put_self]
    · rw [put_ne _ _ c, put_ne _ _ fun e => c (Sum.inl.inj e)]; exact h.plain z' p'
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ fun e => by cases e; exact p]; exact h.mark ..
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ (by nofun)]; exact h.cover ..
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ (by nofun)]; exact h.hash ..
  · rw [put_ne _ _ (by rintro rfl; exact p)]; exact h.unread _ _ _ _ _ _
theorem Twin.put_mark (h : Twin ok d T T') {o n l j i v} (y : Mark) (e : d ((o, n), l, j, i, v) = none) (u : ok o l j i v) :
    Twin ok d (put T (tagCell o l j i n v) y) (put T' (.inl (tagCell o l j i n v)) y) := by
  refine ⟨fun z p => ?_, fun o' n' l' j' i' v' => ?_, fun l y v i => ?_, fun v j i y => ?_, fun o' n' l' j' i' v' => ?_⟩
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ fun e => by cases e; exact p]; exact h.plain z p
  · by_cases c : (o', n', l', j', i', v') = (o, n, l, j, i, v)
    · cases c; rw [put_self, put_self, e]; rfl
    · rw [put_ne _ _ fun e => c (by cases e; rfl), put_ne _ _ fun e => c (by cases e; rfl)]; exact h.mark ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.cover ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.hash ..
  · by_cases c : (o', n', l', j', i', v') = (o, n, l, j, i, v)
    · cases c; exact fun _ => u
    · rw [put_ne _ _ fun e => c (by cases e; rfl)]; exact h.unread _ _ _ _ _ _
theorem Twin.put_cover (h : Twin ok d T T') {l y v i} (w : Stream) :
    Twin ok d (put T (.inl (.inl (.base (.cover l y v i)))) w) (put T' (.inr (.cover l y v i)) w) := by
  refine ⟨fun z p => ?_, fun o n l j i v => ?_, fun l' y' v' i' => ?_, fun v j i y => ?_, fun o n l j i v => ?_⟩
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ (by nofun)]; exact h.plain z p
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.mark ..
  · by_cases c : (l', y', v', i') = (l, y, v, i)
    · cases c; rw [put_self, put_self]
    · rw [put_ne _ _ fun e => c (by cases e; rfl), put_ne _ _ fun e => c (by cases e; rfl)]; exact h.cover ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.hash ..
  · rw [put_ne _ _ (by nofun)]; exact h.unread _ _ _ _ _ _
theorem Twin.put_hash (h : Twin ok d T T') {v j i y} (w : Stream) :
    Twin ok d (put T (.inl (.inl (.base (.markHash v j i y)))) (head w)) (put T' (.inr (.hash v j i y)) w) := by
  refine ⟨fun z p => ?_, fun o n l j i v => ?_, fun l y v i => ?_, fun v' j' i' y' => ?_, fun o n l j i v => ?_⟩
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ (by nofun)]; exact h.plain z p
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.mark ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.cover ..
  · by_cases c : (v', j', i', y') = (v, j, i, y)
    · cases c; rw [put_self, put_self]; rfl
    · rw [put_ne _ _ fun e => c (by cases e; rfl), put_ne _ _ fun e => c (by cases e; rfl)]; exact h.hash ..
  · rw [put_ne _ _ (by nofun)]; exact h.unread _ _ _ _ _ _
abbrev Up (p : Low G α) (T : Tab (Below G)) (p' : High G β) (T' : Tab (Joint G)) := Sim (belowLaw G) (jointLaw G) p T p' T'
/-- The cells that a call with real seals may read. -/
def Fair (ok : Places G) (z : Spots G) : Prop := Plain z ∨ (∃ o l a b n v, z = tagCell o l a b n v ∧ ok o l a b v) ∨
  (∃ l y v i, z = .inl (.inl (.base (.cover l y v i)))) ∨ ∃ v j i y, z = .inl (.inl (.base (.markHash v j i y)))
theorem cell_right (h : Twin ok d T T') {z} (f : Fair ok z) : Up (pure ()) T (pickUp d (fun _ => none) z) T'
    fun _ U y T' => Twin ok d U T' ∧ Common.Ext T U ∧ U z = some y := by
  rcases f with p | ⟨o, l, j, i, n, v, rfl, u⟩ | ⟨l, y, v, i, rfl⟩ | ⟨v, j, i, y, rfl⟩
  · rw [pickUp_plain _ _ p]
    exact Sim.askRx (ν := belowLaw G) (ν' := jointLaw G) (z := z) (z' := .inl z) (fun y => y) (PMF.map_id _) (Option.map_id'.trans (h.plain z p).symm)
      fun y x => .pure ⟨h.put_plain y p, x, put_self ..⟩
  · simp only [pickUp]
    rcases e : d ((o, n), l, j, i, v) with _ | y
    · exact Sim.askRx (ν := belowLaw G) (ν' := jointLaw G) (z := tagCell o l j i n v) (z' := .inl (tagCell o l j i n v)) (fun y => y) (PMF.map_id _)
        (Option.map_id'.trans (by rw [h.mark, e]; rfl)) fun y x => .pure ⟨h.put_mark y e u, x, put_self ..⟩
    · exact .pure ⟨h, fun _ _ x => x, by rw [h.mark, e]; rfl⟩
  · exact Sim.askRx (ν := belowLaw G) (ν' := jointLaw G) (z := .inl (.inl (.base (.cover l y v i)))) (z' := .inr (.cover l y v i)) (fun w => w) (PMF.map_id _)
      (Option.map_id'.trans (h.cover ..).symm) fun w x => .pure ⟨h.put_cover w, x, put_self ..⟩
  · exact Sim.askRx (ν := belowLaw G) (ν' := jointLaw G) (z := .inl (.inl (.base (.markHash v j i y)))) (z' := .inr (.hash v j i y)) head head_law
      (h.hash ..).symm fun w x => .pure ⟨h.put_hash w, x, put_self ..⟩
theorem both {L : α → Prop} {p : Low G α} (u : Obeys (Fair ok) L p) : ∀ {T T'}, Twin ok d T T' →
    Up p T (lifted d (fun _ => none) p) T' fun a T a' T' => a = a' ∧ L a ∧ Twin ok d T T' := by
  induction p with
  | ret a => exact fun h => .pure ⟨rfl, u, h⟩
  | draw q k ih => exact fun h => .draw q fun b _ => ih b (u b) h
  | ask z k ih =>
    exact fun h => Sim.right (f' := fun y => lifted d (fun _ => none) (k y)) (cell_right h u.1) fun U y T' x => Sim.knownL x.2.2 (ih y (u.2 y) x.1)
theorem both' {p : Low G α} (u : Only (Fair ok) p) (h : Twin ok d T T') :
    Up p T (lifted d (fun _ => none) p) T' fun a T a' T' => a = a' ∧ Twin ok d T T' :=
  (both (L := fun _ => True) (.any u fun _ => trivial) h).mono fun _ _ _ _ x => ⟨x.1, x.2.2⟩
theorem right {p : Low G α} (u : Only (Fair ok) p) (n : NoDraw p) : ∀ {T T'}, Twin ok d T T' →
    Up (pure ()) T (lifted d (fun _ => none) p) T' fun _ U y T' => Twin ok d U T' ∧ Common.Ext T U ∧ Gives U y p := by
  induction p with
  | ret a => exact fun h => .pure ⟨h, fun _ _ x => x, rfl⟩
  | draw q k ih => exact n.elim
  | ask z k ih =>
    exact fun h => Sim.right (f' := fun y => lifted d (fun _ => none) (k y)) (cell_right h u.1) fun U y T' x => (ih y (u.2 y) (n y) x.1).mono
      fun _ _ _ _ w => ⟨w.1, x.2.1.trans w.2.1, y, w.2.1 _ _ x.2.2, w.2.2⟩
theorem known_marks {A : Type} {f : A → Low G Mark} {js : List A} {ys : List Mark} (h : List.Forall₂ (fun j y => Gives T y (f j)) js ys) :
    ∀ {k : List Mark → Low G α} {q : High G β} {P}, Up (k ys) T q T' P → Up (js.mapM f >>= k) T q T' P := by
  induction h with
  | nil => exact id
  | cons a _ ih =>
    intro k q P u
    rw [List.mapM_cons, then_assoc]
    refine a.left ?_
    rw [then_assoc]; exact ih u
/-- The places of tags that may have been read: one end has sealed or has fallen. -/
def Sent (s : Mid G) : Places G := fun o l j i v => (s.Met l v j i o ∨ s.Gave l v i) ∨ j ∈ gone s ∨ i ∈ gone s
theorem fair_tag {i κ l j out v} (k : Tidy s.toChest) (up : ∀ o l a b v, Sent s o l a b v → ok o l a b v) (h : ok (κ j) l (ends i j out).1 (ends i j out).2 v) :
    Only (Fair ok) (tagOf W s.toChest i κ l j out v) :=
  tag_reads k (fun _ => .inl) (fun _ _ _ _ _ _ u => .inr (.inl ⟨_, _, _, _, _, _, rfl, up _ _ _ _ _ (.inr (u.imp mem_gone.2 mem_gone.2))⟩))
    fun _ _ => .inr (.inl ⟨_, _, _, _, _, _, rfl, h⟩)
theorem other_obeys {x : Svc G} (h : isClose x = false) (k : Tidy s.toChest) : Obeys (Fair (Sent s)) (fun r => After s r.2) (mid W true true false x s) := by
  by_cases f : flat x
  · exact obeys_weak (flat_obeys f false k) (fun _ => .inl) fun _ u => u.1
  have me : After s s := ⟨.same rfl rfl, k, rfl, rfl, rfl, id⟩
  have ask (x : Spot G) : Only (Fair (Sent s)) (@Mid.answer G W s (now s) true false x) := by
    rw [@answer_real G W (now s)]
    by_cases c : sealed x
    · cases x with
      | cover => exact ⟨.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)), fun _ => trivial⟩
      | markHash => exact ⟨.inr (.inr (.inr ⟨_, _, _, _, rfl⟩)), fun _ => trivial⟩
      | _ => cases c
    · exact only_mono (one_seen _ (eq_false_of_ne_true c)).only.1 fun z => Or.imp_right fun ⟨o, l, a, b, n, v, e, u⟩ =>
        .inl ⟨o, l, a, b, n, v, e, .inr ((u k).imp mem_gone.2 mem_gone.2)⟩
  rcases not_flat f with ⟨x, rfl⟩ | ⟨i, κ, ⟨x, rfl⟩ | ⟨l, v, S, last, m, rfl⟩ | ⟨v, S, y, rfl⟩ | ⟨v, j, y, rfl⟩⟩
  · exact .map (.any (ask x) fun _ => me)
  · rw [mid_want _ _ _ _ rfl]; split_ifs; exacts [me, .map (.any (ask _) fun _ => me)]
  · cases h
  all_goals rw [mid_want _ _ _ _ rfl]; simp only [Mid.want, true_and, Bool.false_eq_true, false_and, or_false]; split_ifs with a c
  · exact me
  · exact me
  · exact .map (.any (only_mapM fun j _ => fair_tag (out := false) k (fun _ _ _ _ _ => id) (.inl (.inr (gave_of (not_not.1 c))))) fun _ => me)
  · exact me
  · obtain ⟨S, e, -⟩ := c
    exact .map (.any (fair_tag (out := false) k (fun _ _ _ _ _ => id) (.inl (.inr (gave_of e)))) fun _ => me)
  · exact me
theorem due_fits {H : Party G → Mark → Prop} {ns : List (Party G)} {a : Party G → Mark} {js : List (Party G)} {olds : List Mark}
    (h : List.Forall₂ (fun j y => j ∉ ns → H j y) js olds) (u : ∀ j ∈ ns, H j (a j)) : List.Forall₂ H js (dueOf js ns olds a) := by
  induction h with
  | nil => exact .nil
  | @cons j y _ _ x _ ih =>
    refine .cons ?_ ih
    by_cases c : j ∈ ns
    · simp only [if_pos c]; exact u j c
    · simp only [if_neg c]; exact x c
/-- The places of tags that were read before the draw at a close of party i. -/
def Before (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) : Places G := fun o l' a b v' =>
  Sent s o l' a b v' ∨ l' = l ∧ v' = v ∧ (a = i ∧ o = κ b ∨ b = i ∧ a ∉ news s l v S i κ)
theorem due_both {m ε n l v S i κ} (k : Tidy s.toChest) (hi : i ∉ gone s) (h : Twin (Before s l v S i κ) d T T')
    (up : ∀ o l' a b v', Before s l v S i κ o l' a b v' → ok o l' a b v') (me : ∀ o j, ok o l j i v) :
    Up ((others S i).mapM fun j => tagOf W s.toChest i κ l j false v) T (dueUp false m ε W s d i κ l v S (n, fun _ => none)) T'
      fun a T a' T' => a = a'.1.1 ∧ a'.2.2 = (fun _ => none) ∧ Twin ok a'.1.2 T T' := by
  unfold dueUp; dsimp only
  by_cases c : s.Gave l v i ∨ news s l v S i κ = []
  · rw [if_pos c, ← lifted_mapM, ← id_map (List.mapM (m := Low G) _ _), lifted_map, id_map (lifted ..)]
    exact .map ((both' (only_mapM fun j _ => fair_tag (out := false) k (fun _ _ _ _ _ u => up _ _ _ _ _ (.inl u)) (me _ j)) (h.mono up)).mono fun _ _ _ _ x => ⟨x.1, rfl, x.2⟩)
  rw [if_neg c]
  set ns := news s l v S i κ with hn
  refine Sim.right (Sim.mapR (fun pre u U T' => Twin (Before s l v S i κ) d U T' ∧
    List.Forall₂ (fun j y => j ∉ ns → Gives U y (tagOf W s.toChest i κ l j false v)) pre u) _ ⟨h, .nil⟩ fun j _ pre u U T' x => ?_) fun U olds T' x => ?_
  · split_ifs with e
    · exact .pure ⟨x.1, List.rel_append x.2 (.cons (fun n => (n e).elim) .nil)⟩
    · exact (right (fair_tag (out := false) k (fun _ _ _ _ _ => .inl) (.inr ⟨rfl, rfl, .inr ⟨rfl, e⟩⟩)) quiet_tag x.1).mono fun _ _ _ _ y =>
        ⟨y.1, List.rel_append (x.2.imp fun _ _ w n => (w n).ext y.2.1) (.cons (fun _ => y.2.2) .nil)⟩
  let e (j : Party G) : Spots G := ownCell (κ j) κ.new l j i v
  have inj : Injective e := fun _ _ u => (Extra.mark.inj (Sum.inr.inj (Sum.inl.inj u))).2.2.1
  have free (j) (mj : j ∈ ns) : U (e j) = none := by
    by_contra w
    obtain ⟨mo, nj, ng⟩ := mem_news.1 mj
    rcases x.1.unread _ _ _ _ _ _ w with ((g | g) | g | g) | ⟨-, -, g | g⟩
    exacts [ng g, c (.inl g), nj g, hi g, (Finset.mem_erase.1 (mem_others.1 mo)).1 g.1, g.2 mj]
  let F (a : Party G → Mark) := puts (V := Below G) e (fun j a => a j) U a ns
  have fill (u : Low G Bool) : avg (unif (Party G → Mark)) (fun a => lazy (belowLaw G) u (F a) true) = lazy (belowLaw G) u U true :=
    fill_all (ν := belowLaw G) (X := Party G → Mark) (Y := Mark) inj (fun j a => a j) (fun j a y => update a j y) (fun _ y => y) (fun _ _ => rfl)
      (fun _ => PMF.map_id _) (fun _ _ _ => update_self ..) (fun _ _ _ => by simp) (fun _ _ _ _ u => update_of_ne u ..) u
      ((nodup_others S i).filter _) free
  have off (a z) (w : ∀ j ∈ ns, e j ≠ z) : F a z = U z := puts_off w
  have fin (a : Party G → Mark) (n' : ℕ) : Up ((others S i).mapM fun j => tagOf W s.toChest i κ l j false v) (F a)
      (Prog.ret ((dueOf (others S i) ns olds a, drawnBy d l v i κ ns a), ((n', fun _ => none) : Written G))) T'
      fun a T a' T' => a = a'.1.1 ∧ a'.2.2 = (fun _ => none) ∧ Twin ok a'.1.2 T T' := by
    have ext : Common.Ext U (F a) := fun z w y => by rw [off a z fun j mj u => by subst u; rw [free j mj] at y; cases y]; exact y
    rw [← bind_pure (List.mapM _ _)]
    refine known_marks (due_fits (a := a) (x.2.imp fun _ _ w n => (w n).ext ext) fun j mj => ?_) (.pure ⟨rfl, rfl, ?_⟩)
    · exact gives_good k (fun u => hi (mem_gone.2 u)) (fun u => (mem_news.1 mj).2.1 (mem_gone.2 u)) (puts_at inj mj)
    refine ⟨fun z p => (off a z fun j _ u => by subst u; exact p).trans (x.1.plain z p), fun o n₀ l' j i' v' => ?_,
      fun _ _ _ _ => (off a _ fun _ _ u => by cases u).trans (x.1.cover ..), fun _ _ _ _ => (off a _ fun _ _ u => by cases u).trans (x.1.hash ..),
      fun o n₀ l' j i' v' w => ?_⟩
    · unfold drawnBy; dsimp only
      split_ifs with y
      · obtain ⟨rfl, mj, y, y'⟩ := y; cases y; cases y'; exact puts_at inj mj
      · rw [off a _ fun k mk u => y (by cases u; exact ⟨rfl, mk, rfl, rfl⟩)]; exact x.1.mark ..
    · by_cases y : ∃ k ∈ ns, e k = tagCell o l' j i' n₀ v'
      · obtain ⟨k, -, y⟩ := y; cases y; exact me ..
      · rw [off a _ fun k mk u => y ⟨k, mk, u⟩] at w; exact up _ _ _ _ _ (x.1.unread _ _ _ _ _ _ w)
  simp only [Bool.false_eq_true, if_false]
  split_ifs
  · exact Sim.drawR _ (fun z => F z.2) (fun u => (avg_map ..).trans (fill u)) fun z _ =>
      Sim.drawR _ (fun _ => F z.2) (fun _ => avg_const ..) fun _ _ => fin z.2 _
  · exact Sim.drawR _ F fill fun a _ => fin a n
theorem close_real (h : s.held = []) (i κ l v S last msg) : @Mid.close G W s (now s) false i κ l v S last msg =
    ((others S i).mapM fun j => tagOf W s.toChest i κ l j true v) >>= fun give => ((others S i).mapM fun j => tagOf W s.toChest i κ l j false v) >>= fun due =>
    (if last then ((others S i).zip due).mapM fun y => look (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2)) else pure []) >>= fun hashes =>
    look (.base (.cover l (total due) v (number κ.new i))) >>= fun pad =>
    pure ((give, hashes, under pad (List.replicate 48 0 ++ msg)), if s.Gave l v i then s else formedBy s l v S i κ []) := by
  rw [close_eq]
  refine congrArg _ (funext fun give => congrArg _ (funext fun due => ?_))
  by_cases c : s.Gave l v i <;> cases last <;> simp [c, h, formedBy]
def Twinned (s : Mid G) (T : Tab (Below G)) (t : (Mid G × Picks G) × Written G) (T' : Tab (Joint G)) : Prop :=
  t.1.1 = s ∧ t.2.2 = (fun _ => none) ∧ s.held = [] ∧ Tidy s.toChest ∧ Twin (Sent s) t.1.2 T T'
theorem drawing_step {m ε} (x : Svc G) {t} (r : Twinned s T t T') :
    Up (wary W false x s) T (jointHost false m ε W x t) T' fun a T a' T' => a.1 = a'.1 ∧ Twinned a.2 T a'.2 T' := by
  obtain ⟨⟨s', d⟩, n, w⟩ := t
  obtain ⟨e₁, e₂, hh, k, h⟩ := r
  obtain rfl : s = s' := e₁.symm
  obtain rfl : w = fun _ => none := e₂
  by_cases f : isClose x
  swap
  · replace f := eq_false_of_ne_true f
    rw [joint_other _ f, wary_other f, ← id_map (mid W true true false x s), lifted_map, id_map (lifted ..)]
    refine .map ((both (other_obeys f k) h).mono ?_)
    rintro a _ _ _ ⟨rfl, u, y⟩
    exact ⟨rfl, rfl, rfl, u.held.trans hh, u.tidy, y.mono fun _ _ _ _ _ => Or.imp (.imp u.met.2 u.gave.2) (.imp u.gone u.gone)⟩
  rcases not_flat (fun c => by rw [flat_other c] at f; cases f) with ⟨x, rfl⟩ | ⟨i, κ, ⟨x, rfl⟩ | ⟨l, v, S, last, msg, rfl⟩ | ⟨v, S, y, rfl⟩ | ⟨v, j, y, rfl⟩⟩
  any_goals cases f
  rw [joint_close]; simp only [wary]
  split_ifs with c
  · exact .pure ⟨rfl, rfl, rfl, hh, k, h⟩
  have hi : i ∉ gone s := fun u => c (.inl u)
  have ag : Fine s l v S i κ := of_not_not fun u => c (.inr u)
  rw [close_real hh]; unfold closeUp
  set s' := if s.Gave l v i then s else formedBy s l v S i κ [] with e
  have me : s'.formed.lookup (l, v, i) = some (S, κ) := by rw [e]; split_ifs with c; exacts [own_set ag c, formed_new]
  have up {o l' v' a b} (g : Sent s o l' a b v') : Sent s' o l' a b v' := by
    rw [e]; split_ifs with c; exacts [g, g.imp_left (.imp (met_up c) fun g => gave_formedBy.2 (.inr g))]
  have hh' : s'.held = [] ∧ Tidy s'.toChest := by rw [e]; split_ifs; exacts [⟨hh, k⟩, ⟨hh, k⟩]
  rw [← lifted_mapM]
  refine (both' (ok := Before s l v S i κ) (only_mapM fun j _ => fair_tag (out := true) k (fun _ _ _ _ _ => .inl)
    (.inr ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩)) (h.mono fun _ _ _ _ _ => .inl)).bind ?_
  rintro give T _ T' ⟨rfl, h⟩
  refine (due_both (ok := Sent s') k hi h ?_ fun _ _ => .inl (.inr (gave_of me))).bind ?_
  · rintro o l' a b v' (g | ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, -⟩⟩)
    exacts [up g, .inl (.inl (met_of me b)), .inl (.inr (gave_of me))]
  rintro due T ⟨⟨_, d'⟩, n', _⟩ T' ⟨rfl, rfl, h⟩
  refine Sim.bind (P := fun a T a' T' => a = a' ∧ Twin (Sent s') d' T T') ?_ ?_
  · cases last
    · exact .pure ⟨rfl, h⟩
    · have := both' (p := ((others S i).zip due).mapM fun y => look (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2)))
        (only_mapM fun y _ => ⟨.inr (.inr (.inr ⟨_, _, _, _, rfl⟩)), fun _ => trivial⟩) h
      rw [lifted_mapM] at this
      exact this
  rintro hashes T _ T' ⟨rfl, h⟩
  refine Sim.bind (both' (p := look (.base (.cover l (total due) v (number κ.new i)))) ⟨.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)), fun _ => trivial⟩ h) ?_
  rintro pad T _ T' ⟨rfl, h⟩
  exact .pure ⟨rfl, rfl, rfl, hh'.1, hh'.2, h⟩
theorem drawing : Drawing := fun G W B m ε => by
  rw [redraw_eq, hosted_eq]
  refine lazy_of_sim _ fun K => .draw _ fun x _ => ?_
  refine (Sim.serve (fun _ => false) (fun _ => false) (fun _ => Twinned) (fun _ x _ _ _ _ _ r => drawing_step x r) (B ()) 0 _ _ _ _ (calls_none _) (calls_none _)
    (by exact ⟨rfl, rfl, rfl, (kept_start K x).tidy, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ e => (e rfl).elim⟩)).mono ?_
  rintro r _ r' _ ⟨e, -, u, -⟩
  rw [e, u]
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Seal
