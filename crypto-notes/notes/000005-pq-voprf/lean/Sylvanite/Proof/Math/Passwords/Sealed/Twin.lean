import Sylvanite.Proof.Math.Passwords.Sealed.TwinWay
/-! The layer that shows stand-ins is the layer that seals them, under other names. -/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Model Harden Web
open Sylvanite.Comp hiding pure
variable {K St SK α ι : Type}

def ended (o : Except Why (Way.Next St) × Desk × Ways K St) : Out × Ways K St :=
  (some (o.1.map fun | .send e => Seen.send e.msg | .passed n => .passed n.2.2.1 | .done k => .done k,
      o.2.1.written, o.2.1.stored),
    match o.1 with
    | .ok (.send e) => { o.2.2 with jobs := o.2.2.jobs ++ [some e] }
    | .ok (.passed n) => { o.2.2 with renewals := o.2.2.renewals ++ [some n] }
    | _ => o.2.2)

def Closing (v : Veil) (J : List (Option (Errand St))) (Q : Way.Next St → Way.Next St → Prop) (o o' : Out × Ways K St) : Prop :=
  ∃ t, NamedAt v J t ∧ (o = (none, t.rename v.other) ∧ o' = (none, t) ∨
    ∃ r r' d, ExRel Q r r' ∧ o = ended (r, d, t.rename v.other) ∧ o' = ended (r', d, t))

def Rn (x x' : Ways K St × Veil) : Prop := x = (x'.1.rename x'.2.other, x'.2.swap) ∧ Named x'.2 x'.1
theorem rn_init : Rn (K := K) (St := St) ({}, {}) ({}, {}) := ⟨rfl, nofun, nofun, nofun, nofun, nofun⟩

def Twins (o o' : α × Ways K St × Veil) : Prop := (¬ o.2.2.Whole ∧ ¬ o'.2.2.Whole) ∨ o.1 = o'.1 ∧ Rn o.2 o'.2

theorem Twins.of {a a' : α} {w w' : Ways K St} {u u' : Veil} (e : u = u'.swap)
    (h : u'.Whole → a = a' ∧ w = w'.rename u'.other ∧ Named u' w') : Twins (a, w, u) (a', w', u') := by
  by_cases x : u'.Whole
  · obtain ⟨a, b, c⟩ := h x; exact .inr ⟨a, Prod.ext b e, c⟩
  · exact .inl ⟨e ▸ mt u'.whole_swap.1 x, x⟩

variable {v : Veil} {w : Ways K St} {b g} {Q : Way.Next St → Way.Next St → Prop}

theorem fin_Z {J s} {p p' : Way K St SK _} (z : Z v J b g s p p' Q) :
    Alike (Closing v J Q) (ended <$> p.run (s.1, s.2.rename v.other)) (steer b g (ended <$> p'.run s)) := by
  rw [steer_map]
  refine z.run.map ?_
  rintro ⟨r, _⟩ ⟨r', d, t⟩ ⟨⟨⟩, h, q⟩
  exact ⟨t, h, .inr ⟨r, r', d, q, rfl, rfl⟩⟩

theorem run_Z (h : Named v w) (d) {p p' : Way K St SK _} (z : ∀ s, NamedAt v w.jobs s.2 → Z v w.jobs b g s p p' Q) :
    Alike (Closing v w.jobs Q) ((w.rename v.other).run d p) (steer b g (w.run d p')) := fin_Z (z (_, w) ⟨h, rfl⟩)

theorem start_Z (h : Named v w) (tenant c d) {p p' : _ → _ → Way K St SK _}
    (z : ∀ c W s, NamedAt v w.jobs s.2 → Z v w.jobs b g s (p c W) (p' c W) Q) :
    Alike (Closing v w.jobs Q) ((w.rename v.other).start tenant c d p) (steer b g (w.start tenant c d p')) := by
  unfold Ways.start
  rw [steer_bind, steer_own]
  refine (Alike.refl' _).bind ?_
  rintro (_ | W) _ rfl
  · exact (steer_pure b g _).symm ▸ .pure ⟨w, ⟨h, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  · exact run_Z h d (z _ W)

theorem Closing.idle {t : Ways K St} {J} (h : NamedAt v J t) : Closing v J Q (none, t.rename v.other) (none, t) := ⟨t, h, .inl ⟨rfl, rfl⟩⟩

theorem Closing.asks {J} {o o' : Out × Ways K St} (h : Closing v J AskAs o o') : o.1 = o'.1 ∧ o.2 = o'.2.rename v.other ∧ Named v o'.2 := by
  obtain ⟨t, h, ⟨rfl, rfl⟩ | ⟨_ | _, _ | _, d, q, rfl, rfl⟩⟩ := h
  · exact ⟨rfl, rfl, h.1⟩
  · cases q; exact ⟨rfl, rfl, h.1⟩
  · exact q.elim
  · exact q.elim
  obtain ⟨rfl, _, _, _, _, _, _, _, rfl⟩ := q
  refine ⟨rfl, by simp only [ended, Ways.rename, List.map_append]; rfl, { h.1 with jobs := fun e c => ?_ }⟩
  exact (List.mem_append.1 c).elim (h.1.jobs e) fun c => by cases List.mem_singleton.1 c; trivial

theorem Closing.sets {P} {o o' : Out × Ways K St} (h : Closing v w.jobs (SetAs P) o o') : o.1 = o'.1 ∧
    (((w.rename v.other).fresh o.2 = [] ∧ w.fresh o'.2 = [] ∧ o.2 = o'.2.rename v.other ∧ Named v o'.2) ∨
    ∃ p k k', P p k k' ∧ (w.rename v.other).fresh o.2 = [k] ∧ w.fresh o'.2 = [k'] ∧ ∀ u, v.Grows u → u.Sized → u.Whole →
      u.other k' = k → p.elim (fun _ => k' ∈ u.plain) (fun _ => u.Known k') → o.2 = o'.2.rename u.other ∧ Named u o'.2) := by
  have idle {t : Ways K St} (h : NamedAt v w.jobs t) : (w.rename v.other).fresh (t.rename v.other) = [] ∧ w.fresh t = [] ∧
      t.rename v.other = t.rename v.other ∧ Named v t := ⟨by simp only [Ways.fresh, Ways.rename, h.2, List.drop_length, List.filterMap_nil], by simp [Ways.fresh, h.2], rfl, h.1⟩
  obtain ⟨t, h, ⟨rfl, rfl⟩ | ⟨_ | _, _ | _, d, q, rfl, rfl⟩⟩ := h
  · exact ⟨rfl, .inl (idle h)⟩
  · cases q; exact ⟨rfl, .inl (idle h)⟩
  · exact q.elim
  · exact q.elim
  obtain ⟨a, m, kr, p, r, k, rfl, rfl, q⟩ := q
  refine ⟨rfl, .inr ⟨p, k, _, q, by simp [Ways.fresh, Ways.rename, ended, h.2, Errand.key],
    by simp [Ways.fresh, ended, h.2, Errand.key], fun u gr s x e y => ⟨?_, { h.1.grows gr s with jobs := fun j c => ?_ }⟩⟩⟩
  · rw [← h.1.same gr s x, ← e]
    simp only [ended, Ways.rename, List.map_append]; rfl
  · exact (List.mem_append.1 c).elim ((h.1.grows gr s).jobs j) fun c => by
      cases List.mem_singleton.1 c; cases p <;> exact y

theorem Closing.ends {J} {own : Bool} {a : α} {o o' : Out × Ways K St} (h : Closing v J (EndAs v own) o o') :
    Twins ((a, o.1.map (Prod.map (Except.map (v.swap.hide false)) id)), o.2,
        { v.swap with plain := (if own then (Out.key o.1).toList else []) ++ v.swap.plain })
      ((a, o'.1.map (Prod.map (Except.map (v.hide true)) id)), o'.2,
        { v with plain := (if own then (Out.key o'.1).toList else []) ++ v.plain }) := by
  have gr (l) : v.Grows { v with plain := l ++ v.plain } := ⟨List.prefix_rfl, List.subset_append_right ..⟩
  obtain ⟨t, h, ⟨rfl, rfl⟩ | ⟨_ | _, _ | _, d, q, rfl, rfl⟩⟩ := h
  · exact .of rfl fun _ => ⟨rfl, rfl, h.1.grows (gr _) h.1.sized⟩
  · cases q; exact .of rfl fun _ => ⟨rfl, rfl, h.1.grows (gr _) h.1.sized⟩
  · exact q.elim
  · exact q.elim
  obtain ⟨k, k', a₁, a₂, q⟩ := q
  let u : Veil := { v with plain := (if own then [k'] else []) ++ v.plain }
  have key (x : u.Whole) : v.swap.other k = k' ∧ k = v.other k' ∧ (k'.length ≤ 32 → u.Known k') ∧ (own → k' ∈ u.plain) := by
    cases own
    · obtain ⟨rfl, y⟩ := a₂ nofun
      exact ⟨y.back h.1.sized x, rfl, fun _ => y, nofun⟩
    · cases a₁ rfl
      have m : k ∈ u.plain := List.mem_cons_self
      exact ⟨Veil.other_plain (v := u.swap) (u.whole_swap.2 x) m, (Veil.other_plain x m).symm, fun l => .inl ⟨m, l⟩, fun _ => m⟩
  have eq : (if own then [k] else []) = if own then [k'] else [] := by cases own; exacts [rfl, a₁ rfl ▸ rfl]
  have inv := h.1.grows (v' := u) (gr _) h.1.sized
  obtain ⟨rfl, rfl⟩ | ⟨_, _, mv, rfl, rfl, l, m⟩ := q
  · exact .of (u' := u) (congrArg (fun l => Veil.mk _ (l ++ _)) eq) fun x =>
      ⟨congrArg (fun k => (a, some (Except.ok (Seen.done k), _))) (key x).1, rfl, inv⟩
  · refine .of (u' := u) (congrArg (fun l => Veil.mk _ (l ++ _)) eq) fun x =>
      ⟨congrArg (fun k => (a, some (Except.ok (Seen.passed k), _))) (key x).1, ?_, { inv with renewals := fun n c => ?_ }⟩
    · simp only [ended, Ways.rename, List.map_append, (key x).2.1]; rfl
    · exact (List.mem_append.1 c).elim (inv.renewals n) fun c => by
        cases List.mem_singleton.1 c
        exact ⟨(key x).2.2.1 l, fun o e => (m o e).2 ▸ (key x).2.2.2 (m o e).1⟩

variable [Raid.Channel] (shape : Bytes → Option Shape) (tenant : Bytes) (tested : Bytes → Bool)

def seals (c : Cfg) (W : Web K) (a x k : Bytes) : Way K St SK (Way.Next St) := do
  Way.luck
  let (m, j) ← Way.opens (.call (.enrol c a x x))
  pure (.send ⟨a, m, W.key.1, .set (.inr j) ⟨W.key.1, W.stretch, m.take 32, k⟩⟩)

theorem enrol_norm (c d a) (w : Ways K St) : let P (t : Ways K St) := t.drawn = w.drawn ∧ t.keys = w.keys ∧ t.records = w.records
    (∃ o, ∀ t, P t → t.step (SK := SK) shape tenant (.enrol c d a none) = pure (o, t)) ∨ ∃ c' W d', ∀ t, P t →
      t.step (SK := SK) shape tenant (.enrol c d a none) =
        .query (.own (.rand 32)) fun k => ended <$> (seals c' W a k k).run (d', t) := by
  intro P
  simp only [Ways.step, Ways.start]
  by_cases dr : w.drawn
  swap; · exact .inl ⟨none, fun t h => if_pos ⟨trivial, by simp [h.1, dr]⟩⟩
  have web : ∃ r, ({ c with tenant }.web w.keys : Party K St SK _).run = pure r := by
    unfold Cfg.web check
    split
    · cases w.keys[c.key]? <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨_ | W, web⟩ := web
  · exact .inl ⟨none, fun t h => by rw [if_neg (by simp [h.1, dr]), h.2.1, web]; rfl⟩
  obtain ⟨r, d', rd⟩ : ∃ r d', (ready : Web.Act K St SK _).run { d with written := [], stored := false } = pure (r, d') := by
    obtain ⟨g, e⟩ := Deskly.ready'; exact ⟨_, _, e ..⟩
  have go (t : Ways K St) (p : Way K St SK (Way.Next St)) : t.run d (Ways.sized [a] >>= fun _ => Way.own ready >>= fun _ => p) =
      if [a].any (2 ^ 20 ≤ ·.length) then pure (ended (.error (some .malformed), { d with written := [], stored := false }, t))
      else ended <$> (match (generalizing := false) r with | .ok _ => p.run (d', t) | .error e => pure (.error e, d', t)) := by
    unfold Ways.sized
    split; · rfl
    refine congrArg (ended <$> ·) ?_
    rw [pure_bind, tw_bind]
    erw [show (Way.own ready : Way K St SK _).run (_, t) = (fun o => (o.1, o.2, t)) <$> Acts.own (ready.run _) from rfl, rd]
    cases r <;> rfl
  have red (t : Ways K St) (h : P t) {X Y : Acts Loud Loud.Ans K St SK _} {k : _ → Acts Loud Loud.Ans K St SK (Out × Ways K St)}
      (e : k (.ok W) = Y) : (if True ∧ (!t.drawn) = true then X else
        Acts.own ({ c with tenant }.web t.keys : Party K St SK _).run >>= k) = Y := by
    rw [if_neg (by simp [h.1, dr]), h.2.1, web]; exact e
  by_cases z : [a].any (2 ^ 20 ≤ ·.length)
  · exact .inl ⟨some (.error (some .malformed), [], false), fun t h => red t h ((go t _).trans ((if_pos z).trans rfl))⟩
  rcases r with e | _
  · exact .inl ⟨some (.error e, d'.written, d'.stored), fun t h => red t h ((go t _).trans ((if_neg z).trans rfl))⟩
  by_cases y : d.get = .fails
  · exact .inl ⟨some (.error none, d'.written, d'.stored), fun t h => red t h ((go t _).trans ((if_neg z).trans
      (by dsimp only; rw [if_pos y]; rfl)))⟩
  by_cases x : (w.records a).isSome
  · exact .inl ⟨some (.error (some .conflict), d'.written, d'.stored), fun t h => red t h ((go t _).trans ((if_neg z).trans
      (by dsimp only; rw [if_neg y, h.2.2, if_pos x]; rfl)))⟩
  have fin (t : Ways K St) : (Way.set shape { c with tenant } W a none none : Way K St SK _).run (d', t) =
      if d'.faults.headD false then pure (.error none, { d' with faults := d'.faults.tail }, t) else .query (.own (.rand 32)) fun k =>
        (seals { c with tenant } W a k k).run ({ d' with faults := d'.faults.tail }, t) := by
    obtain ⟨_, _, _, _, _, _ | ⟨_ | _, fl⟩, _, _, _⟩ := d' <;> rfl
  by_cases f : d'.faults.headD false
  · exact .inl ⟨some (.error none, d'.written, d'.stored), fun t h => red t h ((go t _).trans ((if_neg z).trans
      (by dsimp only; rw [if_neg y, h.2.2, if_neg x, fin, if_pos f]; rfl)))⟩
  · exact .inr ⟨{ c with tenant }, W, { d' with faults := d'.faults.tail }, fun t h => red t h ((go t _).trans ((if_neg z).trans
      (by dsimp only; rw [if_neg y, h.2.2, if_neg x, fin, if_neg f]; rfl)))⟩

variable {v : Veil} {w : Ways K St} (h : Named v w) (x : v.Whole)
include h

theorem twin_plain (q : Op) (hq : ¬ q matches .enrol .. | .renew .. | .answer ..) :
    Alike (fun o o' => o.1 = o'.1 ∧ o.2 = o'.2.rename v.other ∧ Named v o'.2)
      ((w.rename v.other).step (SK := SK) shape tenant q) (w.step shape tenant q) := by
  cases q <;> dsimp only [Ways.step]
  case enrol | renew | answer => exact (hq rfl).elim
  case key =>
    refine (Alike.refl' _).bind ?_
    rintro (_ | ⟨_, _⟩) _ rfl
    exacts [.pure ⟨rfl, rfl, h⟩, (Alike.refl' _).map (by rintro _ _ rfl; exact ⟨rfl, rfl, { h with }⟩)]
  case load =>
    refine (Alike.refl' _).bind ?_
    rintro _ _ rfl
    exact (Alike.refl' _).map (by rintro _ _ rfl; exact ⟨rfl, rfl, { h with }⟩)
  case corrupt | send => exact (Alike.refl' _).map (by rintro _ _ rfl; exact ⟨rfl, rfl, { h with }⟩)
  case draw =>
    split
    exacts [(Alike.refl' _).map (by rintro _ _ rfl; exact ⟨rfl, rfl, { h with }⟩), .pure ⟨rfl, rfl, h⟩]
  case check | change =>
    erw [show (w.rename v.other).drawn = w.drawn from rfl]
    split; · exact .pure ⟨rfl, rfl, h⟩
    exact (start_Z (b := false) (g := id) h _ _ _ fun c W s h => (Z.sized _ h).next fun _ _ h => (Z.own' _ h).next fun _ _ h =>
      test_Z h ..).mono fun _ _ => Closing.asks
  case steal a =>
    erw [show (w.rename v.other).records = w.records from rfl]
    split
    swap; · exact .pure ⟨rfl, rfl, h⟩
    rename_i i _
    have kn : v.Known ((w.made[i]?.map (·.secret)).getD []) ∧ ((w.rename v.other).made[i]?.map (·.secret)).getD [] =
        v.other ((w.made[i]?.map (·.secret)).getD []) := by
      simp only [Ways.rename, List.getElem?_map]
      rcases e : w.made[i]? with _ | r
      · exact ⟨.inr (.inr (by simp)), (List.length_eq_zero_iff.1 (Veil.other_length h.sized [])).symm⟩
      · exact ⟨h.made r (List.mem_of_getElem? e), rfl⟩
    refine (Alike.refl' _).map ?_
    rintro y _ rfl
    refine ⟨rfl, by rw [kn.2]; cases y <;> rfl, { h with stolen := List.forall_mem_append.2 ⟨fun z c => ?_, h.stolen⟩ }⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 c; exact kn.1
  case plant => exact .pure ⟨rfl, rfl, { h with }⟩
  case restore i =>
    erw [show (w.rename v.other).past = w.past from rfl]
    cases w.past[i]? <;> exact .pure ⟨rfl, rfl, { h with }⟩

include x in
theorem twin_answer (d j src cl) : Alike (fun o o' => o.1.1 = o'.1.1 ∧
      ∃ J, Closing v J (EndAs v (w.jobs[j]?.join.any (·.number = none))) (o.1.2, o.2) (o'.1.2, o'.2))
    ((w.rename v.other).step (SK := SK) shape tenant (.answer d j src cl)) (w.step shape tenant (.answer d j src cl)) := by
  dsimp only [Ways.step]
  have e₀ : (w.rename v.other).jobs[j]?.join = w.jobs[j]?.join.map (Errand.rename v.other) := by
    simp only [Ways.rename, List.getElem?_map]; rcases w.jobs[j]? with _ | _ | _ <;> rfl
  rw [e₀]
  rcases he : w.jobs[j]?.join with _ | e
  · exact .pure ⟨rfl, _, .idle ⟨h, rfl⟩⟩
  have ok := h.jobs e (List.mem_of_getElem? (Option.join_eq_some_iff.1 he))
  have n : (e.rename v.other).number = e.number := by obtain ⟨_, _, _, _ | _⟩ := e <;> rfl
  dsimp only [Option.map_some, Option.elim_some]
  erw [show (w.rename v.other).holds (e.rename v.other).kref = w.holds e.kref from rfl]
  refine if c : _ then by erw [if_pos c, if_pos c]; exact .pure ⟨rfl, _, .idle ⟨h, rfl⟩⟩ else ?_
  erw [if_neg c, if_neg c]
  have h' : Named v { w with jobs := w.jobs.set j none } :=
    { h with jobs := fun z m => h.jobs z ((List.mem_or_eq_of_mem_set m).resolve_right (by simp)) }
  have e₁ : { w.rename v.other with jobs := (w.rename v.other).jobs.set j none } =
      Ways.rename v.other { w with jobs := w.jobs.set j none } := by simp only [Ways.rename, List.map_set]; rfl
  rw [e₁]
  unfold Ways.answer
  rw [n]
  extract_lets rest rest'
  have r (y z a) : Alike (fun o o' : (Option (Except Why Bytes) × Out) × _ => o.1.1 = o'.1.1 ∧
      ∃ J, Closing v J (EndAs v ((some e).any (·.number = none))) (o.1.2, o.2) (o'.1.2, o'.2))
      (Prod.map (a, ·) id <$> rest y z) (Prod.map (a, ·) id <$> rest' y z) := by
    refine (run_Z (b := false) (g := id) h' d fun s hs => ?_).map fun _ _ y => ⟨rfl, _, y⟩
    by_cases c : e.number = none <;> simp only [c, if_true, if_false, Option.any_some, decide_true, decide_false, Bool.false_eq_true]
    exacts [own_Z hs ok x .., raid_Z hs ok c ..]
  split
  · refine (Alike.refl' _).bind ?_
    rintro (_ | ⟨_, _⟩) _ rfl <;> exact r ..
  · exact (Alike.refl' _).bind (by rintro _ _ rfl; exact r ..)
  · split
    exacts [(Alike.refl' _).bind (by rintro _ _ rfl; exact r ..), r ..]
  all_goals exact r ..

include x in
theorem twin_enrol (c d a pw) : Alike Twins
    (Ways.veiled (SK := SK) shape tenant tested false false (.enrol c d a pw) (w.rename v.other, v.swap))
    (Ways.veiled shape tenant tested true true (.enrol c d a pw) (w, v)) := by
  simp only [Ways.veiled, steer_false]
  by_cases test : pw = none ∧ tested a
  · simp only [if_pos test]
    obtain ⟨rfl, -⟩ := test
    rcases enrol_norm (SK := SK) shape tenant c d a w with ⟨o, e⟩ | ⟨c', W, d', e⟩
    · simp only [e w ⟨rfl, rfl, rfl⟩, e (w.rename v.other) ⟨rfl, rfl, rfl⟩, steer_pure, pure_bind]
      refine .query (.own (.rand 32)) fun _ _ => .pure (.of ?_ fun _ => ?_) <;>
        simp only [Ways.fresh, List.drop_length, List.filterMap_nil, List.map_nil, List.append_nil]
      exact ⟨trivial, trivial, h⟩
    rw [e w ⟨rfl, rfl, rfl⟩, e (w.rename v.other) ⟨rfl, rfl, rfl⟩]
    refine .swap (k := fun x y => ended <$> (seals c' W a y y).run (d', w.rename v.other) >>= _)
      (k' := fun y x => steer true (fun _ => y) (ended <$> (seals c' W a x x).run (d', w)) >>= _) fun x y lx ly => ?_
    refine (fin_Z (hidden_Z (s := (d', w)) ⟨h, rfl⟩ c' W a (x := y) (k := x) (by simp [lx, ly]) y)).bind ?_
    rintro ⟨o, t⟩ ⟨o', t'⟩ f
    obtain ⟨e₁, ⟨a₁, a₂, a₃, a₄⟩ | ⟨p, _, _, ⟨pr, rfl, rfl⟩, a₁, a₂, a₃⟩⟩ := f.sets <;> dsimp only at e₁ a₁ a₂ a₃ ⊢ <;> rw [a₁, a₂]
    · simp only [List.map_nil, List.append_nil]
      exact .pure (.of rfl fun _ => ⟨e₁, a₃, a₄⟩)
    · refine .pure (.of (by simp [Veil.swap]) fun z => ⟨e₁, a₃ _ ⟨List.prefix_append .., fun _ => id⟩
        (List.forall_mem_append.2 ⟨h.sized, by simp [lx, ly]⟩) z (Veil.other_pair z (by simp)) ?_⟩)
      cases p; exacts [(nomatch pr), .inr (.inl (by simp))]
  simp only [if_neg test]
  refine .query (.own (.rand 32)) fun _ _ => ?_
  refine Alike.bind (Φ := Closing v w.jobs (SetAs fun _ k k' => k = k' ∧ k'.length ≤ 32)) ?_ ?_
  · dsimp only [Ways.step]
    erw [show (w.rename v.other).drawn = w.drawn from rfl, show (w.rename v.other).records = w.records from rfl]
    split; · exact .pure (.idle ⟨h, rfl⟩)
    refine start_Z h _ _ _ fun c W s h => (Z.sized _ h).next fun _ _ h => (Z.own' _ h).next fun _ _ h =>
      .ite (.stop h) (.ite (.throw h) ?_)
    cases pw
    · refine (Z.own (a := {}) (.party (SpP.rand 32)) h).bind ?_
      rintro k _ s ⟨rfl, l⟩ h
      exact (hidden_Z h c W a (by simp) k).mono fun _ _ ⟨_, _, _, _, _, _, e, e', _, y, z⟩ =>
        ⟨_, _, _, _, _, _, e, e', y.trans z.symm, z ▸ l.le⟩
    · exact (Z.own (a := {}) (.party (enrol_cost' shape W _ _ (by simp))) h).map (by
        rintro _ _ ⟨rfl, l⟩; exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, l.2⟩)
  rintro ⟨o, t⟩ ⟨o', t'⟩ f
  obtain ⟨e₁, ⟨a₁, a₂, a₃, a₄⟩ | ⟨p, _, k, ⟨rfl, l⟩, a₁, a₂, a₃⟩⟩ := f.sets <;> dsimp only at e₁ a₁ a₂ a₃ ⊢ <;> rw [a₁, a₂]
  · exact .pure (.of rfl fun _ => ⟨e₁, a₃, a₄⟩)
  · refine .pure (.of rfl fun z => ⟨e₁, a₃ _ ⟨List.prefix_rfl, List.subset_append_right ..⟩ h.sized z
      (Veil.other_plain z List.mem_cons_self) ?_⟩)
    cases p; exacts [List.mem_cons_self, .inl ⟨List.mem_cons_self, l⟩]

include x in
theorem twin_renew (c d i) (hn : ∀ n ∈ w.renewals[i]?.join, known n → v.other n.2.2.1 = n.2.2.1) : Alike Twins
    (Ways.veiled (SK := SK) shape tenant tested false false (.renew c d i) (w.rename v.other, v.swap))
    (Ways.veiled shape tenant tested true true (.renew c d i) (w, v)) := by
  simp only [Ways.veiled, steer_false, Ways.step]
  have e₀ : (w.rename v.other).renewals[i]?.join = w.renewals[i]?.join.map (Ren.rename v.other) := by
    simp only [Ways.rename, List.getElem?_map]; rcases w.renewals[i]? with _ | _ | _ <;> rfl
  rw [e₀]
  rcases he : w.renewals[i]?.join with _ | n
  · exact .pure (.of rfl fun _ => ⟨rfl, rfl, h⟩)
  have ok := h.renewals n (List.mem_of_getElem? (Option.join_eq_some_iff.1 he))
  replace hn := hn n he
  let w' := { w with renewals := w.renewals.set i none }
  have h' : Named v w' := { h with renewals := fun z m => h.renewals z ((List.mem_or_eq_of_mem_set m).resolve_right (by simp)) }
  have e₁ : { w.rename v.other with renewals := (w.rename v.other).renewals.set i none } = Ways.rename v.other w' := by
    simp only [w', Ways.rename, List.map_set]; rfl
  let u : Veil := { v with plain := ((some n).filter known).toList.map (·.2.2.1) ++ v.plain }
  have gr : v.Grows u := ⟨List.prefix_rfl, List.subset_append_right ..⟩
  dsimp only [Option.map_some, Option.elim_some]
  rw [e₁]
  refine Alike.map (Φ := Closing v w'.jobs (SetAs fun p k k' => k = v.other k' ∧ p.elim (fun _ => k' ∈ u.plain) fun _ => u.Known k'))
    (start_Z h' _ _ _ fun c W s h => (Z.own' _ h).next fun _ s h => ?_) ?_
  · obtain ⟨a, pw, k, _ | o | j⟩ := n <;> dsimp only [Ren.rename, Option.elim_none, Option.elim_some, Way.move]
    · rcases pw with _ | pw
      · exact (hidden_Z h c W a (x := v.other k) (by simp [Veil.other_length h'.sized]) _).mono
          fun _ _ ⟨_, _, _, p, _, _, e, e', r, y, z⟩ => ⟨_, _, _, _, _, _, e, e', z ▸ y, by
            cases p; exacts [(nomatch r), by rw [z]; exact ok.1.grows gr]⟩
      have : v.other k = k := hn rfl
      rw [this]
      refine (Z.own (a := {}) (.party (enrol_cost shape W _ _)) h).map ?_
      rintro _ _ ⟨rfl, l⟩
      exact ⟨_, _, _, _, _, _, rfl, rfl, by rw [l.2, this], by rw [l.2]; exact List.mem_cons_self⟩
    · refine (Z.own (a := {}) (.party (rekey_cost shape W o)) h).map ?_
      rintro _ _ ⟨rfl, l⟩
      exact ⟨_, _, _, _, _, _, rfl, rfl, by rw [l.2, Veil.other_plain x (ok.2 _ rfl)], by rw [l.2]; exact gr.2 (ok.2 _ rfl)⟩
    · refine (Z.opens (by trivial) h).map ?_
      rintro _ _ rfl
      exact ⟨_, _, _, _, ⟨_, _, _, k⟩, _, rfl, rfl, rfl, ok.1.grows gr⟩
  rintro ⟨o, t⟩ ⟨o', t'⟩ f
  refine .of (u' := u) ?_ fun z => ?_
  · refine congrArg (fun l => Veil.mk _ (l ++ _)) ?_
    by_cases k : known n
    · simp [Option.filter, k, show known (Ren.rename v.other n) = known n from rfl, Ren.rename, hn k]
    · simp [Option.filter, k, show known (Ren.rename v.other n) = known n from rfl]
  obtain ⟨e₁, ⟨-, -, a₃, a₄⟩ | ⟨p, _, k, ⟨rfl, l⟩, -, -, a₃⟩⟩ := f.sets
  exacts [⟨e₁, a₃, a₄.grows gr h.sized⟩, ⟨e₁, a₃ u gr h.sized z rfl l⟩]

omit h

theorem twin_step (q) {y y' : Ways K St × Veil} (r : Rn y y') (x : y'.2.Whole) :
    Alike Twins (Ways.veiled (SK := SK) shape tenant tested false false q y) (Ways.veiled shape tenant tested true true q y') ∨
    Bis (fun o _ => ¬ o.2.2.Whole) (Ways.veiled (SK := SK) shape tenant tested false false q y)
        (Ways.veiled shape tenant tested false false q y) ∧
      Bis (fun o _ => ¬ o.2.2.Whole) (Ways.veiled (SK := SK) shape tenant tested true true q y')
        (Ways.veiled shape tenant tested true true q y') := by
  obtain ⟨w, v⟩ := y'
  obtain ⟨rfl, h⟩ := r
  cases q
  case enrol => exact .inl (twin_enrol shape tenant tested h x ..)
  case renew c d i =>
    by_cases hn : ∀ n ∈ w.renewals[i]?.join, known n → v.other n.2.2.1 = n.2.2.1
    · exact .inl (twin_renew shape tenant tested h x c d i hn)
    simp only [not_forall] at hn
    obtain ⟨n, he, k, ne⟩ := hn
    have m := Veil.other_mem (by_contra fun c => ne (Veil.other_of c))
    have e₀ : (w.rename v.other).renewals[i]?.join = some (Ren.rename v.other n) := by
      simp only [Ways.rename, List.getElem?_map, Option.join_eq_some_iff.1 he]; rfl
    refine .inr ⟨Bis.both _ fun _ z => z.2 (v.other n.2.2.1) ?_ ((Veil.mem_both _).2 ⟨_, List.mem_map_of_mem m, .inl rfl⟩),
      Bis.both _ fun _ z => z.2 n.2.2.1 ?_ ((Veil.mem_both _).2 ⟨_, m, .inl rfl⟩)⟩
    · dsimp only
      rw [e₀, Option.filter_some, if_pos (show known (Ren.rename v.other n) = true from k)]; exact List.mem_cons_self
    · simp [show _ = some n from he, Option.filter, k]
  case answer d j src cl =>
    refine .inl ((twin_answer shape tenant h x d j src cl).map ?_)
    rintro ⟨⟨a, o⟩, t⟩ ⟨⟨_, o'⟩, t'⟩ ⟨rfl, _, f⟩
    have e : (w.rename v.other).jobs[j]?.join.any (·.number = none) = w.jobs[j]?.join.any (·.number = none) := by
      simp only [Ways.rename, List.getElem?_map]; rcases w.jobs[j]? with _ | _ | ⟨_, _, _, _ | _⟩ <;> rfl
    dsimp only
    rw [e]
    exact f.ends
  all_goals exact .inl ((twin_plain shape tenant h _ (by simp)).map fun _ _ z => .of rfl fun _ => z)

variable {Leak : Type} {M : Model Bytes H} {T : Scheme Bytes H Leak} {hard : Stretch → Bytes → Bytes → Bytes} (rates : Rate × Rate)

omit [Raid.Channel] in
theorem ev_flat {G G' RG RG'} (C : Cast G RG G' RG') (g : Game G RG ι) (t q s O l) : ev T hard ((C.flat g t).step q s) O l =
    (ev T hard ((C.step q s.1).sim (Act.over g) s.2) O l).map (Prod.map (fun o => (o.1.1, o.1.2, o.2)) id) := ev_map ..

variable (win : ∀ {K St SK}, ι × Bool → Raid.Site K St SK → Prop)

def Spoilt (s : (Ways K St × Veil) × Bool × Raid.Site K St SK) : Prop := ¬ s.1.2.Whole ∨ s.2.1 = true

theorem spoilt_keeps (r t b q s) (h : Spoilt s) : Certain T hard (Spoilt ·.2)
    (((veiling shape tenant tested r t).flat (calm shape rates @win b) (false, {})).step q s) := fun O l o c => by
  replace c := (congrArg (o ∈ PMF.support ·) (ev_flat (veiling shape tenant tested r t) (calm shape rates @win b) _ q s O l)).mp c
  obtain ⟨x, c', rfl⟩ := (PMF.mem_support_map_iff ..).1 c
  rcases h with h | h
  · exact .inl (mt (certain_over (veiled_grows tenant tested r t q s.1) _ s.2 O l x c').whole h)
  · exact .inr (Certain.over (g := calm shape rates @win b) (P := fun s : Bool × _ => s.1 = true)
      (calm_frozen shape rates @win b) _ h O l x c')

theorem twin_lift (q y y') (s : Bool × Raid.Site ..) (r : Rn y y') (wh : y'.2.Whole) (O l) :
    Lift (fun o o' => (Spoilt o.1.2 ∧ Spoilt o'.1.2) ∨ (o.1.1 = o'.1.1 ∧ Rn o.1.2.1 o'.1.2.1 ∧ o.1.2.2 = o'.1.2.2) ∧ o.2 = o'.2) 0
      (ev T hard (((veiling shape tenant tested false false).flat (calm shape rates @win false) (false, {})).step q (y, s)) O l)
      (ev T hard (((veiling shape tenant tested true true).flat (calm shape rates @win false) (false, {})).step q (y', s)) O l) := by
  refine (congrArg₂ (Lift _ 0) (ev_flat (veiling shape tenant tested false false) (calm shape rates @win false) _ q (y, s) O l)
    (ev_flat (veiling shape tenant tested true true) (calm shape rates @win false) _ q (y', s) O l)).mpr (Lift.map_iff ?_)
  rcases twin_step (SK := T.SK) shape tenant tested q r wh with z | z
  · refine (z.till shape rates @win s O l).mono ?_ le_rfl
    rintro _ _ (a | ⟨a | a, b⟩)
    exacts [.inl ⟨.inr a.1, .inr a.2⟩, .inl ⟨.inl a.1, .inl a.2⟩, .inr ⟨⟨a.1, a.2, b.1⟩, b.2⟩]
  · exact Lift.of_forall fun o c o' c' =>
      .inl ⟨.inl (certain_over z.1 _ s O l o c), .inl (certain_over z.2 _ s O l o' c')⟩

theorem twin_pr {ok} (hM : M.Pointwise ok) (A : Adv M Leak Op Op.Ans α)
    (E : α → Raid.Site T.CK T.St T.SK → Prop) :
    ((veiling shape tenant tested false false).flat (calm shape rates @win false) (false, {})).pr T hard A
        (fun a s => E a s.2.2 ∧ s.1.2.Whole ∧ s.2.1 = false) =
      ((veiling shape tenant tested true true).flat (calm shape rates @win false) (false, {})).pr T hard A
        (fun a s => E a s.2.2 ∧ s.1.2.Whole ∧ s.2.1 = false) := by
  have wh {y y' : Ways T.CK T.St × Veil} (r : Rn y y') : y.2.Whole ↔ y'.2.Whole := by rw [r.1]; exact y'.2.whole_swap
  let Φ (s t : (Ways T.CK T.St × Veil) × Bool × Raid.Site T.CK T.St T.SK) := Rn s.1 t.1 ∧ s.2 = t.2
  have U := @Flat.until _ _ α _ _ T hard _ hM
    ((veiling shape tenant tested false false).flat (calm shape rates @win false) (false, {}))
    ((veiling shape tenant tested true true).flat (calm shape rates @win false) (false, {})) Φ
  refine le_antisymm ((U Spoilt (fun _ => False) ⟨rn_init, rfl⟩ (spoilt_keeps shape tenant tested rates @win _ _ _)
    (fun _ _ => False.elim) ?_ A _ _).1 ?_) ((U (fun _ => False) Spoilt ⟨rn_init, rfl⟩ (fun _ _ => False.elim)
    (spoilt_keeps shape tenant tested rates @win _ _ _) ?_ A _ _).2 ?_)
  · rintro q ⟨y, s⟩ ⟨y', _⟩ ⟨r, ⟨⟩⟩ n - O l
    exact (twin_lift shape tenant tested rates @win q y y' s r ((wh r).1 (not_not.1 (not_or.1 n).1)) O l).mono
      (fun _ _ z => z.imp (·.1) .inr) le_rfl
  · rintro _ _ _ _ ((z | z) | z | ⟨rfl, r, e⟩) c
    exacts [(z c.2.1).elim, (nomatch c.2.2.symm.trans z), z.elim, ⟨e ▸ c.1, (wh r).1 c.2.1, e ▸ c.2.2⟩]
  · rintro q ⟨y, s⟩ ⟨y', _⟩ ⟨r, ⟨⟩⟩ - n O l
    exact (twin_lift shape tenant tested rates @win q y y' s r (not_not.1 (not_or.1 n).1) O l).mono
      (fun _ _ z => .inr (z.imp_left (·.2))) le_rfl
  · rintro _ _ _ _ (z | (z | z) | ⟨rfl, r, e⟩) c
    exacts [z.elim, (z c.2.1).elim, (nomatch c.2.2.symm.trans z), ⟨e ▸ c.1, (wh r).2 c.2.1, e ▸ c.2.2⟩]

end Sylvanite.Pw.Yard
