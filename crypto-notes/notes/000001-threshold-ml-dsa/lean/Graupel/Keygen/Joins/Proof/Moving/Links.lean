import Graupel.Keygen.Joins.Proof.Moving.Plan
import Common.Ladder.Proof.Each
/-! # Resharing under one ML-KEM key: the links of a run, and the law of the keys -/
noncomputable section
namespace Graupel.Reshare.Joins.Moving
open Classical Finset Function Common Common.Threshold Graupel.Keygen.Joins
open Graupel.Keygen.Links (Trim.Near Trim.Calm)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (ek : Seat L → kem.EK) (i : Party)

/-! ## Round 2 on the store -/
section
variable (r : ℕ) (me : Number) (tid : Digest) (caps : Number → Option kem.CT)
def pending (g : Ring kem) (k : Number) : Option (kem.CT × Pairing kem.CT × Key) :=
  (caps k).bind fun got => (g.sent r k).map fun (c, mine) =>
    let lo := if me < k then c else got; let hi := if me < k then got else c
    (got, (k, me, tid, lo, hi), F.prf mine (.pair me k tid lo hi))
def halves (d : kem.DK) (w : Number → Option (kem.CT × Pairing kem.CT × Key)) (k : Number) : Key :=
  (w k).elim 0 fun y => half F (kem.decaps d y.1) y.2.1
/-- The store after the links with the peers in S. -/
def upTo (g : Ring kem) (S : Number → Prop) : Ring kem := let w k := if S k then pending F r me tid caps g k else none
  linked g r w (halves F g.dk w)
theorem linked_none (g : Ring kem) {w : Number → Option (kem.CT × Pairing kem.CT × Key)} (e : ∀ k, w k = none) (h) : linked g r w h = g := by
  simp only [linked, e, Option.isSome_none, Bool.false_eq_true, if_false, Option.elim_none, update_eq_self]
theorem link_one (g : Ring kem) {S : Number → Prop} {k : Number} (n : ¬ S k) :
    ((caps k).elim (pure ()) fun got => (Reshare.keys (.link r me k tid got) : Reshare.Steps E L kem.CT _)).serve (answer F ek i)
      (upTo F r me tid caps g S) = pure ((), upTo F r me tid caps g fun j => S j ∨ j = k) := by
  have off {j : Number} (u : j ≠ k) : (S j ∨ j = k) = S j := propext (or_iff_left u)
  have still (e : pending F r me tid caps g k = none) : upTo F r me tid caps g (fun j => S j ∨ j = k) = upTo F r me tid caps g S := by
    refine congrArg (fun w => linked g r w (halves F g.dk w)) (funext fun j => ?_)
    by_cases u : j = k
    · subst u; rw [e, if_neg n, ite_self]
    · simp only [off u]
  have sent : (upTo F r me tid caps g S).sent r k = g.sent r k := by simp only [upTo, linked, update_self, if_neg n]; rfl
  rcases a : caps k with _ | got
  · rw [still (by simp only [pending, a]; rfl)]; rfl
  refine (serve_call ..).trans (congrArg (fun g => pure ((), g)) ?_)
  show Option.elim ((upTo F r me tid caps g S).sent r k) _ _ = _
  rw [sent]
  rcases b : g.sent r k with _ | ⟨c, mine⟩
  · exact (still (by simp only [pending, a, b]; rfl)).symm
  have p : pending F r me tid caps g k = some (got, (k, me, tid, if me < k then c else got, if me < k then got else c),
      F.prf mine (.pair me k tid (if me < k then c else got) (if me < k then got else c))) := by simp only [pending, a, b]; rfl
  have put_eq {β : Type} (f : ℕ → Number → β) (a b : Number → β) (v) (e : ∀ j, update a k v j = b j) :
      Reshare.put (update f r a) r k v = update f r b := by rw [Reshare.put, update_self, update_idem, funext e]
  refine congrArg₂ (fun s m => ({ g with sent := s, made := m } : Ring kem)) (put_eq _ _ _ _ fun j => ?_) (put_eq _ _ _ _ fun j => ?_)
  all_goals by_cases u : j = k
  · subst u; simp only [update_self, or_true, if_true, p, Option.isSome_some]
  · simp only [update_of_ne u, off u]
  · subst u; simp only [update_self, or_true, if_true, p, halves, Option.elim_some]; rfl
  · simp only [update_of_ne u, off u, halves]
theorem link_each (g : Ring kem) {n : ℕ} (ι : Fin n → Number) (inj : Injective ι) : ∀ S : Number → Prop, (∀ a, ¬ S (ι a)) →
    (each n fun a => (caps (ι a)).elim (pure ()) fun got => (Reshare.keys (.link r me (ι a) tid got) : Reshare.Steps E L kem.CT _)).serve
      (answer F ek i) (upTo F r me tid caps g S) = pure (fun _ => (), upTo F r me tid caps g fun j => S j ∨ ∃ a, j = ι a) := by
  induction n with
  | zero =>
    intro S _
    have : (fun j => S j ∨ ∃ a, j = ι a) = S := funext fun j => propext (or_iff_left fun ⟨a, _⟩ => a.elim0)
    rw [this]
    exact congrArg (fun v => Prog.ret (v, upTo F r me tid caps g S)) (Subsingleton.elim _ _)
  | succ n ih =>
    intro S out
    have : (fun j => (S j ∨ j = ι 0) ∨ ∃ a : Fin n, j = ι a.succ) = fun j => S j ∨ ∃ a, j = ι a :=
      funext fun j => propext (by rw [Fin.exists_fin_succ, or_assoc])
    rw [each_succ, serve_seq, link_one F ek i r me tid caps g (out 0), pure_bind, serve_seq,
      ih (fun a => ι a.succ) (inj.comp (Fin.succ_injective n)) _ fun a u => u.elim (out _) fun e => Fin.succ_ne_zero a (inj e), this]
    exact congrArg (fun v => Prog.ret (v, upTo F r me tid caps g fun j => S j ∨ ∃ a, j = ι a)) (Subsingleton.elim _ _)
theorem link_all (g : Ring kem) :
    (each 256 fun k => (caps k).elim (pure ()) fun got => (Reshare.keys (.link r me k tid got) : Reshare.Steps E L kem.CT _)).serve (answer F ek i) g =
      pure (fun _ => (), linked g r (pending F r me tid caps g) (halves F g.dk (pending F r me tid caps g))) := by
  have := link_each F ek i r me tid caps g id injective_id (fun _ => False) fun _ => id
  rw [show upTo F r me tid caps g (fun _ => False) = g from linked_none r g (fun _ => if_neg id) _] at this
  refine this.trans (congrArg (fun w => pure (fun _ => (), linked g r w (halves F g.dk w))) (funext fun k => if_pos (.inr ⟨k, rfl⟩)))
theorem pending_done (g : Ring kem) (h d k) : pending F r me tid caps (rekeyed d (linked g r (pending F r me tid caps g) h)) k = none := by
  simp only [pending, rekeyed, linked, update_self]
  cases caps k; · rfl
  cases g.sent r k <;> rfl
end

/-! ## Steps with no link -/
def NoLink : Ask E L kem.CT → Prop | .key (.link ..) => False | _ => True
theorem answer_rekeyed (d) (x : Ask E L kem.CT) (g : Ring kem) (h : NoLink x) :
    answer F ek i x (rekeyed d g) = (fun r => (r.1, rekeyed d r.2)) <$> answer F ek i x g := by
  rcases x with z | y | x
  · rfl
  · rfl
  cases x
  case link => exact h.elim
  case tag k _ => cases k <;> rfl
  case test k _ _ => cases k <;> rfl
  all_goals rfl
theorem tags_free (r) (o : Role L) (P rid name view) : Trim.Calm (NoLink (E := E) (kem := kem)) (o.tags r P rid name view) :=
  .each fun _ => .ite (fun _ => .map (.call trivial) fun _ => trivial) fun _ => trivial
/-- Round 2, with a message that passes its first test. -/
def Second (c : Core E L) (r : ℕ) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) : Prop := ∃ o tid nonce u caps,
  x = .inr (.inr (.greetings u caps)) ∧ c.runs r = .greeted o tid nonce ∧
    On (fun k => o.q.Old k ∨ o.q.New k) u ∧ u o.me = some nonce ∧ On (o.q.Keyed o.me) caps
theorem step_free {c : Core E L} {r} {x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT} (no : ¬ Second c r x) :
    Trim.Calm NoLink (c.step r x) := by
  have tags := tags_free (E := E) (kem := kem) (L := L) r
  have heard (o : Role L) (P rid name view t) : Trim.Calm (NoLink (E := E) (kem := kem)) (o.heard r P rid name view t) :=
    .map (.each fun _ => .ite (fun _ => .map (.call trivial) fun _ => trivial) fun _ => trivial) fun _ => trivial
  have some {n : ℕ} (P : Fin n → Prop) {β : Type} (f : Fin n → Reshare.Steps E L kem.CT β) (e : ∀ k, Trim.Calm NoLink (f k)) :
      Trim.Calm NoLink (whenever P f) := .each fun k => .ite (fun _ => .map (e k) fun _ => trivial) fun _ => trivial
  unfold Core.step
  dsimp only
  split
  · trivial
  · cases c.held
    · trivial
    refine .map (near_via (near_leaves (Keygen.Links.Trim.leaves_all _)) ?_) fun _ => trivial
    rintro (_ | _ | _) - <;> exact .call trivial
  · refine .ite (fun _ => ?_) fun _ => trivial
    cases c.role _
    · trivial
    exact near_bind (P := fun _ : Reply kem.CT × Core E L => True) (.seq (.sample _) fun _ => .seq (.call trivial) fun _ =>
      .seq (.call trivial) fun _ => .seq (some _ _ fun _ => .call trivial) fun _ => trivial) fun _ _ => trivial
  · rename_i y act
    obtain rfl : x = .inr (.inr y) := by
      unfold action at act
      split at act
      all_goals try dsimp only at act
      all_goals try split_ifs at act
      all_goals cases act
      rfl
    refine near_bind (P := fun _ : Reply kem.CT × Core E L => True) ?_ fun _ _ => trivial
    unfold advance
    dsimp only
    split
    · exact .ite (fun u => (no ⟨_, _, _, _, _, rfl, ‹_›, u⟩).elim) fun _ => trivial
    · refine .ite (fun _ => trivial) fun _ => .seq (heard ..) fun _ => .ite (fun _ => .seq (.call trivial) fun _ =>
        .seq (some _ _ fun _ => .call trivial) fun _ => ?_) fun _ => trivial
      first | exact .map (tags ..) fun _ => trivial | trivial
    · refine .ite (fun _ => ?_) fun _ => trivial
      try refine .seq (heard ..) fun _ => .ite (fun _ => ?_) fun _ => trivial
      exact .seq (some _ _ fun _ => .call trivial) fun _ => .seq (.call trivial) fun _ => trivial
    · exact .ite (fun _ => .seq (.call trivial) fun _ => .seq (.call trivial) fun _ => .map (tags ..) fun _ => trivial) fun _ => trivial
    · exact .seq (heard ..) fun _ => .ite (fun _ => trivial) fun _ => trivial
    · exact .ite (fun _ => .seq (.call trivial) fun _ => .seq (.call trivial) fun _ => .seq (.call trivial) fun _ =>
        .map (tags ..) fun _ => trivial) fun _ => trivial
    · trivial
theorem wanted_none {z : Machine E L kem} {r x} (no : ¬ Second z.1 r x) (k) : wanted F z r x k = none := by
  unfold wanted
  split
  · split
    · exact if_neg fun u => no ⟨_, _, _, _, _, rfl, ‹_›, u⟩
    · rfl
  · rfl
theorem second_serve {c : Core E L} {r o tid nonce u caps} (e : c.runs r = .greeted o tid nonce)
    (ok : On (fun k => o.q.Old k ∨ o.q.New k) u ∧ u o.me = some nonce ∧ On (o.q.Keyed o.me) caps) (g : Ring kem) :
    (c.step (EK := kem.EK) r (.inr (.inr (.greetings u caps)))).serve (answer F ek i) g = let rid := F.hash (.inr (.run tid u))
      ((fun t => ((.inr (.tags t), c.put r (.joined o rid)) : (Output ⊕ Reply kem.CT) × Core E L)) <$> o.tags r o.q.Old rid .joined rid).serve (answer F ek i)
        (linked g r (pending F r o.me tid caps g) (halves F g.dk (pending F r o.me tid caps g))) := by
  show Prog.serve _ (Prod.map Sum.inr id <$> advance c r (.greetings u caps)) g = _
  unfold advance
  rw [e]
  dsimp only
  rw [if_pos ok, serve_map, serve_seq, digestOf, serve_call]
  simp only [answer, pure_bind]
  rw [serve_seq, link_all, pure_bind, serve_map, serve_map, Functor.map_map]
  rfl
theorem links : Links := fun E L kem F ⟨c, g, ek⟩ r x => by
  refine ⟨?_, fun h d => ?_, ?_⟩
  · by_cases two : Second c r x
    swap; · rw [linked_none r g (wanted_none F (z := (c, g, ek)) two)]
    obtain ⟨o, tid, nonce, u, caps, rfl, e, ok⟩ := two
    have w : wanted F (c, g, ek) r (.inr (.inr (.greetings u caps))) = pending F r o.me tid caps g := by
      funext k; simp only [wanted, e, if_pos ok]; rfl
    simp only [running, w, second_serve F ek _ e ok]
    erw [linked_none r _ (pending_done F r o.me tid caps g _ g.dk)]
    rfl
  · by_cases two : Second c r x
    swap
    · simp only [running, serve_near (step_free two) (rekeyed d) (answer_rekeyed F ek c.seat.2 d), Functor.map_map]
    obtain ⟨o, tid, nonce, u, caps, rfl, e, ok⟩ := two
    have w : wanted F (c, g, ek) r (.inr (.inr (.greetings u caps))) = pending F r o.me tid caps g := by
      funext k; simp only [wanted, e, if_pos ok]; rfl
    simp only [running, w, second_serve F ek _ e ok]
    have done : ∀ k, pending F r o.me tid caps (linked g r (pending F r o.me tid caps g) h) k = none := pending_done F r o.me tid caps g h g.dk
    rw [linked_none r _ (pending_done F r o.me tid caps g h d), linked_none r _ done, serve_map, serve_map,
      serve_near (tags_free r ..) (rekeyed d) (answer_rekeyed F ek c.seat.2 d)]
    simp only [Functor.map_map]
  · refine then_map (serve_all (J := fun s : Ring kem => s.dk = g.dk) ?_ _ _ rfl) fun _ v => ⟨v, rfl⟩
    rintro (z | y | y) s v
    · exact fun _ => v
    · exact v
    cases y
    case link r me k tid got => show (Option.elim (s.sent r k) _ _ : Ring kem).dk = _; cases s.sent r k <;> exact v
    all_goals exact v
theorem same : Same := fun E L kem F z _ r x d => let h := links E L kem F z r x
  (congrArg onOracles ((h.2.1 _ d).trans (congrArg _ h.1))).trans (via_map ..)

/-! ## The law of the keys -/
section
variable {A B : Type} {n m U : ℕ} (ν : PMF A) (f : A → B)
theorem resample (s : Fin n × Fin m) (μ : PMF B) : (each n fun _ => each m fun _ => μ) =
    μ.bind fun y => (each n fun _ => each m fun _ => μ).map fun k => update k s.1 (update (k s.1) s.2 y) := by
  have outer := Ladder.each_resample (fun _ : Fin n => each m fun _ : Fin m => μ) s.1
  have inner := Ladder.each_resample (fun _ : Fin m => μ) s.2
  symm
  conv_lhs => rw [outer]
  simp only [PMF.map_bind, PMF.map_comp, comp_def, update_self, update_idem]
  conv_rhs => rw [outer]; enter [1]; rw [inner]
  simp only [PMF.bind_bind, PMF.bind_map, comp_def]
def plant (e : Fin U → Fin n × Fin m) (x : Fin U → A) (k : Fin n → Fin m → B) : Fin n → Fin m → B :=
  fun r i => if h : ∃ u, (r, i) = e u then f (x h.choose) else k r i
theorem planted (e : Fin U → Fin n × Fin m) (inj : Injective e) : ((each U fun _ => ν).bind fun x =>
    (each n fun _ => each m fun _ => ν.map f).map (plant f e x)) = each n fun _ => each m fun _ => ν.map f := by
  induction U with
  | zero =>
    have (x : Fin 0 → A) : plant f e x = id := funext fun k => funext₂ fun r i => dif_neg fun ⟨u, _⟩ => u.elim0
    simp only [this, PMF.map_id, PMF.bind_const]
  | succ U ih =>
    have step (a x) : plant f e (Fin.cons a x) = (fun k => update k (e 0).1 (update (k (e 0).1) (e 0).2 (f a))) ∘ plant f (fun u => e u.succ) x := by
      funext k r i
      have pick {V : ℕ} {e : Fin V → Fin n × Fin m} (inj : Injective e) (x : Fin V → A) (u) : plant f e x k (e u).1 (e u).2 = f (x u) :=
        (dif_pos ⟨u, rfl⟩).trans (congrArg (f ∘ x) (inj (Exists.choose_spec (⟨u, rfl⟩ : ∃ v, ((e u).1, (e u).2) = e v))).symm)
      by_cases z : (r, i) = e 0
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 z
        simp only [comp, update_self]
        exact pick inj _ 0
      have right : ((fun k => update k (e 0).1 (update (k (e 0).1) (e 0).2 (f a))) ∘ plant f (fun u => e u.succ) x) k r i =
          plant f (fun u => e u.succ) x k r i := by
        by_cases p : r = (e 0).1
        · subst p
          simp only [comp, update_self]
          exact update_of_ne (fun q => z (Prod.ext rfl q)) ..
        · simp only [comp, update_of_ne p]
      rw [right]
      by_cases h : ∃ u : Fin U, (r, i) = e u.succ
      · obtain ⟨u, h⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        exact (pick inj _ u.succ).trans (pick (inj.comp (Fin.succ_injective U)) x u).symm
      · exact (dif_neg fun ⟨u, q⟩ => Fin.cases (motive := fun u => (r, i) = e u → False) z (fun v q => h ⟨v, q⟩) u q).trans (Eq.symm (by exact dif_neg h))
    conv_rhs => rw [resample (e 0) (ν.map f), ← ih (fun u => e u.succ) (inj.comp (Fin.succ_injective U))]
    simp only [Ladder.each_succ', PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def, step]
end
theorem merges : Merges := fun L kem C R J σ _ party G inj => by
  let f (y : kem.EK × kem.DK) : (shown C J party G).EK × (shown C J party G).DK := ((y.1, fun c => table C J party G (kem.decaps y.2 c) c), y.2)
  have key := planted (n := L.last + 1) (m := 128) kem.keygen f (seat party) inj
  unfold keys
  conv_rhs => erw [← key]
  simp only [bind, pure, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def]
  refine congrArg _ (funext fun x => congrArg _ (funext fun k => congrArg _ (funext fun hk => congrArg _ (Prod.ext ?_ ?_))))
  all_goals
    funext s
    simp only [merged, plant]
    split_ifs <;> rfl
end Graupel.Reshare.Joins.Moving
