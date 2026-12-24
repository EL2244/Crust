import MoulinCores.Proof.Engine.Early.KeepsFacts

/-! # Early calls for weights: a move of the translator keeps the values of a fixed rounding -/
noncomputable section
namespace MoulinCores.Run.Soon
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Core Client Client.Stay
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'}

/-- Named rounds, views that were given and the streams of joined names stay. -/
structure Holds (f f' : (F.setting C C').Func) : Prop where
  records : ∀ rid b, f.records rid = some b → ∃ b', f'.records rid = some b' ∧ b'.x = b.x ∧ b'.req = b.req ∧ b.stage ≤ b'.stage ∧
    (∀ y, b.req.prog.round y ≤ b.stage → b'.named y = b.named y) ∧ (∀ j r, (b.given j r).isSome → (b'.given j r).isSome) ∧
    (b.Joined → f.known.isSome → ∀ P, f'.streams P rid = f.streams P rid)
  known : f.known.isSome → f'.known.isSome
section Func
variable {f f' : (F.setting C C').Func}
theorem Holds.same (r : f'.records = f.records) (h : f'.hid = f.hid) (k : f.known.isSome → f'.known = f.known) : Holds f f' :=
  ⟨fun rid b e => ⟨b, r ▸ e, rfl, rfl, le_rfl, fun _ _ => rfl, fun _ _ => id, fun _ z _ => by unfold Func.streams; rw [h, k z]⟩, fun z => k z ▸ z⟩
theorem Holds.refl (f : (F.setting C C').Func) : Holds f f := .same rfl rfl fun _ => rfl
theorem Holds.note {rid b b'} (e : f.records rid = some b) (r : f'.records = update f.records rid (some b')) (h : f'.hid = f.hid) (k : f'.known = f.known)
    (x : b'.x = b.x) (q : b'.req = b.req) (st : b.stage ≤ b'.stage) (nm : ∀ y, b.req.prog.round y ≤ b.stage → b'.named y = b.named y)
    (gv : ∀ j r, (b.given j r).isSome → (b'.given j r).isSome) : Holds f f' := by
  have str (rid' P) : f'.streams P rid' = f.streams P rid' := by unfold Func.streams; rw [h, k]
  refine ⟨fun rid' b₀ e₀ => ?_, fun z => k ▸ z⟩
  by_cases a : rid' = rid
  · subst a
    obtain rfl : b₀ = b := Option.some.inj (e₀.symm.trans e)
    exact ⟨b', by rw [r, update_self], x, q, st, nm, gv, fun _ _ => str _⟩
  · exact ⟨b₀, by rw [r, update_of_ne a, e₀], rfl, rfl, le_rfl, fun _ _ => rfl, fun _ _ => id, fun _ _ => str _⟩
theorem Holds.hid {f₀ : (F.setting C C').Func} (h : Holds f₀ f) {rid} (n : ∀ b, f₀.records rid = some b → ¬ b.Joined) (a) :
    Holds f₀ { f with hid := update f.hid rid a } := by
  refine ⟨fun rid' b e => ?_, h.known⟩
  obtain ⟨b', e', x, q, st, nm, gv, d⟩ := h.records rid' b e
  refine ⟨b', e', x, q, st, nm, gv, fun z k P => .trans ?_ (d z k P)⟩
  have ne : rid' ≠ rid := fun w => n b (w ▸ e) z
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (h.known k)
  simp only [Func.streams, update_of_ne ne, ht, Option.getD_some]
theorem given_put {G : Setting} {β : Type} (s : G.H → ℕ → Option β) (i n b j r) (h : (s j r).isSome) : (put s i n (some b) j r).isSome := by
  rw [put_at]; split_ifs; exacts [rfl, h]
theorem holds_adversary (M) (z : (F.setting C C').Adv) (f : (F.setting C C').Func) : Leaves (fun r => Holds f r.2) (adversary M z f) := by
  have still {t} : Holds f { f with stand := t } := .same rfl rfl fun _ => rfl
  cases z with
  | hash z => exact map (all _ fun _ => .refl f)
  | fix k => exact .same rfl rfl fun z => by obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 z; simp [ht]
  | points => exact .refl f
  | «show» rid places => exact .refl f
  | go i n =>
    show Holds f _
    split
    · split
      · split_ifs
        exacts [.same rfl rfl fun _ => rfl, .refl f]
      · exact .refl f
    · exact .refl f
  | name rid e =>
    show Holds f _
    split
    · rename_i b hb
      split_ifs with c
      · exact .note hb rfl rfl rfl rfl rfl (Nat.le_succ _) (fun y u => if_neg fun v => by omega) fun _ _ => id
      · exact .refl f
    · exact .refl f
  | spoil rid =>
    show Holds f (Prod.snd _)
    split
    · rename_i b hb
      split_ifs
      · exact .note hb rfl rfl rfl rfl rfl le_rfl (fun _ _ => rfl) fun _ _ => id
      · exact .refl f
    · exact .refl f
  | enter i n e offset =>
    simp only [adversary]
    split
    · split
      · rename_i b hb
        split
        · split_ifs
          · exact map (all _ fun u => .note hb rfl rfl rfl rfl rfl le_rfl (fun _ _ => rfl) (given_put _ _ _ _))
          · exact .refl f
        · exact .refl f
      · exact .refl f
    · exact .refl f
  | judge i n o =>
    show Holds f _
    dsimp only
    split
    · split
      · rename_i b hb
        split
        · split_ifs with c
          exacts [.note hb rfl rfl rfl rfl rfl le_rfl (fun _ _ => rfl) fun _ _ => id, still]
        · exact still
      · exact still
    · exact still
    · exact still
    · exact .refl f
theorem both {Q α : Type} {R : Q → Type} {P P' : α → Prop} {x : Prog Q R α} (h : Leaves P x) (h' : Leaves P' x) : Leaves (fun a => P a ∧ P' a) x := by
  induction x with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun r => ih r (h r) (h' r)
theorem holds_user (z) (f : (F.setting C C').Func) : Leaves (fun r => Holds f r.2) (user X.profile z f) := by
  cases z <;> simp only [user]
  case draw => split_ifs; exacts [map (all _ fun _ => .same rfl rfl fun _ => rfl), .refl f]
  case start j x w =>
    split
    · exact .refl f
    split_ifs
    swap
    · exact .refl f
    refine any _ fun rid => ?_
    change Holds f _
    split_ifs
    swap
    · exact .same rfl rfl fun _ => rfl
    rcases e : f.records rid with _ | b₀
    · refine ⟨fun rid' b e' => ?_, id⟩
      have ne : rid' ≠ rid := fun w => by rw [w, e] at e'; cases e'
      exact ⟨b, (note_ne _ ne _).trans e', rfl, rfl, le_rfl, fun _ _ => rfl, fun _ _ => id, fun _ _ _ => rfl⟩
    · exact .note e rfl rfl rfl rfl rfl le_rfl (fun _ _ => rfl) fun _ _ => id
  all_goals exact .same rfl rfl fun _ => rfl
end Func

variable {c c' : F.Copy C C'} {W W' : Desk F.rings}
theorem start_holds (h : Fine c W) (j o) : Leaves (fun r => Holds c.func r.2 ∧ ∀ b, r.1 = some b → ∀ b₀, c.func.records b.1 = some b₀ → ¬ b₀.Joined)
    (c.start X j (.inl o)) := by
  refine seq (via (both (holds_user _ _) (user_began X h j o)) _) fun ⟨b, f⟩ r => any _ fun a => ?_
  change Holds c.func _ ∧ _
  rcases b with _ | ⟨rid, n⟩
  · exact ⟨r.1, nofun⟩
  refine ⟨?_, fun b e => (r.2.2 b e).2.2.2.2⟩
  dsimp only
  split_ifs
  exacts [r.1.hid (r.2.2 _ rfl).2.2.2.2 a, r.1]
theorem make_holds {f₀ : (F.setting C C').Func} (s : F.Copy C C') (o rid) (h : Holds f₀ s.func) (n : ∀ b, f₀.records rid = some b → ¬ b.Joined) :
    Leaves (fun s' => Holds f₀ s'.func) (s.make o rid) := by
  simp only [Copy.make]
  split_ifs
  · split
    exacts [any _ fun e => h.hid n _, map (all _ fun _ => h), h]
  · exact h
theorem move_holds (h : Fine c W) (x) : Leaves (fun r => Holds c.func r.2.func) (Copy.move N X x c) := by
  have still := Holds.refl c.func
  have adv (z : (F.setting C C').Adv) (t) : Leaves (fun r : Adv.Ans _ z × F.Copy C C' => Holds c.func r.2.func)
      ((fun r => (r.1, { c with func := r.2 })) <$> inner (adversary X.matching z { c.func with entry := t })) :=
    map (via (imp (holds_adversary _ z _) fun r m => ⟨m.1, m.2⟩) _)
  cases x with
  | hash z => simp only [Copy.move]; split_ifs; exacts [map (all _ fun _ => still), still]
  | late x m => simp only [Copy.move]; split_ifs; exacts [any _ fun _ => any _ fun _ => still, still]
  | key named short =>
    simp only [Copy.move]
    generalize List.foldl _ c.func.store _ = st
    split_ifs with k
    · exact still
    · refine any _ fun b => ?_
      cases b
      exacts [still, .same rfl rfl fun _ => rfl]
  | draw j => simp only [Copy.move]; split_ifs; exacts [still, map (via (holds_user _ _) _)]
  | start j x =>
    rcases x with o | x
    swap
    · exact still
    simp only [Copy.move]
    by_cases sg : j ∈ p.signers o.crew
    · rw [if_pos sg]
      split
      · exact still
      refine seq (start_holds h j o) fun ⟨b, f⟩ r => ?_
      rcases b with _ | b
      · exact r.1
      dsimp only
      split_ifs
      exacts [any _ fun _ => map (make_holds _ o b.1 r.1 (r.2 b rfl)), any _ fun _ => any _ fun _ => map (make_holds _ o b.1 r.1 (r.2 b rfl))]
    · rw [if_neg sg]
      refine seq (start_holds h j o) fun ⟨b, f⟩ r => ?_
      rcases b with _ | b
      exacts [r.1, map (make_holds { c with func := f } o b.1 r.1 (r.2 b rfl))]
  | collect j m =>
    simp only [Copy.move]
    split
    · split_ifs; exacts [map (all _ fun _ => still), still]
    · exact still
  | fail j m => simp only [Copy.move]; split; exacts [map (all _ fun _ => still), still]
  | engine z =>
    cases z with
    | enter j m e offset =>
      simp only [Copy.move]
      split_ifs with y
      · exact any _ fun _ => .note y.choose_spec.2.1 rfl rfl rfl rfl rfl le_rfl (fun _ _ => rfl) (given_put _ _ _ _)
      · exact adv (.enter j m e offset) _
    | hash z => exact adv (.hash z) c.func.entry
    | fix k => exact adv (.fix k) c.func.entry
    | points => exact adv .points c.func.entry
    | go i n => exact adv (.go i n) c.func.entry
    | name rid e => exact adv (.name rid e) c.func.entry
    | «show» rid places => exact adv (.show rid places) c.func.entry
    | spoil rid => exact adv (.spoil rid) c.func.entry
    | judge i n o => exact adv (.judge i n o) c.func.entry
theorem note_book (D : Desk F.rings) (a b B x r) : (D.note a b B x r).1.book = B := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try rfl
  cases x <;> cases r <;> rfl
theorem move_stays' [Draws] (h : Fine c W) (x) : Leaves (fun r => ∀ W', Fine r.2 W' → Stays c r.2) (Copy.move N X x c) := by
  by_cases hx : Batch x
  · exact move_stays X h hx
  cases x <;> try exact (hx trivial).elim
  all_goals simp only [Copy.move]; split_ifs with u
  · exact map (all _ fun _ _ _ => .refl c)
  · exact fun _ _ => .refl c
  · exact any _ fun _ => seq (via (LateLeft.Kept.late_moves u.1) _) fun r m _ _ => .desk c ((congrArg Book.requests (note_book ..)).trans m.requests)
  · exact fun _ _ => .refl c

/-- The replies at inputs alone count. -/
theorem dealt_named (o : F.Order) (t : F.Streams) (a) {e e' : F.Values} (h : ∀ x i, e (.input x i) = e' (.input x i)) :
    o.dealt (C' := C') t a (some e) = o.dealt (C' := C') t a (some e') := by
  simp only [Order.dealt, Option.elim_some, h]
theorem round_input (o : F.Order) (L : F.Layout C C') (x i) : (o.program' L).round (.input x i) ≤ 1 := by
  simp only [Order.program']
  split
  exacts [Nat.zero_le _, le_rfl]
theorem round_terms (o : F.Order) (L : F.Layout C C') (a) : (o.program' L).round (.terms a) ≤ o.sends := by
  simp only [Order.program']
  split
  exacts [Nat.zero_le _, le_rfl]
section After
variable (h : Sure X c W) (h' : Fine c' W') (s : Stays c c') (k : Holds c.func c'.func)
include h h' s k
theorem Settled.both {n} (a : Settled c n) : ∃ o rid b b', c.orders[n]? = some o ∧ c'.orders[n]? = some o ∧ c.name n = some rid ∧ c'.name n = some rid ∧
    c.func.records rid = some b ∧ c'.func.records rid = some b' ∧ b.x = .inl o ∧ c'.under rid = c.under rid ∧ 1 ≤ b.stage ∧
    ∀ y, (o.program' (X.layout o)).round y ≤ b.stage → b'.named y = b.named y := by
  obtain ⟨o, rid, b, a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := a
  obtain ⟨b', e, x, q, -, nm, -, d⟩ := k.records rid b a₃
  obtain ⟨⟨rid', b₁, u, v, w⟩, -⟩ := h'.named n o (s.orders n o a₁)
  obtain rfl := (h'.one _ _ _ _ v e).1 (w.trans (x.trans a₄).symm)
  refine ⟨o, rid', b, b', a₁, s.orders n o a₁, a₂, u, a₃, e, a₄, ?_, a₇, by rwa [h.req _ b o a₃ a₄] at nm⟩
  simp only [Copy.under, a₃, e, Option.map_some, Option.getD_some, q, d a₅ a₆]
theorem Settled.entered {y : Name} (a : Settled c y.1) : c'.entered y = c.entered y := by
  obtain ⟨o, rid, b, b', a₁, a₂, a₃, a₄, a₅, a₆, -, u, st, nm⟩ := a.both h h' s k
  simp only [Copy.entered, a₁, a₂, a₃, a₄, a₅, a₆, u, Option.map_some]
  split_ifs
  exacts [dealt_named _ _ _ fun x i => nm _ ((round_input ..).trans st), rfl]
theorem fixed_stays {a} (e : c.Fixed c.func a) : c'.Fixed c'.func a ∧ c'.rounding a = c.rounding a := by
  obtain ⟨-, set, r, hr, all⟩ := h.fixed a e
  obtain ⟨o, rid, b, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := e
  obtain ⟨b', z, x, -, st, -, gv, -⟩ := k.records rid b e₂
  refine ⟨⟨o, rid, b', s.orders _ o e₁, z, x.trans e₃, e₄, e₅, e₆.trans st, e₇.imp fun l u => ⟨u.1, gv _ _ u.2⟩⟩, ?_⟩
  obtain ⟨o', rid', b₀, b₁, a₁, a₂, a₃, a₄, a₅, a₆, a₇, u, -, nm⟩ := set.both h h' s k
  obtain rfl := Option.some.inj (e₁.symm.trans a₁)
  obtain rfl := (h.fine.one _ _ _ _ e₂ a₅).1 (e₃.trans a₇.symm)
  obtain rfl := Option.some.inj (e₂.symm.trans a₅)
  have stand : c'.standing a.1 a.2 = c.standing a.1 a.2 := by
    have (g : Fin F.e.groups) : c'.entered _ = c.entered _ := (all (F.home g)).entered h h' s k
    simp only [Copy.standing, hr, s.requests _ r hr, Option.map_some, Option.getD_some, this]
  simp only [Copy.rounding, a₁, a₂, a₃, a₄, a₅, a₆, u, stand, Option.elim_some]
  split_ifs with lt
  · refine Prod.ext (funext fun i => ?_) rfl
    simp only [Order.sumOfCells, Order.reply, nm _ ((round_terms ..).trans e₆)]
  · rfl
end After

end MoulinCores.Run.Soon
