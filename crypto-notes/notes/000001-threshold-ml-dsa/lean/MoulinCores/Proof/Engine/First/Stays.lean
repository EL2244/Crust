import MoulinCores.Proof.Engine.First.Right

/-! # What a move of the translator keeps in its copy -/
noncomputable section
namespace MoulinCores.Run.Client
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame Over Core
open Wire.First (Label)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- The record has had its first pass. -/
def Done (b : (F.setting C C').Record) : Prop := b.first.isSome ∧ b.req.prog.span ≤ b.stage ∧ b.Joined
/-- How the functionality of the copy moves. -/
structure Moves (f f' : (F.setting C C').Func) : Prop where
  records : ∀ rid b, f.records rid = some b → ∃ b', f'.records rid = some b' ∧ b'.x = b.x ∧ b'.req = b.req ∧ (b.first.isSome → b'.first = b.first) ∧
    (Done b → f.known.isSome → b'.Joined ∧ b'.named = b.named ∧ b'.stage = b.stage ∧ b'.car = b.car ∧ b'.las = b.las ∧ b'.privs 0 = b.privs 0 ∧
      ∀ P, f'.streams P rid = f.streams P rid)
  known : f.known.isSome → f'.known.isSome
  count : ∀ j, f.count j ≤ f'.count j
  stand : ∀ j m, f'.stand j m = f.stand j m ∨ f.stand j m = .idle ∨ ∃ rid, (f.stand j m = .joined rid ∨ ∃ r, f.stand j m = .going rid r) ∧
    (f'.stand j m = .over ∨ (∃ r, f'.stand j m = .going rid r) ∨
      ∃ out b y, f'.stand j m = .passed out ∧ f'.records rid = some b ∧ b.first = some (out.digest, y))
/-- How the copy moves. -/
structure Stays (c c' : F.Copy C C') : Prop where
  func : Moves c.func c'.func
  orders : ∀ (n : ℕ) o, c.orders[n]? = some o → c'.orders[n]? = some o
  requests : ∀ (n : ℕ) r, c.desk.book.requests[n]? = some r → c'.desk.book.requests[n]? = some r
  name : ∀ n, Passed c n → c'.name n = c.name n
  named : c.desk.book.keyed → c'.named = c.named
  batch : ∀ g n, c.batch g = some n → c'.batch g = some n
  runs : ∀ j m n, c.runs j m = some n → c'.runs j m = some n

namespace Stay
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}
theorem seq {P : α → Prop} {P' : β → Prop} {x : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P x) (h' : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (x >>= f) := by
  induction x with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun r => ih r (h r)
theorem all {P : α → Prop} (x : Prog Q R α) (h : ∀ a, P a) : Leaves P x := by
  induction x with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem any {P : β → Prop} (x : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (x >>= f) :=
  seq (all (P := fun _ => True) x fun _ => trivial) fun a _ => h a
theorem map {P : β → Prop} {x : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) x) : Leaves P (f <$> x) := seq h fun _ => id
theorem imp {P P' : α → Prop} {x : Prog Q R α} (h : Leaves P x) (i : ∀ a, P a → P' a) : Leaves P' x := by
  have := seq (P' := P') (f := pure) h i; rwa [bind_pure] at this
theorem via {P : α → Prop} {x : Prog Q R α} (h : Leaves P x) (k : (z : Q) → Prog Q' R' (R z)) : Leaves P (x.via k) := by
  induction x with
  | ret a => exact h
  | draw l g ih => exact fun b => ih b (h b)
  | ask z g ih => exact any (k z) fun r => ih r (h r)
theorem put_at {G : Setting} {β : Type} (s : G.H → ℕ → β) (i n b j m) : put s i n b j m = if j = i ∧ m = n then b else s j m := by
  unfold Setting.put
  by_cases a : j = i
  · subst a; by_cases c : m = n <;> simp [c]
  · simp [a]
end Stay
open Stay

/-! ## The functionality -/
section Func
variable {f f' : (F.setting C C').Func}
/-- Records, streams, counts and runs are as before. -/
theorem Moves.same (r : f'.records = f.records) (h : f'.hid = f.hid) (k : f.known.isSome → f'.known = f.known) (c : ∀ j, f.count j ≤ f'.count j)
    (s : ∀ j m, f'.stand j m = f.stand j m ∨ f.stand j m = .idle ∨ ∃ rid, (f.stand j m = .joined rid ∨ ∃ r, f.stand j m = .going rid r) ∧
      (f'.stand j m = .over ∨ (∃ r, f'.stand j m = .going rid r) ∨
        ∃ out b y, f'.stand j m = .passed out ∧ f'.records rid = some b ∧ b.first = some (out.digest, y))) : Moves f f' :=
  ⟨fun rid b e => ⟨b, r ▸ e, rfl, rfl, fun _ => rfl, fun d z => ⟨d.2.2, rfl, rfl, rfl, rfl, rfl, fun _ => by unfold Func.streams; rw [h, k z]⟩⟩,
    fun z => k z ▸ z, c, s⟩
theorem Moves.refl (f : (F.setting C C').Func) : Moves f f := .same rfl rfl (fun _ => rfl) (fun _ => le_rfl) fun _ _ => .inl rfl
theorem note_self (f : (F.setting C C').Func) (rid b) : (f.note rid b).records rid = some b := by simp [Func.note]
theorem note_ne (f : (F.setting C C').Func) {rid rid'} (h : rid' ≠ rid) (b) : (f.note rid b).records rid' = f.records rid' := update_of_ne h ..
/-- One record changes. -/
theorem Moves.note {rid b b'} (e : f.records rid = some b) (r : f'.records = update f.records rid (some b')) (h : f'.hid = f.hid) (k : f'.known = f.known)
    (c : f'.count = f.count) (x : b'.x = b.x) (q : b'.req = b.req) (fi : b.first.isSome → b'.first = b.first)
    (d : Done b → b'.priv = b.priv ∧ b'.named = b.named ∧ b'.stage = b.stage ∧ b'.car = b.car ∧ b'.las = b.las)
    (s : ∀ j m, f'.stand j m = f.stand j m ∨ f.stand j m = .idle ∨ ∃ rid, (f.stand j m = .joined rid ∨ ∃ r, f.stand j m = .going rid r) ∧
      (f'.stand j m = .over ∨ (∃ r, f'.stand j m = .going rid r) ∨
        ∃ out b y, f'.stand j m = .passed out ∧ f'.records rid = some b ∧ b.first = some (out.digest, y))) : Moves f f' := by
  have st (rid' P) : f'.streams P rid' = f.streams P rid' := by unfold Func.streams; rw [h, k]
  refine ⟨fun rid' b₀ e₀ => ?_, fun z => k ▸ z, fun j => c ▸ le_rfl, s⟩
  by_cases a : rid' = rid
  · subst a
    obtain rfl : b₀ = b := Option.some.inj (e₀.symm.trans e)
    refine ⟨b', by rw [r, update_self], x, q, fi, fun z _ => ?_⟩
    obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := d z
    exact ⟨fun j hj hc => d₁ ▸ z.2.2 j (q ▸ hj) hc, d₂, d₃, d₄, d₅, by unfold Record.privs; rw [d₁], st _⟩
  · exact ⟨b₀, by rw [r, update_of_ne a, e₀], rfl, rfl, fun _ => rfl, fun z _ => ⟨z.2.2, rfl, rfl, rfl, rfl, rfl, st _⟩⟩
/-- One run moves on. -/
theorem put_moves {i n y} (e : f'.stand = put f.stand i n y) (h : f.stand i n = .idle ∨ ∃ rid, (f.stand i n = .joined rid ∨ ∃ r, f.stand i n = .going rid r) ∧
    (y = .over ∨ (∃ r, y = .going rid r) ∨ ∃ out b z, y = .passed out ∧ f'.records rid = some b ∧ b.first = some (out.digest, z))) (j m) :
    f'.stand j m = f.stand j m ∨ f.stand j m = .idle ∨ ∃ rid, (f.stand j m = .joined rid ∨ ∃ r, f.stand j m = .going rid r) ∧
      (f'.stand j m = .over ∨ (∃ r, f'.stand j m = .going rid r) ∨
        ∃ out b y, f'.stand j m = .passed out ∧ f'.records rid = some b ∧ b.first = some (out.digest, y)) := by
  rw [e, put_at]
  split_ifs with c
  · obtain ⟨rfl, rfl⟩ := c; exact .inr h
  · exact .inl rfl
/-- The stream of a name that was not yet joined may change. -/
theorem Moves.hid {f₀ : (F.setting C C').Func} (h : Moves f₀ f) {rid} (n : ∀ b, f₀.records rid = some b → ¬ b.Joined) (a) :
    Moves f₀ { f with hid := update f.hid rid a } := by
  refine ⟨fun rid' b e => ?_, h.known, h.count, h.stand⟩
  obtain ⟨b', e', x, q, fi, d⟩ := h.records rid' b e
  refine ⟨b', e', x, q, fi, fun z k => ?_⟩
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇⟩ := d z k
  refine ⟨d₁, d₂, d₃, d₄, d₅, d₆, fun P => .trans ?_ (d₇ P)⟩
  have ne : rid' ≠ rid := fun w => n b (w ▸ e) z.2.2
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (h.known k)
  simp only [Func.streams, update_of_ne ne, ht, Option.getD_some]
theorem moves_adversary (M) (z : (F.setting C C').Adv) (f : (F.setting C C').Func) : Leaves (fun r => Moves f r.2) (adversary M z f) := by
  have fail {i n rid} (h : f.stand i n = .joined rid ∨ ∃ r, f.stand i n = .going rid r) : Moves f { f with stand := put f.stand i n .over } :=
    .same rfl rfl (fun _ => rfl) (fun _ => le_rfl) (put_moves rfl (.inr ⟨rid, h, .inl rfl⟩))
  cases z with
  | hash z => exact map (all _ fun _ => .refl f)
  | fix k => exact .same rfl rfl (fun z => by obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 z; simp [ht]) (fun _ => le_rfl) fun _ _ => .inl rfl
  | points => exact .refl f
  | «show» rid places => exact .refl f
  | go i n =>
    show Moves f _
    split
    · split
      · rename_i rid hs _ b hb
        split_ifs
        · exact .same rfl rfl (fun _ => rfl) (fun _ => le_rfl) (put_moves rfl (.inr ⟨rid, .inl hs, .inr (.inl ⟨1, rfl⟩)⟩))
        · exact .refl f
      · exact .refl f
    · exact .refl f
  | name rid e =>
    show Moves f _
    split
    · rename_i b hb
      split_ifs with c
      · exact .note hb rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun d => absurd d.2.1 (not_le.2 c.2)) fun _ _ => .inl rfl
      · exact .refl f
    · exact .refl f
  | spoil rid =>
    show Moves f (Prod.snd _)
    split
    · rename_i b hb
      split_ifs
      · exact .note hb rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => .inl rfl
      · exact .refl f
    · exact .refl f
  | enter i n e offset =>
    simp only [adversary]
    split
    · rename_i rid r y hs hy
      split
      · rename_i b hb
        split
        · split_ifs
          · exact map (all _ fun u => .note hb rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
              (put_moves rfl (.inr ⟨rid, .inr ⟨r, hs⟩, .inr (.inl ⟨_, rfl⟩)⟩)))
          · exact .refl f
        · exact .refl f
      · exact .refl f
    · exact .refl f
  | judge i n o =>
    show Moves f _
    dsimp only
    split
    · rename_i rid r g _ _ _ hs
      split
      · rename_i b hb
        split
        · split_ifs with c
          · refine .note hb rfl rfl rfl rfl rfl rfl (fun z => ?_) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
              (put_moves rfl (.inr ⟨rid, .inr ⟨r, hs⟩, .inr (.inr ⟨_, _, _, rfl, note_self .., rfl⟩)⟩))
            obtain ⟨⟨g', y'⟩, e⟩ := Option.isSome_iff_exists.1 z
            have := c.2
            simp only [e, Option.elim_some] at this
            simp [e, this]
          · exact fail (.inr ⟨r, hs⟩)
        · exact fail (.inr ⟨r, hs⟩)
      · exact fail (.inr ⟨r, hs⟩)
    · rename_i hs; exact fail (.inr ⟨_, hs⟩)
    · rename_i hs; exact fail (.inl hs)
    · exact .refl f
theorem Moves.entry {t} (h : Moves { f with entry := t } f') : Moves f f' := ⟨h.1, h.2, h.3, h.4⟩
variable (X : F.Rules C C')
theorem moves_draw (j) (f : (F.setting C C').Func) : Leaves (fun r => Moves f r.2) (user X.profile (.draw j) f) := by
  simp only [user]
  split_ifs
  · refine map (all _ fun a => .same rfl rfl (fun _ => rfl) (fun i => ?_) fun _ _ => .inl rfl)
    by_cases e : i = j
    · subst e; simp
    · simp [update_of_ne e]
  · exact .refl f
end Func

/-! ## The parts of the translator -/
section Parts
variable (X : F.Rules C C') {c : F.Copy C C'} {W : Wire.Desk F.rings}
/-- What a start leaves. -/
def Began (f : (F.setting C C').Func) (j : p.Party) (o : F.Order) (r : Option (F.Dg × ℕ) × (F.setting C C').Func) : Prop := Moves f r.2 ∧
  ∀ b, r.1 = some b → (f.salt j).isSome ∧ r.2.count = f.count ∧ r.2.stand j (f.count j) = .joined b.1 ∧ (∃ b', r.2.records b.1 = some b' ∧ b'.x = .inl o) ∧
    ∀ b₀, f.records b.1 = some b₀ → ¬ b₀.Joined
theorem user_began (h : Fine c W) (j o) : Leaves (Began c.func j o) (user X.profile (.start j (.inl o) 0) c.func) := by
  have still (t) : Began c.func j o (none, { c.func with salt := t }) :=
    ⟨.same rfl rfl (fun _ => rfl) (fun _ => le_rfl) fun _ _ => .inl rfl, nofun⟩
  simp only [user]
  split
  · exact still _
  rename_i y hy
  split_ifs with fit
  swap
  · exact still _
  have salt : (c.func.salt j).isSome := by rw [fit.2.1]; rfl
  have tar : j ∈ F.preparers o.crew := by
    have := fit.1
    simp only [Rules.profile] at hy
    split_ifs at hy
    cases hy; exact this
  refine any _ fun rid => ?_
  change Began c.func j o _
  split_ifs with ok
  swap
  · exact still _
  rcases e : c.func.records rid with _ | b₀
  · refine ⟨⟨fun rid' b e' => ?_, id, fun _ => le_rfl, put_moves rfl (.inl (h.salt j salt).1)⟩, fun b hb => ?_⟩
    · have ne : rid' ≠ rid := fun w => by rw [w, e] at e'; cases e'
      exact ⟨b, (note_ne _ ne _).trans e', rfl, rfl, fun _ => rfl, fun z _ => ⟨z.2.2, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩
    · cases hb
      exact ⟨salt, rfl, by simp [Setting.put], ⟨_, note_self .., rfl⟩, fun b₀ z => by rw [e] at z; cases z⟩
  · simp only [e, Option.getD_some] at ok
    have nj : ¬ b₀.Joined := fun J => by
      have := J j (h.req rid b₀ o e ok.1 ▸ tar) (h.salt j salt).2.2
      rw [ok.2] at this; cases this
    refine ⟨.note e rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun d => absurd d.2.2 nj) (put_moves rfl (.inl (h.salt j salt).1)), fun b hb => ?_⟩
    cases hb
    exact ⟨salt, rfl, by simp [Setting.put], ⟨_, note_self .., ok.1⟩, fun b z => by cases e.symm.trans z; exact nj⟩
theorem start_began (h : Fine c W) (j o) : Leaves (Began c.func j o) (c.start X j (.inl o)) := by
  refine seq (via (user_began X h j o) _) fun ⟨b, f⟩ r => any _ fun a => ?_
  change Began c.func j o _
  rcases b with _ | ⟨rid, n⟩
  · exact r
  dsimp only
  split_ifs
  · exact ⟨r.1.hid (r.2 _ rfl).2.2.2.2 a, r.2⟩
  · exact r
theorem make_moves {f₀ : (F.setting C C').Func} (s : F.Copy C C') (o rid) (h : Moves f₀ s.func) (n : ∀ b, f₀.records rid = some b → ¬ b.Joined) :
    Leaves (fun s' => Moves f₀ s'.func ∧ s'.toFront = s.toFront ∧ s'.name = s.name ∧ s'.func.stand = s.func.stand ∧
      s'.func.records = s.func.records ∧ s'.func.count = s.func.count) (s.make o rid) := by
  simp only [Copy.make]
  split_ifs
  · split
    · exact any _ fun e => ⟨h.hid n _, rfl, rfl, rfl, rfl, rfl⟩
    · exact map (all _ fun _ => ⟨h, rfl, rfl, rfl, rfl, rfl⟩)
    · exact ⟨h, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨h, rfl, rfl, rfl, rfl, rfl⟩
theorem enter_moves {j m y} (h : c.Enters j m y) (e offset) :
    Leaves (fun r => Moves c.func r.2.func ∧ r.2.toFront = c.toFront ∧ r.2.name = c.name) (c.enter j m y.1 y.2.1 y.2.2 e offset) :=
  any _ fun _ => ⟨.note h.2.1 rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (put_moves rfl (.inr ⟨y.1, .inr ⟨_, h.1⟩, .inr (.inl ⟨_, rfl⟩)⟩)), rfl, rfl⟩
end Parts

/-! ## Whole moves -/
section Whole
variable {N : Counts} (X : F.Rules C C') {c c' : F.Copy C C'} {W : Wire.Desk F.rings}
/-- The functionality moves, and the desk keeps its requests. -/
theorem Stays.of (h : Moves c.func c'.func) (o : c'.orders = c.orders) (r : c'.desk.book.requests = c.desk.book.requests) (n : c'.name = c.name)
    (k : c.desk.book.keyed → c'.named = c.named) (b : c'.batch = c.batch) (u : c'.runs = c.runs) : Stays c c' :=
  ⟨h, fun _ _ e => o ▸ e, fun _ _ e => r ▸ e, fun _ _ => n ▸ rfl, k, fun _ _ e => b ▸ e, fun _ _ _ e => u ▸ e⟩
theorem Stays.refl (c : F.Copy C C') : Stays c c := .of (.refl _) rfl rfl rfl (fun _ => rfl) rfl rfl
theorem Stays.store (c : F.Copy C C') (t) : Stays c { c with func := { c.func with store := t } } :=
  .of (.same rfl rfl (fun _ => rfl) (fun _ => le_rfl) fun _ _ => .inl rfl) rfl rfl rfl (fun _ => rfl) rfl rfl
theorem Stays.desk (c : F.Copy C C') {V : Wire.Desk F.rings} (r : V.book.requests = c.desk.book.requests) : Stays c { c with desk := V } :=
  .of (.refl _) rfl r rfl (fun _ => rfl) rfl rfl
theorem Stays.step {f} (h : Moves c.func f) : Stays c { c with func := f } := .of h rfl rfl rfl (fun _ => rfl) rfl rfl
theorem join_front {s s' : F.Front} {j o} (e : s.join N C j o = some s') : s'.orders = (s.list o).orders ∧
    s'.desk.book.requests = (s.list o).desk.book.requests ∧ s'.named = s.named ∧ s'.batch = s.batch ∧ s'.salts = s.salts ∧
    s'.runs = update s.runs j (update (s.runs j) (s.salts j) (some (s.number o))) := by
  simp only [Front.join] at e
  split_ifs at e with z
  cases e
  obtain ⟨r, -, -, -, -, e⟩ := local_join (s.list o) _ j z.1
  refine ⟨rfl, (congrArg Book.requests e :), ?_, ?_, ?_, rfl⟩ <;> (unfold Front.list; split_ifs <;> rfl)
theorem list_orders (s : F.Front) (o) (n : ℕ) (o') (e : s.orders[n]? = some o') : (s.list o).orders[n]? = some o' := by
  unfold Front.list
  by_cases m : o ∈ s.orders
  · rwa [if_pos m]
  · rw [if_neg m]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e
theorem list_requests (s : F.Front) (o) (n : ℕ) (r) (e : s.desk.book.requests[n]? = some r) : (s.list o).desk.book.requests[n]? = some r := by
  unfold Front.list
  by_cases m : o ∈ s.orders
  · rwa [if_pos m]
  · rw [if_neg m]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e
/-- What a start leaves, for a signer or a helper. -/
theorem start_leaves (h : Fine c W) (j o) : Leaves (fun r => (∀ W', Fine r.2 W' → Stays c r.2) ∧ (r.1.isSome → On r.2.func j (c.salts j) o))
    (Copy.move N X (.start j (.inl o)) c) := by
  have run {b f} (r : Began c.func j o (some b, f)) {f' : (F.setting C C').Func} (s : f'.stand = f.stand) (q : f'.records = f.records)
      (k : f'.count = f.count) : On f' j (c.salts j) o := by
    obtain ⟨-, cn, st, ⟨b', e, x⟩, -⟩ := r.2 b rfl
    rw [h.orders.2.2]
    exact ⟨by rw [k, cn], .inr ⟨b.1, b', q ▸ e, x, .inl (s ▸ st)⟩⟩
  simp only [Copy.move]
  by_cases sg : j ∈ p.signers o.crew
  · rw [if_pos sg]
    split
    · exact ⟨fun _ _ => .refl c, nofun⟩
    rename_i s' e
    obtain ⟨e₁, e₂, e₃, e₄, -, e₆⟩ := join_front e
    refine seq (start_began X h j o) fun ⟨b, f⟩ r => ?_
    rcases b with _ | b
    · exact ⟨fun _ _ => .step r.1, nofun⟩
    have fin : Leaves (fun r : Option (F.Dg × ℕ) × F.Copy C C' => (∀ W', Fine r.2 W' → Stays c r.2) ∧ (r.1.isSome → On r.2.func j (c.salts j) o))
        ((some b, ·) <$> Copy.make ⟨s', f, update c.name (c.number o) (some b.1)⟩ o b.1) := by
      refine map (imp (make_moves _ o b.1 r.1 (r.2 b rfl).2.2.2.2) fun c' ⟨m, a₁, a₂, a₃, a₄, a₅⟩ => ⟨fun W' h' => ?_, fun _ => run r a₃ a₄ a₅⟩)
      refine ⟨m, fun n o' z => ?_, fun n q z => ?_, fun n z => ?_, fun _ => ?_, fun g n z => ?_, fun i k n z => ?_⟩
      · rw [a₁]; exact e₁ ▸ list_orders _ o n o' z
      · rw [a₁]; exact e₂ ▸ list_requests _ o n q z
      · rw [a₂]
        by_cases w : n = c.number o
        swap
        · exact update_of_ne w ..
        obtain ⟨o', rid, b₀, z₁, z₂, z₃, z₄, -⟩ := z
        have lt := (List.getElem?_eq_some_iff.1 z₁).1
        obtain rfl : o' = o := by
          have := List.getElem_idxOf (xs := c.orders) (x := o) (lt_of_eq_of_lt w.symm lt)
          obtain ⟨_, z⟩ := List.getElem?_eq_some_iff.1 z₁
          subst w; exact z.symm.trans this
        obtain ⟨b₁, y₁, y₂, -⟩ := m.records rid b₀ z₃
        obtain ⟨-, -, -, ⟨b', y₃, y₄⟩, -⟩ := r.2 b rfl
        change update c.name _ _ n = _
        rw [w, update_self, ← w, z₂, (h'.one _ _ _ _ y₁ (a₄ ▸ y₃)).1 (y₂.trans (z₄.trans y₄.symm))]
      · rw [a₁]; exact e₃
      · rw [a₁]; exact e₄ ▸ z
      · rw [a₁]
        change s'.runs i k = _
        rw [e₆]
        by_cases w : i = j
        · subst w
          have ne : k ≠ c.salts i := fun w => by
            rw [w, h.orders.2.2, (h.salt i (r.2 b rfl).1).2.1] at z; cases z
          rw [update_self, update_of_ne ne, z]
        · rw [update_of_ne w, z]
    dsimp only
    split_ifs
    exacts [any _ fun _ => fin, any _ fun _ => any _ fun _ => fin]
  · rw [if_neg sg]
    refine seq (start_began X h j o) fun ⟨b, f⟩ r => ?_
    rcases b with _ | b
    · exact ⟨fun _ _ => .step r.1, nofun⟩
    exact map (imp (make_moves { c with func := f } o b.1 r.1 (r.2 b rfl).2.2.2.2) fun c' ⟨m, a₁, a₂, a₃, a₄, a₅⟩ =>
      ⟨fun _ _ => .of m (by rw [a₁]) (by rw [a₁]) a₂ (fun _ => by rw [a₁]) (by rw [a₁]) (by rw [a₁]), fun _ => run r a₃ a₄ a₅⟩)
theorem start_on (h : Fine c W) (j o) : Leaves (fun r => r.1.isSome → On r.2.func j (c.salts j) o) (Copy.move N X (.start j (.inl o)) c) :=
  imp (start_leaves X h j o) fun _ => And.right
theorem batch_kept {s : F.Dg → Option ℕ} {g n} (g' n') (z : s g = some n) : update s g' (some ((s g').getD n')) g = some n := by
  by_cases w : g = g'
  · subst w; rw [update_self, z]; rfl
  · rw [update_of_ne w, z]
/-- The moves before the message. -/
def Batch : F.Turn (F.setting C C').Adv → Prop | .hash _ | .late .. => False | _ => True
theorem move_stays (h : Fine c W) {x} (hx : Batch x) : Leaves (fun r => ∀ W', Fine r.2 W' → Stays c r.2) (Copy.move N X x c) := by
  have still : ∀ W', Fine c W' → Stays c c := fun _ _ => .refl c
  have adv (z : (F.setting C C').Adv) (t) : Leaves (fun r : Adv.Ans _ z × F.Copy C C' => ∀ W', Fine r.2 W' → Stays c r.2)
      ((fun r => (r.1, { c with func := r.2 })) <$> inner (adversary X.matching z { c.func with entry := t })) :=
    map (via (imp (moves_adversary _ z _) fun r m _ _ => .step m.entry) _)
  cases x with
  | hash | late => exact hx.elim
  | key named short =>
    simp only [Copy.move]
    generalize List.foldl _ c.func.store _ = st
    split_ifs with k
    · exact still
    · refine any _ fun b _ _ => .of ?_ rfl rfl rfl (fun z => absurd z k) rfl rfl
      cases b
      exacts [.refl _, (Stays.store c st).func]
  | draw j =>
    simp only [Copy.move]
    split_ifs
    exacts [still, map (via (imp (moves_draw X j _) fun r m _ _ => .of m rfl rfl rfl (fun _ => rfl) rfl rfl) _)]
  | start j x =>
    cases x with
    | inl o => exact imp (start_leaves X h j o) fun _ => And.left
    | inr x => exact still
  | collect j m =>
    simp only [Copy.move]
    split
    · split_ifs
      · refine map (all _ fun _ _ _ => ⟨.refl _, fun _ _ => id, fun _ _ => id, fun _ _ => rfl, fun _ => rfl, fun g n z => ?_, fun _ _ _ => id⟩)
        exact batch_kept _ _ z
      · exact still
    · exact still
  | fail j m =>
    simp only [Copy.move]
    split
    · rename_i n _
      refine map (all _ fun _ _ _ => .of (.refl _) rfl ?_ rfl (fun _ => rfl) rfl rfl)
      rcases local_fail (N := N) (C := C) c.toFront n j with e | ⟨-, e⟩ <;> exact (congrArg Book.requests e :)
    · exact still
  | engine z =>
    cases z with
    | enter j m e offset =>
      simp only [Copy.move]
      split_ifs with y
      · exact imp (enter_moves y.choose_spec e offset) fun r ⟨a, b, d⟩ _ _ =>
          .of a (by rw [b]) (by rw [b]) d (fun _ => by rw [b]) (by rw [b]) (by rw [b])
      · exact adv (.enter j m e offset) _
    | hash z => exact adv (.hash z) c.func.entry
    | fix k => exact adv (.fix k) c.func.entry
    | points => exact adv .points c.func.entry
    | go i n => exact adv (.go i n) c.func.entry
    | name rid e => exact adv (.name rid e) c.func.entry
    | «show» rid places => exact adv (.show rid places) c.func.entry
    | spoil rid => exact adv (.spoil rid) c.func.entry
    | judge i n o => exact adv (.judge i n o) c.func.entry
end Whole

/-! ## What follows for batches that have passed -/
section After
theorem Moves.passed {f f' : (F.setting C C').Func} (h : Moves f f') {j m out} (e : f.stand j m = .passed out) : f'.stand j m = .passed out := by
  rcases h.stand j m with z | z | ⟨_, z | ⟨_, z⟩, -⟩
  · exact z.trans e
  all_goals cases e.symm.trans z
theorem On.mono {f f' : (F.setting C C').Func} (h : Moves f f') {j m o} (a : On f j m o) : On f' j m o := by
  refine ⟨a.1.trans (h.count j), ?_⟩
  rcases a.2 with e | ⟨rid, b, e, x, s⟩
  · rcases h.stand j m with z | z | ⟨_, z | ⟨_, z⟩, -⟩
    · exact .inl (z.trans e)
    all_goals cases e.symm.trans z
  obtain ⟨b', e', x', -, fi, -⟩ := h.records rid b e
  rcases h.stand j m with z | z | ⟨rid', z, z'⟩
  · refine .inr ⟨rid, b', e', x'.trans x, ?_⟩
    rw [z]
    rcases s with s | s | ⟨out, y, s, t⟩
    exacts [.inl s, .inr (.inl s), .inr (.inr ⟨out, y, s, (fi (by rw [t]; rfl)).trans t⟩)]
  · rcases s with s | ⟨_, s⟩ | ⟨_, _, s, -⟩ <;> cases s.symm.trans z
  · obtain rfl : rid' = rid := by
      rcases z with z | ⟨_, z⟩ <;> rcases s with s | ⟨_, s⟩ | ⟨_, _, s, -⟩ <;> cases s.symm.trans z <;> rfl
    rcases z' with z' | z' | ⟨out, b₁, y, z₁, z₂, z₃⟩
    · exact .inl z'
    · exact .inr ⟨_, b', e', x'.trans x, .inr (.inl z')⟩
    · cases e'.symm.trans z₂
      exact .inr ⟨_, _, e', x'.trans x, .inr (.inr ⟨out, y, z₁, z₃⟩)⟩
variable {c c' : F.Copy C C'} {n : ℕ}
/-- The record of a batch that has passed, before and after. -/
theorem Stays.both (h : Stays c c') (a : Passed c n) : ∃ o rid b b', c.orders[n]? = some o ∧ c'.orders[n]? = some o ∧ c.name n = some rid ∧
    c'.name n = some rid ∧ c.func.records rid = some b ∧ c'.func.records rid = some b' ∧ b'.x = .inl o ∧ b'.req = b.req ∧ b'.first = b.first ∧
    b.first.isSome ∧ b.req.prog.span ≤ b.stage ∧ b'.Joined ∧ c'.func.known.isSome ∧ b'.named = b.named ∧ b'.stage = b.stage ∧ b'.car = b.car ∧
    b'.las = b.las ∧ b'.privs 0 = b.privs 0 ∧ ∀ P, c'.func.streams P rid = c.func.streams P rid := by
  have nm := h.name n a
  obtain ⟨o, rid, b, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := a
  obtain ⟨b', e, x, q, fi, d⟩ := h.func.records rid b a₃
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇⟩ := d ⟨a₅, a₆, a₇⟩ a₈
  exact ⟨o, rid, b, b', a₁, h.orders n o a₁, a₂, nm.trans a₂, a₃, e, x.trans a₄, q, fi a₅, a₅, a₆, d₁, h.func.known a₈, d₂, d₃, d₄, d₅, d₆, d₇⟩
theorem Passed.mono (h : Stays c c') (a : Passed c n) : Passed c' n := by
  obtain ⟨o, rid, b, b', -, a₂, -, a₄, -, a₆, a₇, a₈, a₉, b₁, b₂, b₃, b₄, -, b₆, -⟩ := h.both a
  exact ⟨o, rid, b', a₂, a₄, a₆, a₇, a₉ ▸ b₁, by rw [a₈, b₆]; exact b₂, b₃, b₄⟩
theorem Stays.outs (h : Stays c c') (a : Passed c n) : outs c' n = outs c n := by
  obtain ⟨o, rid, b, b', -, -, a₃, a₄, a₅, a₆, -, -, a₉, -⟩ := h.both a
  simp only [Core.outs, a₃, a₄, Option.bind_some, a₅, a₆, a₉]
theorem Stays.ownTau (h : Stays c c') (a : Passed c n) {rid} (e : c.name n = some rid) : ownTau c' rid = ownTau c rid := by
  obtain ⟨o, rid', b, b', -, -, a₃, -, a₅, a₆, -, a₈, -, -, -, -, -, b₅, b₆, b₇, b₈, b₉, d⟩ := h.both a
  cases e.symm.trans a₃
  simp only [Core.ownTau, a₅, a₆, Option.elim_some, Record.run, Record.hand, a₈, b₅, b₆, b₇, b₈, b₉, d]
theorem Stays.helperOf (h : Stays c c') (a : Passed c n) {V V' : Vault p} (j) (o : F.Order)
    (v : ∀ i : F.Index, (o.Has .nonces i → V'.nonces (n, i) = V.nonces (n, i)) ∧ (o.Has .kits i → V'.kits (n, i) = V.kits (n, i))) :
    helperOf c' V' j n o = helperOf c V j n o := funext fun i => by
  simp only [Client.helperOf, h.outs a]
  by_cases x : o.Has .nonces i <;> by_cases y : o.Has .kits i <;> simp only [x, y, if_true, if_false, (v i).1, (v i).2]
variable {s s' : First.Copy F C C'} (h : Stays s.base s'.base) (a : Passed s.base n)
include h a
theorem Stays.recordNamed : (s'.record n).elim 0 (·.2.named) = (s.record n).elim 0 (·.2.named) := by
  obtain ⟨o, rid, b, b', -, -, a₃, a₄, a₅, a₆, -, -, -, -, -, -, -, b₅, -⟩ := h.both a
  simp only [First.Copy.record, a₃, a₄, Option.bind_some, a₅, a₆, Option.map_some, Option.elim_some, b₅]
theorem Stays.trueMove (k i v) : trueMove k s' (n, i) v = trueMove k s (n, i) v := by simp only [Client.trueMove, h.recordNamed a]
theorem Stays.hiddenPart (k S i j v) : hiddenPart k s' S (n, i) j v = hiddenPart k s S (n, i) j v := by simp only [Client.hiddenPart, h.trueMove a]
theorem Stays.padShift (r : s.base.desk.book.requests.length = s.base.orders.length) (k) (l : Label F.rings) (e : l.attempt.1 = n) :
    padShift k s' l = padShift k s l := by
  rcases l with _ | ⟨⟨n', i⟩, t, v⟩ | _ | _ <;> try rfl
  cases e
  replace a : Passed s.base n' := a
  obtain ⟨o, -, -, z, -⟩ := id a
  have lt := (List.getElem?_eq_some_iff.1 z).1
  have y := List.getElem?_eq_getElem (r ▸ lt : n' < s.base.desk.book.requests.length)
  funext u
  simp only [Client.padShift, y, h.requests _ _ y, h.hiddenPart a]
variable (k : s'.more.key = s.more.key)
include k
theorem Stays.moveTag (i v) : s'.moveTag (n, i) v = s.moveTag (n, i) v := by simp only [First.Copy.moveTag, h.recordNamed a, k]
theorem Stays.shift (i v) : s'.shift (n, i) v = s.shift (n, i) v := by
  rw [First.Copy.shift, First.Copy.shift, h.moveTag a k]
  obtain ⟨o, rid, b, b', -, -, a₃, a₄, a₅, a₆, -, a₈, -, -, -, -, -, b₅, b₆, b₇, b₈, b₉, d⟩ := h.both a
  simp only [First.Copy.record, a₃, a₄, Option.bind_some, a₅, a₆, Option.map_some, Option.elim_some, Record.run, Record.hand, a₈, b₅, b₆, b₇, b₈, b₉, d]
theorem Stays.weighed (r i j v) : s'.weighed r (n, i) j v = s.weighed r (n, i) j v := by simp only [First.Copy.weighed, h.shift a k]
theorem Stays.naming (y : s.base.desk.book.keyed) : s'.naming n = s.naming n := by
  have sh := h.shift a k
  obtain ⟨o, rid, b, b', a₁, a₂, a₃, a₄, a₅, a₆, -, -, a₉, -⟩ := h.both a
  funext e i
  simp only [First.Copy.naming, First.Copy.record, a₁, a₂, a₃, a₄, Option.bind_some, a₅, a₆, Option.map_some, a₉, k, h.named y, sh]
end After

end MoulinCores.Run.Client
