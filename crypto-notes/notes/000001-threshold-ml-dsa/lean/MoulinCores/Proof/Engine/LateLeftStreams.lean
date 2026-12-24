import MoulinCores.Proof.Engine.LateLeftForms
import MoulinCores.Proof.Engine.Unread

/-! # The hidden stream of a name is drawn late on the left side -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Unread LateLeft
namespace LateLeft.Streams
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {α : Type}

/-- The streams of born names, and `t` at the others. -/
def hidOf (f : (F.setting C C').Func) (t : F.Dg → F.Sources × F.Values) : F.Dg → F.Sources × F.Values :=
  fun rid => if Born f rid then f.hid rid else t rid
/-- Uniform streams at the names that are not born. -/
def fill (u : Left F C C') : PMF (Left F C C') := (unif _).map fun t => (u.1, withHid (hidOf u.2 t) u.2)
/-- The state of a result with other streams. -/
def moved (t : F.Dg → F.Sources × F.Values) (r : α × Left F C C') : α × Left F C C' := (r.1, r.2.1, withHid t r.2.2)
/-- What follows a late step. -/
def filled (r : α × Left F C C') : O F C C' (α × Left F C C') := (r.1, ·) <$> sample (fill r.2)

theorem hidOf_born {f : (F.setting C C').Func} {t rid} (h : Born f rid) : hidOf f t rid = f.hid rid := if_pos h
theorem hidOf_same {f f' : (F.setting C C').Func} (a : f'.hid = f.hid) (b : ∀ rid, Born f' rid ↔ Born f rid) : hidOf f' = hidOf f := by
  funext t rid; simp only [hidOf, a, b]
theorem hidOf_birth {f f' : (F.setting C C').Func} {rid a} (no : ¬ Born f rid) (h : f'.hid = update f.hid rid a) (yes : Born f' rid)
    (b : ∀ rid', rid' ≠ rid → (Born f' rid' ↔ Born f rid')) (m) : hidOf f' m = hidOf f (update m rid a) := by
  funext rid'
  by_cases e : rid' = rid
  · subst e; simp only [hidOf, if_pos yes, if_neg no, h, update_self]
  · simp only [hidOf, b rid' e, h, update_of_ne e]
theorem filled_same (r : α × Left F C C') : (filled r).Same (sample (unif _) >>= fun t => pure (moved (hidOf r.2.2 t) r)) := by
  unfold filled fill
  rw [map_eq_pure_bind]
  exact Prog.Same.sample_map _ _ _
theorem fill_same (u : Left F C C') (k : Left F C C' → O F C C' α) :
    (sample (fill u) >>= k).Same (sample (unif _) >>= fun t => k (u.1, withHid (hidOf u.2 t) u.2)) := Prog.Same.sample_map _ _ _
/-- Streams that a step does not read are drawn after it. -/
theorem after {β : Type} (g : (F.Dg → F.Sources × F.Values) → F.Dg → F.Sources × F.Values) (c : O F C C' β) (e : β → α × Left F C C') :
    (sample (unif _) >>= fun t => (fun r => moved (g t) (e r)) <$> c).Same
      (c >>= fun r => sample (unif _) >>= fun t => pure (moved (g t) (e r))) := by
  simp only [map_eq_pure_bind]
  exact Prog.Same.sample_comm _ _ _
/-- A step that reads born streams alone, and bears no name. -/
theorem idle {s : F.Home C C'} {f} {k : Left F C C' → O F C C' (α × Left F C C')} {c : O F C C' (α × Left F C C')}
    (h : ∀ t, k (s, withHid (hidOf f t) f) = moved (hidOf f t) <$> c) (kept : Leaves (fun r => Kept X f r.2.2) c) :
    (sample (fill (s, f)) >>= k).Same (c >>= filled) := by
  refine (fill_same _ _).trans ?_
  simp only [h]
  refine (after (hidOf f) c id).trans (same_right kept fun r hr => ?_)
  rw [← hidOf_same hr.2.1 hr.2.2]
  exact (filled_same r).symm

theorem leaves_port {Q : Type} {A : Q → Type} {P : α → Prop} {c : Prog Q A α} (h : Leaves P c) : Leaves P (port (F := F) c) := leaves_via h _

/-! ## The moves that both hosts share -/
variable (g : Given X) (key : Key) {s : F.Home C C'} {f : (F.setting C C').Func} (h : Inv X f)
/-- The move is neither a start on a request nor an entry of a signer's terms. -/
def Shared (f : (F.setting C C').Func) : F.Turn (F.setting C C').Adv → Prop
  | .start _ (.inl _) => False
  | .engine (.enter j m ..) => ¬ ∃ y, Next f j m y
  | _ => True
theorem ready_kept (h : Inv X f) (z) : Kept X f (ready f z) := by
  cases z <;> first | exact h.entry _ | exact h.kept
theorem ready_first {z} (hz : Shared f (.engine z)) : ¬ FirstTerms (ready f z) z := by
  cases z <;> first | exact fun ⟨y, a, _⟩ => hz ⟨y, a⟩ | exact id
theorem Kept.trans {f f' f'' : (F.setting C C').Func} (a : Kept X f f') (b : Kept X f' f'') : Kept X f f'' :=
  ⟨b.1, b.2.1.trans a.2.1, fun rid => (b.2.2 rid).trans (a.2.2 rid)⟩
include g h in
theorem left_kept (x) (hx : Shared f x) : Leaves (fun r => Kept X f r.2.2) (Over.left N X key x (s, f)) := by
  cases x with
  | hash z => rw [left_hash]; split_ifs; exacts [leaves_map (leaves_all _ fun _ => h.kept), h.kept]
  | key named short =>
    rw [left_key]; show Kept X f (Prod.snd (Prod.snd _))
    generalize stored key f short _ = t
    generalize (if KeyTest key.2.1 then some key.pub else none) = k
    split_ifs
    · exact h.kept
    · dsimp only; split_ifs; exacts [h.store _, h.kept]
  | draw j =>
    rw [left_draw]; split_ifs
    exacts [h.kept, leaves_map (leaves_port (draw_kept h j))]
  | start j x =>
    rcases x with o | x
    · exact hx.elim
    · rw [left_other]; exact h.kept
  | collect j m =>
    rw [left_collect]; show Kept X f (Prod.snd (Prod.snd _))
    split
    · split_ifs <;> exact h.kept
    · exact h.kept
  | fail j m => rw [left_fail]; exact h.kept
  | late x marks => rw [left_late]; exact leaves_map (leaves_all _ fun _ => h.kept)
  | engine z =>
    rw [left_engine]
    exact leaves_map (leaves_port (leaves_mono (adv_kept g (ready_kept h z).1 z (ready_first hx)) fun _ a => Kept.trans (ready_kept h z) a))
theorem stored_hid (t short l) : stored key (withHid t f) short l = stored key f short l := rfl
include g h in
theorem left_hid (x) (hx : Shared f x) {t} (ht : ∀ rid, Born f rid → t rid = f.hid rid) :
    Over.left N X key x (s, withHid t f) = moved t <$> Over.left N X key x (s, f) := by
  cases x with
  | hash z => rw [left_hash, left_hash]; split_ifs; exacts [by rw [Functor.map_map]; rfl, rfl]
  | key named short =>
    rw [left_key, left_key, map_pure, stored_hid]; refine congrArg pure ?_
    generalize stored key f short _ = t
    generalize (if KeyTest key.2.1 then some key.pub else none) = k
    split_ifs
    · rfl
    · cases k <;> rfl
  | draw j =>
    rw [left_draw, left_draw]; split_ifs
    · rfl
    · rw [user_hid _ (fun _ _ _ e => by cases e), port_map, Functor.map_map, Functor.map_map]; rfl
  | start j x =>
    rcases x with o | x
    · exact hx.elim
    · rw [left_other, left_other]; rfl
  | collect j m =>
    rw [left_collect, left_collect, map_pure]; refine congrArg pure ?_
    rw [show (withHid t f).stand = f.stand from rfl]
    generalize f.stand j m = y
    generalize Option.bind _ _ = z
    rcases z with _ | ⟨n, r⟩
    · rfl
    · cases y <;> first | rfl | (dsimp only; split_ifs <;> rfl)
  | fail j m => rfl
  | late x marks => rw [left_late, left_late, Functor.map_map]; rfl
  | engine z =>
    have e : ready (withHid t f) z = withHid t (ready f z) := by cases z <;> rfl
    have k := ready_kept h z
    rw [left_engine, left_engine, e, adv_hid g k.1 (fun rid b => (ht rid ((k.2.2 rid).1 b)).trans (congrFun k.2.1 rid).symm) z (ready_first hx),
      port_map, Functor.map_map, Functor.map_map]
    rfl
theorem mid_shared (x) (hx : Shared f x) : midLeft N X key x (s, f) = Over.left N X key x (s, f) := by
  rcases x with _ | _ | _ | ⟨j, o | x⟩ | _ | _ | _ | z
  case start.inl => exact hx.elim
  case engine => cases z <;> first | exact dif_neg hx | rfl
  all_goals rfl
theorem late_shared (x) (hx : Shared f x) : lateLeft N X key x (s, f) = Over.left N X key x (s, f) := by
  rcases x with _ | _ | _ | ⟨j, o | x⟩ | _ | _ | _ | z
  case start.inl => exact hx.elim
  case engine => cases z <;> first | exact dif_neg hx | rfl
  all_goals rfl
theorem shared_hid {x} (hx : Shared f x) (t) : Shared (withHid t f) x := by
  rcases x with _ | _ | _ | ⟨j, o | x⟩ | _ | _ | _ | z
  case engine => cases z <;> exact hx
  all_goals exact hx

/-! ## The late host, with its draws written out -/
/-- A new stream for the name if `c` holds. -/
def anew (c : Prop) [Decidable c] (f : (F.setting C C').Func) (rid : F.Dg) : O F C C' (F.setting C C').Func :=
  if c then (fun a => withHid (update f.hid rid a) f) <$> sample (unif (F.Sources × F.Values)) else pure f
theorem anew_same {β : Type} (c : Prop) [Decidable c] (f rid) (k : (F.setting C C').Func → O F C C' β) :
    (sample (if c then redraw f rid else pure f) >>= k).Same (anew c f rid >>= k) := by
  unfold anew; split_ifs
  · rw [bind_map_left]; exact Prog.Same.sample_map _ _ _
  · exact Prog.Same.sample_pure _ _
theorem anew_inv (h : Inv X f) (c) [Decidable c] (rid) : Leaves (Inv X) (anew c f rid) := by
  unfold anew; split_ifs
  exacts [leaves_map (leaves_all _ fun _ => h.hid _), h]
variable (X) in
def goLate (s : F.Home C C') (f : (F.setting C C').Func) (j : p.Party) (o : F.Order) (s' : F.Front) : O F C C' (Option (F.Dg × ℕ) × Left F C C') :=
  port (user X.profile (.start j (.inl o) 0) f) >>= fun r : Option (F.Dg × ℕ) × _ => match r with
    | (none, f) => pure (none, s, f)
    | (some b, f) => anew ((∃ B, f.records b.1 = some B ∧ B.Joined) ∧ o.program ≠ .attempts) f b.1 >>= fun f =>
      pure (some b, { s with toFront := s' }, f)
/-- The state in which a signer sends its terms, with the noise `y`. -/
def armed (key : Key) (f : (F.setting C C').Func) (j : p.Party) (m : ℕ) (y₀ : F.Dg × (F.setting C C').Record × F.Order) (y : F.Index → Pair) :
    (F.setting C C').Func :=
  { f.note y₀.1 { y₀.2.1 with priv := update y₀.2.1.priv j (some fun a => image key.1.2 (y a)) } with entry := put f.entry j m (some fun _ => ()) }
variable (X) in
/-- The entry of the terms. -/
def sends (key : Key) (s : F.Home C C') (f : (F.setting C C').Func) (j : p.Party) (m : ℕ) (e offset : F.Values) (y₀ : F.Dg × (F.setting C C').Record × F.Order) :
    O F C C' (F.Values × Left F C C') :=
  sample (noiseOf s j y₀.2.2) >>= fun y => (fun r => (r.1, { s with noise := withNoise s (s.number y₀.2.2) j y }, r.2)) <$>
    port (adversary X.matching (.enter j m e offset) (armed key f j m y₀ y))
variable (N X) in
def written (key : Key) : (x : F.Turn (F.setting C C').Adv) → Left F C C' → O F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × Left F C C')
  | .start j (.inl o), (s, f) =>
    if j ∈ p.signers o.crew then (s.join N C j o).elim (pure (none, s, f)) (goLate X s f j o) else goLate X s f j o s.toFront
  | .engine (.enter j m e offset), (s, f) =>
    if h : ∃ y, Next f j m y then anew (Unsent h.choose.2.1 h.choose.2.2) f h.choose.1 >>= fun f => sends X key s f j m e offset h.choose
    else Over.left N X key (.engine (.enter j m e offset)) (s, f)
  | x, s => Over.left N X key x s
theorem written_shared (x) (hx : Shared f x) : written N X key x (s, f) = Over.left N X key x (s, f) := by
  rcases x with _ | _ | _ | ⟨j, o | x⟩ | _ | _ | _ | z
  case start.inl => exact hx.elim
  case engine => cases z <;> first | exact dif_neg hx | rfl
  all_goals rfl
theorem cases_turn {P : F.Turn (F.setting C C').Adv → Prop} (f : (F.setting C C').Func) (a : ∀ x, Shared f x → P x)
    (b : ∀ j o, P (.start j (.inl o))) (c : ∀ j m e offset, (∃ y, Next f j m y) → P (.engine (.enter j m e offset))) (x) : P x := by
  by_cases hx : Shared f x
  · exact a x hx
  · rcases x with _ | _ | _ | ⟨j, o | x⟩ | _ | _ | _ | z
    case start.inl => exact b j o
    case engine => cases z <;> first | exact c _ _ _ _ (not_not.1 hx) | exact (hx trivial).elim
    all_goals exact (hx trivial).elim
theorem late_written (x) (u : Left F C C') : (lateLeft N X key x u).Same (written N X key x u) := by
  obtain ⟨s, f⟩ := u
  have go (j o s') : (do
      match (← port (user X.profile (.start j (.inl o) 0) f) : Option (F.Dg × ℕ) × _) with
      | (none, f) => pure (none, s, f)
      | (some b, f) => (fun f => (some b, { s with toFront := s' }, f)) <$> sample (atJoin f o b.1) :
      O F C C' (Option (F.Dg × ℕ) × Left F C C')).Same (goLate X s f j o s') := by
    refine Prog.Same.right _ ?_
    rintro ⟨_ | b, f'⟩
    · rfl
    · exact (Prog.Same.of_eq (map_eq_pure_bind ..)).trans (anew_same _ _ _ _)
  induction x using cases_turn f with
  | a x hx => rw [late_shared key x hx, written_shared key x hx]
  | b j o =>
    simp only [lateLeft, written]
    split_ifs
    · cases s.join N C j o
      exacts [.refl _, go _ _ _]
    · exact go _ _ _
  | c j m e offset hn =>
    simp only [lateLeft, written, dif_pos hn]
    refine (anew_same _ _ _ _).trans (Prog.Same.right _ fun f' => Prog.Same.right _ fun y => .of_eq ?_)
    exact (map_eq_pure_bind ..).symm

/-! ## A start -/
include h in
theorem go_inv (j o s') : Leaves (fun r => Inv X r.2.2) (goLate X s f j o s') := by
  refine leaves_bind (leaves_port (start_kept h j o 0)) ?_
  rintro ⟨_ | b, f'⟩ hr
  · exact hr.1
  · exact leaves_bind (anew_inv hr.1 _ _) fun _ a => a
include h in
theorem go_step (j o s') : (sample (unif _) >>= fun t => (fun r : Option (F.Dg × ℕ) × _ => (r.1, r.1.elim s fun _ => { s with toFront := s' }, r.2)) <$>
    port (user X.profile (.start j (.inl o) 0) (withHid (hidOf f t) f))).Same (goLate X s f j o s' >>= filled) := by
  refine .trans (.of_eq (congrArg _ (funext fun t => ?_))) ((after (hidOf f) (port (user X.profile (.start j (.inl o) 0) f))
    fun r : Option (F.Dg × ℕ) × _ => (r.1, r.1.elim s fun _ => { s with toFront := s' }, r.2)).trans ?_)
  · rw [user_hid _ (fun _ _ _ e => by cases e), port_map, Functor.map_map]; rfl
  rw [goLate, bind_assoc]
  refine same_right (leaves_port (start_kept h j o 0)) ?_
  rintro ⟨_ | b, f'⟩ ⟨-, hh, hr⟩
  · rw [← hidOf_same hh (born_same hr)]; exact (filled_same (none, s, f')).symm
  · obtain ⟨B, hr, hx, no, same⟩ := hr
    have now : f'.records b.1 = some B := by rw [show f'.records = _ from hr, update_self]
    show Prog.Same _ ((anew _ f' b.1 >>= fun f => pure (some b, { s with toFront := s' }, f)) >>= filled)
    unfold anew
    split_ifs with c
    · rw [bind_assoc, bind_map_left]
      refine (same_update b.1 _).trans (Prog.Same.right _ fun a => ?_)
      obtain ⟨⟨B', e, J⟩, c⟩ := c
      obtain rfl := Option.some.inj (e.symm.trans now)
      refine .trans (.of_eq ?_) (filled_same (some b, { s with toFront := s' }, withHid (update f'.hid b.1 a) f')).symm
      refine congrArg _ (funext fun m => ?_)
      rw [hidOf_birth (f' := withHid (update f'.hid b.1 a) f') (no c) (by rw [← show f'.hid = f.hid from hh]) ⟨B', o, e, hx, by rwa [if_neg c]⟩
        fun rid' e => born_off (f' := f') hr e]
      rfl
    · rw [← hidOf_same hh fun rid => ?_]
      · exact (filled_same (some b, { s with toFront := s' }, f')).symm
      · by_cases e : rid = b.1
        · subst e
          by_cases a : o.program = .attempts
          · exact same a
          · refine iff_of_false (fun d => c ⟨⟨B, now, ?_⟩, a⟩) (no a)
            have := (born_iff now hx).1 d
            rwa [if_neg a] at this
        · exact born_off hr e

/-! ## An entry of terms -/
section Terms
variable {j : p.Party} {m : ℕ} {y₀ : F.Dg × (F.setting C C').Record × F.Order} (hn : Next f j m y₀) (e offset : F.Values)
include hn in
theorem next_hid (t) : Next (withHid t f) j m y₀ := hn
include h hn in
theorem armed_kept (y) : Kept X f (armed key f j m y₀ y) := by
  obtain ⟨B, hB, J⟩ := h.going j m _ _ hn.1
  obtain rfl := Option.some.inj (hB.symm.trans hn.2.1)
  have J' : ({ y₀.2.1 with priv := update y₀.2.1.priv j (some fun a => image key.1.2 (y a)) } : (F.setting C C').Record).Joined :=
    fun l a b => by
      by_cases e : l = j
      · subst e; simp
      · simpa [update_of_ne e] using J l a b
  exact ⟨h.note hB rfl rfl rfl (fun _ => J') rfl (fun _ => id) fun _ _ _ => .inl, rfl,
    born_note hB rfl rfl (iff_of_true J' J) fun _ _ _ => .rfl⟩
include g h hn in
/-- The answer to the entry, written out. -/
theorem enter_eq (y) : adversary X.matching (.enter j m e offset) (armed key f j m y₀ y) =
    let f' := armed key f j m y₀ y
    let B : (F.setting C C').Record := { y₀.2.1 with priv := update y₀.2.1.priv j (some fun a => image key.1.2 (y a)) }
    (fun u => let o := B.enter (f.streams y₀.2.1.req.prog y₀.1) (fun a => image key.1.2 (y a)) j y₀.2.2.sends (B.extend j y₀.2.2.sends e) () offset u
      (o.1, { f'.note y₀.1 o.2 with stand := put f'.stand j m (.going y₀.1 (y₀.2.2.sends + 1)), entry := put f'.entry j m none })) <$> sample (unif _) := by
  obtain ⟨-, o, hx, -, hr⟩ := h.records _ _ hn.2.1
  obtain rfl : o = y₀.2.2 := Sum.inl.inj (hx.symm.trans hn.2.2.1)
  have a : (armed key f j m y₀ y).stand j m = .going y₀.1 y₀.2.2.sends := hn.1
  have b : (armed key f j m y₀ y).entry j m = some (fun _ => ()) := by simp [armed, Setting.put]
  have c : (armed key f j m y₀ y).records y₀.1 = some { y₀.2.1 with priv := update y₀.2.1.priv j (some fun a => image key.1.2 (y a)) } :=
    update_self y₀.1 _ f.records
  simp only [adversary, a, b, c, update_self]
  rw [if_pos ⟨by rw [hr]; exact (g.frame.roles _).1 hn.2.2.2.2.1, by
    rw [hr]; exact Nat.le_succ_of_le (Depth.sends _ hn.2.2.2.1), hn.2.2.2.2.2⟩]
  rfl
include g h hn in
theorem sends_hid {t} (ht : t y₀.1 = f.hid y₀.1) :
    sends X key s (withHid t f) j m e offset y₀ = moved t <$> sends X key s f j m e offset y₀ := by
  simp only [sends, _root_.map_bind, Functor.map_map]
  refine congrArg _ (funext fun y => ?_)
  rw [enter_eq g key (h.hid t) (next_hid hn t), enter_eq g key h hn, streams_born ht]
  simp only [port_map, Functor.map_map]
  rfl
include g h hn in
theorem sends_leaves : Leaves (fun r => Inv X r.2.2 ∧ r.2.2.hid = f.hid ∧ Born r.2.2 y₀.1 ∧ ∀ rid, rid ≠ y₀.1 → (Born r.2.2 rid ↔ Born f rid))
    (sends X key s f j m e offset y₀) := by
  refine leaves_bind (leaves_true _) fun y _ => leaves_map (leaves_port ?_)
  rw [enter_eq g key h hn]
  refine leaves_map (leaves_all _ fun u => ?_)
  have k := armed_kept key h hn y
  have c : (armed key f j m y₀ y).records y₀.1 = some { y₀.2.1 with priv := update y₀.2.1.priv j (some fun a => image key.1.2 (y a)) } :=
    update_self y₀.1 _ f.records
  obtain ⟨B, hB, J⟩ := k.1.going j m _ _ hn.1
  obtain rfl := Option.some.inj (hB.symm.trans c)
  refine ⟨k.1.note c rfl rfl rfl id rfl (fun _ => id) fun l n z d =>
    (put_cases d).elim (fun a => .inr (.inr (.inr (.inr ⟨J, _, a.symm⟩)))) .inl, rfl,
    ⟨_, y₀.2.2, update_self y₀.1 _ (armed key f j m y₀ y).records, hn.2.2.1, ?_⟩, fun rid d => (born_off rfl d).trans (k.2.2 rid)⟩
  rw [if_pos hn.2.2.2.1]
  intro u
  have := u j hn.2.2.2.2.1
  simp [Record.enter, Setting.put] at this
include g h hn in
theorem terms_step : (sample (unif _) >>= fun t => sends X key s (withHid (hidOf f t) f) j m e offset y₀).Same
    ((anew (Unsent y₀.2.1 y₀.2.2) f y₀.1 >>= fun f => sends X key s f j m e offset y₀) >>= filled) := by
  have born : Born f y₀.1 ↔ ¬ Unsent y₀.2.1 y₀.2.2 := by rw [born_iff hn.2.1 hn.2.2.1, if_pos hn.2.2.2.1]
  unfold anew
  split_ifs with c
  · rw [bind_assoc, bind_map_left]
    refine (same_update y₀.1 _).trans (Prog.Same.right _ fun a => ?_)
    have no : ¬ Born f y₀.1 := fun b => born.1 b c
    have eq (t) : sends X key s (withHid (hidOf f (update t y₀.1 a)) f) j m e offset y₀ =
        moved (hidOf f (update t y₀.1 a)) <$> sends X key s (withHid (update f.hid y₀.1 a) f) j m e offset y₀ :=
      sends_hid g key (h.hid (update f.hid y₀.1 a)) (next_hid hn _) e offset (t := hidOf f (update t y₀.1 a))
        (by simp only [hidOf, if_neg no, update_self])
    simp only [eq]
    refine (after (fun t => hidOf f (update t y₀.1 a)) _ id).trans (same_right (sends_leaves g key (h.hid (update f.hid y₀.1 a)) (next_hid hn _) e offset) fun r hr => ?_)
    refine .trans (.of_eq (congrArg _ (funext fun t => ?_))) (filled_same r).symm
    rw [hidOf_birth no hr.2.1 hr.2.2.1 hr.2.2.2]; rfl
  · rw [pure_bind]
    have yes := born.2 c
    simp only [fun t => sends_hid (s := s) g key h hn e offset (hidOf_born (t := t) yes)]
    refine (after (hidOf f) _ id).trans (same_right (sends_leaves g key h hn e offset) fun r hr => ?_)
    rw [← hidOf_same hr.2.1 fun rid => ?_]
    · exact (filled_same r).symm
    · by_cases d : rid = y₀.1
      · rw [d]; exact iff_of_true hr.2.2.1 yes
      · exact hr.2.2.2 rid d
end Terms

/-! ## All moves -/
include g h in
theorem written_inv (x) : Leaves (fun r => Inv X r.2.2) (written N X key x (s, f)) := by
  induction x using cases_turn f with
  | a x hx => rw [written_shared key x hx]; exact leaves_mono (left_kept g key h x hx) fun _ a => a.1
  | b j o =>
    simp only [written]
    split_ifs
    · cases s.join N C j o
      exacts [h, go_inv h _ _ _]
    · exact go_inv h _ _ _
  | c j m e offset hn =>
    simp only [written, dif_pos hn]
    unfold anew
    split_ifs
    · rw [bind_map_left]
      exact leaves_bind (leaves_true _) fun a _ => leaves_mono (sends_leaves g key (h.hid (update f.hid hn.choose.1 a)) (next_hid hn.choose_spec _) e offset) fun _ b => b.1
    · exact leaves_mono (sends_leaves g key h hn.choose_spec e offset) fun _ b => b.1
include g h in
theorem move_step (x) : (sample (fill (s, f)) >>= midLeft N X key x).Same (written N X key x (s, f) >>= filled) := by
  induction x using cases_turn f with
  | a x hx =>
    rw [written_shared key x hx]
    exact idle (fun t => (mid_shared key x (shared_hid hx _)).trans (left_hid g key h x hx fun _ => hidOf_born)) (left_kept g key h x hx)
  | b j o =>
    refine (fill_same _ _).trans ?_
    simp only [midLeft, written]
    split_ifs
    · cases s.join N C j o
      · exact (filled_same (none, s, f)).symm
      · exact go_step h _ _ _
    · exact go_step h _ _ _
  | c j m e offset hn =>
    refine (fill_same _ _).trans ?_
    simp only [written, dif_pos hn]
    refine .trans (.of_eq (congrArg _ (funext fun t => ?_))) (terms_step g key h hn.choose_spec e offset)
    exact dif_pos (show ∃ y, Next (withHid (hidOf f t) f) j m y from hn)

/-- The code of a host. -/
def code {σ : Type} (k : (x : F.Turn (F.setting C C').Adv) → σ → O F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × σ)) (book : σ → Book p) :
    (x : Q F C C') → σ → O F C C' (QV F C C' x × σ)
  | .inl (.inl z), s => (·, s) <$> hashed z
  | .inl (.inr x), s => k x s
  | .inr _, s => pure (((book s).key, (book s).signed), s)
theorem chance_code {σ : Type} (P : F.RunPlayer C C' (Bytes × Sig)) (k) (book : σ → Book p) (s : σ) (T) :
    chance P key (host k book) (s, T) =
      mean (lawWith (ro ν) (Prod.fst <$> (judged P key.pub.pk).serve (code k book) s) T) fun r => ind r.1 := by
  have : host k book = under (ro ν) (code k book) :=
    congrArg (under (ro ν)) (funext₂ fun (x : Q F C C') (s : σ) => by rcases x with (z | x) | x <;> rfl)
  rw [mean_lawWith_map, mean_lawWith_serve, chance, this]
include g in
/-- The two facts on each call that the late draw asks for. -/
theorem code_step (x : Q F C C') (u : Left F C C') (hu : Inv X u.2) :
    Leaves (fun r => Inv X r.2.2) (code (written N X key) (·.1.desk.book) x u) ∧
    (sample (fill u) >>= code (midLeft N X key) (·.1.desk.book) x).Same
      (code (written N X key) (·.1.desk.book) x u >>= fun r => (r.1, ·) <$> sample (fill r.2)) := by
  rcases x with (z | x) | x
  · exact ⟨leaves_map (leaves_all _ fun _ => hu),
      idle (fun t => by simp only [code, Functor.map_map]; rfl) (leaves_map (leaves_all _ fun _ => hu.kept))⟩
  · exact ⟨written_inv g key hu x, move_step g key hu x⟩
  · exact ⟨hu, idle (fun t => rfl) hu.kept⟩
theorem code_written (x : Q F C C') (u : Left F C C') :
    (code (lateLeft N X key) (·.1.desk.book) x u).Same (code (written N X key) (·.1.desk.book) x u) := by
  rcases x with (z | x) | x
  exacts [.refl _, late_written key x u, .refl _]
end LateLeft.Streams
open LateLeft.Streams in
theorem stepStreams : StepStreams := by
  intro p F C C' X N P key g
  have no (t rid) : ¬ Born (first (F := F) (C := C) (C' := C') t) rid := fun ⟨_, _, e, _⟩ => nomatch e
  have a := serve_fill (k := code (midLeft N X key) (·.1.desk.book)) (k' := code (written N X key) (·.1.desk.book)) fill (fun u => Inv X u.2)
    (fun x u hu => (code_step g key x u hu).1) (fun x u hu => (code_step g key x u hu).2)
    (judged P key.pub.pk) ({}, first fun _ => (default, 0)) (inv_first _)
  have b := (Prog.Same.serve_host (judged P key.pub.pk) (k := code (lateLeft N X key) (·.1.desk.book))
    (k' := code (written N X key) (·.1.desk.book)) (code_written key) ({}, first fun _ => (default, 0))).map Prod.fst
  simp only [chance_code]
  rw [b _ _ _, ← ((fill_same _ _).symm.trans a) _ _ _, mean_lawWith_sample_seq]
  refine le_of_eq (congrArg _ (funext fun t => ?_))
  rw [show hidOf (first fun _ => (default, 0)) t = t from funext fun rid => if_neg (no _ rid)]
  rfl

end MoulinCores.Run
