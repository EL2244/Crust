import OutsideTables.Known.Statement.Engine
import OutsideTables.Known.Proof.Moves
import OutsideTables.Known.Proof.Agree
import Common.Tools.Calls

/-! # One move on the engine with all streams is one move of the shifted player, until two requests share a name -/
noncomputable section
namespace OutsideTables.Wire.Known
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key} {κ : (z : Table R) → z.Val}

theorem leaves_via {Q Q' α : Type} {A : Q → Type} {A' : Q' → Type} {P : α → Prop} {x : Prog Q A α} (h : Leaves P x) (k : (z : Q) → Prog Q' A' (A z)) : Leaves P (x.via k) := by
  induction x with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask z _ ih => exact leaves_bind (leaves_true (k z)) fun b _ => ih b (h b)
/-- Moves of `Wire/Game` that read nothing of what is named. -/
def Blind : Move R → Prop | .key _ | .take .. | .call (.join ..) => True | _ => False
theorem wire_keeps (x : Move R) (h : Blind x) (s : Desk R × Vault p) : Leaves (fun r => Keeps s r.2) (Wire.move C C' Cs cap key x s) := by
  obtain ⟨W, V⟩ := s
  cases x
  case key =>
    refine leaves_bind (booked_keeps True .key nofun (W, V)) fun r k => ?_
    show Keeps _ (ite _ _ _, _); split_ifs <;> exact k
  case take j b w c _ => exact leaves_bind (leaves_true _) fun _ _ => booked_keeps _ (.take j b w c) nofun _
  case call x =>
    cases x <;> try exact h.elim
    rw [Wire.move, if_pos (by trivial)]
    exact leaves_bind (booked_keeps True (.join ..) nofun (W, V)) fun r k => k
  all_goals exact h.elim
theorem wire_filled (o : Filed p) (x : Move R) (h : Blind x) (W : Desk R) (V : Vault p) : Wire.move C C' Cs cap key x (filled Cs κ o W, V) =
    (fun r => (r.1, filled Cs κ o r.2.1, r.2.2)) <$> Wire.move C C' Cs cap key x (W, V) := by
  cases x
  case key =>
    simp only [Wire.move, booked_filled, map_bind, bind_map_left, map_pure]
    refine congrArg _ (funext fun r => ?_)
    by_cases c : W.book.key = none
    · rw [if_pos c, if_pos (show (filled Cs κ o W).book.key = none from c)]; rfl
    · rw [if_neg c, if_neg (show ¬ (filled Cs κ o W).book.key = none from c)]
  case take => simp only [Wire.move, booked_filled, map_bind]; rfl
  case call x =>
    cases x <;> try exact h.elim
    rw [Wire.move, Wire.move, if_pos (by trivial), if_pos (by trivial)]
    simp only [Wire.sending, booked_filled, map_bind, bind_map_left]; rfl
  all_goals exact h.elim
/-- The other late moves. -/
def Sent : Move R → Prop | .hand .. | .take .. | .call (.order ..) => False | _ => True
theorem move_keeps (x : Move R) (h : Sent x) (s : Desk R × Vault p) (f : Filing s) : Leaves (fun r => Keeps s r.2) (move C C' Cs cap κ key x s) := by
  obtain ⟨W, V⟩ := s
  cases x
  case oracle => exact leaves_map (leaves_all _ fun _ => ⟨rfl, rfl⟩)
  case key n => exact wire_keeps (C' := C') (.key n) trivial _
  case enrol =>
    simp only [move]; split_ifs
    exacts [leaves_bind (leaves_true _) fun _ _ => leaves_map (leaves_all _ fun _ => ⟨rfl, rfl⟩), ⟨rfl, rfl⟩]
  case seeds j n e => exact leaves_bind (leaves_true _) fun _ _ => booked_keeps _ (.seeds j n e) nofun _
  case «show» j n i b _ => exact leaves_bind (leaves_true _) fun _ _ => booked_keeps _ (.show j n i b) nofun _
  case answer j n i e =>
    simp only [move]; split_ifs
    exacts [⟨rfl, rfl⟩, leaves_map (f := fun r : (Prop × Option (Message R)) × _ => (r.1.2, r.2)) (sending_keeps (.answer j n i) nofun e _)]
  case call x =>
    simp only [move]; split_ifs
    exacts [sending_keeps x (by rintro _ _ rfl; exact h) 0 _, ⟨rfl, rfl⟩]
  all_goals exact h.elim
theorem shift_form (x : Move R) (h : Sent x) : ∃ (c : Prop) (f : x.Reply → x.Reply) (no : x.Reply), ∀ t, shift C Cs κ (.inr x) t =
    if c then (fun r => (f r, t)) <$> call (R := Two (fun _ => Out) (Move.Reply (R := R))) (.inr x) else pure (no, t) := by
  cases x
  case enrol a S => exact ⟨True, Option.map (· + inRows Cs κ (.enrol S) a S), none, fun _ => by rw [if_pos trivial]; rfl⟩
  case answer j _ _ _ => exact ⟨j ∉ Cs, message C Cs κ (some j), none, fun _ => by by_cases c : j ∈ Cs <;> simp only [shift, c, not_true, not_false_iff, if_true, if_false]⟩
  case call x =>
    refine ⟨Plain x ∧ ∀ j ∈ sender x, j ∉ Cs, fun r => (r.1, message C Cs κ (sender x) r.2), (x.refuse, none), fun _ => ?_⟩
    cases x <;> first | exact h.elim | simp only [shift]
  case oracle z => exact ⟨True, id, by cases z <;> exact 0, fun _ => by rw [if_pos trivial]; rfl⟩
  case key => exact ⟨True, id, none, fun _ => by rw [if_pos trivial]; rfl⟩
  case seeds | «show» => exact ⟨True, id, False, fun _ => by rw [if_pos trivial]; rfl⟩
  all_goals exact h.elim
end OutsideTables.Wire.Known

namespace OutsideTables.Run.Known
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Wire.Known
open MoulinTables (Shares KeyShown)
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {sampler : Shares → PMF Pair} {Cs : Finset p.Holder} {cap : ℕ}
  {κ : (z : Table F.R) → z.Val} {Q Z β : Type} {A : Q → Type} {B : Z → Type} {E : Ports F C C' Q A Z β B} {key : Key} {υ : F.Dg → F.Rounds}

abbrev Kept (F : Frame p) := (p.Helper → ℕ) × (p.Helper → ℕ → Option (F.Dg × F.Order))
variable (Cs κ) in
def fill (o : Filed p) (s : F.Home) : F.Home := { s with desk := filled Cs κ o s.desk }
variable (Cs κ) in
def image (s : F.Home) : Kept F × F.Home := ((s.salts, s.runs), fill Cs κ s.desk.book.orders s)
/-- Each run stands on the request that is filed under its name. -/
def Sound (s : F.Home) : Prop := (∀ b, s.desk.named b ≠ none → s.desk.book.orders b ≠ none) ∧
  ∀ a n r, s.runs a n = some r → s.desk.book.orders (F.number r.1) = some r.2.toOrder
def Still (s s' : F.Home) : Prop := s'.desk.book.orders = s.desk.book.orders ∧ s'.desk.named = s.desk.named ∧ s'.salts = s.salts ∧ s'.runs = s.runs
theorem Still.sound {s s' : F.Home} (k : Still s s') (h : Sound s) : Sound s' := by
  unfold Sound; rw [k.1, k.2.1, k.2.2.2]; exact h
theorem of_still {α : Type} {s : F.Home} {c : Frame.Code F Q A (α × F.Home)} (k : Leaves (fun r => Still s r.2) c) (h : Sound s)
    {d} (e : (fun r => (r.1, (s.salts, s.runs), fill Cs κ s.desk.book.orders r.2)) <$> c = d) :
    (fun r => (r.1, image Cs κ r.2)) <$> c = d ∧ Leaves (fun r => r.2.clash ∨ Sound r.2) c :=
  ⟨(map_leaves k fun r hr => by rw [image, hr.1, hr.2.2.1, hr.2.2.2]).trans e, leaves_mono k fun _ hr => .inr (hr.sound h)⟩
theorem wired_still (x : Move F.R) (h : Blind x) (s : F.Home) : Leaves (fun r => Still s r.2) (wired C C' Cs cap key x s : Frame.Code F Q A _) :=
  leaves_map (leaves_via (leaves_mono (wire_keeps x h _) fun _ k => ⟨k.1, k.2, rfl, rfl⟩) _)
theorem wired_fill (o : Filed p) (x : Move F.R) (h : Blind x) (s : F.Home) : (wired C C' Cs cap key x (fill Cs κ o s) : Frame.Code F Q A _) =
    (fun r => (r.1, fill Cs κ o r.2)) <$> wired C C' Cs cap key x s := by
  simp only [wired, fill, wire_filled o x h, via_map, Functor.map_map]
theorem file_image {s : F.Home} (h : ∀ b, s.desk.named b ≠ none → s.desk.book.orders b ≠ none) (rid o) :
    fill Cs κ (s.file rid o).desk.book.orders (s.file rid o) = (fill Cs κ s.desk.book.orders s).file rid o := by
  simp only [Home.file, fill]
  rw [show (filled Cs κ s.desk.book.orders s.desk).book = s.desk.book from rfl]
  rcases e : s.desk.book.orders (F.number rid) with _ | x
  · have n : s.desk.named (F.number rid) = none := by_contra fun n => h _ n e
    simp only [filled]; congr 2; funext b; by_cases hb : b = F.number rid
    · rw [hb, n]; rfl
    · rw [update_of_ne hb]
  · rfl
theorem file_fields (s : F.Home) (rid o) : (s.file rid o).salts = s.salts ∧ (s.file rid o).runs = s.runs ∧ (s.file rid o).desk.named = s.desk.named ∧
    (s.clash → (s.file rid o).clash) ∧ (∀ b x, s.desk.book.orders b = some x → (s.file rid o).desk.book.orders b = some x) ∧
    ((s.file rid o).clash ∨ (s.file rid o).desk.book.orders (F.number rid) = some o.toOrder) := by
  simp only [Home.file]
  rcases e : s.desk.book.orders (F.number rid) with _ | x
  · refine ⟨rfl, rfl, rfl, id, fun b x h => ?_, .inr (by simp)⟩
    have : b ≠ F.number rid := fun hb => by rw [hb, e] at h; cases h
    simpa [update_of_ne this] using h
  · refine ⟨rfl, rfl, rfl, .inl, fun _ _ h => h, ?_⟩
    by_cases c : x = o.toOrder
    exacts [.inr (c ▸ e), .inl (.inr c)]
theorem file_sound {s : F.Home} (rid o) (h : ∀ b, s.desk.named b ≠ none → s.desk.book.orders b ≠ none)
    (r : ∀ a n r, s.runs a n = some r → r = (rid, o) ∨ s.desk.book.orders (F.number r.1) = some r.2.toOrder) : (s.file rid o).clash ∨ Sound (s.file rid o) := by
  obtain ⟨-, b, c, -, d, e⟩ := file_fields s rid o
  refine e.imp_right fun e => ⟨fun x n => ?_, fun a n y hy => ?_⟩
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h x (c ▸ n)); rw [d x y hy]; nofun
  · rcases r a n y (b ▸ hy) with rfl | k
    exacts [e, d _ _ k]
theorem fold_orders (b : ℕ) (l : List ℕ) (K : Book p) : (l.foldl (fun K i => counted cap K (nameOf b i)) K).orders = K.orders := by
  induction l generalizing K with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, ih, counted]; split <;> rfl

variable (sampler Cs cap κ E key υ) in
def full : (x : Bytes ⊕ F.Turn C C' Z) → F.Home → Frame.Code F Q A (Two (fun _ => Out) (Turn.Reply β B) x × F.Home)
  | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn sampler Cs cap κ E key υ x s
variable (sampler Cs cap E key υ) in
def bare : (x : Bytes ⊕ F.Turn C C' Z) → F.Home → Frame.Code F Q A (Two (fun _ => Out) (Turn.Reply β B) x × F.Home)
  | .inl z, s => (·, s) <$> hashed z | .inr x, s => turnWith sampler Cs cap E key υ x s

theorem hand_step (a n ν) (s : F.Home) (h : Sound s) :
    (fun r => (r.1, image Cs κ r.2)) <$> turn sampler Cs cap κ E key υ (.hand a n ν) s = (fun r => (r.1.1, r.1.2, r.2)) <$>
      (shift Cs κ (.inr (.hand a n ν)) (s.salts, s.runs)).serve (bare sampler Cs cap E key υ) (fill Cs κ s.desk.book.orders s) ∧
    Leaves (fun r => r.2.clash ∨ Sound r.2) (turn sampler Cs cap κ E key υ (.hand a n ν) s) := by
  simp only [turn, shift]
  by_cases ha : a ∈ C
  · rw [if_pos ha, if_pos ha]; exact ⟨rfl, .inr h⟩
  rw [if_neg ha, if_neg ha]
  rcases e : s.runs a n with _ | r
  · exact ⟨rfl, .inr h⟩
  have o := h.2 a n r e
  simp only [Option.elim_some, serve_map, serve_call, bare, turnWith, Functor.map_map]
  rw [show (fill Cs κ s.desk.book.orders s).runs a n = some r from e, Option.elim_some]
  by_cases d : (a, n) ∈ s.done
  · rw [if_pos d, if_pos (show (a, n) ∈ (fill Cs κ s.desk.book.orders s).done from d)]; exact ⟨rfl, .inr h⟩
  rw [if_neg d, if_neg (show (a, n) ∉ (fill Cs κ s.desk.book.orders s).done from d),
    show (fill Cs κ s.desk.book.orders s).desk.naming (F.number r.1) (parts (naming Cs κ r.2.toOrder.signers ν)) =
      naming Cs κ r.2.toOrder.signers (s.desk.naming (F.number r.1) (parts ν)) from naming_filled o s.desk (parts ν)]
  generalize s.desk.naming (F.number r.1) (parts ν) = μ
  have k := fold_orders (cap := cap) (F.number r.1) (List.range r.2.toOrder.attempts) s.desk.book
  have u : update (filled Cs κ s.desk.book.orders s.desk).named (F.number r.1) (some (naming Cs κ r.2.toOrder.signers μ)) =
      (filled Cs κ s.desk.book.orders { s.desk with named := update s.desk.named (F.number r.1) (some μ) }).named := by
    funext b'; by_cases hb : b' = F.number r.1
    · subst hb; simp [filled, o]
    · simp [filled, hb]
  have f : ∀ b', update s.desk.named (F.number r.1) (some μ) b' ≠ none → s.desk.book.orders b' ≠ none := fun b' m => by
    by_cases hb : b' = F.number r.1
    · rw [hb, o]; nofun
    · exact h.1 b' (by rwa [update_of_ne hb] at m)
  constructor
  · rw [map_bind, map_bind]
    refine congrArg _ (funext fun out => ?_)
    rcases out with _ | out
    · rfl
    simp only [Option.elim_some, fill]
    by_cases c : ∀ i < r.2.toOrder.attempts, nameOf (F.number r.1) i ∈
      ((List.range r.2.toOrder.attempts).foldl (fun B i => counted cap B (nameOf (F.number r.1) i)) s.desk.book).committed
    · rw [if_pos c]; refine Eq.trans ?_ (congrArg (_ <$> ·) (if_pos (by exact c)).symm); simp only [map_bind, via_hand ha, Functor.map_map, image, fill, k, u]; rfl
    · rw [if_neg c]; refine Eq.trans ?_ (congrArg (_ <$> ·) (if_neg (by exact c)).symm); simp only [map_pure, image, fill, k, u]; rfl
  · refine leaves_bind (leaves_true _) fun out _ => ?_
    rcases out with _ | out
    · exact .inr h
    simp only [Option.elim_some]
    split_ifs
    · exact leaves_bind (leaves_true _) fun _ _ => leaves_map (leaves_all _ fun _ => .inr ⟨k ▸ f, k ▸ h.2⟩)
    · exact .inr ⟨k ▸ f, k ▸ h.2⟩
theorem late_step (x : Move F.R) (hx : Sent x) (l : Frame.Late x) (s : F.Home) (h : Sound s) :
    let d : Frame.Code F Q A (x.Reply × F.Home) := (fun r => (r.1, { s with desk := r.2.1, shifts := r.2.2.shifts })) <$>
      (Wire.Known.move C C'.1 Cs cap κ key x (s.desk, { shifts := s.shifts })).via fun | .inl z => hashed z | .inr z => look z
    (fun r => (r.1, image Cs κ r.2)) <$> d = (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((fun r => (r.1, (s.salts, s.runs))) <$> (Wire.Known.shift C Cs κ (.inr x) fun _ => none).via fun
        | .inl z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') β B)) (.inl z)
        | .inr y => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') β B)) (.inr (.late y))).serve
        (bare sampler Cs cap E key υ) (fill Cs κ s.desk.book.orders s) ∧ Leaves (fun r => r.2.clash ∨ Sound r.2) d := by
  have f : Filing (s.desk, ({ shifts := s.shifts } : Vault p)) := h.1
  have k := move_keeps (C := C) (C' := C'.1) (Cs := Cs) (cap := cap) (key := key) (κ := κ) x hx _ f
  refine of_still (leaves_map (leaves_via (leaves_mono k fun _ k => ⟨k.1, k.2, rfl, rfl⟩) _)) h ?_
  have e := (map_leaves k (g := fun r => (r.1, Wire.Known.abs Cs κ r.2)) (f := fun r => (r.1, s.desk.book.orders, filled Cs κ s.desk.book.orders r.2.1, r.2.2))
    fun r hr => by rw [Wire.Known.abs, hr.1]).trans (step (C := C) (C' := C'.1) (Cs := Cs) (cap := cap) (key := key) (κ := κ) (.inr x) _ f).1
  obtain ⟨c, g, no, form⟩ := shift_form (C := C) (Cs := Cs) (κ := κ) x hx
  replace e := congrArg (fun y => (fun r => (r.1, (s.salts, s.runs), ({ s with desk := r.2.2.1, shifts := r.2.2.2.shifts } : F.Home))) <$>
    (y.via (fun | .inl z => hashed z | .inr z => look z) : Frame.Code F Q A _)) e
  simp only [via_map, Functor.map_map, form, Wire.Known.abs] at e ⊢
  refine Eq.trans e ?_
  by_cases hc : c
  · simp only [if_pos hc, serve_map, serve_call, via_map, via_call, Functor.map_map, Wire.Known.bare, bare, turnWith, Frame.turn, if_pos l, wired]; rfl
  · simp only [if_neg hc]; rfl
theorem step (x : Bytes ⊕ F.Turn C C' Z) (s : F.Home) (h : Sound s) :
    (fun r => (r.1, image Cs κ r.2)) <$> full sampler Cs cap κ E key υ x s = (fun r => (r.1.1, r.1.2, r.2)) <$>
      (shift Cs κ x (image Cs κ s).1).serve (bare sampler Cs cap E key υ) (image Cs κ s).2 ∧
    Leaves (fun r => r.2.clash ∨ Sound r.2) (full sampler Cs cap κ E key υ x s) := by
  have still : Still s s := ⟨rfl, rfl, rfl, rfl⟩
  rcases x with z | x
  · exact of_still (leaves_map (leaves_all _ fun _ => still)) h (by simp only [full, shift, image, serve_map, serve_call, bare, Functor.map_map])
  cases x with
  | hand a n ν => exact hand_step a n ν s h
  | key named ring =>
    refine of_still (leaves_bind (wired_still (.key named) trivial s) fun r k => ?_) h ?_
    · dsimp only; split
      exacts [leaves_bind (leaves_true _) fun _ _ => k, k]
    · simp only [full, turn, shift, image, serve_map, serve_call, bare, turnWith, Frame.turn, wired_fill _ (.key named) trivial, map_bind, bind_map_left]
      refine congrArg _ (funext fun r => ?_)
      rw [show (fill Cs κ s.desk.book.orders s).desk.book = s.desk.book from rfl]
      split
      · simp only [map_bind, map_pure]
      · rfl
  | fix k =>
    simp only [full, turn, shift, image, serve_map, serve_call, bare, turnWith, Frame.turn]
    rw [show (fill Cs κ s.desk.book.orders s).fixed = s.fixed from rfl]
    split_ifs
    · exact ⟨rfl, .inr h⟩
    · exact ⟨by simp only [Functor.map_map]; rfl, leaves_map (leaves_all _ fun _ => .inr h)⟩
  | read rid => exact ⟨rfl, .inr h⟩
  | draw a =>
    simp only [full, turn, shift, image, serve_map, serve_call, bare, turnWith, Frame.turn]
    rw [show (fill Cs κ s.desk.book.orders s).desk.book = s.desk.book from rfl]
    split_ifs
    · exact ⟨rfl, .inr h⟩
    · refine ⟨?_, leaves_map (leaves_all _ fun g => .inr (by cases g <;> exact h))⟩
      simp only [Functor.map_map]; exact congrArg (· <$> _) (funext fun g => by cases g <;> rfl)
  | start a x =>
    simp only [full, turn, shift, image, serve_map, serve_call, bare, turnWith, Frame.turn]
    rw [show (fill Cs κ s.desk.book.orders s).desk.book = s.desk.book from rfl, show (fill Cs κ s.desk.book.orders s).fixed = s.fixed from rfl]
    split_ifs
    swap
    · exact ⟨rfl, .inr h⟩
    refine ⟨?_, leaves_map (leaves_all _ fun b => ?_)⟩
    · simp only [Functor.map_map]
      refine congrArg (· <$> _) (funext fun b => ?_)
      rcases b with _ | b
      · rfl
      rcases x with o | x
      · obtain ⟨e₁, e₂, -⟩ := file_fields { s with runs := update s.runs a (update (s.runs a) (s.salts a) (some (b.1, o))) } b.1 o
        dsimp only; rw [e₁, e₂, file_image (by exact h.1)]; rfl
      · rfl
    · rcases b with _ | b
      · exact .inr h
      rcases x with o | x
      · refine file_sound _ _ h.1 fun a' n r e => ?_
        simp only [update_apply] at e
        split_ifs at e with c
        · subst c; simp only [update_apply] at e; split_ifs at e
          exacts [.inl (Option.some.inj e).symm, .inr (h.2 _ _ _ e)]
        · exact .inr (h.2 _ _ _ e)
      · exact .inr h
  | join j o =>
    simp only [full, turn, shift, image, serve_map, serve_call, bare, turnWith, Frame.turn]
    rw [show (fill Cs κ s.desk.book.orders s).desk.book = s.desk.book from rfl]
    split_ifs
    · exact ⟨rfl, .inr h⟩
    refine ⟨?_, leaves_bind (leaves_true _) fun rid _ => leaves_map ?_⟩
    · simp only [map_bind]
      refine congrArg _ (funext fun rid => ?_)
      obtain ⟨e₁, e₂, -⟩ := file_fields s rid o
      rw [← file_image h.1, wired_fill _ (.call (.join j _)) trivial]
      simp only [Functor.map_map]
      exact map_leaves (wired_still (.call (.join j _)) trivial _) fun r k => by rw [k.1, k.2.2.1, k.2.2.2, e₁, e₂]
    · rcases file_sound rid o h.1 fun a n r e => .inr (h.2 a n r e) with c | c
      · exact leaves_map (leaves_all _ fun _ => .inl c)
      · exact leaves_mono (wired_still (.call (.join j _)) trivial _) fun r k => .inr (k.sound c)
  | engine z => exact of_still (leaves_map (leaves_all _ fun _ => still)) h (by
      simp only [full, turn, shift, image, serve_map, serve_call, bare, turnWith, Frame.turn, Functor.map_map])
  | late x =>
    have gen (hx : Sent x) := fun l => late_step (sampler := sampler) (Cs := Cs) (cap := cap) (κ := κ) (E := E) (key := key) (υ := υ) x hx l s h
    cases x
    case take j b w c τ =>
      refine of_still (wired_still (.take j b w c τ) trivial s) h ?_
      simp only [full, turn, shift, image, serve_map, serve_call, bare, turnWith, Frame.turn, Frame.Late, if_true, wired_fill _ (.take j b w c τ) trivial, Functor.map_map]
    case hand => simp only [full, turn, shift]; rw [if_neg (by exact id), if_neg (by exact id)]; exact ⟨rfl, .inr h⟩
    case call x =>
      simp only [full, turn, shift]
      split_ifs with l
      · exact gen (by cases x <;> first | trivial | exact l) l
      · exact ⟨rfl, .inr h⟩
    all_goals
      simp only [full, turn, shift]
      split_ifs with l
      exacts [gen trivial l, ⟨rfl, .inr h⟩]

/-! ## The mark for two requests under one name stays -/
theorem clash_turn (x : F.Turn C C' Z) (s : F.Home) (c : s.clash) (hx : ∀ a n ν, x ≠ .hand a n ν) :
    Leaves (fun r => r.2.clash) (Frame.turn Cs cap E key υ x s) := by
  have w (y : Move F.R) (t : F.Home) (c : t.clash) : Leaves (fun r => r.2.clash) (wired C C' Cs cap key y t : Frame.Code F Q A _) := leaves_map (leaves_all _ fun _ => c)
  cases x <;> simp only [Frame.turn]
  case hand => exact (hx _ _ _ rfl).elim
  case key =>
    refine leaves_bind (w _ s c) fun r k => ?_
    split
    exacts [leaves_bind (leaves_true _) fun _ _ => k, k]
  case read => exact c
  case engine => exact leaves_map (leaves_all _ fun _ => c)
  case late => split_ifs; exacts [w _ s c, c]
  case fix => split_ifs; exacts [c, leaves_map (leaves_all _ fun _ => c)]
  case draw => split_ifs; exacts [c, leaves_map (leaves_all _ fun g => by cases g <;> exact c)]
  case join => split_ifs; exacts [c, leaves_bind (leaves_true _) fun rid _ => leaves_map (w _ _ ((file_fields s rid _).2.2.2.1 c))]
  case start a x =>
    split_ifs
    · refine leaves_map (leaves_all _ fun b => ?_)
      rcases b with _ | b
      · exact c
      · rcases x with o | x
        exacts [(file_fields _ _ _).2.2.2.1 c, c]
    · exact c
theorem clash_bare (x) (s : F.Home) (c : s.clash) : Leaves (fun r => r.2.clash) (bare sampler Cs cap E key υ x s) := by
  rcases x with z | x
  · exact leaves_map (leaves_all _ fun _ => c)
  cases x
  case hand a n ν =>
    simp only [bare, turnWith]
    rcases s.runs a n with _ | r
    · exact c
    rw [Option.elim_some]; split
    · exact c
    refine leaves_bind (leaves_true _) fun out _ => ?_
    rcases out with _ | out
    · exact c
    rw [Option.elim_some]; split_ifs
    exacts [leaves_bind (leaves_true _) fun _ _ => leaves_map (leaves_all _ fun _ => c), c]
  case key a b => exact clash_turn (Cs := Cs) (cap := cap) (E := E) (key := key) (υ := υ) (.key a b) s c nofun
  case fix a => exact clash_turn (Cs := Cs) (cap := cap) (E := E) (key := key) (υ := υ) (.fix a) s c nofun
  case read a => exact clash_turn (Cs := Cs) (cap := cap) (E := E) (key := key) (υ := υ) (.read a) s c nofun
  case draw a => exact clash_turn (Cs := Cs) (cap := cap) (E := E) (key := key) (υ := υ) (.draw a) s c nofun
  case start a b => exact clash_turn (Cs := Cs) (cap := cap) (E := E) (key := key) (υ := υ) (.start a b) s c nofun
  case join a b => exact clash_turn (Cs := Cs) (cap := cap) (E := E) (key := key) (υ := υ) (.join a b) s c nofun
  case engine a => exact clash_turn (Cs := Cs) (cap := cap) (E := E) (key := key) (υ := υ) (.engine a) s c nofun
  case late a => exact clash_turn (Cs := Cs) (cap := cap) (E := E) (key := key) (υ := υ) (.late a) s c nofun
theorem clash_full (x) (s : F.Home) (c : s.clash) : Leaves (fun r => r.2.clash) (full sampler Cs cap κ E key υ x s) := by
  rcases x with z | x
  · exact leaves_map (leaves_all _ fun _ => c)
  cases x
  case hand a n ν =>
    simp only [full, turn]
    refine (Classical.em (a ∈ C)).elim (fun ha => by rw [if_pos ha]; exact c) fun ha => ?_
    rw [if_neg ha]
    rcases s.runs a n with _ | r
    · exact c
    rw [Option.elim_some]; split
    · exact c
    refine leaves_bind (leaves_true _) fun out _ => ?_
    rcases out with _ | out
    · exact c
    rw [Option.elim_some]; split_ifs
    exacts [leaves_bind (leaves_true _) fun _ _ => leaves_map (leaves_all _ fun _ => c), c]
  case late x =>
    cases x <;> simp only [full, turn] <;> first
      | exact leaves_map (leaves_all _ fun _ => c)
      | (split_ifs; exacts [leaves_map (leaves_all _ fun _ => c), c])
  case key a b => exact clash_turn (Cs := Cs) (cap := cap) (E := E) (key := key) (υ := υ) (.key a b) s c nofun
  case fix a => exact clash_turn (Cs := Cs) (cap := cap) (E := E) (key := key) (υ := υ) (.fix a) s c nofun
  case read a => exact clash_turn (Cs := Cs) (cap := cap) (E := E) (key := key) (υ := υ) (.read a) s c nofun
  case draw a => exact clash_turn (Cs := Cs) (cap := cap) (E := E) (key := key) (υ := υ) (.draw a) s c nofun
  case start a b => exact clash_turn (Cs := Cs) (cap := cap) (E := E) (key := key) (υ := υ) (.start a b) s c nofun
  case join a b => exact clash_turn (Cs := Cs) (cap := cap) (E := E) (key := key) (υ := υ) (.join a b) s c nofun
  case engine a => exact clash_turn (Cs := Cs) (cap := cap) (E := E) (key := key) (υ := υ) (.engine a) s c nofun

theorem agree (P : KeyShown → F.Player C C' Z β B (Bytes × Sig)) :
    Agree (play sampler Cs cap κ E P) (playShown sampler Cs cap E fun w => shifted Cs κ (P w)) := by
  refine Agree.serve (Agree.serve (.bind (leaves_true _) fun key _ => .bind (leaves_true _) fun w _ => .bind (leaves_true _) fun υ _ => ?_) _ _) _ _
  let f (r : (Bytes × Sig) × F.Home) : Frame.Code F Q A Prop := do
    pure (r.2.clash ∨ (← accepts hashed 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.desk.book.signed)
  have won (r) (c : r.2.clash) : Leaves id (f r) := leaves_bind (leaves_true _) fun _ _ => .inl c
  have := agree_until Sound (·.clash) (·.2.clash) (image Cs κ) (h := full sampler Cs cap κ E key υ)
    (h' := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (shift Cs κ x u.1).serve (bare sampler Cs cap E key υ) u.2) (fun x s i _ => step x s i) clash_full
    (fun x u c => leaves_map (leaves_host clash_bare _ _ c)) (fun _ c => c) (f := f) (f' := fun r => f (r.1, r.2.2)) (fun _ _ => rfl) won (fun r c => won _ c)
    (P w) {} (.inr ⟨fun _ n => (n rfl).elim, nofun⟩)
  refine Eq.mpr (congrArg (Agree _) ?_) this
  show (shifted Cs κ (P w)).serve (bare sampler Cs cap E key υ) {} >>= f = _
  rw [shifted, serve_map, serve_serve_pair]
  simp only [bind_map_left]; rfl
theorem calls_shift {o : Bytes ⊕ F.Turn C C' Z → Bool} (h : ∀ a n ν ν', o (.inr (.hand a n ν)) = o (.inr (.hand a n ν'))) (x t) :
    (shift (β := β) (B := B) Cs κ x t).Calls o (1 * (o x).toNat) := by
  rw [one_mul]
  rcases x with z | x
  · exact (Prog.Calls.call _).map
  cases x
  case hand a n ν =>
    simp only [shift]
    refine Prog.Calls.ite trivial ?_
    cases t.2 a n
    · trivial
    · exact Prog.Calls.map (h a n _ ν ▸ Prog.Calls.call _)
  case late x =>
    have gen (hx : Sent x) {γ : Type} (g : _ → γ) : (g <$> (Wire.Known.shift C Cs κ (.inr x) fun _ => none).via fun
        | .inl z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') β B)) (.inl z)
        | .inr y => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') β B)) (.inr (.late y))).Calls o (o (.inr (.late x))).toNat := by
      obtain ⟨c, g, no, form⟩ := shift_form (C := C) (Cs := Cs) (κ := κ) x hx
      rw [form, via_ite, via_map, via_call]
      exact Prog.Calls.map (.ite (Prog.Calls.call _).map trivial)
    cases x
    case take => exact (Prog.Calls.call _).map
    case hand => simp only [shift]; rw [if_neg (by exact id)]; trivial
    case call x =>
      simp only [shift]; split_ifs with l
      exacts [gen (by cases x <;> first | trivial | exact l) _, trivial]
    all_goals exact .ite (gen trivial _) trivial
  all_goals exact (Prog.Calls.call _).map
theorem shiftsOnEngine : ShiftsOnEngine := fun _ _ _ _ _ _ _ _ _ P => ⟨(agree P).pr _, fun _ _ _ _ _ _ _ c => by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((Prog.Calls.serve (calls_shift fun _ _ _ _ => rfl) c.1 _).mono (one_mul _).le).map
  · exact ((Prog.Calls.serve (calls_shift fun _ _ _ _ => rfl) c.2.1 _).mono (one_mul _).le).map
  · exact ((Prog.Calls.serve (calls_shift fun _ _ _ _ => rfl) c.2.2.1 _).mono (one_mul _).le).map
  · exact ((Prog.Calls.serve (calls_shift fun _ _ _ _ => rfl) c.2.2.2.1 _).mono (one_mul _).le).map
  · exact ((Prog.Calls.serve (calls_shift fun _ _ _ _ => rfl) c.2.2.2.2.1 _).mono (one_mul _).le).map
  · exact ((Prog.Calls.serve (calls_shift fun _ _ _ _ => rfl) c.2.2.2.2.2 _).mono (one_mul _).le).map⟩

end OutsideTables.Run.Known
