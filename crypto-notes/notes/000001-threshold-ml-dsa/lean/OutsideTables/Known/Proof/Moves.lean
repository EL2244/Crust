import OutsideTables.Known.Proof.Orders

/-! # One move with all streams is one move of the shifted player -/
noncomputable section
namespace OutsideTables.Wire.Known
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Item)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key} (κ : (z : Table R) → z.Val)

abbrev Filed (p : Profile) := Name → Option (Order p)
variable (Cs) in
/-- The desk of `Wire/Game`: what is named holds the known parts of tokens and seeds. -/
def filled (o : Filed p) (W : Desk R) : Desk R := { W with named b := (W.named b).map fun ν => (o b).elim ν fun x => naming Cs κ x.signers ν }
variable (Cs) in
def abs (s : Desk R × Vault p) : Filed p × Desk R × Vault p := (s.1.book.orders, filled Cs κ s.1.book.orders s.1, s.2)
/-- Only a filed request has named values. -/
def Filing (s : Desk R × Vault p) : Prop := ∀ b, s.1.named b ≠ none → s.1.book.orders b ≠ none
def Keeps (s s' : Desk R × Vault p) : Prop := s'.1.book.orders = s.1.book.orders ∧ s'.1.named = s.1.named
variable {κ}
theorem Keeps.filing {s s' : Desk R × Vault p} (k : Keeps s s') (h : Filing s) : Filing s' := fun b => by rw [k.1, k.2]; exact h b
/-- A step that keeps the requests and what is named. -/
theorem of_keeps {α : Type} {s : Desk R × Vault p} {c : With R Bytes (fun _ => Out) (α × Desk R × Vault p)} (k : Leaves (fun r => Keeps s r.2) c) (h : Filing s)
    {d} (e : (fun r => (r.1, s.1.book.orders, filled Cs κ s.1.book.orders r.2.1, r.2.2)) <$> c = d) :
    (fun r => (r.1, abs Cs κ r.2)) <$> c = d ∧ Leaves (fun r => Filing r.2) c :=
  ⟨(map_leaves k fun r hr => by rw [abs, hr.1]).trans e, leaves_mono k fun _ hr => hr.filing h⟩
theorem booked_keeps (gate : Prop) (x : Call p) (hx : ∀ b y, x ≠ .order b y) (s : Desk R × Vault p) :
    Leaves (fun r => Keeps s r.2) (booked C Cs cap key gate x s) := leaves_map (leaves_mono (leaves_serve (step_orders gate x hx _) _ _) fun _ h => ⟨h, rfl⟩)
theorem booked_filled (o : Filed p) (gate : Prop) (x : Call p) (W : Desk R) (V : Vault p) : booked C Cs cap key gate x (filled Cs κ o W, V) =
    (fun r => (r.1, filled Cs κ o r.2.1, r.2.2)) <$> booked C Cs cap key gate x (W, V) := by
  simp only [booked, Functor.map_map]; rfl
theorem sends_sender {B : Book p} {e : R.L × R.K} {x : Call p} {r y} (h : sends B e x r = some y) : sender x = some y.1 := by
  cases x
  case list => cases r; · cases h
               · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  case mask => cases r; · cases h
               · simp only [sends, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h; obtain ⟨_, -, _, -, rfl⟩ := h; rfl
  case «open» | answer | respond =>
    simp only [sends] at h; split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h; obtain ⟨_, -, _, -, _, -, rfl⟩ := h; rfl
    · cases h
  all_goals cases h
theorem sending_keeps (x : Call p) (hx : ∀ b y, x ≠ .order b y) (e) (s : Desk R × Vault p) :
    Leaves (fun r => Keeps s r.2) (sending C Cs cap κ key x e s) := by
  refine leaves_bind (booked_keeps True x hx s) fun r h => ?_
  dsimp only
  generalize sends _ e x _ = y
  rcases y with _ | y
  exacts [h, leaves_map (leaves_all _ fun _ => h)]
theorem sending_filled (o : Filed p) (x : Call p) (hx : ∀ j ∈ sender x, j ∉ Cs) (e) (W : Desk R) (V : Vault p) :
    (fun r => (r.1, filled Cs κ o r.2.1, r.2.2)) <$> sending C Cs cap κ key x e (W, V) =
      (fun r => ((r.1.1, message C Cs κ (sender x) r.1.2), r.2)) <$> Wire.sending C Cs cap key x e (filled Cs κ o W, V) := by
  simp only [sending, Wire.sending, booked_filled, map_bind, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  change _ = _ <$> (sends r.2.1.book e x r.1).elim _ _
  rcases h : sends r.2.1.book e x r.1 with _ | y
  · rfl
  · have := sends_sender h
    simp only [Option.elim_some, via_send (hx _ this), Functor.map_map, this]; rfl
theorem naming_filled {o : Filed p} {b x} (h : o b = some x) (W : Desk R) (ν : Named R) :
    (filled Cs κ o W).naming b (naming Cs κ x.signers ν) = naming Cs κ x.signers (W.naming b ν) := by
  simp only [Desk.naming, filled, h]
  rcases W.named b with _ | ν' <;> rfl
theorem points_filled (o : Filed p) (W : Desk R) (V : Vault p) (a) {Q : Type} {A : Q → Type} :
    (points C' key V ((filled Cs κ o W).naming 0) 0 a : With R Q A _) = points C' key V (W.naming 0) 0 a := by
  simp only [Desk.naming, filled]
  rcases W.named 0 with _ | ν'
  · rfl
  · rcases o 0 with _ | x <;> rfl
theorem fold_filled (o : Filed p) (x : ℕ → Call p) (l : List ℕ) (W : Desk R) (V : Vault p) :
    l.foldlM (fun s i => (·.2) <$> booked C Cs cap key True (x i) s) (filled Cs κ o W, V) =
      (fun r => (filled Cs κ o r.1, r.2)) <$> l.foldlM (fun s i => (·.2) <$> booked C Cs cap key True (x i) s) (W, V) := by
  induction l generalizing W V with
  | nil => rfl
  | cons i l ih => simp only [List.foldlM_cons, booked_filled, Functor.map_map, bind_map_left, map_bind, ih]
theorem fold_keeps (x : ℕ → Call p) (hx : ∀ i b y, x i ≠ .order b y) (l : List ℕ) (s : Desk R × Vault p) :
    Leaves (Keeps s) (l.foldlM (fun s i => (·.2) <$> booked C Cs cap key True (x i) s) s) := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons i l ih => exact leaves_bind (leaves_map (booked_keeps True _ (hx i) s)) fun r h => leaves_mono (ih r) fun _ h' => ⟨h'.1.trans h.1, h'.2.trans h.2⟩

variable (C C' Cs cap κ key) in
/-- Both hosts. -/
def full : (x : Bytes ⊕ Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (Two (fun _ => Out) Move.Reply x × Desk R × Vault p)
  | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' Cs cap κ key x s
variable (C C' Cs cap key) in
def bare : (x : Bytes ⊕ Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (Two (fun _ => Out) Move.Reply x × Desk R × Vault p)
  | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => Wire.move C C' Cs cap key x s

theorem hand_step (a b ν) (W : Desk R) (V : Vault p) (h : Filing (W, V)) :
    (fun r => (r.1, abs Cs κ r.2)) <$> move C C' Cs cap κ key (.hand a b ν) (W, V) = (fun r => (r.1.1, r.1.2, r.2)) <$>
      (shift C Cs κ (.inr (.hand a b ν)) W.book.orders).serve (bare C C' Cs cap key) (filled Cs κ W.book.orders W, V) ∧
    Leaves (fun r => Filing r.2) (move C C' Cs cap κ key (.hand a b ν) (W, V)) := by
  simp only [move, shift]
  rcases e : W.book.orders b with _ | x
  · exact ⟨rfl, h⟩
  simp only [Option.elim_some, serve_map, serve_call, bare, Wire.move, Functor.map_map]
  rw [show (filled Cs κ W.book.orders W).book.orders b = some x from e, Option.elim_some]
  by_cases rd : W.Ready C a b x
  swap
  · rw [if_neg rd, if_neg (show ¬ (filled Cs κ W.book.orders W).Ready C a b x from rd)]; exact ⟨rfl, h⟩
  rw [if_pos rd, if_pos (show (filled Cs κ W.book.orders W).Ready C a b x from rd), naming_filled e]
  generalize W.naming b ν = μ
  have k := fold_keeps (C := C) (Cs := Cs) (cap := cap) (key := key) (fun i => .commit (nameOf b i) (μ.split C' (nameOf b i))) nofun (List.range x.attempts) (W, V)
  constructor
  · rw [show (naming Cs κ x.signers μ).split C' = μ.split C' from rfl, fold_filled, map_bind, map_bind, bind_map_left]
    refine bind_leaves k fun r hr => ?_
    have u : update (filled Cs κ W.book.orders r.1).named b (some (naming Cs κ x.signers μ)) =
        (filled Cs κ W.book.orders { r.1 with named := update r.1.named b (some μ) }).named := by
      funext b'; by_cases hb : b' = b
      · subst hb; simp [filled, e]
      · simp [filled, hb]
    dsimp only
    split_ifs with c c' c'
    · simp only [map_bind, via_hand rd.1, Functor.map_map, abs, hr.1, u]; rfl
    · exact (c' c).elim
    · exact (c c').elim
    · simp only [map_pure, abs, hr.1, u]; rfl
  · refine leaves_bind k fun r hr => ?_
    have f : ∀ b', update r.1.named b (some μ) b' ≠ none → r.1.book.orders b' ≠ none := fun b' n => by
      by_cases hb : b' = b
      · rw [hr.1, hb, e]; nofun
      · exact hr.filing h b' (by rwa [update_of_ne hb] at n)
    split_ifs
    exacts [leaves_bind (leaves_true _) fun _ _ => leaves_map (leaves_all _ fun _ => f), f]
theorem order_step (b x) (W : Desk R) (V : Vault p) (h : Filing (W, V)) :
    (fun r => (r.1, abs Cs κ r.2)) <$> move C C' Cs cap κ key (.call (.order b x)) (W, V) = (fun r => (r.1.1, r.1.2, r.2)) <$>
      (shift C Cs κ (.inr (.call (.order b x))) W.book.orders).serve (bare C C' Cs cap key) (filled Cs κ W.book.orders W, V) ∧
    Leaves (fun r => Filing r.2) (move C C' Cs cap κ key (.call (.order b x)) (W, V)) := by
  have s (W : Desk R) : booked C Cs cap key True (.order b x) (W, V) = pure (if W.book.key ≠ none ∧ W.book.orders b = none then
      (True, { W with book := { W.book with orders := update W.book.orders b (some x) } }, V) else (False, W, V)) := by
    simp only [booked, Book.step]
    rcases e : W.book.key with _ | k
    · simp [Call.refuse]
    · simp only [Book.act, serve_pure, map_pure, ne_eq, reduceCtorEq, not_false_eq_true, true_and]; split_ifs <;> first | rfl | (rw [← e])
  simp only [move, shift, serve_map, serve_call, bare, Wire.move, Plain, sender, sending, Wire.sending, s, pure_bind, sends, Option.elim_none, if_true,
    Option.mem_def, reduceCtorEq, false_implies, implies_true, and_self, map_pure]
  by_cases c : W.book.key ≠ none ∧ W.book.orders b = none
  · rw [if_pos c, if_pos (show (filled Cs κ W.book.orders W).book.key ≠ none ∧ (filled Cs κ W.book.orders W).book.orders b = none from c)]
    have n : W.named b = none := by_contra fun n => h b n c.2
    refine ⟨?_, fun b' hb => ?_⟩
    · have : filled Cs κ (update W.book.orders b (some x)) W = filled Cs κ W.book.orders W := by
        simp only [filled]; congr 1; funext b'; by_cases hb : b' = b
        · rw [hb, n]; rfl
        · rw [update_of_ne hb]
      simp only [abs, if_true]
      exact congrArg (fun w : Desk R => (pure ((True, none), update W.book.orders b (some x),
        ({ w with book := { W.book with orders := update W.book.orders b (some x) } } : Desk R), V) : With R Bytes (fun _ => Out) _)) this
    · by_cases e : b' = b
      · simp [e]
      · simpa [update_of_ne e] using h b' hb
  · rw [if_neg c, if_neg (show ¬ ((filled Cs κ W.book.orders W).book.key ≠ none ∧ (filled Cs κ W.book.orders W).book.orders b = none) from c)]
    exact ⟨by simp only [if_false]; rfl, h⟩
theorem call_step (x : Call p) (hx : ∀ b y, x ≠ .order b y) (W : Desk R) (V : Vault p) (h : Filing (W, V)) :
    (fun r => (r.1, abs Cs κ r.2)) <$> move C C' Cs cap κ key (.call x) (W, V) = (fun r => (r.1.1, r.1.2, r.2)) <$>
      (if Plain x ∧ ∀ j ∈ sender x, j ∉ Cs then (fun r : x.Reply × Option (Message R) => ((r.1, message C Cs κ (sender x) r.2), W.book.orders)) <$>
        call (R := Two (fun _ => Out) (Move.Reply (R := R))) (.inr (.call x)) else pure ((x.refuse, none), W.book.orders)).serve
        (bare C C' Cs cap key) (filled Cs κ W.book.orders W, V) ∧
    Leaves (fun r => Filing r.2) (move C C' Cs cap κ key (.call x) (W, V)) := by
  simp only [move]
  split_ifs with c
  · refine of_keeps (sending_keeps x hx 0 _) h ?_
    have := congrArg ((fun r => (r.1, W.book.orders, r.2)) <$> ·) (sending_filled (C := C) (cap := cap) (key := key) (κ := κ) W.book.orders x c.2 0 W V)
    simp only [Functor.map_map] at this
    simp only [serve_map, serve_call, bare, Wire.move, if_pos c.1, Functor.map_map]; exact this
  · exact ⟨rfl, h⟩
theorem step (x : Bytes ⊕ Move R) (s : Desk R × Vault p) (h : Filing s) :
    (fun r => (r.1, abs Cs κ r.2)) <$> full C C' Cs cap key κ x s = (fun r => (r.1.1, r.1.2, r.2)) <$>
      (shift C Cs κ x (abs Cs κ s).1).serve (bare C C' Cs cap key) (abs Cs κ s).2 ∧ Leaves (fun r => Filing r.2) (full C C' Cs cap key κ x s) := by
  obtain ⟨W, V⟩ := s
  rcases x with z | x
  · exact ⟨rfl, fun _ => h⟩
  cases x with
  | oracle z => exact ⟨rfl, fun _ => h⟩
  | hand a b ν => exact hand_step a b ν W V h
  | key named =>
    refine of_keeps (leaves_bind (booked_keeps True .key nofun (W, V)) fun r k => ?_) h ?_
    · show Keeps _ (ite _ _ _, _); split_ifs <;> exact k
    · simp only [full, move, shift, abs, serve_map, serve_call, bare, Wire.move, booked_filled, map_bind, bind_map_left, map_pure]
      refine congrArg _ (funext fun r => ?_)
      by_cases c : W.book.key = none
      · rw [if_pos c, if_pos (show (filled Cs κ W.book.orders W).book.key = none from c)]; rfl
      · rw [if_neg c, if_neg (show ¬ (filled Cs κ W.book.orders W).book.key = none from c)]
  | enrol a S =>
    simp only [full, move, shift, abs, serve_map, serve_call, bare, Wire.move, points_filled]
    by_cases c : a ∉ C ∧ W.book.key ≠ none ∧ #S = p.T
    · rw [if_pos c, if_pos (show a ∉ C ∧ (filled Cs κ W.book.orders W).book.key ≠ none ∧ #S = p.T from c)]
      exact ⟨by simp only [map_bind, via_enrol c.1, Functor.map_map]; rfl, leaves_bind (leaves_true _) fun _ _ => leaves_map (leaves_all _ fun _ => h)⟩
    · rw [if_neg c, if_neg (show ¬ (a ∉ C ∧ (filled Cs κ W.book.orders W).book.key ≠ none ∧ #S = p.T) from c)]; exact ⟨rfl, h⟩
  | take j b w c mac =>
    simp only [full, move, shift, abs]
    split_ifs with hj
    · exact ⟨rfl, h⟩
    refine of_keeps (leaves_bind (leaves_true _) fun _ _ => booked_keeps _ (.take j b w c) nofun _) h ?_
    simp only [via_macs hj, serve_map, serve_call, bare, Wire.move, booked_filled, map_bind, Functor.map_map]; rfl
  | seeds j n e =>
    refine of_keeps (leaves_bind (leaves_true _) fun _ _ => booked_keeps _ (.seeds j n e) nofun _) h ?_
    simp only [full, move, shift, abs, serve_map, serve_call, bare, Wire.move, booked_filled, map_bind, Functor.map_map]; rfl
  | «show» j n i b τ =>
    refine of_keeps (leaves_bind (leaves_true _) fun _ _ => booked_keeps _ (.show j n i b) nofun _) h ?_
    simp only [full, move, shift, abs, serve_map, serve_call, bare, Wire.move, booked_filled, map_bind, Functor.map_map]; rfl
  | answer j n i e =>
    simp only [full, move, shift, abs]
    split_ifs with hj
    · exact ⟨rfl, h⟩
    refine of_keeps (leaves_map (f := fun r : (Prop × Option (Message R)) × _ => (r.1.2, r.2)) (sending_keeps (.answer j n i) nofun e _)) h ?_
    have := congrArg ((fun r => (r.1.2, W.book.orders, r.2)) <$> ·) (sending_filled (C := C) (cap := cap) (key := key) (κ := κ) W.book.orders (.answer j n i)
      (fun _ e => by cases e; exact hj) e W V)
    simp only [Functor.map_map] at this
    simp only [serve_map, serve_call, bare, Wire.move, Functor.map_map]; exact this
  | call x =>
    cases x
    case order b y => exact order_step b y W V h
    all_goals exact call_step _ (by intro _ _ e; cases e) W V h

end OutsideTables.Wire.Known
