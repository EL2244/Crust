import OutsideTables.Proof.Sampled.Frame

/-! # The two hosts, move by move -/
noncomputable section
namespace OutsideTables.Sampled
open Common Common.KeyOnly Function Classical Wire
open MoulinCores.Joined (Below)
open MoulinTables (Name Shift Shares Under exactNoise)
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α : Type} (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (key : Key)

abbrev Ans : Bytes ⊕ Move R → Type := Two (fun _ => Out) Move.Reply
abbrev Run (R : Rings p) := With R Bytes fun _ => Out
abbrev Both (R : Rings p) := Desk R × Vault p
def hostOf (g : (x : Move R) → Both R → Run R (x.Reply × Both R)) : (x : Bytes ⊕ Move R) → Both R → Run R (Ans x × Both R)
  | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, s => g x s
/-- The moves for the attempts of one batch. -/
abbrev Moves (p : Profile) := Fin p.most → p.Helper → Shift
def moved (ν : Named R) (δ : Moves p) : Named R := { ν with move n := beyond δ n.unpair.2 }
def relay (μ : PMF Shift) : (x : Bytes ⊕ Move R) → Player R (Ans x)
  | .inr (.hand a b ν) => do let δ ← sample (each p.most fun _ => each p.M fun _ => μ); call (R := Ans) (.inr (.hand a b (moved ν δ)))
  | x => call (R := Ans) x
theorem moving_eq (μ) (A : Player R α) : moving μ A = A.via (relay μ) := by
  unfold moving
  refine congrArg (Prog.via · A) (funext fun x => ?_)
  rcases x with x | x
  · rfl
  · cases x <;> rfl
abbrev Cells (p : Profile) := Name → Moves p
/-- The desk with the moves of the cells. -/
def place (u : Cells p) (W : Desk R) : Desk R := { W with named b := (W.named b).map (moved · (u b)) }
def lift {β : Type} (u : Cells p) (r : β × Both R) : β × Both R := (r.1, place u r.2.1, r.2.2)
/-- A cell that was not named takes a new value. -/
def merge (W : Desk R) (b : Name) (u : Cells p) (δ : Moves p) : Cells p := if W.named b = none then update u b δ else u
theorem naming_place (u : Cells p) (W : Desk R) (b ν δ) : (place u W).naming b (moved ν δ) = moved (W.naming b ν) (merge W b u δ b) := by
  simp only [Desk.naming, place, merge]
  cases W.named b <;> simp [moved]
theorem points_place (u : Cells p) (W : Desk R) (V b a) :
    (points C' key V ((place u W).naming 0) b a : Run R _) = points C' key V (W.naming 0) b a := by
  simp only [Desk.naming, place, Wire.points]
  cases W.named 0 <;> rfl
theorem booked_place (u : Cells p) (gate x) (W : Desk R) (V) : booked C Cs cap key gate x (place u W, V) = lift u <$> booked C Cs cap key gate x (W, V) := by
  simp only [booked, Functor.map_map]; rfl
theorem sending_place (u : Cells p) (x e) (W : Desk R) (V) : sending C Cs cap key x e (place u W, V) = lift u <$> sending C Cs cap key x e (W, V) := by
  simp only [sending, booked_place, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun r => ?_)
  show Option.elim (sends r.2.1.book e x r.1) _ _ = lift u <$> Option.elim (sends r.2.1.book e x r.1) _ _
  cases sends r.2.1.book e x r.1
  · rfl
  · simp only [Option.elim_some, Functor.map_map]; rfl

/-- The desk after a move that is no hand-off. -/
def Still (W W' : Desk R) : Prop := Calm W.book W'.book ∧ W'.named = W.named ∧ W'.handed = W.handed
theorem still_booked (gate) {x : Call p} (hx : ∀ a s, x ≠ .commit a s) (W : Desk R) (V) :
    Ends (fun r => Still W r.2.1) (booked C Cs cap key gate x (W, V)) :=
  .map (mono ((leaves_step gate W.book hx).serve _ V) fun _ h => ⟨h, rfl, rfl⟩)
theorem still_sending {x : Call p} (hx : ∀ a s, x ≠ .commit a s) (e) (W : Desk R) (V) :
    Ends (fun r => Still W r.2.1) (sending C Cs cap key x e (W, V)) := (still_booked C Cs cap key True hx W V).bind fun r h => by
  show Ends _ (Option.elim (sends r.2.1.book e x r.1) _ _)
  cases sends r.2.1.book e x r.1
  · exact ends_pure h
  · exact .map (.all _ fun _ => h)
theorem plain (ν μ) {x : Bytes ⊕ Move R} (hx : ∀ a b n, x ≠ .inr (.hand a b n)) (W : Desk R) (V : Vault p) :
    (∀ u, (relay μ x).serve (hostOf (move C C' Cs cap key)) (place u W, V) = lift u <$> hostOf (moveWith ν C C' Cs cap key) x (W, V)) ∧
    Ends (fun r => Still W r.2.1) (hostOf (moveWith ν C C' Cs cap key) x (W, V)) := by
  have same : Still W W := ⟨.refl _, rfl, rfl⟩
  rcases x with z | x
  · exact ⟨fun u => by simp only [relay, serve_call, hostOf, Functor.map_map, lift], .map (.all _ fun _ => same)⟩
  cases x with
  | hand a b n => exact (hx a b n rfl).elim
  | oracle z => exact ⟨fun u => by simp only [relay, serve_call, hostOf, moveWith, move, Functor.map_map, lift], .map (.all _ fun _ => same)⟩
  | key named =>
    simp only [relay, serve_call, hostOf, moveWith, move, booked_place, bind_map_left, _root_.map_bind]
    refine ⟨fun u => congrArg _ (funext fun r => ?_), (still_booked C Cs cap key True (by rintro _ _ ⟨⟩) W V).bind fun r h => ?_⟩
    · show pure (r.1, (if W.book.key = none then _ else _), _) = pure (r.1, place u (if W.book.key = none then _ else _), _)
      split_ifs <;> rfl
    · show Still W (if W.book.key = none then _ else _)
      split_ifs <;> exact h
  | enrol a S =>
    have k (u : Cells p) : (place u W).book = W.book := rfl
    simp only [relay, serve_call, hostOf, moveWith, move, points_place, k]
    split_ifs
    · exact ⟨fun u => by simp only [_root_.map_bind, Functor.map_map, lift], .after _ fun _ => .map (.all _ fun _ => same)⟩
    · exact ⟨fun u => rfl, ends_pure same⟩
  | take j b w c mac =>
    have k (u : Cells p) : (macsHold C (place u W) j b c mac : Run R Prop) = macsHold C W j b c mac := rfl
    simp only [relay, serve_call, hostOf, moveWith, move, booked_place, k, _root_.map_bind]
    exact ⟨fun _ => trivial, .after _ fun g => still_booked C Cs cap key g (x := .take j b w c) (by rintro _ _ ⟨⟩) W V⟩
  | seeds j n e =>
    have k (u : Cells p) : (seedsHold (place u W) j n e : Run R Prop) = seedsHold W j n e := rfl
    simp only [relay, serve_call, hostOf, moveWith, move, booked_place, k, _root_.map_bind]
    exact ⟨fun _ => trivial, .after _ fun g => still_booked C Cs cap key g (x := .seeds j n e) (by rintro _ _ ⟨⟩) W V⟩
  | «show» j n i b κ =>
    have k (u : Cells p) : (tokensHold (place u W) j n i b κ : Run R Prop) = tokensHold W j n i b κ := rfl
    simp only [relay, serve_call, hostOf, moveWith, move, booked_place, k, _root_.map_bind]
    exact ⟨fun _ => trivial, .after _ fun g => still_booked C Cs cap key g (x := .show j n i b) (by rintro _ _ ⟨⟩) W V⟩
  | answer j n i e =>
    simp only [relay, serve_call, hostOf, moveWith, move, sending_place, Functor.map_map]
    exact ⟨fun _ => rfl, .map (still_sending C Cs cap key (by rintro _ _ ⟨⟩) e W V)⟩
  | call x =>
    simp only [relay, serve_call, hostOf, moveWith, move, sending_place]
    split_ifs with g
    · exact ⟨fun _ => rfl, still_sending C Cs cap key (fun a s e => by subst e; exact g) 0 W V⟩
    · exact ⟨fun _ => rfl, ends_pure same⟩

/-! ## A hand-off -/
theorem booked_commit (W : Desk R) (V : Vault p) (n s) :
    (·.2) <$> booked C Cs cap key True (.commit n s) (W, V) = pure ({ W with book := counted C cap W.book n s }, V) := by
  simp only [booked, Book.step, counted]
  cases e : W.book.key with
  | none => simp only [ne_eq, not_true_eq_false, false_and, if_false]; rfl
  | some k =>
    simp only [Book.act, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    split_ifs
    · simp only [e]; rfl
    · rfl
theorem fold_commit (g : ℕ → Name) (s : ℕ → MoulinTables.Split p.helpers) (V : Vault p) (l : List ℕ) (W : Desk R) :
    l.foldlM (fun t i => (·.2) <$> booked C Cs cap key True (.commit (g i) (s i)) t) (W, V) =
      pure ({ W with book := l.foldl (fun B i => counted C cap B (g i) (s i)) W.book }, V) := by
  induction l generalizing W with
  | nil => rfl
  | cons i l ih => rw [List.foldlM_cons, booked_commit, pure_bind, ih]; rfl
/-- The desk once the attempts of a batch are counted and its values are named. -/
def opened (W : Desk R) (b : Name) (x : Order p) (ν : Named R) : Desk R := { W with
  book := (List.range x.attempts).foldl (fun B i => counted C cap B (nameOf b i) (ν.split C' (nameOf b i))) W.book, named := update W.named b (some ν) }
/-- The rest of a hand-off, for a way to draw the noise. -/
def giving (noise : Mine R → Name → PMF Pair) (W : Desk R) (V : Vault p) (a : p.Helper) (b : Name) (x : Order p) (ν : Named R) :
    Run R (Option (Handed R) × Both R) := do
  let m ← points C' key V ν b a
  (fun u => (some u, { W with handed := insert (a, b) W.handed }, V)) <$> hand C Cs m ν W.matrix a (noise m) b x
/-- All attempts of the batch are counted. -/
abbrev Full (W : Desk R) (b : Name) (x : Order p) : Prop := ∀ i < x.attempts, nameOf b i ∈ W.book.committed
theorem with_hand (sampler) (W : Desk R) (V : Vault p) (a b ν) : moveWith sampler C C' Cs cap key (.hand a b ν) (W, V) =
    (W.book.orders b).elim (pure (none, W, V)) fun x => if W.Ready C a b x then
      let ν := W.naming b ν; let W := opened C C' cap W b x ν
      if Full W b x then giving C C' Cs key (fun m n => sampler (m.shares (ν.slot n) n a)) W V a b x ν else pure (none, W, V)
    else pure (none, W, V) := by
  simp only [moveWith, fold_commit, pure_bind]; rfl
theorem move_hand (W : Desk R) (V : Vault p) (a b ν) : move C C' Cs cap key (.hand a b ν) (W, V) =
    (W.book.orders b).elim (pure (none, W, V)) fun x => if W.Ready C a b x then
      let ν := W.naming b ν; let W := opened C C' cap W b x ν
      if Full W b x then giving C C' Cs key (fun m n => m.noise ν n a) W V a b x ν else pure (none, W, V)
    else pure (none, W, V) := by
  simp only [move, fold_commit, pure_bind]; rfl
theorem noise_eq (m : Mine R) (ν : Named R) (n a) : m.noise ν n a = exactNoise 17 p.dev (m.shares (ν.slot n) n a) (ν.move n a) := by
  unfold Mine.noise exactNoise Mine.shares
  congr 1 <;> funext i <;> split_ifs <;> rfl
theorem opened_place (u : Cells p) (W : Desk R) (b x ν δ) :
    opened C C' cap (place u W) b x (moved ν (merge W b u δ b)) = place (merge W b u δ) (opened C C' cap W b x ν) := by
  simp only [opened, place]
  congr 1
  funext k
  by_cases e : k = b
  · subst e; simp
  · simp only [update_of_ne e, merge]; split_ifs <;> simp [e]
theorem placed_hand (u : Cells p) (δ) (W : Desk R) (V : Vault p) (a b ν) : move C C' Cs cap key (.hand a b (moved ν δ)) (place u W, V) =
    (W.book.orders b).elim (pure (none, place u W, V)) fun x => if W.Ready C a b x then
      let ν := W.naming b ν; let u := merge W b u δ; let W := opened C C' cap W b x ν
      lift u <$> if Full W b x then giving C C' Cs key (fun m n => exactNoise 17 p.dev (m.shares (ν.slot n) n a) (beyond (u b) n.unpair.2 a)) W V a b x ν
        else pure (none, W, V)
    else pure (none, place u W, V) := by
  rw [move_hand]
  show (W.book.orders b).elim _ _ = _
  cases W.book.orders b with
  | none => rfl
  | some x =>
    simp only [Option.elim_some, naming_place, opened_place]
    have r : (place u W).Ready C a b x = W.Ready C a b x := rfl
    have f (u : Cells p) (W : Desk R) : Full (place u W) b x = Full W b x := rfl
    simp only [r, f]
    split_ifs
    · simp only [giving, noise_eq, _root_.map_bind, Functor.map_map]; rfl
    · rfl
    · rfl
theorem hand_split (m : Mine R) (ν : Named R) (A a b) (x : Order p) : ∃ f, ∀ noise, (hand C Cs m ν A a noise b x : Run R _) =
    (each p.most fun i => if i.val < x.attempts then sample (noise (nameOf b i)) >>= gift C Cs m ν A a x.signers (nameOf b i) else pure 0) >>= f :=
  ⟨_, fun _ => rfl⟩
theorem below_hand {sampler μ F} (under : Under 17 p.dev sampler μ F) (m : Mine R) (ν : Named R) (A a b) (x : Order p) (s : Name → Shares) (δ : Moves p) :
    Below (.ofReal F ^ x.attempts) (hand C Cs m ν A a (fun n => sampler (s n)) b x : Run R _) (sample (each p.most fun _ => μ) >>= fun v =>
      hand C Cs m ν A a (fun n => exactNoise 17 p.dev (s n) (beyond (fun i => update (δ i) a (v i)) n.unpair.2 a)) b x) := by
  obtain ⟨f, e⟩ := hand_split C Cs m ν A a b x
  have step := below_each (Q := Bytes ⊕ Table R) (Y := Two (fun _ => Out) Table.Val) μ p.most (fun i => if i.val < x.attempts then .ofReal F else 1)
    (fun i => if i.val < x.attempts then sample (sampler (s (nameOf b i))) >>= gift C Cs m ν A a x.signers (nameOf b i) else pure 0)
    (fun i v => if i.val < x.attempts then sample (exactNoise 17 p.dev (s (nameOf b i)) v) >>= gift C Cs m ν A a x.signers (nameOf b i) else pure 0)
    fun i τ g t φ => by
      split_ifs
      · simp only [mean_draw]
        exact ((under _).mean_le _).trans_eq (by rw [mean_bind])
      · simp only [mean_draw, mean_const, one_mul, le_refl]
  have := (below_le step (prod_le_pow (MoulinTables.Sampled.Under.one_le under) p.most x.attempts)).left f
  simp only [e, Nat.unpair_pair, beyond, Fin.is_lt, dite_true, update_self]
  rwa [LawfulMonad.bind_assoc] at this
theorem below_giving {sampler μ F} (under : Under 17 p.dev sampler μ F) (W : Desk R) (V : Vault p) (a b) (x : Order p) (ν : Named R) (δ : Moves p) :
    Below (.ofReal F ^ x.attempts) (giving C C' Cs key (fun m n => sampler (m.shares (ν.slot n) n a)) W V a b x ν)
      (sample (each p.most fun _ => μ) >>= fun v => giving C C' Cs key
        (fun m n => exactNoise 17 p.dev (m.shares (ν.slot n) n a) (beyond (fun i => update (δ i) a (v i)) n.unpair.2 a)) W V a b x ν) := by
  let g (u : Handed R) : Option (Handed R) × Both R := (some u, { W with handed := insert (a, b) W.handed }, V)
  have one (m : Mine R) := (below_hand C Cs under m ν W.matrix a b x (fun n => m.shares (ν.slot n) n a) δ).map g
  simp only [_root_.map_bind] at one
  exact below_le ((below_after (points C' key V ν b a) one).trans (below_swap _ _ _)) (mul_one _).le

end OutsideTables.Sampled
