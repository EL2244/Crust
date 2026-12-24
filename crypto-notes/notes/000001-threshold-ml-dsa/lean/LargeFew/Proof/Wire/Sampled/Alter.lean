import LargeFew.Proof.Wire.Ends.Real
import LargeFew.Proof.Use.Stock
import LargeFew.Statement.Wire.Sampled

/-! # Only a hand-off reads the noise, the named values and the record of Commits -/
noncomputable section
namespace LargeFew.Wire.Sampling
open Common Common.KeyOnly Function Classical Finset Ends
open MoulinTables (Name)
variable {p : Profile} {R : Rings p} {α β : Type} {g : Bytes → Out} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {key : Key} {B : Book p}

abbrev Noise (p : Profile) := p.Req → Name → Fin p.T₂ → Pair
def marked (K : Set (p.Req × Name)) (B : Book p) : Book p := { B with committed := K }
def noised (N : Noise p) (V : Vault p) : Vault p := { V with noise := N }
def alter (K : Set (p.Req × Name)) (N : Noise p) (M : p.Req → Option (Named R)) (W : Desk R) : Desk R := ⟨marked K W.book, M, noised N W.vault⟩
/-- The calls that read neither. -/
def Deaf : Call p → Prop | .commit .. | .ask _ => False | _ => True
theorem onList_marked {K j n} {f f' : View p → Option (Book p)} (h : ∀ v, f' v = (f v).map (marked K)) :
    (marked K B).onList j n f' = ((B.onList j n f).1, marked K (B.onList j n f).2) := by
  unfold Book.onList
  change (B.lists j n).elim _ _ = _
  rcases B.lists j n with _ | v
  · rfl
  · simp only [Option.elim, h]; rcases f v with _ | D <;> rfl
theorem act_marked {K} (gate k) {x : Call p} (hx : Deaf x) : (marked K B).act C Cs Q gate k x = (fun o => (o.1, marked K o.2)) <$> B.act C Cs Q gate k x := by
  cases x with
  | commit | ask => exact hx.elim
  | key | plus | erase | forget | close | restart => rfl
  | nonce | kit => simp only [Book.act, apply_ite (Functor.map _), Functor.map_map, map_pure]; rfl
  | list => simp only [Book.act_list, apply_ite (Functor.map _), Functor.map_map, map_pure]; rfl
  | batch | hold | hand | draw | take | void => simp only [Book.act, map_pure, apply_ite (fun o : _ × Book p => (o.1, marked K o.2))]; rfl
  | seeds | respond | «show» =>
    simp only [Book.act, map_pure]
    exact congrArg pure (onList_marked fun v => by simp only [apply_ite (Option.map _)]; rfl)
  | spend j y =>
    simp only [Book.act, map_pure]
    change pure (True, match B.mark j y with | .listed n | .masked n => _ | _ => _) = _
    rcases B.mark j y with _ | _ | _ | _ <;> rfl
  | step j n numbers count said =>
    simp only [Book.act]
    change (B.lists j n).elim _ _ = _
    rcases B.lists j n with _ | v
    · rfl
    simp only [Option.elim]
    split
    · split_ifs
      · simp only [_root_.map_bind, apply_ite (Functor.map _), map_pure]; rfl
      · rfl
    · rfl
  | number n i π =>
    simp only [Book.act]
    change (B.records n).elim _ _ = _
    rcases B.records n with _ | r
    · rfl
    simp only [Option.elim, apply_ite (Functor.map _), Functor.map_map, map_pure]; rfl
theorem step_marked {K} (gate) {x : Call p} (hx : Deaf x) : (marked K B).step C Cs Q gate x = (fun o => (o.1, marked K o.2)) <$> B.step C Cs Q gate x := by
  rcases hk : B.key with _ | k
  · have hk' : (marked K B).key = none := hk
    unfold Book.step; rw [hk, hk']; dsimp only
    split
    · simp only [apply_ite (Functor.map _), Functor.map_map, map_pure]; rfl
    · rfl
  · rw [step_some hk, step_some (B := marked K B) hk, act_marked gate k hx]

def Loud : Bytes ⊕ Ask p → Prop | .inr (.commit ..) | .inr (.verdict ..) => True | _ => False
def Soft : Code p α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Soft (k b)
  | .ask x k => ¬ Loud x ∧ ∀ r, Soft (k r)
theorem Soft.bind {c : Code p α} {f : α → Code p β} (h : Soft c) (hf : ∀ a, Soft (f a)) : Soft (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem soft_pure (a : α) : Soft (pure a : Code p α) := trivial
theorem soft_each {n : ℕ} {f : Fin n → Code p α} (h : ∀ i, Soft (f i)) : Soft (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem soft_mapM {γ : Type} {f : γ → Code p α} (h : ∀ i, Soft (f i)) (l : List γ) : Soft (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => trivial
attribute [local irreducible] each Soft in
theorem soft_pick (k l e i) : Soft (pick (p := p) k l e i) := by
  have hh (x) : Soft (hash (p := p) x) := by unfold hash call Soft; exact ⟨id, fun _ => soft_pure _⟩
  have pl : Soft (vault (p := p) (.plus e l i)) := by unfold vault call Soft; exact ⟨id, fun _ => soft_pure _⟩
  unfold pick
  refine pl.bind fun y => Soft.bind ((hh _).bind fun _ => (hh _).bind fun _ => soft_pure _) fun mu => ?_
  exact (soft_each fun _ => (hh _).bind fun _ => (hh _).bind fun _ => soft_pure _).bind fun _ => soft_pure _
theorem soft_step (gate : Prop) {x : Call p} (hx : Deaf x) : Soft (B.step C Cs Q gate x) := by
  unfold Book.step
  split
  case h_2 => split; · split_ifs; exacts [trivial, ⟨id, fun _ => trivial⟩]
              · trivial
  case h_1 k e =>
  by_cases s : Book.Still x
  · obtain ⟨o, a, -⟩ := Book.act_quiet C Cs Q (B := B) gate k s
    rw [a]; trivial
  cases x with
  | nonce | kit | list => simp only [Book.act]; split_ifs <;> first | trivial | exact ⟨id, fun _ => trivial⟩
  | plus => exact ⟨id, fun _ => trivial⟩
  | commit | ask => exact hx.elim
  | step j n numbers count said =>
    simp only [Book.act]
    rcases B.lists j n with _ | o
    · trivial
    simp only [Option.elim]
    split
    · split_ifs
      · exact (soft_mapM (soft_pick _ _ _) _).bind fun _ => by split_ifs <;> trivial
      · trivial
    · trivial
  | number n i π =>
    simp only [Book.act]
    rcases B.records n with _ | r
    · trivial
    simp only [Option.elim]; split_ifs; exacts [⟨id, fun _ => trivial⟩, trivial]
  | _ => exact (s trivial).elim
theorem Soft.served {c : Code p α} (h : Soft c) (seed : Hashed R Word) (N : Noise p) (V : Vault p) :
    (c.serve (served g key seed) (noised N V)).Same ((fun r => (r.1, noised N r.2)) <$> c.serve (served g key seed) V) := by
  induction c generalizing V with
  | ret a => rfl
  | draw q k ih =>
    rw [Prog.draw_eq, serve_seq, serve_seq, serve_sample, serve_sample, bind_map_left, bind_map_left, _root_.map_bind]
    exact Prog.Same.right _ fun b => ih b (h b) V
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, _root_.map_bind]
    have one : (Ends.served g key seed x (noised N V)).Same ((fun r => (r.1, noised N r.2)) <$> Ends.served g key seed x V) := by
      have of {γ : Type} {l : PMF (γ × Vault p)} {l'} (e : l' = l.map fun r => (r.1, noised N r.2)) :
          (sample l' : Hashed R _).Same ((fun r => (r.1, noised N r.2)) <$> sample l) := by
        rw [e, ← bind_pure (sample _), ← bind_pure_comp]; exact Prog.Same.sample_map _ _ _
      rcases x with x | x
      · rfl
      cases x with
      | commit | verdict => exact (h.1 trivial).elim
      | seed | complete => exact .of_eq (by simp only [Ends.served, Functor.map_map])
      | key | number => exact of (by simp only [Vault.answer, pure, PMF.pure_map] <;> rfl)
      | nonce | kit | plus => exact of (by simp only [Vault.answer, PMF.monad_map_eq_map, PMF.map_comp]; rfl)
    exact (one.left _).trans (by rw [bind_map_left]; exact Prog.Same.right _ fun r => ih r.1 (h.2 _) r.2)
variable {K : Set (p.Req × Name)} {N : Noise p} {M : p.Req → Option (Named R)} {W : Desk R}
theorem booked_alter (gate) {x : Call p} (hx : Deaf x) (seed : Hashed R Word) :
    (booked C Cs Q key gate x (alter K N M W) seed).Same ((fun r => (r.1, alter K N M r.2)) <$> booked C Cs Q key gate x W seed) := by
  rw [booked_eq (g := fun _ => default), booked_eq (g := fun _ => default)]
  change (_ <$> ((marked K W.book).step C Cs Q gate x).serve _ (noised N W.vault)).Same _
  rw [step_marked gate hx, serve_map, Functor.map_map, Functor.map_map]
  refine (((soft_step gate hx).served seed N W.vault).map _).trans (.of_eq ?_)
  rw [Functor.map_map]; rfl
def Hands : Move R → Prop | .hand .. => True | _ => False
theorem move_alter {x : Move R} (hx : ¬ Hands x) : (move C C' Cs Q key x (alter K N M W)).Same ((fun r => (r.1, alter K N M r.2)) <$> move C C' Cs Q key x W) := by
  have tail {γ δ : Type} (c : Hashed R (γ × Desk R)) {c'} (e : c'.Same ((fun r => (r.1, alter K N M r.2)) <$> c)) {f : γ × Desk R → Hashed R (δ × Desk R)}
      (k : ∀ a W, (f (a, alter K N M W)).Same ((fun r => (r.1, alter K N M r.2)) <$> f (a, W))) :
      (c' >>= f).Same ((fun r => (r.1, alter K N M r.2)) <$> (c >>= f)) := by
    rw [_root_.map_bind]; exact (e.left _).trans (by rw [bind_map_left]; exact Prog.Same.right _ fun r => k r.1 r.2)
  have opt {γ δ : Type} (o : Option γ) (a : δ) (W : Desk R) {f f' : γ → Hashed R (δ × Desk R)} (k : ∀ v, (f' v).Same ((fun r => (r.1, alter K N M r.2)) <$> f v)) :
      (o.elim (pure (a, alter K N M W)) f').Same ((fun r => (r.1, alter K N M r.2)) <$> o.elim (pure (a, W)) f) := by
    cases o; exacts [.refl _, k _]
  have test {δ : Type} (t : Hashed R Prop) {f f' : Prop → Hashed R (δ × Desk R)} (k : ∀ v, (f' v).Same ((fun r => (r.1, alter K N M r.2)) <$> f v)) :
      (t >>= f').Same ((fun r => (r.1, alter K N M r.2)) <$> (t >>= f)) := by rw [_root_.map_bind]; exact Prog.Same.right _ k
  cases x with
  | hand => exact (hx trivial).elim
  | hash => exact .of_eq (by simp only [move, Functor.map_map])
  | draw j coins => exact tail _ (booked_alter _ (x := .draw j coins) trivial _) fun a W => opt a none W fun n => .of_eq (by simp only [Functor.map_map])
  | take j x w mac =>
    simp only [move]
    change (if W.book.Takes j x then _ else _ : Hashed R _).Same _
    split_ifs <;> exact test _ fun ok => booked_alter ok (x := .take j x w) trivial _
  | list j n msg root pairs => exact booked_alter _ (x := .list j n msg root pairs 0) trivial _
  | seeds j n e =>
    refine opt (W.book.lists j n) False W fun v => ?_
    dsimp only
    split_ifs <;> exact test _ fun ok => booked_alter ok (x := .seeds j n e) trivial _
  | step j n y count =>
    exact opt (W.book.lists j n) none W fun v => tail _ (booked_alter _ (x := .step j n _ count y) trivial _) fun a W => opt _ none W fun v => .of_eq (by simp only [Functor.map_map])
  | respond j n i => exact tail _ (booked_alter _ (x := .respond j n i) trivial _) fun a W => opt _ none W fun v => .of_eq (by simp only [Functor.map_map])
  | «show» j n i k =>
    refine opt (W.book.lists j n) False W fun v => ?_
    dsimp only
    split_ifs <;> exact test _ fun ok => booked_alter ok (x := .show j n i) trivial _
  | call x =>
    simp only [move]
    split_ifs with c
    · exact booked_alter _ (by cases x <;> first | trivial | exact c.elim) _
    · rfl

/-! ## What each move keeps of the book -/
variable (C Q) in
def Later (W W' : Desk R) : Prop := (W.book.Stocked C Q → W'.book.Stocked C Q ∧ W.book.handed ⊆ W'.book.handed) ∧ W'.named = W.named
theorem Later.rfl : Later C Q W W := ⟨fun h => ⟨h, subset_rfl⟩, .refl _⟩
theorem leaves_bind {X : Type} {Y : X → Type} {P : α → Prop} {P' : β → Prop} {c : Prog X Y α} {f : α → Prog X Y β} (h : Leaves P c)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_all {X : Type} {Y : X → Type} {P : α → Prop} (c : Prog X Y α) (h : ∀ a, P a) : Leaves P c := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_map {X : Type} {Y : X → Type} {P : β → Prop} {c : Prog X Y α} {f : α → β} (h : Leaves (fun a => P (f a)) c) : Leaves P (f <$> c) :=
  leaves_bind h fun _ => id
theorem leaves_serve {X X' σ : Type} {Y : X → Type} {Y' : X' → Type} {P : α → Prop} {c : Prog X Y α} (h : Leaves P c) (H : (x : X) → σ → Prog X' Y' (Y x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (c.serve H s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun r _ => ih r.1 (h r.1) r.2
theorem leaves_via {X X' : Type} {Y : X → Type} {Y' : X' → Type} {P : α → Prop} {c : Prog X Y α} (h : Leaves P c) (H : (x : X) → Prog X' Y' (Y x)) : Leaves P (c.via H) := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun r _ => ih r (h r)
theorem booked_later (gate x) (seed : Hashed R Word) : Leaves (fun r => Later C Q W r.2) (booked C Cs Q key gate x W seed) :=
  leaves_map (leaves_mono (leaves_serve (Book.step_next (C := C) (Cs := Cs) (Q := Q) gate x W.book) _ _) fun _ q => ⟨fun h => ⟨h.next q, q.handed.1⟩, rfl⟩)
theorem move_later {x : Move R} (hx : ¬ Hands x) : Leaves (fun r => Later C Q W r.2) (move C C' Cs Q key x W) := by
  have stay {γ : Type} (a : γ) : Leaves (fun r : γ × Desk R => Later C Q W r.2) (pure (a, W) : Hashed R _) := Later.rfl
  have opt {γ δ : Type} {P : δ → Prop} (o : Option γ) {a : Hashed R δ} {f : γ → Hashed R δ} (h : Leaves P a) (k : ∀ v, Leaves P (f v)) : Leaves P (o.elim a f) := by
    cases o; exacts [h, k _]
  have test {δ : Type} {P : δ → Prop} (t : Hashed R Prop) {f : Prop → Hashed R δ} (k : ∀ v, Leaves P (f v)) : Leaves P (t >>= f) :=
    leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun a _ => k a
  cases x with
  | hand => exact (hx trivial).elim
  | hash => exact leaves_map (leaves_all _ fun _ => Later.rfl)
  | draw j coins => exact leaves_bind (booked_later _ _ _) fun r h => opt _ h fun _ => leaves_map (leaves_all _ fun _ => h)
  | take j x w mac => simp only [move]; split_ifs <;> exact test _ fun _ => booked_later _ (.take j x w) _
  | list j n msg root pairs => exact booked_later _ (.list j n msg root pairs 0) _
  | seeds j n e => refine opt _ (stay _) fun v => ?_; dsimp only; split_ifs <;> exact test _ fun _ => booked_later _ (.seeds j n e) _
  | step j n y count => exact opt _ (stay _) fun v => leaves_bind (booked_later _ _ _) fun r h => opt _ h fun _ => leaves_map (leaves_all _ fun _ => h)
  | respond j n i => exact leaves_bind (booked_later _ _ _) fun r h => opt _ h fun _ => leaves_map (leaves_all _ fun _ => h)
  | «show» j n i k => refine opt _ (stay _) fun v => ?_; dsimp only; split_ifs <;> exact test _ fun _ => booked_later _ (.show j n i) _
  | call x => simp only [move]; split_ifs; exacts [booked_later _ _ _, stay _]

/-! ## The hand-off -/
variable (Q) in
def Goes (B : Book p) (a : p.Helper) (x : p.Req) : Prop := B.key ≠ none ∧ B.Hands Q a x
theorem booked_hand (a x) : booked C Cs Q key True (.hand a x) W =
    pure (if Goes Q W.book a x then (True, { W with book := W.book.handing a x }) else (False, W)) := by
  rw [booked_eq (g := fun _ => default)]
  rcases hk : W.book.key with _ | k
  · rw [if_neg fun z => z.1 hk]; simp only [Book.step, hk]; rfl
  · rw [step_some hk]
    by_cases c : W.book.Hands Q a x
    · rw [if_pos ⟨by simp [hk], c⟩]; simp only [Book.act]; erw [if_pos c]; rfl
    · rw [if_neg fun z => c z.2]; simp only [Book.act]; erw [if_neg c]; rfl
variable (C C' Cs key) in
/-- The message of the helper. -/
def message (V : Vault p) (y : Named R) (x : p.Req) (a : p.Helper) : OnCells R (Handed R) :=
  onCells do let u ← hand C C' Cs key V y x a; (fun c => ⟨u.1, u.2, c⟩) <$> macs Cs x a
theorem message_congr {V V' : Vault p} {y y' : Named R} {x a} (h₁ : V'.nonces = V.nonces) (h₂ : V'.kits = V.kits) (h₃ : y'.points = y.points) (h₄ : y'.above = y.above)
    (h : ∀ n ∈ x.allAttempts, ∀ t, p.maker x n t = a → V'.noise x n t = V.noise x n t) : message C C' Cs key V' y' x a = message C C' Cs key V y x a := by
  have s {g : Fin p.most} {s : ℕ} (hg : g ∈ x.groups ∧ s < x.slots) : ∑ t with p.maker x (nameOf x.attempts g s) t = a, V'.noise x (nameOf x.attempts g s) t =
      ∑ t with p.maker x (nameOf x.attempts g s) t = a, V.noise x (nameOf x.attempts g s) t :=
    sum_congr rfl fun t ht => h _ (mem_image.2 ⟨(g, s), mem_product.2 ⟨hg.1, mem_range.2 hg.2⟩, rfl⟩) t (mem_filter.1 ht).2
  have tr (G) : truth x y' key.2 V'.nonces V'.kits G = truth x y key.2 V.nonces V.kits G := by funext s; simp only [truth, h₁, h₂, h₄]
  suffices e : (hand C C' Cs key V' y' x a : Bare R _) = hand C C' Cs key V y x a by unfold message; rw [e]
  unfold hand
  simp only [tr, h₃]
  refine bind_congr fun G => bind_congr fun r => congrArg₂ _ ?_ ?_
  · unfold eachAttempt; refine congrArg (each p.most) (funext fun g => congrArg (each R.κ) (funext fun t => ?_)); split_ifs with c
    · dsimp only; rw [s c]
    · rfl
  · funext d; refine congrArg (fun u => pure (u, d)) (funext fun z => ?_)
    unfold sentBy; split_ifs with c
    · cases z <;> first | rfl | (simp only [Pi.sub_apply, Wires.rows]; rw [s c.1])
    · rfl

end LargeFew.Wire.Sampling
