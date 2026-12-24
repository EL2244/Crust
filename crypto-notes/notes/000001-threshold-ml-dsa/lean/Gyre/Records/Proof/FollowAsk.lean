import Gyre.Records.Proof.FollowRead
/-! # The values of single reads -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {α β : Type} {g : Whole p π} {D : Party p × Sid p → Prop} {s : Shadow p π} {z : Seeds p.N π}
  {wd : Batch p π → Script p π → ℕ}

/-- Each dealer's batch translates, and its points are known only for a corrupt member or after its disclosure. -/
def Shows (D : Party p × Sid p → Prop) (s : Shadow p π) : Prop := ∀ sid i, ∀ y ∈ s.dealer sid i, i ∉ p.C ∧ ∃ a, trSid s sid = some a ∧
  ∀ l, (s.known y.1 l).isSome → l ∈ p.C ∨ D (i, a)
theorem Shows.grown (h : Shows D s) {u} (m : Grown g s u) : Shows D u := fun sid i y hy => by
  rw [m.dealer] at hy; obtain ⟨c, a, ha, k⟩ := h sid i y hy; exact ⟨c, a, m.wider.sid ha, m.known ▸ k⟩
/-- On the places of the block, the stream holds the ideal pads. -/
def Padded (g : Whole p π) (wd : Batch p π → Script p π → ℕ) (a : Sid p) (b : View p) (sid : Batch p π) (V : Script p π)
    (G : Finset (Party p)) (v : ℕ) (i l : Party p) (r : Long) : Prop :=
  ∀ c : Fin (2 ^ 25), start (wd sid V) #V.D v + c.val < start (wd sid V) #V.D (v + 1) ∧ v < #V.D →
    r c = gPad g (a, b, G, start (wd sid V) #V.D v + c.val, i, l)
namespace Tri
theorem keyed (h : Prop) (x : In p π) k sid i l st : Tri g D (keyed h x k sid i l st) s fun a u =>
    (∃ y ∈ s.dealer sid i, y.2.1 l = k ∧ (h ∨ (s.known y.1 l).isSome) ∧ u = s ∧
      a = st ((s.known y.1 l).getD (y.2.2.elim 0 (filler sid.1.com ·.sigma l)) - s.items y.1 l) (gPriv g x)) ∨
    (¬ (∃ y ∈ s.dealer sid i, y.2.1 l = k ∧ (h ∨ (s.known y.1 l).isSome)) ∧ a = gPub g x ∧ u = logged (g := g) s x) := by
  refine get ?_
  split
  · rename_i n o own e
    obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
    simp only [decide_eq_true_eq] at e2
    exact map ((hidden x).imp fun a u m => .inl ⟨_, e1, e2.1, e2.2, m.2, by rw [m.1]⟩)
  · rename_i e
    exact (table x).imp fun a u m => .inr ⟨fun ⟨y, hy, c⟩ => e y.1 y.2.1 y.2.2 (Option.filter_eq_some_iff.2 ⟨hy, by simpa using c⟩), m⟩
/-- The half of a pad key that the adversary can know. -/
def trHalf (g : Whole p π) (s : Shadow p π) (sid : Batch p π) (V : Script p π) (i l : Party p) : Option Key := (V.heads i).bind fun h =>
  if i ∈ p.C then ((s.find sid i h.wires).bind (·.keys l)).map fun k => gPub g (.half k sid i l)
  else ((s.dealer sid i).filter fun y => l ∈ sid.1.com.members ∧ (s.known y.1 l).isSome).map fun y => gPriv g (.half (y.2.1 l) sid i l)
theorem halfOf (L : Listed g s) {sid V} (t : (trView s sid V).isSome) (i l) :
    Tri g D (halfOf sid V i l).run s fun a u => a = trHalf g s sid V i l ∧ u = s := by
  refine obind (olift (post := fun e v => some s = e ∧ s = v) ⟨rfl, rfl⟩) (fun s' v m => ?_) fun _ m => by cases m.1
  obtain ⟨e1, rfl⟩ := m
  obtain rfl := Option.some.inj e1
  unfold trHalf
  cases e : V.heads i with
  | none => exact ⟨rfl, rfl⟩
  | some h =>
    rw [Option.bind_some]; dsimp only; split
    · rename_i c
      have f : (s.find sid i h.wires).isSome := by
        unfold trView at t; split at t
        · rename_i t'; simpa [trHead, c] using t' i h e
        · cases t
      refine obind (olift (post := fun e v => e = s.find sid i h.wires ∧ v = s) ((entry L c _).imp fun e v m => ?_))
        (fun e v ⟨a, b⟩ => ?_) fun v ⟨a, _⟩ => by simp [← a] at f
      · obtain rfl := m.2.2.2 f; exact ⟨m.2.2.1.symm, rfl⟩
      · subst b; rw [← a, Option.bind_some]
        cases e.keys l with
        | none => exact ⟨rfl, rfl⟩
        | some k => exact olift ((table _).imp fun a u m => ⟨congrArg some m.1, m.2⟩)
    · cases s.dealer sid i with
      | none => exact ⟨rfl, rfl⟩
      | some y =>
        obtain ⟨n, o, own⟩ := y
        dsimp only; split <;> rename_i c
        · exact olift ((hidden _).imp fun a u m => ⟨by simp [Option.filter, c, m.1], m.2⟩)
        · exact ⟨by simp [Option.filter, c], rfl⟩
/-- Both translations at once. -/
theorem both (L : Listed g s) (sid V) {β : Type} {f : Sid p → View p → OptionT (Sim p π) β} {post}
    (h : ∀ a b u, Grown g s u → u.hashed = s.hashed → trSid u sid = some a → trView u sid V = some b →
      ((trSid s sid).isSome → (trView s sid V).isSome → u = s) → Tri g D (f a b).run u post)
    (hn : ∀ u, Grown g s u → ¬ ((trSid s sid).isSome ∧ (trView s sid V).isSome) → post none u) :
    Tri g D (Records.batch sid >>= fun a => Records.view sid V >>= f a).run s post :=
  obind (batch L sid) (fun a u m => obind (view m.1.listed sid V)
    (fun b v m' => h a b v (m.1.trans m'.1) (m'.2.1.trans m.2.1) (m'.1.wider.sid m.2.2.1.symm) m'.2.2.1.symm fun x y => by
      obtain rfl := m.2.2.2 x; exact m'.2.2.2 y)
    fun v m' => hn v (m.1.trans m'.1) fun ⟨x, y⟩ => by
      obtain rfl := m.2.2.2 x; obtain rfl := m'.2.2.2 y; have := m'.2.2.1; simp [← this] at y)
    fun u m => hn u m.1 fun ⟨x, _⟩ => by obtain rfl := m.2.2.2 x; have := m.2.2.1; simp [← this] at x
/-- The pair of translations, read at the end. -/
theorem pair (L : Listed g s) (sid V) : Tri g D (do Pure.pure (← Records.batch sid, ← Records.view sid V) : OptionT (Sim p π) _).run s fun o u =>
    Grown g s u ∧ (∀ w ∈ o, trSid u sid = some w.1 ∧ trView u sid V = some w.2) ∧
      ∀ a b, trSid s sid = some a → trView s sid V = some b → u = s ∧ o = some (a, b) :=
  both (f := fun a b => Pure.pure (a, b)) L sid V (fun a b u m _ ha hb same => ⟨m, fun w hw => by cases hw; exact ⟨ha, hb⟩, fun a' b' e1 e2 => by
      obtain rfl := same (by simp [e1]) (by simp [e2])
      rw [ha] at e1; rw [hb] at e2; cases e1; cases e2; exact ⟨rfl, rfl⟩⟩)
    fun u m c => ⟨m, by simp, fun a b x y => absurd ⟨by simp [x], by simp [y]⟩ c⟩
theorem pad (x) (h : okT (π := π) D (.inl (.pad x))) :
    Tri g D ((·.getD 0 0) <$> ideal (.pad x)) s fun a u => a = gPad g x ∧ u = s :=
  map ((call (x := .inl (.pad x)) h).imp fun a u m => ⟨by rw [m.1]; rfl, m.2⟩)
theorem block (a b sid V G v i l w) (h : okT (π := π) D (.inl (.pad (a, b, G, v, i, l)))) :
    Tri g D (block wd a b sid V G v i l w) s fun r u => Padded g wd a b sid V G v i l r ∧ u = s :=
  (each (R := fun a b => a = b) (P := fun c (r : Fq) _ => start (wd sid V) #V.D v + c.val < start (wd sid V) #V.D (v + 1) ∧ v < #V.D →
      r = gPad g (a, b, G, start (wd sid V) #V.D v + c.val, i, l)) Eq.trans (fun _ _ _ _ h _ => h) (fun c u _ => by
    split
    · exact (pad (a, b, G, start (wd sid V) #V.D v + c.val, i, l) h).imp fun _ _ m => ⟨m.2.symm, rfl, fun _ => m.1⟩
    · exact ⟨rfl, rfl, fun c => absurd c ‹_›⟩) rfl).imp fun _ _ m => ⟨m.2.2, m.1.symm⟩
theorem pairPad (L : Listed g s) (k sid V G v i l) (ok : ∀ u a b, Grown g s u → trSid u sid = some a →
    okT (π := π) D (.inl (.pad (a, b, G, v, i, l)))) : Tri g D (pairPad wd k sid V G v i l) s fun r u =>
    Grown g s u ∧ ∀ a b, trSid s sid = some a → trView s sid V = some b → u = s ∧ Padded g wd a b sid V G v i l r := by
  refine bind (both (post := fun o u => Grown g s u ∧ (∀ w ∈ o, trSid u sid = some w.1) ∧
      ∀ a b, trSid s sid = some a → trView s sid V = some b → u = s ∧ o = some (a, b)) L sid V (fun a b u m _ ha hb same => ?_)
    fun u m c => ⟨m, by simp, fun a b x y => absurd ⟨by simp [x], by simp [y]⟩ c⟩) fun o u m => ?_
  · refine ⟨m, fun w hw => by cases hw; exact ha, fun a' b' e1 e2 => ?_⟩
    obtain rfl := same (by simp [e1]) (by simp [e2])
    rw [ha] at e1; rw [hb] at e2; cases e1; cases e2; exact ⟨rfl, rfl⟩
  · split
    · rename_i a b
      refine (hidden _).bind fun _ _ k => k.2 ▸ ?_
      exact (block _ _ _ _ _ _ _ _ _ (ok u a b m.1 (m.2.1 _ rfl))).imp fun r w e => ⟨e.2 ▸ m.1, fun a' b' e1 e2 => by
        obtain ⟨c, d⟩ := m.2.2 a' b' e1 e2; cases d; exact ⟨e.2.trans c, e.1⟩⟩
    · rename_i c
      exact (hidden _).imp fun r w e => ⟨e.2 ▸ m.1, fun a' b' e1 e2 => absurd (m.2.2 a' b' e1 e2).2 (c _ _)⟩
theorem readPad (L : Listed g s) (K : Shows D s) (h : Prop) (k sid V G v i l) : Tri g D (read z wd h (.pad k sid V G v i l)) s fun r u =>
    Grown g s u ∧ (i ≠ l → i ∈ p.C ∨ l ∈ p.C → ∀ a b x y, trSid s sid = some a → trView s sid V = some b → trHalf g s sid V i l = some x →
      trHalf g s sid V l i = some y → k = x + y → u = s ∧ Padded g wd a b sid V G v i l r) := by
  rw [Records.read]
  split
  · exact (table _).imp fun _ _ e => ⟨e.2 ▸ .refl L, fun c => absurd ‹_› c⟩
  split
  swap
  · rename_i c
    refine get ?_
    dsimp only; split
    swap
    · exact (table _).imp fun _ _ e => ⟨e.2 ▸ .refl L, fun _ c' => absurd c' c⟩
    rename_i a b e
    refine (hidden _).bind fun _ u m => (hidden _).bind fun _ w m' => ?_
    obtain rfl := m.2; obtain rfl := m'.2
    split
    · refine (pairPad L _ _ _ _ _ _ _ fun u a' b' gr t => ?_).imp fun _ _ m => ⟨m.1, fun _ c' => absurd c' c⟩
      obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 (Prod.mk.inj e).1
      obtain ⟨-, a'', ha, kn⟩ := K sid i a e1
      cases (gr.wider.sid ha).symm.trans t
      exact (kn l e2).elim (fun d => absurd (.inr d) c) fun d => .inl (.inr d)
    · exact (table _).imp fun _ _ e => ⟨e.2 ▸ .refl L, fun _ c' => absurd c' c⟩
  refine imp (a := fun r u => Grown g s u ∧ ∀ a b x y, trSid s sid = some a → trView s sid V = some b → trHalf g s sid V i l = some x →
      trHalf g s sid V l i = some y → k = x + y → u = s ∧ Padded g wd a b sid V G v i l r) ?_ fun _ _ m => ⟨m.1, fun _ _ => m.2⟩
  refine bind (both (post := fun o u => Grown g s u ∧ (∀ w ∈ o, okT D (.inl (.pad (w.1, w.2, G, v, i, l)) : Ocall p π)) ∧
      ∀ a b x y, trSid s sid = some a → trView s sid V = some b → trHalf g s sid V i l = some x →
      trHalf g s sid V l i = some y → k = x + y → u = s ∧ o = some (a, b)) L sid V (fun a b u m _ ha hb same => ?_)
    fun u m c => ⟨m, by simp, fun a b _ _ x y => absurd ⟨by simp [x], by simp [y]⟩ c⟩) fun o u m => ?_
  · have fix {P : Prop} {o : Option (Sid p × View p)} (H : u = s → ∀ x y, trHalf g s sid V i l = some x →
        trHalf g s sid V l i = some y → k = x + y → o = some (a, b)) : ∀ a b x y, trSid s sid = some a → trView s sid V = some b →
        trHalf g s sid V i l = some x → trHalf g s sid V l i = some y → k = x + y → u = s ∧ o = some (a, b) := fun a' b' x y e1 e2 e3 e4 e5 => by
      obtain rfl := same (by simp [e1]) (by simp [e2])
      rw [ha] at e1; rw [hb] at e2; cases e1; cases e2; exact ⟨rfl, H rfl x y e3 e4 e5⟩
    refine obind (halfOf m.listed (by simp [hb]) i l) (fun x _ ⟨hx, e⟩ => ?_) fun _ ⟨hx, e⟩ =>
      e ▸ ⟨m, by simp, fix (P := True) fun e x y c => by subst e; rw [← hx] at c; cases c⟩
    subst e
    refine obind (halfOf m.listed (by simp [hb]) l i) (fun y _ ⟨hy, e⟩ => ?_) fun _ ⟨hy, e⟩ =>
      e ▸ ⟨m, by simp, fix (P := True) fun e x y _ c => by subst e; rw [← hy] at c; cases c⟩
    subst e
    split <;> rename_i c
    · refine ⟨m, fun w hw => ?_, fix (P := True) fun _ _ _ _ _ _ => rfl⟩
      cases hw
      by_cases ci : i ∈ p.C
      · exact .inl (.inl ci)
      obtain ⟨hd, -, e⟩ := Option.bind_eq_some_iff.1 hx.symm
      rw [if_neg ci] at e; obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 hw
      obtain ⟨-, a', ha', kn⟩ := K.grown m sid i w e1
      rw [ha] at ha'; cases ha'
      exact (kn l (of_decide_eq_true e2).2).elim (fun c => .inr (.inl c)) fun c => .inl (.inr c)
    · exact ⟨m, by simp, fix (P := True) fun e x' y' c1 c2 c3 => by
        subst e; rw [← hx] at c1; rw [← hy] at c2; cases c1; cases c2; exact absurd c3 c⟩
  · split
    · rename_i a b
      refine (table _).bind fun _ _ k => k.2 ▸ ?_
      exact (block _ _ _ _ _ _ _ _ _ (m.2.1 _ rfl)).imp fun r w e => ⟨e.2 ▸ m.1, fun a' b' x y e1 e2 e3 e4 e5 => by
        obtain ⟨c, d⟩ := m.2.2 a' b' x y e1 e2 e3 e4 e5; cases d; exact ⟨e.2.trans c, e.1⟩⟩
    · rename_i c
      exact (table _).imp fun r w e => ⟨e.2 ▸ m.1, fun a' b' x y e1 e2 e3 e4 e5 => absurd (m.2.2 a' b' x y e1 e2 e3 e4 e5).2 (c _ _)⟩
theorem readDeal (L : Listed g s) (h : Prop) (sid i w) : Tri g D (read z wd h (.deal sid i w)) s fun r u =>
    Grown g s u ∧ u.hashed = s.hashed ∧ ∀ a, trSid s sid = some a → (∀ e, i ∈ p.C → s.find sid i w = some e → u = s ∧ r = gHash g (a, .inl (i, some e.points))) ∧
      (i ∉ p.C → u = s ∧ ((∃ x ∈ s.dealer sid i, ∃ h ∈ x.2.2, h.wires = w) → r = gHash g (a, .inl (i, none)))) := by
  refine bind (batch L sid) fun o u m => ?_
  split
  · rename_i a
    have fix {a'} (e : trSid s sid = some a') : u = s ∧ a' = a := by
      obtain rfl := m.2.2.2 (by simp [e]); have := m.2.2.1; simp only [e, Option.some.injEq] at this; exact ⟨rfl, this.symm⟩
    split <;> rename_i c
    · refine bind (entry m.1.listed c w) fun e v m' => (idealG _).imp fun r x f => ⟨f.2 ▸ m.1.trans m'.1, f.2 ▸ m'.2.1.trans m.2.1,
        fun a' e' => ⟨fun e2 _ h2 => ?_, fun c' => absurd c c'⟩⟩
      obtain ⟨rfl, rfl⟩ := fix e'
      obtain rfl := m'.2.2.2 (by simp [h2]); rw [m'.2.2.1] at h2; cases h2; exact ⟨f.2, f.1⟩
    · refine get ?_
      split <;> rename_i c'
      · exact (idealG _).imp fun r x f => ⟨f.2 ▸ m.1, f.2 ▸ m.2.1, fun a' e' => ⟨fun _ c'' => absurd c'' c, fun _ => by
          obtain ⟨rfl, rfl⟩ := fix e'; exact ⟨f.2, fun _ => f.1⟩⟩⟩
      · exact (table _).imp fun r x f => ⟨f.2 ▸ m.1, f.2 ▸ m.2.1, fun a' e' => ⟨fun _ c'' => absurd c'' c, fun _ => by
          obtain ⟨rfl, rfl⟩ := fix e'; exact ⟨f.2, fun d => absurd d c'⟩⟩⟩
  · rename_i c
    exact (table _).imp fun r x f => ⟨f.2 ▸ m.1, f.2 ▸ m.2.1, fun a' e' => by
      obtain rfl := m.2.2.2 (by simp [e']); exact absurd (m.2.2.1.trans e') (c _)⟩
theorem readCoin (L : Listed g s) (h : Prop) (sid V) : Tri g D (read z wd h (.coin sid V)) s fun r u =>
    Grown g s u ∧ ∀ a b, trSid s sid = some a → trView s sid V = some b → u = s ∧ r = gHash g (a, .inr b) := by
  refine bind (both (f := fun a b => Pure.pure (a, b)) (post := fun o u => Grown g s u ∧
      ∀ a b, trSid s sid = some a → trView s sid V = some b → u = s ∧ o = some (a, b)) L sid V (fun a b u m _ ha hb same => ⟨m, fun a' b' e1 e2 => ?_⟩)
    fun u m c => ⟨m, fun a b x y => absurd ⟨by simp [x], by simp [y]⟩ c⟩) fun o u m => ?_
  · obtain rfl := same (by simp [e1]) (by simp [e2])
    rw [ha] at e1; rw [hb] at e2; cases e1; cases e2; exact ⟨rfl, rfl⟩
  · split
    · exact (idealG _).imp fun r w e => ⟨e.2 ▸ m.1, fun a' b' e1 e2 => by
        obtain ⟨c, d⟩ := m.2 a' b' e1 e2; cases d; exact ⟨e.2.trans c, e.1⟩⟩
    · rename_i c
      exact (table _).imp fun r w e => ⟨e.2 ▸ m.1, fun a' b' e1 e2 => absurd (m.2 a' b' e1 e2).2 (c _ _)⟩
theorem readMask (h : Prop) (b K ct sid i l κ) : Tri g D (read z wd h (.mask b K ct sid i l κ)) s fun r u => u = s ∧
    r = if h ∧ b = false ∧ secret z (sid.1.record.keys l) ct = some K then gPriv g (.mask b K ct sid i l κ)
      else gPub g (.mask b K ct sid i l κ) := by
  rw [Records.read]
  split
  · exact (hidden _).imp fun _ _ m => m.symm
  · exact (table _).imp fun _ _ m => m.symm
theorem readGive (h : Prop) (K ct sid V i j) : Tri g D (read z wd h (.give K ct sid V i j)) s fun r u => u = s ∧
    r = if h ∧ secret z (sid.1.taker j) ct = some K then gPriv g (.give K ct sid V i j) else gPub g (.give K ct sid V i j) := by
  rw [Records.read]
  split
  · exact (hidden _).imp fun _ _ m => m.symm
  · exact (table _).imp fun _ _ m => m.symm
/-- Every read makes allowed calls and only grows the registry. -/
theorem read (L : Listed g s) (K : Shows D s) (h : Prop) (x : In p π) : Tri g D (read z wd h x) s fun _ u => Grown g s u := by
  have key (x : In p π) k sid i l st : Tri g D (Records.keyed h x k sid i l st) s fun _ u => Grown g s u :=
    (keyed h x k sid i l st).imp fun _ _ m => m.elim (fun ⟨_, _, _, _, e, _⟩ => by subst e; exact .refl L) fun m => m.2.2 ▸ grown_logged L x
  cases x with
  | mask => exact (readMask ..).imp fun _ _ m => by obtain ⟨rfl, -⟩ := m; exact .refl L
  | give => exact (readGive ..).imp fun _ _ m => by obtain ⟨rfl, -⟩ := m; exact .refl L
  | pad => exact (readPad L K ..).imp fun _ _ m => m.1
  | deal => exact (readDeal L ..).imp fun _ _ m => m.1
  | coin => exact (readCoin L ..).imp fun _ _ m => m.1
  | tag k sid i l y =>
    refine get ?_
    split
    · refine (hidden _).bind fun _ _ k => ?_
      obtain ⟨-, rfl⟩ := k
      split
      · exact (hidden _).imp fun _ _ m => by rw [m.2]; exact .refl L
      · exact (table _).imp fun _ _ m => by rw [m.2]; exact .refl L
    · exact (table _).imp fun _ _ m => m.2 ▸ .refl L
  | _ => unfold Records.read; exact key _ _ _ _ _ _
end Tri
end Gyre.Records
