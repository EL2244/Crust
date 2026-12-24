import MoulinTables.Proof.Two.Engine.Late.Book

/-! # The two sides agree on Commit, on a showing and on the calls after them -/
noncomputable section
namespace MoulinTables.Two.Run.Late
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Wire.Ends _root_.MoulinTables.Two.Run.Frame Over Book
open MoulinCores (Chal coupled_maps coupled_binds)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : ℕ) (X : F.Rules C C') (g : (z : Z F C C') → ZV F C C' z)
  {α : Type} (key : Key)

abbrev gH (z : Bytes) : Out := g (.inl (.inr z))
/-- The oracles of the game on messages. -/
def gW : (z : Bytes ⊕ Wire.Table F.R) → Two (fun _ => Out) Table.Val z | .inl z => gH g z | .inr z => tab g z
/-- The host of honest code on the left. -/
def hostL : (x : ((F.setting C C').Both ⊕ Bytes) ⊕ Wire.Table F.R) → (F.setting C C').Func →
    PMF (Two (Two (Both.Ans _) fun _ => Out) Table.Val x × (F.setting C C').Func)
  | .inl (.inl (.inl u)), f => fixed g (port (user X.profile u f))
  | .inl (.inl (.inr z)), f => fixed g (port (adversary matching z f))
  | .inl (.inr z), f => .pure (gH g z, f)
  | .inr z, f => .pure (tab g z, f)
theorem left_eq (x : Move' F C C') (s f) : fixed g (Over.left N X key 0 x (s, f)) =
    (lawWith (hostL X g) (turnBy N (F.runPorts C C') key 0 x s) f).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [Over.left, fixed_map, serveRuns, fixed_serve]
  congr 2
  funext z f
  rcases z with ((u | z) | z) | z <;> first | rfl | exact PMF.pure_map ..
theorem law_still {Q Q' σ τ : Type} {Y : Q → Type} {Y' : Q' → Type} {H : (x : Q') → τ → PMF (Y' x × τ)} {k : (x : Q) → σ → Prog Q' Y' (Y x × σ)}
    {h : (x : Q) → σ → PMF (Y x × σ)} {t : τ} (e : ∀ x s, lawWith H (k x s) t = (h x s).map (·, t)) (c : Prog Q Y α) (s : σ) :
    lawWith H (c.serve k s) t = (lawWith h c s).map (·, t) := by
  induction c generalizing s with
  | ret a => simp only [Prog.serve, lawWith, PMF.pure_map]
  | draw μ c ih => simp only [Prog.serve, lawWith, ih, PMF.map_bind]
  | ask x c ih => rw [Prog.serve, ← bind_eq, lawWith_seq, e, PMF.bind_map, lawWith, PMF.map_bind]; exact congrArg _ (funext fun r => ih ..)
theorem beside_right (x : Two.Code p α) (V) : fixed (gW g) (Wire.beside key x V) = lawWith (Ends.beside (gH g) (half key)) x V := by
  rw [Wire.beside, fixed_serve]
  congr 1
  funext z V
  rcases z with z | z
  · rfl
  · simp only [Ends.beside, half]; split_ifs; exacts [fixed_sample .., rfl]
theorem beside_left (x : Two.Code p α) (V f) :
    lawWith (hostL X g) (Frame.beside key x V) f = (lawWith (Ends.beside (gH g) (half key)) x V).map (·, f) := by
  rw [Frame.beside, law_still (h := Ends.beside (gH g) (half key))]
  rintro (z | z) U
  · rw [lawWith_map, hashed, lawWith_call]; simp only [hostL, Ends.beside, PMF.pure_map]
  · simp only [Ends.beside, half]; split_ifs; exacts [rfl, by rw [lawWith_pure, PMF.pure_map]]

variable {N X g key}
theorem matches_shifts {m : Mine F.R} {j n} {V : Vault p} {y} (h : Matches g m j n V y) (sh) : Matches g m j n { V with shifts := sh } y := by
  cases y <;> exact h
theorem keeps_first {s : F.Home} {f ρ c W V} (h : Rel X g key (s, f, ρ) (c, W, V)) : Keeps s.desk s.desk.book :=
  ⟨rfl, rfl, rfl, fun _ _ => .rfl, h.desks.taken, h.desks.lists⟩
/-- The relation after a change of book and of the shifts. -/
theorem rel_after {s : F.Home} {f ρ c W V} (h : Rel X g key (s, f, ρ) (c, W, V)) {B : Book p} (k : Keeps s.desk B) {sh sh'} (e₂ : sh' = sh) :
    Rel X g key ({ s with desk := { s.desk with book := B }, shifts := sh }, f, ρ)
      (c, { W with book := remade W.book.made B }, { V with shifts := sh' }) := by
  subst e₂
  have d := h.desks; have n := h.noted
  refine { h with noted := { n with key := ?_, keyed := ?_ }, secrets := ⟨h.secrets.made, h.secrets.values⟩, desks := { d with
    book := rfl, all := k.made.trans d.all, shifts := rfl, lists := k.lists, copy := ?_, pub := ?_, key := ?_, keyNamed := ?_, held := ?_
    taken := k.taken, keys := fun j a e => ⟨(k.marks _ _).2 (d.keys j a e).1, (d.keys j a e).2⟩ } }
  all_goals dsimp only
  · rw [k.key, k.keyed]; exact n.key
  · rw [k.key]; exact n.keyed
  · rw [k.key, k.keyed]; exact d.copy
  · rw [k.key]; exact d.pub
  · rw [k.keyed]; exact d.key
  · rw [k.keyed]; exact d.keyNamed
  · intro j y e
    obtain ⟨a₁, a₂, a₃, a₄, u, a₅, a₆⟩ := d.held j y ((k.marks j y).1 e)
    exact ⟨k.key ▸ a₁, a₂, a₃, a₄, u, a₅, matches_shifts a₆ _⟩
/-- The relation after a Commit, at which the party keeps its keys. -/
theorem rel_commit {s : F.Home} {f ρ c W V} (h : Rel X g key (s, f, ρ) (c, W, V)) {j a} (e : s.desk.book.mark j (.attempt a) ≠ none) :
    Rel X g key ({ s with
        desk := { s.desk with committed := insert (j, a) s.desk.committed }
        mine := update s.mine j { s.mine j with keys := update (s.mine j).keys a ((s.mine j).bunch C j (asideAt g a) a) } }, f, ρ)
      (c, { W with committed := insert (j, a) W.committed }, V) := by
  have d := h.desks; have n := h.noted
  have same (l : p.Party) : ∃ k, update s.mine j { s.mine j with keys := update (s.mine j).keys a ((s.mine j).bunch C j (asideAt g a) a) } l =
      { s.mine l with keys := k } := by
    by_cases z : l = j
    · subst z; exact ⟨_, update_self ..⟩
    · exact ⟨_, update_of_ne z ..⟩
  refine { h with noted := { n with }, secrets := ⟨h.secrets.made, h.secrets.values⟩, desks := { d with
    committed := congrArg (insert (j, a)) d.committed, lists := fun l m o z => ?_, key := fun z l => ?_, held := fun l y z => ?_
    taken := fun l b z => Set.mem_insert_of_mem _ (d.taken l b z), keys := fun l b z => ?_ } }
  · obtain ⟨a₁, a₂, a₃, a₄⟩ := d.lists l m o z
    exact ⟨a₁, a₂, fun x hx => Set.mem_insert_of_mem _ (a₃ x hx), a₄⟩
  · obtain ⟨k, hk⟩ := same l
    dsimp only; rw [hk]; exact d.key z l
  · obtain ⟨k, hk⟩ := same l
    obtain ⟨a₁, a₂, a₃, a₄, u, a₅, a₆⟩ := d.held l y z
    refine ⟨a₁, a₂, a₃, a₄, u, a₅, ?_⟩
    dsimp only; rw [hk]; cases y <;> exact a₆
  · dsimp only at z ⊢
    by_cases w : (l, b) = (j, a)
    · cases w
      refine ⟨e, fun u hu t => ?_⟩
      obtain ⟨-, -, -, -, u', a₅, a₆⟩ := d.held j _ e
      obtain rfl : u' = u := Option.some.inj (a₅.symm.trans hu)
      rw [update_self]
      exact (congrFun (update_self ..) t).trans (bunch_eq a₆ t)
    · have old := d.keys l b (z.resolve_left w)
      refine ⟨old.1, fun u hu t => Eq.trans ?_ (old.2 u hu t)⟩
      by_cases z : l = j
      · subst z
        rw [update_self]
        exact congrFun (update_of_ne (fun v => w (by rw [v])) ..) t
      · rw [update_of_ne z]
section Held
variable {s : F.Home} {f ρ c W V} (h : Rel X g key (s, f, ρ) (c, W, V)) {j : p.Party} {y : Item} (e : s.desk.book.mark j y ≠ none)
include h e
theorem held_matches : Matches g (s.mine j) j (W.at' (some y)) V y := by
  obtain ⟨-, -, -, -, u, a, b⟩ := h.desks.held j y e
  rw [Desk.at', show W.named (some y) = some u from a]; exact b
theorem held_key : s.desk.book.key = some key.pub := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (h.desks.held j y e).1
  rw [← h.desks.pub k hk]; exact hk
theorem held_keyed (chals) : Keyed (C' := C') key (s.mine j) j (W.setting chals) ∧ (W.setting chals).A = key.1.2 := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (h.desks.held j y e).2.2.1
  obtain ⟨a, b⟩ := h.desks.keyNamed n hn
  have : (W.setting chals).key = c.named := by rw [← b]; exact congrArg (·.getD {}) hn
  refine ⟨by rw [Keyed, this]; exact h.desks.key a j, ?_⟩
  have k : W.book.key = some key.pub := (congrArg Book.key h.desks.book).trans (held_key h e)
  simp only [Desk.setting, k]; rfl
/-- The two messages. -/
theorem sends_eq (chals t y' l) (r : Reads g V (s.mine j) j (W.setting chals) t l) : ∃ u,
    lawWith (hostL X g) ((s.mine j).send C j chals t key.1.2 y' l) f = .pure (u, f) ∧
    fixed (gW g) (Wire.send C C'.1 (W.setting chals) (values key V) y' j l) = .pure u := by
  obtain ⟨k, A⟩ := held_keyed h e chals
  refine ⟨_, law_send C (T := tab g) (fun _ _ => rfl) .., ?_⟩
  rw [fixed_send C C'.1 (tab g) fun _ => rfl, ← value_eq k y' t l r, A]; rfl
end Held

theorem late_left (x : Move' F C C') (l : Left F C C') (h : match x with | .commit .. | .show .. | .late _ => True | _ => False) :
    fixed g (lateLeft N X key x l) = (lawWith (hostL X g) (turnBy N (F.runPorts C C') key 0 x l.1) l.2.1).map fun r => (r.1.1, r.1.2, r.2, l.2.2) := by
  have e : lateLeft N X key x l = (fun r => (r.1, r.2.1, r.2.2, l.2.2)) <$> Over.left N X key 0 x (l.1, l.2.1) := by
    cases x <;> first | rfl | exact h.elim
  rw [e, fixed_map, left_eq, PMF.map_comp]; rfl
theorem right_relay {x : Move' F C C'} {y : Wire.Move F.R} {r : Right F C C'} (φ : y.Reply → x.Reply ℕ (Adv.Ans _))
    (e : Copy.move X x r.1 = (fun a => (φ a, r.1)) <$> Frame.relay (C := C) (C' := C') (.inr y)) :
    fixed g (Over.right N X key x r) = (fixed (gW g) (moveBy C C'.1 N key y r.2)).map fun a => (φ a.1, r.1, a.2) := by
  rw [Over.right, e, fixed_map, serveWire, serve_map, fixed_map, Frame.relay, serve_call, fixed_via g _ (gW g), PMF.map_comp]
  · rfl
  · rintro (z | z) <;> rfl
/-- The points and keys at a position whose body was sent. -/
theorem item_held {s : F.Home} {f ρ c W V} (h : Rel X g key (s, f, ρ) (c, W, V)) {j n o i} (e : s.desk.book.lists j n = some o) (hi : i < o.sent) :
    let a := attemptAt o.view i; Matches g (s.mine j) j (W.at' (some (.attempt a))) V (.attempt a) ∧
      ∀ b, (s.mine j).keys a b = (W.at' (some (.attempt a))).bunch C C'.1 (hiddenAt g a) a j b := by
  obtain ⟨-, -, a, -, b, -⟩ := h.desks.lists j n o e
  obtain ⟨x, hx, z⟩ := Locks.attempt_mem (v := o.view) (hi.trans_le b)
  obtain ⟨m, k⟩ := h.desks.keys j _ (z ▸ a x hx)
  obtain ⟨-, -, -, -, u, hu, -⟩ := h.desks.held j _ m
  refine ⟨held_matches h m, fun b => ?_⟩
  rw [Desk.at', show W.named _ = some u from hu]; exact k u hu b
theorem step_reclaim (D : Finset p.Party) (B : Book p) (j n i) : Book.step C D N (.reclaim j n i) B = pure ((), still C D N B (.reclaim j n i)) := by
  unfold still Book.step
  cases B.key <;> rfl

theorem agree_show (j n i k) : Agree N X g key (.show j n i k) := by
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ h
  have hb := h.desks.book
  dsimp only at hb
  rw [late_left _ _ trivial, right_relay (y := .show j n i k) id rfl]
  have ka : W.sentAt j n i = s.desk.sentAt j n i := by rw [Desk.sentAt, hb]; rfl
  simp only [turnBy, moveBy, ka, lawWith_pure, PMF.pure_map]
  cases hκ : s.desk.sentAt j n i with
  | none => rw [if_neg (by simp), Option.elim, fixed_pure, PMF.pure_map]; exact .pure ⟨rfl, h⟩
  | some κ =>
    obtain ⟨o, ho, hi⟩ := Option.bind_eq_some_iff.1 hκ
    split_ifs at hi with lt
    obtain rfl := Option.some.inj hi
    have acc := (item_held h ho lt).2 true
    have hd : fixed (gW g) (Wire.hidden (attemptAt o.view i)) = .pure (hiddenAt g (attemptAt o.view i)) := by
      rw [fixed_law, law_hidden (T := tab g) fun _ _ => rfl, PMF.pure_map]; rfl
    rw [Option.elim, fixed_bind, hd, PMF.pure_bind, ← acc]
    by_cases e : k = (s.mine j).keys (attemptAt o.view i) true
    · have a : After (.reclaim j n i : Two.Call p) := .inr ⟨_, _, _, rfl⟩
      rw [if_pos ⟨_, rfl, e⟩, if_pos e, fixed_map, beside_right, hb, step_made _ _ _ a, step_reclaim, map_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]
      have kp : Keeps s.desk (still C univ N s.desk.book (.reclaim j n i)) := keeps_goes (keeps_first h) a nofun
        (goes (g := gH g) (C := C) (F := univ) (Q := N) (fair_half key) h.desks.pub (.reclaim j n i) V (o := (((), still C univ N s.desk.book (.reclaim j n i)), V))
          (by rw [step_reclaim]; simp))
      exact .pure ⟨rfl, rel_after h kp h.desks.shifts⟩
    · rw [if_neg (by simpa using e), if_neg e, fixed_pure, PMF.pure_map]; exact .pure ⟨rfl, h⟩

theorem draws_eq {m : Mine F.R} {j V a} {n : Named F.R} (h : Matches g m j n V (.attempt a)) :
    Draws.left m j a = Draws.right n C'.1 a (V.attempts a).x j := by
  obtain ⟨⟨s, a₁, a₂, -, -, m₁, m₂⟩, -⟩ := h
  refine Draws.same m j a n C'.1 _ ?_ m₁ m₂
  simp only [Mine.shares, Named.share₁, Named.share₂, s, a₁, a₂]
theorem agree_commit {ε} (G : Given X ε) (j a) : Agree N X g key (.commit j a) := by
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ h
  have hb := h.desks.book; have hc := h.desks.committed
  dsimp only at hb hc
  rw [late_left _ _ trivial, right_relay (y := .commit j a) id rfl]
  have wa : W.Waits j a ↔ s.desk.Waits j a := by rw [Desk.Waits, hb, hc]; rfl
  simp only [turnBy, moveBy]
  by_cases w : s.desk.Waits j a
  swap
  · rw [if_neg fun e => w e.1, if_neg (wa.not.2 w), lawWith_pure, fixed_pure, PMF.pure_map, PMF.pure_map]; exact .pure ⟨rfl, h⟩
  have held : s.desk.book.mark j (.attempt a) ≠ none := by rw [w.1]; simp
  have m := held_matches h held
  have sums := split_sums G.profile G.rings G.within C'.2 (W.at' (some (.attempt a))) a
  have made : .attempt a ∈ W.book.made := (h.desks.held j _ held).2.2.2.1
  have kW : W.book.key = some key.pub := (congrArg Book.key hb).trans (held_key h held)
  have c₁ : W.book.committed = s.desk.book.committed := by rw [hb]
  have c₂ : W.book.tries = s.desk.book.tries := by rw [hb]
  rw [if_pos (wa.2 w), fixed_bind, beside_right]
  have bk₀ (n : ¬ (a ∉ s.desk.book.committed ∧ s.desk.book.tries < N)) : lawWith (Ends.beside (gH g) (half key))
      (Book.step C C'.1 N (.commit a ((W.at' (some (.attempt a))).split C'.1 a)) W.book) V = .pure ((none, W.book), V) := by
    simp only [Book.step, kW, Book.act, c₁, c₂]
    rw [if_neg fun e => n ⟨e.2.1, e.2.2.1⟩]; rfl
  have bk₁ (i : a ∉ s.desk.book.committed) (t : s.desk.book.tries < N) : lawWith (Ends.beside (gH g) (half key))
      (Book.step C C'.1 N (.commit a ((W.at' (some (.attempt a))).split C'.1 a)) W.book) V = .pure ((some 0, remade W.book.made
        { s.desk.book with committed := insert a s.desk.book.committed, tries := s.desk.book.tries + 1 }), V) := by
    simp only [Book.step, kW, Book.act, c₁, c₂]
    rw [if_pos ⟨made, i, t, sums⟩, lawWith_map, vault, lawWith_call]
    simp only [Ends.beside, half, Stays, Bool.false_eq_true, if_false, PMF.pure_map]
    rw [hb]; simp only [held_key h held]; rfl
  have go (B : Book p) (k : Keeps s.desk B) : Coupled (fun a b => a.1 = b.1 ∧ Rel X g key a.2 b.2) 1 0
      ((lawWith (hostL X g) (do
        let y ← sample (Draws.left (s.mine j) j a); let t ← aside' a; let u ← (s.mine j).send C j [] t key.1.2 y (.commit a)
        pure ((some ⟨.commit a, u⟩ : Option (Message F.R)), ({ s with
          desk := { s.desk with book := B, committed := insert (j, a) s.desk.committed }
          mine := update s.mine j { s.mine j with keys := update (s.mine j).keys a ((s.mine j).bunch C j t a) } } : F.Home))) f).map
          fun r => (r.1.1, r.1.2, r.2, ρ))
      ((fixed (gW g) (do
        let y ← sample (Draws.right (W.at' (some (.attempt a))) C'.1 a (V.attempts a).x j); let u ← Wire.send C C'.1 (W.setting []) (values key V) y j (.commit a)
        pure ((some ⟨.commit a, u⟩ : Option (Message F.R)), ({ W with book := remade W.book.made B, committed := insert (j, a) W.committed } : Desk F.R), V))).map
          fun r => (r.1, c, r.2)) := by
    rw [lawWith_sample_seq, fixed_bind, fixed_sample, draws_eq m, PMF.map_bind, PMF.map_bind]
    refine coupled_binds _ fun y _ => ?_
    obtain ⟨u, e₁, e₂⟩ := sends_eq h held [] (asideAt g a) y (.commit a) ⟨m, rfl⟩
    have e₀ : lawWith (hostL X g) (aside' a) f = .pure (asideAt g a, f) := by
      rw [aside', lawWith_map, law_look (T := tab g) fun _ _ => rfl, PMF.pure_map]; rfl
    rw [lawWith_seq, e₀, PMF.pure_bind, lawWith_seq, e₁, fixed_bind, e₂, PMF.pure_bind, PMF.pure_bind, lawWith_pure, fixed_pure, PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, rel_commit (rel_after h k h.desks.shifts) ((k.marks _ _).2 held)⟩
  by_cases i : a ∈ s.desk.book.committed
  · rw [if_pos ⟨w, .inl i⟩, bk₀ fun e => e.1 i, PMF.pure_bind, if_pos i]
    dsimp only
    rw [if_pos (c₁ ▸ i)]
    have := go s.desk.book (keeps_first h)
    rw [show remade W.book.made s.desk.book = W.book from hb.symm] at this
    exact this
  by_cases t : s.desk.book.tries < N
  · rw [if_pos ⟨w, .inr t⟩, bk₁ i t, PMF.pure_bind, if_neg i]
    dsimp only
    rw [if_pos (Set.mem_insert ..)]
    exact go { s.desk.book with committed := insert a s.desk.book.committed, tries := s.desk.book.tries + 1 } ⟨rfl, rfl, rfl, fun _ _ => .rfl, h.desks.taken, h.desks.lists⟩
  · rw [if_neg fun e => e.2.elim i t, bk₀ fun e => t e.2, lawWith_pure, PMF.pure_bind]
    dsimp only
    rw [if_neg (c₁ ▸ i), fixed_pure, PMF.pure_map, PMF.pure_map]; exact .pure ⟨rfl, h⟩

/-- The sender and label of the message that a call sends. -/
def sends (B : Book p) : (x : Two.Call p) → x.Reply → Option (p.Party × Label p)
  | .list j l, some _ => some (j, .list l)
  | .step j n .., some _ => (B.lists j n).map fun o => (j, .step o.view)
  | _, _ => none
theorem note_eq {x : Two.Call p} (lt : Frame.Late x) (D : Desk F.R) (B : Book p) (M) (y : x.Reply) :
    D.note (fun _ => {}) (remade M B) x y = ({ D with book := remade M B }, sends B x y) := by
  cases x with
  | list | step => cases y <;> rfl
  | plus | take | close | spend | restart => rfl
  | _ => exact lt.elim
theorem reads_sends {s : F.Home} {f ρ c W V} (h : Rel X g key (s, f, ρ) (c, W, V)) {B₀ : Book p} {U U' x y j l} (chals)
    (go : Goes (gH g) key (half key) C C'.1 N B₀ U x y s.desk.book U') (k : ∀ j y, s.desk.book.mark j y ≠ none ↔ B₀.mark j y ≠ none)
    (e : sends s.desk.book x y = some (j, l)) : (∃ z, s.desk.book.mark j z ≠ none) ∧ Reads g V (s.mine j) j (W.setting chals) 0 l := by
  cases x with
  | list j' l' =>
    cases y with
    | none => cases e
    | some y =>
      cases e
      have hz : s.desk.book.mark j (.coin l'.coin) ≠ none := by
        refine (k _ _).2 ?_
        generalize s.desk.book = B at go
        cases go with
        | list u | complete u => simp [u.2.2.2.1]
      exact ⟨⟨_, hz⟩, held_matches h hz⟩
  | step j' n toss more =>
    cases y with
    | none => cases e
    | some y =>
      obtain ⟨o, ho, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      obtain ⟨a₁, a₂, -, a₄, a₅, a₆⟩ := h.desks.lists j n o ho
      subst a₁
      exact ⟨⟨_, a₂⟩, held_matches h a₂, by omega, fun i hi => item_held h ho (a₆ ▸ hi)⟩
  | _ => cases e

theorem agree_late (x) : Agree N X g key (.late x) := by
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ h
  have hb := h.desks.book; have hc := h.desks.committed
  dsimp only at hb hc
  rw [late_left _ _ trivial]
  by_cases lt : Frame.Late x
  swap
  · have e : Copy.move X (.late x) c = pure ((x.refuse, none), c) := if_neg lt
    simp only [turnBy, Over.right, e, serveWire, serve_pure, map_pure, fixed_pure]
    rw [if_neg fun e => lt e.1, lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, h⟩
  rw [right_relay (x := .late x) (r := (c, W, V)) (y := .call x fun _ => {}) id (if_pos lt)]
  have ad : W.Admits x ↔ s.desk.Admits x := by cases x <;> simp only [Desk.Admits, hc]
  simp only [turnBy, moveBy]
  by_cases w : s.desk.Admits x
  swap
  · rw [if_neg fun e => w e.2, if_neg (ad.not.2 w), lawWith_pure, fixed_pure, PMF.pure_map, PMF.pure_map]; exact .pure ⟨rfl, h⟩
  have af : After x := .inl lt
  have eR : lawWith (Ends.beside (gH g) (half key)) (Book.step C C'.1 N x W.book) V =
      (lawWith (Ends.beside (gH g) (half key)) (Book.step C C'.1 N x s.desk.book) { shifts := s.shifts }).map
        fun r => ((r.1.1, remade W.book.made r.1.2), { V with shifts := r.2.shifts }) := by
    rw [show W.book = remade W.book.made s.desk.book from hb, step_made _ _ _ af s.desk.book, lawWith_map,
      lite_law _ _ (lite_step _ _ _ af _) { shifts := s.shifts } V h.desks.shifts, PMF.map_comp]; rfl
  rw [if_pos ⟨lt, w⟩, if_pos (ad.2 w), lawWith_seq, beside_left, fixed_bind, beside_right, eR,
    PMF.bind_map, PMF.bind_map, PMF.map_bind, PMF.map_bind]
  refine coupled_binds _ fun r hr => ?_
  obtain ⟨⟨y, B⟩, U⟩ := r
  have go := goes (fair_half key) h.desks.pub x _ hr
  have k := keeps_goes (keeps_first h) af (fun _ _ _ e => by subst e; exact w) go
  have n₁ : s.desk.note (fun _ => {}) B x y = ({ s.desk with book := B }, sends B x y) := note_eq lt s.desk B B.made y
  have n₂ := note_eq lt W B W.book.made y
  simp only [comp_apply, n₁, n₂]
  rcases e : sends B x y with _ | ⟨j, l⟩
  · dsimp only
    rw [lawWith_pure, fixed_pure, PMF.pure_map, PMF.pure_map]; exact .pure ⟨rfl, rel_after h k rfl⟩
  · have pk : ({ W with book := remade W.book.made B } : Desk F.R).picks l = ({ s.desk with book := B } : Desk F.R).picks l := by cases l <;> rfl
    dsimp only
    rw [lawWith_seq, beside_left, fixed_bind, beside_right, pk, lite_law _ _ (lite_picks _ l) U { V with shifts := U.shifts } rfl,
      PMF.bind_map, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    refine coupled_binds _ fun r _ => ?_
    obtain ⟨chals, U'⟩ := r
    have R := rel_after h k (rfl : U'.shifts = U'.shifts)
    obtain ⟨⟨z, hz⟩, r⟩ := reads_sends R chals go k.marks e
    obtain ⟨u, e₁, e₂⟩ := sends_eq R hz chals 0 0 l r
    simp only [comp_apply]
    dsimp only at e₁ e₂ ⊢
    rw [lawWith_map, fixed_map, e₁, e₂, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, R⟩

end Late
/-- **Commit, showings and the calls after them.** -/
theorem simLate [Draws] : SimLate := fun p F C C' X N g key ε x G h => by
  cases x with
  | commit j a => exact Late.agree_commit G j a
  | «show» j n i k => exact Late.agree_show j n i k
  | late x => exact Late.agree_late x
  | _ => exact h.elim

end MoulinTables.Two.Run
