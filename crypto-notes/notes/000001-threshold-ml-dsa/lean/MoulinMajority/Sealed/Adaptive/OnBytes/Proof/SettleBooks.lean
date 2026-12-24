import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SettleRuns
/-! # Each step of the books keeps what they know -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V} {k : Kern G} {s : St G} {b : Books D}

/-! ## Calls that change neither the world nor the shelf -/
def Idle (p : Calls G α) : Prop := ∀ s, Tr p s fun _ => Still' s
theorem Still'.refl : Still' s s := ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
theorem Still'.trans {s' s'' : St G} (h : Still' s s') (h' : Still' s' s'') : Still' s s'' := ⟨h'.1.trans h.1, h.2.1.trans h'.2.1, h'.2.2.trans h.2.2⟩
theorem Idle.ret (a : α) : Idle (G := G) (pure a) := fun _ => .ret .refl
theorem Idle.bind {p : Calls G α} {f : α → Calls G β} (h : Idle p) (h' : ∀ a, Idle (f a)) : Idle (p >>= f) :=
  fun s => (h s).bind fun a s' u => (h' a s').mono fun _ _ => u.trans
theorem Idle.map {p : Calls G α} (f : α → β) (h : Idle p) : Idle (f <$> p) := h.bind fun _ => .ret _
theorem Idle.each {n} {f : Fin n → Calls G α} (h : ∀ i, Idle (f i)) : Idle (each n f) :=
  fun s => tr_each (I := Still' s) (fun i s' u => (h i s').mono fun _ _ => u.trans) .refl
theorem Idle.mapM {A : Type} {f : A → Calls G α} (h : ∀ i, Idle (f i)) (l : List A) : Idle (l.mapM f) :=
  fun s => tr_mapM (I := Still' s) l (fun i s' u => (h i s').mono fun _ _ => u.trans) .refl
theorem Idle.via {Q : Type} {R : Q → Type} {r : (x : Q) → Calls G (R x)} (h : ∀ x, Idle (r x)) (p : Prog Q R α) : Idle (p.via r) := by
  induction p with
  | ret a => exact .ret a
  | draw q k ih => exact fun s => .draw q fun b => ih b s
  | ask x k ih => exact Idle.bind (p := r x) (h x) ih
theorem Idle.of {p : Calls G α} (h : ∀ s, Tr p s fun _ s' => s' = s) : Idle p := fun s => (h s).mono fun _ _ e => e ▸ .refl
theorem idle_cell {c : Cell G} (h : PlainCell c) : Idle (cell c) := .of fun _ => tr_cell h
theorem idle_online (x : OnlineMove G) : Idle (move (.online x)) := fun _ => tr_online _ _
theorem idle_late : Idle (lateRuns (G := G)) := fun _ => tr_late
theorem idle_mark (l i j v) : Idle (b.mark l i j v) := idle_cell (by trivial)
theorem idle_echo (i j v e) : Idle (b.echo i j v e) := idle_cell (by trivial)
theorem idle_sum (l v S i) : Idle (b.sum l v S i) := .map _ (.mapM (fun _ => idle_mark _ _ _ _) _)
theorem idle_pad (l v S i) : Idle (b.pad l v S i) := (idle_sum _ _ _ _).bind fun y => by
  cases b.pads.lookup (l, y, v, i); exacts [idle_cell (by trivial), .ret _]
theorem idle_call (x : Point G) : Idle (aid (.ask x)) := .of fun _ => tr_call _
theorem idle_runKey (rid p) : Idle (G := G) (aid (.runKey rid p)) := .of fun _ => tr_runKey _ _
theorem idle_seedsOf (i x th) : Idle (G := G) (aid (.seedsOf i x th)) := .of fun _ => tr_seedsOf _ _ _
theorem idle_key [Bad] {i j rid} (h : i ∈ G.corrupt ∨ j ∈ G.corrupt) : Idle (b.runKey i j rid) := by unfold Books.runKey; rw [if_pos h]; exact idle_runKey _ _
theorem idle_mock [Bad] (i) (x : Want G) : Idle (b.mock i x) := by
  cases x with
  | ora z => exact idle_online _
  | hash | nonce => exact idle_cell (by trivial)
  | check => simp only [Books.mock]; split_ifs; exacts [.map _ (idle_echo _ _ _ _), .ret _]
  | due => simp only [Books.mock]; split_ifs; exacts [.map _ (idle_sum _ _ _ _), .ret _]
  | expects => simp only [Books.mock]; split_ifs; exacts [.map _ (idle_mark _ _ _ _), .ret _]
  | pub x => cases x <;> simp only [Books.mock] <;> first | with_reducible exact Idle.ret _ | exact idle_cell (by trivial)
  | _ => exact .ret _
theorem idle_ask (x : Point G) : Idle (b.ask x) := by
  cases x with
  | cover l y v i => simp only [Books.ask, Vault.ask]; cases b.pads.lookup (l, y, v, i); exacts [idle_cell (by trivial), .ret _]
  | markHash => simp only [Books.ask, Vault.ask]; split_ifs <;> exact idle_cell (by trivial)
  | keyed y u =>
    simp only [Books.ask, Vault.ask]; split_ifs
    · cases u; exacts [idle_runKey _ _, idle_cell (by trivial), idle_cell (by trivial)]
    · exact idle_call _
  | draw h x =>
    simp only [Books.ask, Vault.ask]; generalize List.find? _ _ = o
    cases o; exacts [idle_call _, idle_cell (by trivial)]
  | nonce | secret =>
    simp only [Books.ask, Vault.ask]; generalize List.find? _ _ = o
    cases o
    · exact idle_call _
    · simp only [Option.elim]; split_ifs <;> exact idle_cell (by trivial)
  | seeds =>
    simp only [Books.ask, Vault.ask]; generalize List.find? _ _ = o
    cases o
    · exact idle_call _
    · simp only [Option.elim]; split_ifs; exacts [idle_seedsOf _ _ _, idle_cell (by trivial)]
  | _ => exact idle_call _

/-! ## Steps on the books -/
def kern (b : Books D) : Kern G := ⟨b.roots, b.base, b.dealt, b.failed, b.vault.fallen⟩
def Tri (m : Deed D α) (b : Books D) (s : St G) (Q : α → Books D → St G → Prop) : Prop := Tr (m.run b) s fun r => Q r.1 r.2
variable {Q : α → Books D → St G → Prop} {R : β → Books D → St G → Prop}
theorem Tri.bind {m : Deed D α} {f : α → Deed D β} (h : Tri m b s Q) (h' : ∀ a b s, Q a b s → Tri (f a) b s R) : Tri (m >>= f) b s R :=
  Tr.bind h fun r s q => h' r.1 r.2 s q
theorem Tri.mono {Q' : α → Books D → St G → Prop} {m : Deed D α} (h : Tri m b s Q) (u : ∀ a b s, Q a b s → Q' a b s) : Tri m b s Q' := Tr.mono h fun _ _ => u _ _ _
theorem Tri.lift {p : Calls G α} {f : α → Deed D β} {P : α → St G → Prop} (h : Tr p s P) (h' : ∀ a s, P a s → Tri (f a) b s R) :
    Tri ((liftM p : Deed D α) >>= f) b s R := Tri.bind (Q := fun a b' s => b' = b ∧ P a s) (Tr.bind h fun _ _ q => .ret ⟨rfl, q⟩) fun a _ s q => q.1 ▸ h' a s q.2
theorem Tri.got {f : Books D → Deed D β} (h : Tri (f b) b s R) : Tri (get >>= f) b s R := h
theorem mapM_lift {A : Type} (l : List A) (f : A → Calls G α) : (l.mapM fun a => (liftM (f a) : Deed D α)) = liftM (l.mapM f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons, ih]; simp only [liftM_bind, liftM_pure]
/-- The step leaves the world, the shelf and the named runs as they are. -/
def Quiet (k : Kern G) (m : Deed D α) : Prop := ∀ b s, kern b = k → Tri m b s fun _ b' s' => kern b' = k ∧ Still' s s'
theorem Quiet.ret (a : α) : Quiet (D := D) k (pure a) := fun _ _ e => Tr.ret ⟨e, .refl⟩
theorem Quiet.bind {m : Deed D α} {f : α → Deed D β} (h : Quiet k m) (h' : ∀ a, Quiet k (f a)) : Quiet k (m >>= f) :=
  fun b s e => (h b s e).bind fun a b s q => (h' a b s q.1).mono fun _ _ _ r => ⟨r.1, q.2.trans r.2⟩
theorem Quiet.got {f : Books D → Deed D β} (h : ∀ b, kern b = k → Quiet k (f b)) : Quiet k (get >>= f) := fun b s e => h b e b s e
theorem Quiet.lift {p : Calls G α} (h : Idle p) : Quiet (D := D) k (liftM p) := fun _ s e => Tr.bind (h s) fun _ _ q => .ret ⟨e, q⟩
theorem Quiet.set {b' : Books D} (h : kern b' = k) : Quiet k (set b' : Deed D _) := fun _ _ _ => Tr.ret ⟨h, .refl⟩
theorem Quiet.modify {f : Books D → Books D} (h : ∀ b, kern (f b) = kern b) : Quiet k (modify f : Deed D _) := fun b _ e => Tr.ret ⟨(h b).trans e, .refl⟩
theorem quiet_tagged (i v e y) : Quiet k (tagged (D := D) i v e y) := .got fun b h => by
  dsimp only; split_ifs
  exacts [(Quiet.lift (.each fun _ => idle_echo _ _ _ _)).bind fun _ => (Quiet.set (by exact h)).bind fun _ => .ret _, (Quiet.ret _).bind fun _ => (Quiet.set (by exact h)).bind fun _ => .ret _]
theorem quiet_marking [Bad] (i l v S last x) : Quiet k (marking (D := D) i l v S last x) := by
  unfold marking
  simp -zeta only [mapM_lift]
  refine .got fun b h => (Quiet.lift (.mapM (fun _ => idle_mark _ _ _ _) _)).bind fun give => ?_
  extract_lets -underBinder +onlyGivenNames jp
  have rest (u) : Quiet k (jp u) := .got fun b _ => by
    dsimp only; split_ifs
    · refine (Quiet.lift (.mapM (fun j => ?_) _)).bind fun _ => .ret _
      split_ifs; exacts [idle_cell (by trivial), (idle_mark _ _ _ _).bind fun _ => idle_cell (by trivial)]
    · exact (Quiet.ret _).bind fun _ => .ret _
  clear_value jp
  split_ifs
  exacts [rest _, (Quiet.set (by exact h)).bind rest]
theorem quiet_opening (l v S j m) : Quiet k (opening (D := D) l v S j m) :=
  .got fun _ h => (Quiet.lift (idle_sum _ _ _ _)).bind fun _ => (Quiet.lift (idle_cell (by trivial))).bind fun _ => .set (by exact h)
variable [Bad]
def Keeps (m : Deed D α) : Prop := ∀ b s, Inv (kern b) s → Tri m b s fun _ b' s' => Inv (kern b') s'
theorem Quiet.keeps {m : Deed D α} (h : ∀ k, Quiet k m) : Keeps m := fun b s i => (h _ b s rfl).mono fun _ _ _ q => q.1 ▸ i.still q.2
theorem Keeps.ret (a : α) : Keeps (D := D) (pure a) := fun _ _ h => Tr.ret h
theorem Keeps.bind {m : Deed D α} {f : α → Deed D β} (h : Keeps m) (h' : ∀ a, Keeps (f a)) : Keeps (m >>= f) := fun b s e => (h b s e).bind h'
theorem Keeps.map {m : Deed D α} (f : α → β) (h : Keeps m) : Keeps (f <$> m) := fun b s e => Tr.map _ (h b s e)
theorem Keeps.got {f : Books D → Deed D β} (h : ∀ b, Keeps (f b)) : Keeps (get >>= f) := fun b s e => h b b s e
theorem Keeps.idle {p : Calls G α} (h : Idle p) : Keeps (D := D) (liftM p) := Quiet.keeps fun _ => .lift h
theorem Keeps.modify {f : Books D → Books D} (h : ∀ b, kern (f b) = kern b) : Keeps (modify f : Deed D _) := Quiet.keeps fun _ => .modify h
theorem Keeps.forIn {A : Type} {f : A → PUnit → Deed D (ForInStep PUnit)} (h : ∀ a u, Keeps (f a u)) (l : List A) (u) : Keeps (forIn l u f) := by
  induction l generalizing u with
  | nil => exact .ret _
  | cons a l ih => rw [List.forIn_cons]; exact (h a u).bind fun | .done _ => .ret _ | .yield _ => ih _
theorem tr_bound {A : Type} (h : Inv k s) (x : A → Sown G) (c : A → Fin 64) (l : List A) : Tr (l.mapM fun a => aid (.bindSeed (x a) (c a))) s fun _ => Inv k :=
  tr_mapM l (fun _ _ i => (tr_bindSeed _ _).mono fun _ _ q => i.grown q.1) h
theorem named_none {A : Type} {n} (f : Fin n → Calls G (Option A)) {bad : Fin n → Prop} (h : ∀ j, bad j ∧ Idle (f j) ∨ f j = pure none) :
    Tr (each n f) s fun y s' => Still' s s' ∧ ∀ j, ¬ bad j → y j = none := by
  induction n generalizing s with
  | zero => exact .ret ⟨.refl, nofun⟩
  | succ n ih =>
    have : Tr (f 0) s fun y s' => Still' s s' ∧ (¬ bad 0 → y = none) :=
      (h 0).elim (fun u => (u.2 s).mono fun _ _ q => ⟨q, fun v => (v u.1).elim⟩) fun u => u ▸ .ret ⟨.refl, fun _ => rfl⟩
    exact this.bind fun _ _ u => (ih _ fun j => h j.succ).bind fun _ _ v => .ret ⟨u.1.trans v.1, Fin.cases u.2 v.2⟩
theorem keeps_dealing (i a) : Keeps (dealing (D := D) i a) := by
  unfold dealing
  simp -zeta only [mapM_lift]
  intro b s h
  refine Tri.got ?_
  extract_lets -underBinder +onlyGivenNames jp
  have next (u b s) (h : Inv (kern b) s) (r : (b.roots.lookup a.rid).isSome) : Tri (jp u) b s fun _ b' s' => Inv (kern b') s' := by
    refine Tri.got ?_
    obtain ⟨⟨t, root⟩, e⟩ := Option.isSome_iff_exists.1 r
    rw [e, Option.getD_some]
    dsimp -zeta only
    extract_lets -underBinder +onlyGivenNames jp'
    have last (u) : Keeps (jp' u) := .got fun _ b s h => Tri.lift (tr_bound h (fun _ => _) id _) fun _ s h =>
      ((Keeps.idle (.mapM (fun j => by
        split_ifs with c; exacts [(idle_key (.inr c)).bind fun _ => idle_call _, .of fun _ => tr_bindKey _ _]) _)).bind fun _ => .ret _) b s h
    clear_value jp'
    split
    · rename_i no n e'
      refine Tri.lift (P := fun y s' => Still' s s' ∧ ∀ j ∉ G.corrupt, y j = none) (named_none _ fun j => ?_) fun named s' q =>
        Tri.lift (tr_deal (h.still q.1) e e' n q.2 _ decide_eq_true_iff rfl) fun y s' h => last PUnit.unit _ s' h
      split_ifs with c
      · exact .inl ⟨c, (idle_key (.inr c)).bind fun _ => (idle_call _).bind fun _ => (idle_call _).bind fun _ => .ret _⟩
      · exact .inr rfl
    · exact last PUnit.unit b s h
  clear_value jp
  split_ifs with c
  · refine Tri.lift (tr_list _ _) fun _ s₁ ⟨l₁, e, li, up⟩ => Tri.lift (tr_starts a.t _) fun l s' q => next PUnit.unit _ s'
      (Inv.rooted (k := kern b) (rid := a.rid) (s := s₁) ?_ (Option.isNone_iff_eq_none.1 c) (by rw [e]; exact li) q) (by simp)
    subst e; exact h.wider { Wider.refl (s := s) with list := up } fun _ _ => .inl
  · exact next PUnit.unit b s h (by simpa [Option.isSome_iff_ne_none] using c)
theorem tri_message (j x) (h : Inv (kern b) s) : Tri (message (D := D) j x) b s fun r b' s' => Inv (kern b') s' ∧ Can (kern b') s' j x.1.rid r.1 r.2 := Tri.got <| by
  dsimp only
  split
  · rename_i keys _ _ e
    have f : ((kern b).failed.lookup (x.1.rid, j)).isSome := by simp [kern, e]
    refine Tri.lift (P := fun _ => Inv (kern b)) ?_ fun _ _ h => Tr.ret ⟨h, f⟩
    split_ifs
    swap; · exact .ret h
    refine .map _ (tr_each (fun c s h => ?_) h)
    obtain ⟨-, ⟨p, m, ov⟩, st⟩ := h.failed _ _ f
    refine .map _ ((tr_dither fun m => st c _ _ m rfl rfl).mono fun _ _ e => ?_)
    subst e
    exact h.wider { Wider.refl (s := s) with } fun _ _ m => m.elim (fun e => by cases e; exact .inr (.inr ⟨p, ‹_›, .inr ov⟩)) .inl
  · rename_i p nf e
    split
    · exact Tr.map _ (Tr.bind (idle_online _ s) fun _ _ q => .ret ⟨h.still q, trivial⟩)
    refine Tri.lift (tr_bindSeed _ _) fun _ s₁ q => Tri.lift (P := fun y s' => ∀ load (c : Bool), (c ↔ ∃ m, y.2.1 = .sent m) →
      let k' := { kern b with base := ((x.1.rid, j), { p with
        load := load, drawn := if c then some (p.drawn.getD (x.1.sown j, (x.1.past.getLastD {}).sid)) else p.drawn }) :: b.base }
      Inv k' s' ∧ Can k' s' j x.1.rid (bodyOf y.2.1) (some (some (p.drawn.getD (x.1.sown j, (x.1.past.getLastD {}).sid))))) ?_ fun ⟨n, y, n'⟩ s' q => Tr.ret (q _ _ (by cases y <;> simp))
    refine (idle_late s₁).bind fun _ s₂ u => (tr_feed (x := x.1.sown j) ((h.grown q.1).still u) e rfl nf (u.2.1.1 ▸ q.2)).bind fun y s₃ v =>
      (idle_late s₃).bind fun _ s₄ w => .ret fun load c hc => ⟨(v load c hc).1.still w, ?_⟩
    unfold Can; rw [w.2.1.1, w.2.2]; exact (v load c hc).2
  · exact Tr.ret ⟨h, trivial⟩
theorem keeps_plain (j x) : Keeps (plain (D := D) j x) := fun b s h => (tri_message j x h).bind fun ⟨y, o⟩ b s q =>
  (quiet_tagged _ _ _ _ b s rfl).bind fun _ b' s' u => Tri.lift (tr_seeds (y := y) (o := o) (q.1.still u.2) (by
    rcases o with _ | _ | o
    exacts [trivial, q.2, by unfold Can; rw [u.2.2.1.1, u.2.2.2]; exact q.2])) fun _ _ h => Tr.ret (show Inv (kern b') _ from u.1 ▸ h)
theorem keeps_sealing (i x) : Keeps (sealing (D := D) i x) := by
  unfold sealing
  refine .got fun _ => (Quiet.keeps fun _ => quiet_marking _ _ _ _ _ _).bind fun ⟨_, _⟩ => ?_
  dsimp -zeta only
  extract_lets -underBinder +onlyGivenNames jp
  have rest (u) : Keeps (jp u) := .got fun _ => .ret _
  clear_value jp
  split_ifs
  · exact rest _
  refine .got fun b => ?_
  extract_lets -underBinder +onlyGivenNames jp'
  have rest' (u) : Keeps (jp' u) := (Keeps.modify (by exact fun _ => rfl)).bind rest
  clear_value jp'
  split_ifs
  · exact (Keeps.forIn (fun _ _ => (keeps_plain _ _).bind fun _ => (Quiet.keeps fun _ => quiet_opening _ _ _ _ _).bind fun _ => .ret _) _ _).bind fun _ =>
      (keeps_plain _ _).bind fun _ => .got fun _ => (Keeps.idle (idle_pad _ _ _ _)).bind fun _ => (Keeps.ret _).bind rest'
  · exact (Keeps.map _ (.idle (idle_cell (by trivial)))).bind rest'
theorem keeps_shownBy (j a) : Keeps (shownBy (D := D) j a) := fun b s h => Tri.got <| by
  simp only [mapM_lift]
  refine Tri.lift (tr_mapM (I := Inv (kern b)) _ (fun c s h => ?_) h) fun _ s h => Tri.lift (tr_mapM (I := Inv (kern b)) _ (fun i s h => ?_) h) fun _ _ h => Tr.ret h
  · split_ifs with f
    swap; · exact .ret h
    obtain ⟨-, ⟨p, m, ov⟩, st⟩ := h.failed _ _ f
    exact (tr_show h ⟨p, m, .inr ov⟩ (st c)).mono fun _ _ q => q.1
  · by_cases c : j ∈ G.corrupt ∨ i ∈ G.corrupt
    · exact (idle_key c s).mono fun _ _ => h.still
    unfold Books.runKey
    rw [if_neg c]
    split_ifs with f
    swap; · exact .ret h
    have n : i ∉ s.z.falls := fun m => c (.inr ((h.now i).2 m))
    refine (tr_showKey fun x y e => ?_).mono fun _ _ ⟨l, e⟩ => ?_
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := pair_cases e
      exacts [((h.failed _ _ f).1 _ n).1, ((h.failed _ _ f).1 _ n).2]
    · subst e; exact h.wider { Wider.refl (s := s) with } fun _ _ => .inl
theorem keeps_ending (rid j) : Keeps (ending (D := D) rid j) := fun b s h => Tri.got <| by
  split
  swap; · exact Tr.ret h
  rename_i p e
  refine Tri.lift (tr_abort h e) fun y s₁ ⟨h₁, ov, sh⟩ => ?_
  split
  swap; · exact Tr.ret h₁
  have sh := sh _ _ rfl
  refine Tri.lift (tr_sets sh h₁.now) fun _ s₂ ⟨f, st⟩ => Tri.lift (P := fun _ s₃ => Filled s₂ s₃ ∧ ∀ x ∈ p.drawn, p.rounds → ∀ c, (s₃.u.dithers.lookup (x.1, x.2, c)).isSome)
    ?_ fun _ s₃ ⟨f', dt⟩ => Tr.ret ?_
  · rcases z : p.drawn with _ | x
    · exact .ret ⟨⟨[], [], rfl⟩, nofun⟩
    by_cases r : p.rounds
    swap; · simp only [Option.filter_some, r]; exact .ret ⟨⟨[], [], rfl⟩, fun _ _ u => by cases u⟩
    simp only [Option.filter_some, r, if_true, Option.elim]
    refine (tr_dithers ?_).mono fun _ _ q => ⟨q.1, fun _ m _ => by cases m; exact q.2⟩
    obtain ⟨_, _, rfl⟩ := f; exact sh.2 x z r
  have g := f.trans f'
  refine (h₁.wider g.wider fun _ _ m => .inl ?_).fail e ?_ (fun i n => let m := st i fun c => n (g.wider.falls ▸ (h₁.now i).1 c)
    ⟨f'.wider.streams _ m.1, f'.wider.streams _ m.2⟩) dt
  all_goals obtain ⟨_, _, rfl⟩ := g; assumption
theorem keeps_stopping (i a) : Keeps (stopping (D := D) i a) := by
  unfold stopping
  simp -zeta only [mapM_lift]
  refine .got fun _ => (Quiet.keeps fun _ => quiet_marking _ _ _ _ _ _).bind fun ⟨_, _⟩ => .got fun b => ?_
  by_cases w : b.Whole .failed a.rid a.t.parties
  · rw [if_pos w]
    extract_lets -underBinder +onlyGivenNames jp
    have rest (u) : Keeps (jp u) := (keeps_shownBy _ _).bind fun _ => .got fun _ => (Keeps.idle (idle_pad _ _ _ _)).bind fun _ => .ret _
    clear_value jp
    split_ifs
    · exact rest _
    · exact (Keeps.forIn (fun _ _ => (keeps_ending _ _).bind fun _ => .ret _) _ _).bind fun _ =>
        (Keeps.forIn (fun _ _ => (keeps_shownBy _ _).bind fun _ => (Quiet.keeps fun _ => quiet_opening _ _ _ _ _).bind fun _ => .ret _) _ _).bind rest
  · rw [if_neg w]
    dsimp only
    refine Keeps.bind (.idle (.mapM (fun c => ?_) _)) fun _ => Keeps.bind (.idle (idle_cell (by trivial))) fun _ => .ret _
    exact .of fun _ => tr_addSeeds _ _ c
theorem keeps_beginning (a v r) : Keeps (beginning (D := D) a v r) := by
  unfold beginning
  refine (Keeps.forIn (fun j _ b s h => Tri.got ?_) _ _).bind fun _ => .ret _
  split
  swap; · exact Tr.ret h
  rename_i p e
  split
  swap; · exact Tr.ret h
  rename_i c _
  extract_lets -underBinder +onlyGivenNames jp
  have rest (u) : Keeps (jp u) :=
    (Keeps.idle (idle_late.bind fun _ => (idle_online _).bind fun _ => .ret _)).bind fun _ => (Keeps.modify (by exact fun _ => rfl)).bind fun _ => .ret _
  clear_value jp
  split_ifs
  · exact rest _ b s h
  refine Tri.lift (idle_online _ s) fun _ s' u => rest PUnit.unit _ s' ?_
  obtain ⟨t, root, x, x'⟩ := h.based _ _ _ e
  obtain ⟨-, -, -, -, -, y, my, -⟩ := h.root _ _ _ _ _ x x'
  exact h.rebase e rfl rfl rfl u.2.1 u.2.2 (by rw [u.1]) (by rw [u.1, set_same my]) fun _ m => .inl (by cases my.symm.trans m; rfl)
theorem keeps_speaking (i a n x) : Keeps (speaking (D := D) i a n x) := by
  unfold speaking
  split
  swap; · exact .ret _
  refine .got fun b => ?_
  extract_lets -underBinder +onlyGivenNames jp
  have rest (u) : Keeps (jp u) := .got fun b => by
    refine Keeps.bind ?_ fun _ => (Quiet.keeps fun _ => quiet_tagged _ _ _ _).bind fun _ => .ret _
    generalize List.lookup _ b.said = o
    cases o
    exacts [.idle (.map _ (idle_online _)), .ret _]
  clear_value jp
  split_ifs
  exacts [(keeps_beginning _ _ _).bind rest, rest _]
theorem keeps_truly (i a a' x w) : Keeps (truly (D := D) i a a' x w) := by
  unfold truly; split
  exacts [(keeps_dealing _ _).bind fun _ => (Keeps.modify (by exact fun _ => rfl)).bind fun _ => .ret _, .got fun _ => keeps_sealing _ _, keeps_stopping _ _,
    .map _ (Quiet.keeps fun _ => quiet_tagged _ _ _ _), keeps_speaking _ _ _ _, .ret _]
theorem keeps_giving (i x) : Keeps (giving (D := D) i x) := fun b s h => Tri.got <|
  Tri.lift (Idle.via (idle_mock i) _ s) fun ⟨y, d⟩ s' u => by
    refine Tri.bind (Q := fun _ b' s' => Inv (kern b') s') (Tr.ret (h.still u)) fun _ => show Keeps _ from ?_
    split
    · split; exacts [.map _ (keeps_truly _ _ _ _ _), .ret _]
    · exact .ret _
theorem keeps_stepping (i x) : Keeps (stepping (D := D) i x) := by
  unfold stepping
  split
  · exact .got fun b => (Keeps.idle (Idle.via (idle_mock i) _)).bind fun _ => (keeps_giving _ _).bind fun _ => .got fun _ => .ret _
  · exact keeps_giving _ _
end MoulinMajority.Adaptive.Sealed.OnBytes.Settle
