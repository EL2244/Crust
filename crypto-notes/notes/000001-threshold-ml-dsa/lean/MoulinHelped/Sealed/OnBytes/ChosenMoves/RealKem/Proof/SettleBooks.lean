import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SettleAll
/-! # Each step of the books keeps what they know -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Settle.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open MoulinHelped.Sealed.OnBytes.Settle (Shows shows_party modeX tabling Draws owned rest Exit reply_cases Settled settled)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {D : Wire G} {k : Kern G} {s : St G} {b : Books D}

/-! ## Calls that change neither the world nor the shelf -/
def Idle (p : Deeds G α) : Prop := ∀ s, Tr p s fun _ => Still' s
theorem Idle.ret (a : α) : Idle (G := G) (pure a) := fun _ => .ret .refl
theorem Idle.bind {p : Deeds G α} {f : α → Deeds G β} (h : Idle p) (h' : ∀ a, Idle (f a)) : Idle (p >>= f) :=
  fun s => (h s).bind fun a s' u => (h' a s').mono fun _ _ => u.trans
theorem Idle.map {p : Deeds G α} (f : α → β) (h : Idle p) : Idle (f <$> p) := h.bind fun _ => .ret _
theorem Idle.each {n} {f : Fin n → Deeds G α} (h : ∀ i, Idle (f i)) : Idle (each n f) :=
  fun s => tr_each (I := Still' s) (fun i s' u => (h i s').mono fun _ _ => u.trans) .refl
theorem Idle.mapM {A : Type} {f : A → Deeds G α} (h : ∀ i, Idle (f i)) (l : List A) : Idle (l.mapM f) :=
  fun s => tr_mapM (I := Still' s) l (fun i s' u => (h i s').mono fun _ _ => u.trans) .refl
theorem Idle.via {Q : Type} {R : Q → Type} {r : (x : Q) → Deeds G (R x)} (h : ∀ x, Idle (r x)) (p : Prog Q R α) : Idle (p.via r) := by
  induction p with
  | ret a => exact .ret a
  | draw q k ih => exact fun s => .draw q fun b => ih b s
  | ask x k ih => exact Idle.bind (p := r x) (h x) ih
theorem Idle.of {p : Deeds G α} (h : ∀ s, Tr p s fun _ s' => s' = s) : Idle p := fun s => (h s).mono fun _ _ e => e ▸ .refl
theorem idle_cell {c : Cell G} (h : PlainCell c) : Idle (cell c) := .of fun _ => tr_cell h
theorem idle_extra {c : Extra G} (h : PlainExtra c) : Idle (extra c) := .of fun _ => tr_extra h
theorem idle_call (x : Spot G) : Idle (aid (.ask x)) := .of fun _ => tr_call _
theorem idle_next (c r h) : Idle (G := G) (deed (.next c r h)) := fun _ => tr_next _ _ _
theorem idle_pair (i j h) : Idle (b.key i j h) := by
  cases h; exacts [.ret _, (idle_extra (by trivial)).bind fun _ => (idle_extra (by trivial)).bind fun _ => .ret _]
theorem idle_mark (i κ l j o v) : Idle (b.mark i κ l j o v) := by
  unfold Books.mark; dsimp only
  by_cases c : j ∈ G.corrupt
  exacts [by rw [if_pos c]; exact (idle_pair _ _ _).bind fun _ => idle_cell (by trivial), by rw [if_neg c]; exact idle_extra (by trivial)]
theorem idle_echo (i κ j o v e) : Idle (b.echo i κ j o v e) := by
  unfold Books.echo; dsimp only
  by_cases c : j ∈ G.corrupt
  exacts [by rw [if_pos c]; exact (idle_pair _ _ _).bind fun _ => idle_cell (by trivial), by rw [if_neg c]; exact idle_extra (by trivial)]
theorem idle_sum (i κ l v S) : Idle (b.sum i κ l v S) := .map _ (.mapM (fun _ => idle_mark _ _ _ _ _ _) _)
theorem idle_pad (l v S i κ) : Idle (b.pad l v S i κ) := (idle_sum _ _ _ _ _).bind fun y => by
  cases b.pads.lookup (l, y, v, i); exacts [idle_cell (by trivial), .ret _]
theorem idle_key {i κ j rid} (h : j ∈ G.corrupt) : Idle (b.runKey i κ j rid) := by
  unfold Books.runKey; rw [if_pos h]; exact (idle_pair _ _ _).bind fun _ => idle_cell (by trivial)
theorem idle_truth (i j t n h) : Idle (b.truth i j t n h) := by
  unfold Books.truth; split_ifs
  swap; · exact .ret _
  split; exacts [.map _ (idle_extra (by trivial)), .ret _]
theorem idle_known (i κ v S) : Idle (b.known i κ v S) :=
  .map _ (.mapM (fun _ => .map _ (by split_ifs; exacts [(idle_pair _ _ _).bind fun _ => idle_cell (by trivial), .ret _])) _)
theorem idle_owed (j a) : Idle (b.owed j a) := by
  unfold Books.owed; cases pool a.proc.memory
  exacts [.ret _, (idle_cell (by trivial)).bind fun _ => (idle_known _ _ _ _).bind fun _ => .ret _]
theorem idle_mock (i t n) (x : Wish G) : Idle (b.mock i t n x) := by
  cases x with
  | old κ x =>
    cases x with
    | ora z => simp only [Books.mock]; exact fun _ => tr_ora _
    | hash | nonce => simp only [Books.mock]; exact idle_cell (by trivial)
    | check => simp only [Books.mock]; split_ifs; exacts [.map _ (idle_echo _ _ _ _ _ _), .ret _]
    | due => simp only [Books.mock]; split_ifs; exacts [.map _ (idle_sum _ _ _ _ _), .ret _]
    | expects => simp only [Books.mock]; split_ifs; exacts [.map _ (idle_mark _ _ _ _ _ _), .ret _]
    | pub x =>
      cases x with
      | streams | bindKey | bindSeed | dither => simp only [Books.mock]; exact .ret _
      | _ => simp only [Books.mock]; exact .map _ (idle_cell (c := .base _) trivial)
    | seeds | runKey | tag | close | deposit | padded => simp only [Books.mock]; exact .ret _
    | verdict => simp only [Books.mock]; split; exacts [.ret _, fun _ => tr_test _ _, .ret _]
  | cts => simp only [Books.mock]; exact idle_cell (by trivial)
  | send | context | cohort => simp only [Books.mock]; exact idle_extra (by trivial)
  | wide => simp only [Books.mock]; exact .ret _
  | flow j h rid out R =>
    simp only [Books.mock]
    by_cases c : j ∈ G.corrupt
    · rw [if_pos c]; exact (idle_key c).bind fun _ => (idle_call _).bind fun _ => (idle_pair _ _ _).bind fun _ => (idle_cell (by trivial)).bind fun _ => .ret _
    · rw [if_neg c]; exact (idle_truth _ _ _ _ _).bind fun y => by cases y; exacts [idle_extra (by trivial), .ret _]
theorem idle_more (x : More G) : Idle (b.more x) := by
  cases x with
  | half => simp only [Books.more]; split_ifs <;> exact idle_extra (by trivial)
  | _ => exact idle_extra (by trivial)
theorem idle_ask (x : Spot G) : Idle (b.ask x) := by
  cases x with
  | cover l y v i => simp only [Books.ask]; cases (b.who v i).bind fun i => b.pads.lookup (l, y, v, i); exacts [idle_cell (by trivial), .ret _]
  | markHash => simp only [Books.ask]; split; exacts [by split_ifs <;> exact idle_cell (by trivial), idle_cell (by trivial)]
  | _ => exact .of fun _ => tr_call _

/-! ## Steps on the books -/
def kern (b : Books D) : Kern G := ⟨b.roots, b.base, b.dealt, b.failed⟩
def Tri (m : Act D α) (b : Books D) (s : St G) (Q : α → Books D → St G → Prop) : Prop := Tr (m.run b) s fun r => Q r.1 r.2
variable {Q : α → Books D → St G → Prop} {R : β → Books D → St G → Prop}
theorem Tri.bind {m : Act D α} {f : α → Act D β} (h : Tri m b s Q) (h' : ∀ a b s, Q a b s → Tri (f a) b s R) : Tri (m >>= f) b s R :=
  Tr.bind h fun r s q => h' r.1 r.2 s q
theorem Tri.mono {Q' : α → Books D → St G → Prop} {m : Act D α} (h : Tri m b s Q) (u : ∀ a b s, Q a b s → Q' a b s) : Tri m b s Q' := Tr.mono h fun _ _ => u _ _ _
theorem Tri.lift {p : Deeds G α} {f : α → Act D β} {P : α → St G → Prop} (h : Tr p s P) (h' : ∀ a s, P a s → Tri (f a) b s R) :
    Tri ((liftM p : Act D α) >>= f) b s R := Tri.bind (Q := fun a b' s => b' = b ∧ P a s) (Tr.bind h fun _ _ q => .ret ⟨rfl, q⟩) fun a _ s q => q.1 ▸ h' a s q.2
theorem Tri.got {f : Books D → Act D β} (h : Tri (f b) b s R) : Tri (get >>= f) b s R := h
theorem Tri.ite {c : Prop} [Decidable c] {m m' : Act D α} (h : Tri m b s Q) (h' : Tri m' b s Q) : Tri (if c then m else m') b s Q := by split_ifs <;> assumption
theorem mapM_lift {A : Type} (l : List A) (f : A → Deeds G α) : (l.mapM fun a => (liftM (f a) : Act D α)) = liftM (l.mapM f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons, ih]; simp only [liftM_bind, liftM_pure]
/-- The step leaves the world, the shelf and the named runs as they are. -/
def Quiet (k : Kern G) (m : Act D α) : Prop := ∀ b s, kern b = k → Tri m b s fun _ b' s' => kern b' = k ∧ Still' s s'
theorem Quiet.ret (a : α) : Quiet (D := D) k (pure a) := fun _ _ e => Tr.ret ⟨e, .refl⟩
theorem Quiet.bind {m : Act D α} {f : α → Act D β} (h : Quiet k m) (h' : ∀ a, Quiet k (f a)) : Quiet k (m >>= f) :=
  fun b s e => (h b s e).bind fun a b s q => (h' a b s q.1).mono fun _ _ _ r => ⟨r.1, q.2.trans r.2⟩
theorem Quiet.got {f : Books D → Act D β} (h : ∀ b, kern b = k → Quiet k (f b)) : Quiet k (get >>= f) := fun b s e => h b e b s e
theorem Quiet.lift {p : Deeds G α} (h : Idle p) : Quiet (D := D) k (liftM p) := fun _ s e => Tr.bind (h s) fun _ _ q => .ret ⟨e, q⟩
theorem Quiet.set {b' : Books D} (h : kern b' = k) : Quiet k (set b' : Act D _) := fun _ _ _ => Tr.ret ⟨h, .refl⟩
theorem Quiet.modify {f : Books D → Books D} (h : ∀ b, kern (f b) = kern b) : Quiet k (modify f : Act D _) := fun b _ e => Tr.ret ⟨(h b).trans e, .refl⟩
theorem quiet_tagged (i κ v e y) : Quiet k (tagged (W := D) i κ v e y) := .got fun b h => by
  dsimp only; split_ifs
  exacts [(Quiet.lift (.each fun _ => idle_echo _ _ _ _ _ _)).bind fun _ => (Quiet.set (by exact h)).bind fun _ => .ret _, (Quiet.ret _).bind fun _ => (Quiet.set (by exact h)).bind fun _ => .ret _]
theorem quiet_marking (i l v S last x) : Quiet k (marking (W := D) i l v S last x) := by
  unfold marking
  simp -zeta only [mapM_lift]
  refine .got fun b h => (Quiet.lift (.mapM (fun _ => idle_mark _ _ _ _ _ _) _)).bind fun give => ?_
  extract_lets -underBinder +onlyGivenNames jp
  have rest (u) : Quiet k (jp u) := .got fun b _ => by
    dsimp only; split_ifs
    · refine (Quiet.lift (.mapM (fun j => ?_) _)).bind fun _ => .ret _
      split_ifs; exacts [idle_cell (by trivial), (idle_mark _ _ _ _ _ _).bind fun _ => idle_cell (by trivial)]
    · exact (Quiet.ret _).bind fun _ => .ret _
  clear_value jp
  split_ifs
  exacts [rest _, (Quiet.set (by exact h)).bind rest]
theorem quiet_opening (l v S j κ m) : Quiet k (opening (W := D) l v S j κ m) :=
  .got fun _ h => (Quiet.lift (idle_sum _ _ _ _ _)).bind fun _ => (Quiet.lift (idle_cell (by trivial))).bind fun _ => .set (by exact h)
def Keeps (m : Act D α) : Prop := ∀ b s, All (kern b) s → Tri m b s fun _ b' s' => All (kern b') s'
theorem Quiet.keeps {m : Act D α} (h : ∀ k, Quiet k m) : Keeps m := fun b s i => (h _ b s rfl).mono fun _ _ _ q => q.1 ▸ i.still q.2
theorem Keeps.ret (a : α) : Keeps (D := D) (pure a) := fun _ _ h => Tr.ret h
theorem Keeps.bind {m : Act D α} {f : α → Act D β} (h : Keeps m) (h' : ∀ a, Keeps (f a)) : Keeps (m >>= f) := fun b s e => (h b s e).bind h'
theorem Keeps.map {m : Act D α} (f : α → β) (h : Keeps m) : Keeps (f <$> m) := fun b s e => Tr.map _ (h b s e)
theorem Keeps.got {f : Books D → Act D β} (h : ∀ b, Keeps (f b)) : Keeps (get >>= f) := fun b s e => h b b s e
theorem Keeps.idle {p : Deeds G α} (h : Idle p) : Keeps (D := D) (liftM p) := Quiet.keeps fun _ => .lift h
theorem Keeps.modify {f : Books D → Books D} (h : ∀ b, kern (f b) = kern b) : Keeps (modify f : Act D _) := Quiet.keeps fun _ => .modify h
theorem Keeps.forIn {A : Type} {f : A → PUnit → Act D (ForInStep PUnit)} (h : ∀ a u, Keeps (f a u)) (l : List A) (u) : Keeps (forIn l u f) := by
  induction l generalizing u with
  | nil => exact .ret _
  | cons a l ih => rw [List.forIn_cons]; exact (h a u).bind fun | .done _ => .ret _ | .yield _ => ih _
theorem tr_bound {A : Type} (h : All k s) (x : A → Sown G) (c : A → Fin 64) (l : List A) : Tr (l.mapM fun a => aid (.bindSeed (x a) (c a))) s fun _ => All k :=
  tr_mapM l (fun _ _ i => (tr_bindSeed _ _).mono fun _ _ q => i.grown q.1) h
theorem named_none {A : Type} {n} (f : Fin n → Deeds G (Option A)) {bad : Fin n → Prop} (h : ∀ j, bad j ∧ Idle (f j) ∨ f j = pure none) :
    Tr (each n f) s fun y s' => Still' s s' ∧ ∀ j, ¬ bad j → y j = none := by
  induction n generalizing s with
  | zero => exact .ret ⟨.refl, nofun⟩
  | succ n ih =>
    have : Tr (f 0) s fun y s' => Still' s s' ∧ (¬ bad 0 → y = none) :=
      (h 0).elim (fun u => (u.2 s).mono fun _ _ q => ⟨q, fun v => (v u.1).elim⟩) fun u => u ▸ .ret ⟨.refl, fun _ => rfl⟩
    exact this.bind fun _ _ u => (ih _ fun j => h j.succ).bind fun _ _ v => .ret ⟨u.1.trans v.1, Fin.cases u.2 v.2⟩
theorem keeps_starting (a) : Keeps (starting (W := D) a) := fun b s h => Tri.got <| by
  simp only [mapM_lift]
  split_ifs with c
  swap; · exact Tr.ret h
  exact Tri.lift (tr_starts a.t _) fun l s' q => tr_ghost _ (Tr.ret (h.rooted (Option.isNone_iff_eq_none.1 c) q.1 q.2))
theorem keeps_first (i a) {named} (nm : ∀ j ∉ G.corrupt, named j = none) : Keeps (firstReply (W := D) i a named) := fun b s h => Tri.got <| by
  split
  swap; · exact Tr.ret h
  rename_i t root e
  split
  swap; · exact Tr.ret h
  rename_i no z
  exact Tri.lift (tr_deal h e (congrArg Prod.snd z) (congrArg Prod.fst z) nm rfl) fun ⟨_, _⟩ _ h => Tr.ret h
theorem keeps_dealing (i a) : Keeps (dealing (W := D) i a) := by
  unfold dealing
  simp -zeta only [mapM_lift]
  refine (keeps_starting _).bind fun _ => .got fun b₀ b s h => Tri.lift (P := fun y s' => Still' s s' ∧ ∀ j ∉ G.corrupt, y j = none) (named_none _ fun j => ?_)
    fun named s' q => ((keeps_first _ _ q.2).bind fun _ => .got fun _ b s h => Tri.lift (tr_bound h (fun _ => _) id _) fun _ s h =>
      ((Keeps.idle (.mapM (fun j => by
        split_ifs with c; exacts [(idle_key c).bind fun _ => idle_call _, .of fun _ => tr_bindKey _ _]) _)).bind fun _ =>
        (Keeps.modify (by exact fun _ => rfl)).bind fun _ => .ret _) b s h) b s' (h.still q.1)
  split_ifs with c
  · exact .inl ⟨c, (idle_key c).bind fun _ => (idle_call _).bind fun _ => (idle_call _).bind fun _ => .ret _⟩
  · exact .inr rfl
theorem keeps_greeting (i p d) : Keeps (greeting (W := D) i p d) := by
  unfold greeting
  extract_lets -underBinder +onlyGivenNames jp
  have rest (u) : Keeps (jp u) := .got fun _ => (Keeps.modify (by exact fun _ => rfl)).bind fun _ => .ret _
  clear_value jp
  split_ifs
  exacts [(keeps_starting _).bind fun _ => (keeps_first _ _ fun _ _ => rfl).bind rest, rest _]
theorem keeps_repeating (j a c) : Keeps (repeating (W := D) j a c) := .got fun b => by
  split
  · exact (Keeps.map _ (.idle (idle_next _ _ _))).bind fun _ => (Keeps.modify (by exact fun _ => rfl)).bind fun _ => .ret _
  · exact .got fun _ => .ret _
theorem keeps_keyMessage (j x) : Keeps (keyMessage (W := D) j x) := by
  unfold keyMessage
  split_ifs
  · exact .ret _
  refine (keeps_first _ _ fun _ _ => rfl).bind fun _ b s h => Tri.got ?_
  split
  swap; · exact Tr.ret h
  rename_i p e
  by_cases r : p.rounds
  · rw [if_pos r]; exact Tr.ret h
  rw [if_neg r]
  split
  · split_ifs
    exacts [keeps_repeating _ _ _ b s h, (Keeps.map _ (.idle (idle_next _ _ _))) b s h]
  · exact Tri.lift (tr_key (x := x.seat.proc.sown j) h e r) fun ⟨_, _⟩ _ q => Tr.ret (q _)
theorem keeps_readying (j a) : Keeps (readying (W := D) j a) := fun b s h => Tri.got <| by
  split
  swap; · exact Tr.ret h
  rename_i p e
  split
  swap; · exact Tr.ret h
  split_ifs
  · exact Tr.ret h
  exact Tri.lift (idle_next _ _ _ s) fun _ s' u => Tr.ret ((h.still u).ready e)
theorem tri_message (j x) (h : All (kern b) s) : Tri (message (W := D) j x) b s fun r b' s' => All (kern b') s' ∧ Can (kern b') s' j x.seat.proc.rid r.1 r.2 := Tri.got <| by
  dsimp only
  refine Tri.ite ?_ ?_
  · exact Tr.map (p := (keyMessage j x).run b) _ (Tr.mono (keeps_keyMessage j x b s h) fun _ _ q => ⟨q, trivial⟩)
  by_cases rd : ready x.seat.proc.memory = true
  · rw [if_pos rd]
    refine (keeps_readying j x.seat.proc b s h).bind fun _ b' s' h => ?_
    split_ifs
    · exact Tr.ret ⟨h, trivial⟩
    · exact Tri.lift (idle_owed _ _ s') fun _ _ u => Tr.ret ⟨h.still u, trivial⟩
  rw [if_neg rd]
  split
  · rename_i keys _ _ e
    have f : ((kern b).failed.lookup (x.seat.proc.rid, j)).isSome := by simp [kern, e]
    refine Tri.lift (P := fun _ => All (kern b)) ?_ fun _ _ h => Tr.ret ⟨h, f⟩
    split_ifs
    swap; · exact .ret h
    refine .map _ (tr_each (fun c s h => ?_) h)
    obtain ⟨-, ⟨p, m, ov⟩, st⟩ := h.1.failed _ _ f
    refine .map _ ((tr_dither fun m => st c _ _ m rfl rfl).mono fun _ _ e => ?_)
    subst e
    exact h.wider { Wider.refl (s := s) with } (fun _ _ m => m.elim (fun e => by cases e; exact .inr ⟨p, ‹_›, .inr ov⟩) .inl) ⟨rfl, rfl, rfl, rfl⟩
  · rename_i p nf e
    split
    · exact Tr.map _ (Tr.bind (idle_next _ _ _ s) fun _ _ q => .ret ⟨h.still q, trivial⟩)
    exact Tri.lift (tr_bindSeed _ _) fun _ s₁ q => Tri.lift (tr_feed (x := x.seat.proc.sown j) (h.grown q.1) e rfl nf q.2) fun ⟨_, _⟩ _ v => Tr.ret (v _)
  · exact Tr.ret ⟨h, trivial⟩
theorem keeps_plain (j x) : Keeps (plain (W := D) j x) := fun b s h => (tri_message j x h).bind fun ⟨y, o⟩ b s q =>
  (quiet_tagged _ _ _ _ _ b s rfl).bind fun _ b' s' u => Tri.lift (tr_seeds (y := y) (o := o) (q.1.still u.2) (by
    rcases o with _ | _ | o
    exacts [trivial, q.2, ⟨q.2.1, by rw [u.2.1.2.1, u.2.1.2.2]; exact q.2.2⟩])) fun _ _ h => Tr.ret (show All (kern b') _ from u.1 ▸ h)
theorem keeps_storing (a key) : Keeps (storing (W := D) a key) := .got fun b => by
  split_ifs
  · exact .ret _
  refine (Keeps.forIn (fun j _ => .got fun b => ?_) _ _).bind fun _ => .modify (by exact fun _ => rfl)
  split
  exacts [(Keeps.idle (idle_next _ _ _)).bind fun _ => .ret _, .ret _]
theorem keeps_sealing (i x) : Keeps (sealing (W := D) i x) := by
  unfold sealing
  refine .got fun _ => (Quiet.keeps fun _ => quiet_marking _ _ _ _ _ _).bind fun ⟨_, _⟩ => ?_
  dsimp -zeta only
  extract_lets -underBinder +onlyGivenNames jp
  have rest (u) : Keeps (jp u) := .got fun _ => .ret _
  clear_value jp
  rw [ite_not]
  split
  · exact rest _
  extract_lets -underBinder +onlyGivenNames jq
  have mid (u) : Keeps (jq u) := by
    refine .got fun b => (Keeps.forIn (fun j _ => ?_) _ _).bind fun _ => ?_
    · split
      swap; · exact .ret _
      split_ifs
      exacts [(keeps_plain _ _).bind fun _ => (Quiet.keeps fun _ => quiet_opening _ _ _ _ _ _).bind fun _ => .ret _, .ret _]
    extract_lets -underBinder +onlyGivenNames jp'
    have rest' (u) : Keeps (jp' u) := (Keeps.modify (by exact fun _ => rfl)).bind rest
    clear_value jp'
    split_ifs
    · exact (keeps_plain _ _).bind fun _ => .got fun _ => (Keeps.idle (idle_pad _ _ _ _ _)).bind fun _ => (Keeps.ret _).bind rest'
    · exact (Keeps.map _ (.idle (idle_cell (by trivial)))).bind rest'
  clear_value jq
  split_ifs
  exacts [(Keeps.modify (by exact fun _ => rfl)).bind mid, mid _]
theorem keeps_shownBy (j a) : Keeps (shownBy (W := D) j a) := fun b s h => Tri.got <| by
  simp only [mapM_lift]
  refine Tri.lift (tr_mapM (I := All (kern b)) _ (fun c s h => ?_) h) fun _ s h => Tri.lift (tr_mapM (I := All (kern b)) _ (fun i s h => ?_) h) fun _ _ h => Tr.ret h
  · split_ifs with f
    swap; · exact .ret h
    obtain ⟨-, ⟨p, m, ov⟩, st⟩ := h.1.failed _ _ f
    exact (tr_show h ⟨p, m, .inr ov⟩ (st c)).mono fun _ _ q => q.1
  · by_cases c : i ∈ G.corrupt
    · exact (idle_key c s).mono fun _ _ => h.still
    unfold Books.runKey
    rw [if_neg c]
    split_ifs with f
    swap; · exact .ret h
    refine (tr_showKey fun _ x y e => ?_).mono fun _ _ ⟨l, e⟩ => ?_
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := pair_cases e
      exacts [((h.1.failed _ _ f).1 _).1, ((h.1.failed _ _ f).1 _).2]
    · subst e; exact h.wider { Wider.refl (s := s) with } (fun _ _ => .inl) ⟨rfl, rfl, rfl, rfl⟩
theorem keeps_ending (rid j) : Keeps (ending (W := D) rid j) := fun b s h => Tri.got <| by
  split
  swap; · exact Tr.ret h
  rename_i p e
  refine Tri.lift (tr_abort h e) fun y s₁ ⟨h₁, ov, sh⟩ => ?_
  split
  swap; · exact Tr.ret h₁
  have sh := sh _ _ rfl
  refine Tri.lift (tr_sets sh) fun _ s₂ ⟨f, st⟩ => Tri.lift (P := fun _ s₃ => Filled s₂ s₃ ∧ ∀ x ∈ p.drawn, p.rounds → ∀ c, (s₃.u.dithers.lookup (x.1, x.2, c)).isSome)
    ?_ fun _ s₃ ⟨f', dt⟩ => Tr.ret ?_
  · rcases z : p.drawn with _ | x
    · exact .ret ⟨⟨[], [], rfl⟩, nofun⟩
    by_cases r : p.rounds
    swap; · simp only [Option.filter_some, r]; exact .ret ⟨⟨[], [], rfl⟩, fun _ _ u => by cases u⟩
    simp only [Option.filter_some, r, if_true, Option.elim]
    refine (tr_dithers ?_).mono fun _ _ q => ⟨q.1, fun _ m _ => by cases m; exact q.2⟩
    obtain ⟨_, _, rfl⟩ := f; exact sh.2 x z r
  have g := f.trans f'
  refine (h₁.wider g.wider (fun _ _ m => .inl ?_) g.keep).fail e ?_ (fun i => ⟨f'.wider.streams _ (st i).1, f'.wider.streams _ (st i).2⟩) dt
  all_goals obtain ⟨_, _, rfl⟩ := g; assumption
theorem keeps_stopping (i a) : Keeps (stopping (W := D) i a) := by
  unfold stopping
  simp -zeta only [mapM_lift]
  refine .got fun _ => (Quiet.keeps fun _ => quiet_marking _ _ _ _ _ _).bind fun ⟨_, _⟩ => .got fun b => ?_
  by_cases w : b.Whole .failed a.proc.rid a.proc.t.parties
  · rw [if_pos w]
    extract_lets -underBinder +onlyGivenNames jp
    have rest (u) : Keeps (jp u) := (keeps_shownBy _ _).bind fun _ => .got fun _ => (Keeps.idle (idle_pad _ _ _ _ _)).bind fun _ => .ret _
    clear_value jp
    split_ifs
    · exact rest _
    · exact (Keeps.forIn (fun _ _ => (keeps_ending _ _).bind fun _ => .ret _) _ _).bind fun _ =>
        (Keeps.forIn (fun _ _ => (keeps_shownBy _ _).bind fun _ => (Quiet.keeps fun _ => quiet_opening _ _ _ _ _ _).bind fun _ => .ret _) _ _).bind rest
  · rw [if_neg w]
    dsimp only
    refine Keeps.bind (.idle (.mapM (fun c => ?_) _)) fun _ => Keeps.bind (.idle (idle_cell (by trivial))) fun _ => .ret _
    exact .of fun _ => tr_addSeeds _ _ c
theorem keeps_beginning (a v r) : Keeps (beginning (W := D) a v r) := by
  unfold beginning
  refine (Keeps.forIn (fun j _ => (keeps_readying j a).bind fun y => ?_) _ _).bind fun _ => .ret _
  split
  swap; · exact .ret _
  exact (Keeps.idle fun _ => tr_sign _ _ _).bind fun _ => (Keeps.modify (by exact fun _ => rfl)).bind fun _ => .ret _
theorem Keeps.mapM {A : Type} {f : A → Act D α} (h : ∀ a, Keeps (f a)) (l : List A) : Keeps (l.mapM f) := by
  induction l with
  | nil => exact .ret _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .ret _
theorem keeps_feeding (j a n v) : Keeps (feeding (W := D) j a n v) := by
  unfold feeding
  dsimp -zeta only
  extract_lets -underBinder +onlyGivenNames a'
  split
  swap; · exact .ret _
  split
  swap; · exact .ret _
  refine .got fun b => (Keeps.idle ((idle_known _ _ _ _).bind fun _ => (idle_owed _ _).bind fun _ => .ret _)).bind fun _ => ?_
  split_ifs
  · refine (keeps_readying _ _).bind fun y => ?_
    split
    swap; · exact .ret _
    exact (Keeps.idle fun _ => tr_fast _ _ _ _).bind fun ⟨_, _⟩ => (Keeps.modify (by exact fun _ => rfl)).bind fun _ => .ret _
  · exact (Keeps.idle fun _ => tr_onward _ _ _).bind fun _ => (Keeps.modify (by exact fun _ => rfl)).bind fun _ => .ret _
theorem keeps_summing (i a n v) : Keeps (summing (W := D) i a n v) := by
  unfold summing
  extract_lets -underBinder +onlyGivenNames a'
  split
  swap; · exact .ret _
  split
  swap; · exact .ret _
  refine .got fun b => ?_
  extract_lets -underBinder rest'
  split
  swap; · exact .ret _
  refine (Keeps.idle (idle_cell (by trivial))).bind fun u => ?_
  extract_lets -underBinder +onlyGivenNames jp
  have rest (u) : Keeps (jp u) := (Keeps.modify (by exact fun _ => rfl)).bind fun _ => .ret _
  clear_value jp
  split_ifs
  · exact (Keeps.map _ (.mapM (fun _ => keeps_feeding _ _ _ _) _)).bind fun _ => (Keeps.modify (by exact fun _ => rfl)).bind fun _ => (Keeps.ret _).bind rest
  · exact (Keeps.ret _).bind rest
theorem keeps_speaking (i a n x) : Keeps (speaking (W := D) i a n x) := by
  unfold speaking
  dsimp -zeta only
  extract_lets -underBinder +onlyGivenNames a'
  split
  swap; · exact .ret _
  refine .got fun b => ?_
  extract_lets -underBinder +onlyGivenNames jp
  have rest (u) : Keeps (jp u) := .got fun b => by
    refine Keeps.bind ?_ fun _ => (Quiet.keeps fun _ => quiet_tagged _ _ _ _ _).bind fun _ => .ret _
    generalize List.lookup _ b.said = o
    cases o
    exacts [.idle (.map _ (idle_next _ _ _)), .ret _]
  clear_value jp
  split_ifs
  exacts [(keeps_beginning _ _ _).bind rest, rest _]
theorem keeps_truly (i a a' key x w) : Keeps (truly (W := D) i a a' key x w) := by
  unfold truly; split
  exacts [keeps_greeting _ _ _, keeps_dealing _ _, Keeps.bind (by cases key; exacts [.ret _, keeps_storing _ _]) fun _ => keeps_sealing _ _, keeps_stopping _ _,
    .map _ (Quiet.keeps fun _ => quiet_tagged _ _ _ _ _), keeps_speaking _ _ _ _, keeps_summing _ _ _ _, keeps_summing _ _ _ _, .ret _]
theorem keeps_giving (i x) : Keeps (giving (W := D) i x) := fun b s h => Tri.got <|
  Tri.lift (Idle.via (idle_mock i _ _) _ s) fun ⟨y, d⟩ s' u => by
    refine Tri.bind (Q := fun _ b' s' => All (kern b') s') (Tr.ret (h.still u)) fun _ => show Keeps _ from ?_
    split
    · exact (Keeps.modify (by exact fun _ => rfl)).bind fun _ => .ret _
    · split; exacts [.map _ (keeps_truly _ _ _ _ _ _), .ret _]
    · exact .ret _
theorem keeps_stepping (i x) : Keeps (stepping (W := D) i x) := by
  unfold stepping
  split
  · exact .got fun b => (Keeps.idle (Idle.via (idle_mock i _ _) _)).bind fun _ => (keeps_giving _ _).bind fun _ => .got fun _ => .got fun _ => by
      dsimp only; split_ifs
      exacts [(Keeps.modify (by exact fun _ => rfl)).bind fun _ => .ret _, .ret _]
  · exact keeps_giving _ _
theorem tr_front (x) (h : All (kern b) s) : Tr (inFront x b) s fun r s' => All (kern r.2) s' := by
  cases x with
  | oracle z =>
    rcases z with (z | z) | z
    exacts [.map _ ((tr_ora _).mono fun _ _ => h.still), .map _ ((idle_ask _ s).mono fun _ _ => h.still), .map _ ((idle_more _ s).mono fun _ _ => h.still)]
  | step i run x => simp only [inFront]; split_ifs; exacts [.map _ (keeps_stepping i x b s h), .ret h]
  | corrupt => exact .ret h
  | ideal c x =>
    simp only [inFront]; split_ifs
    swap; · exact .ret h
    refine .map _ ?_
    cases x with
    | encaps => exact .map _ ((idle_extra (by trivial) s).mono fun _ _ => h.still)
    | secret => simp only [Books.kem]; split_ifs; exacts [.map _ ((idle_extra (by trivial) s).mono fun _ _ => h.still), .ret h]
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Settle.Wider
