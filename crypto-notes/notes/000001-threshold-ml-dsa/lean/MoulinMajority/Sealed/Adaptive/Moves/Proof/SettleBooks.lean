import MoulinMajority.Sealed.Adaptive.Moves.Proof.SettleAll
/-! # Each step of the books keeps what they know -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac fill_all puts_off puts_at)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {D : Gear G} {k : Kern G} {s : St G} {b : Books D}

/-! ## Calls that change neither the world nor the shelf -/
/-- From a shelf and a ghost that meet P the program changes nothing that the books know, and its result meets E. -/
def Idles (P : Shelf G → Ghost G → Prop) (p : Deeds G α) (E : α → Prop) : Prop := ∀ s, P s.u s.γ → Tr p s fun a s' => E a ∧ Still' s s'
abbrev Idle (P : Shelf G → Ghost G → Prop) (p : Deeds G α) : Prop := Idles P p fun _ => True
variable {P : Shelf G → Ghost G → Prop} {E : α → Prop}
theorem Still'.carry {s' : St G} (h : Still' s s') (u : P s.u s.γ) : P s'.u s'.γ := by rw [h.1.2.1.1, h.1.2.2]; exact u
theorem Idles.ret {a : α} (h : E a) : Idles P (pure a) E := fun _ _ => .ret ⟨h, .refl⟩
theorem Idles.bind {E' : β → Prop} {p : Deeds G α} {f : α → Deeds G β} (h : Idles P p E) (h' : ∀ a, E a → Idles P (f a) E') : Idles P (p >>= f) E' :=
  fun s u => (h s u).bind fun a s' v => (h' a v.1 s' (v.2.carry u)).mono fun _ _ w => ⟨w.1, v.2.trans w.2⟩
theorem Idle.ret (a : α) : Idle P (pure a) := Idles.ret trivial
theorem Idle.bind {E' : β → Prop} {p : Deeds G α} {f : α → Deeds G β} (h : Idle P p) (h' : ∀ a, Idles P (f a) E') : Idles P (p >>= f) E' := Idles.bind h fun a _ => h' a
theorem Idle.fin {E' : β → Prop} {p : Deeds G α} {f : α → β} (h : Idle P p) (e : ∀ a, E' (f a)) : Idles P (f <$> p) E' := h.bind fun a => .ret (e a)
theorem Idle.map {p : Deeds G α} (f : α → β) (h : Idle P p) : Idle P (f <$> p) := h.fin fun _ => trivial
theorem Idle.each {n} {f : Fin n → Deeds G α} (h : ∀ i, Idle P (f i)) : Idle P (each n f) := fun s u =>
  (tr_each (I := Still' s) (fun i s' v => (h i s' (v.carry u)).mono fun _ _ w => v.trans w.2) .refl).mono fun _ _ q => ⟨trivial, q⟩
theorem Idle.mapM {A : Type} {f : A → Deeds G α} (h : ∀ i, Idle P (f i)) (l : List A) : Idle P (l.mapM f) := fun s u =>
  (tr_mapM (I := Still' s) l (fun i s' v => (h i s' (v.carry u)).mono fun _ _ w => v.trans w.2) .refl).mono fun _ _ q => ⟨trivial, q⟩
theorem Idle.via {Q : Type} {R : Q → Type} {r : (x : Q) → Deeds G (R x)} (h : ∀ x, Idle P (r x)) (p : Prog Q R α) : Idle P (p.via r) := by
  induction p with
  | ret a => exact .ret a
  | draw q k ih => exact fun s u => .draw q fun b => ih b s u
  | ask x k ih => exact Idle.bind (p := r x) (h x) ih
theorem Idles.serve {Q σ : Type} {R : Q → Type} {r : (x : Q) → σ → Deeds G (R x × σ)} {I : σ → Prop} (h : ∀ x c, I c → Idles P (r x c) (I ·.2)) (p : Prog Q R α) :
    ∀ c, I c → Idles P (p.serve r c) (I ·.2) := by
  induction p with
  | ret a => exact fun _ i => Idles.ret i
  | draw q k ih => exact fun c i s u => .draw q fun b => ih b c i s u
  | ask x k ih => exact fun c i => Idles.bind (p := r x c) (h x c i) fun y => ih y.1 y.2
theorem Idle.of {p : Deeds G α} (h : ∀ s, P s.u s.γ → Tr p s fun _ s' => s' = s) : Idle P p := fun s u => (h s u).mono fun _ _ e => ⟨trivial, e ▸ .refl⟩
theorem Idle.run {p : Deeds G α} (h : Idle (fun _ _ => True) p) (s) : Tr p s fun _ => Still' s := (h s trivial).mono fun _ _ q => q.2
theorem idle_cell {c : Cell G} (h : PlainCell c) : Idle P (cell c) := .of fun _ _ => tr_cell h
def PlainExtra : Extra G → Prop | .flow .. | .idle .. | .wide .. | .given .. => False | _ => True
theorem idle_extra {c : Extra G} (h : PlainExtra c) : Idle P (extra c) := .of fun _ _ => tr_extra (by cases c <;> first | exact h.elim | trivial)
theorem idle_ora (z) : Idle P (deed (.ora z)) := .of fun _ _ => tr_ora _
theorem idle_next (c r h) : Idle P (deed (.next c r h)) := fun _ _ => (tr_next _ _ _).mono fun _ _ q => ⟨trivial, q⟩
theorem idle_call (x : Spot G) : Idle P (aid (.ask x)) := .of fun _ _ => tr_call _
theorem idle_seedsOf (i x th) : Idle P (aid (.seedsOf i x th)) := .of fun _ _ => tr_seedsOf _ _ _
theorem idle_shelved {c : Cell G} (h : PlainCell c) : Idle P (shelved c) := by
  cases c <;> first | exact idle_cell h | exact idle_seedsOf _ _ _ | exact .of fun _ _ => tr_runKey _ _
theorem idle_vault (v : Vault G) {rd : (c : Cell G) → Deeds G c.Ans} {rest : (x : Spot G) → Deeds G x.Ans} (h : ∀ c, PlainCell c → Idle P (rd c))
    (h' : ∀ x, Idle P (rest x)) (x) : Idle P (v.ask rd rest x) := by
  cases x with
  | draw =>
    simp only [Vault.ask]; generalize List.find? _ _ = o
    cases o; exacts [h' _, h _ trivial]
  | nonce | secret | seeds =>
    simp only [Vault.ask]; generalize List.find? _ _ = o
    cases o
    · exact h' _
    · simp only [Option.elim]; split_ifs <;> exact h _ trivial
  | _ => exact h' _
variable (c : Chest G)
theorem idle_read (x) : Idle P (Chest.read (G := G) extra x) := by
  unfold Chest.read; cases x.1 <;> exact idle_extra trivial
theorem idle_value (z : Named G) : Idle P (Chest.value extra z) := (idle_read _).bind fun _ => (idle_read _).bind fun _ => .ret trivial
theorem idle_own (o R u) : Idle P (c.own shelved extra true o R u) := by
  cases u with
  | run => simp only [Chest.own]; split_ifs; exacts [idle_shelved trivial, idle_extra trivial]
  | _ => exact idle_extra trivial
theorem idle_ownAt (o p u) : Idle P (c.ownAt shelved extra true o p u) := by
  cases u with
  | run => simp only [Chest.ownAt]; split_ifs; exacts [idle_shelved trivial, idle_extra trivial]
  | _ => exact idle_extra trivial
theorem idle_late (o rid x n) : Idle P (c.late extra o rid x n) := by
  unfold Chest.late; cases c.lates.lookup (o, rid, x, n); exacts [idle_extra trivial, .ret _]
theorem idle_more (x) : Idle P (c.more extra x) := by
  cases x with
  | half => exact idle_read _
  | coins =>
    simp only [Chest.more]; generalize List.find? _ _ = o
    cases o
    · exact idle_extra trivial
    · simp only [Option.elim]; split_ifs <;> exact idle_extra trivial
  | source y => simp only [Chest.more]; cases c.wides.lookup y; exacts [idle_extra trivial, .ret _]
  | wide y => simp only [Chest.more]; generalize List.find? _ _ = o; cases o; exacts [idle_extra trivial, .ret _]
  | pad y => simp only [Chest.more]; cases c.route y; exacts [idle_extra trivial, idle_late _ _ _ _ _]
  | context => exact idle_extra trivial
theorem idle_padded (i j o R rid x) : Idle P (c.padded D extra i j o R rid x) := by
  unfold Chest.padded; dsimp only
  split
  · split_ifs; exacts [idle_late _ _ _ _ _, (idle_value _).bind fun _ => idle_more _ _]
  · exact idle_late _ _ _ _ _
variable {c}
theorem idle_ask (x : Spot G) : Idle P (b.ask x) := by
  unfold Books.ask Chest.ask
  refine idle_vault _ (fun c h => idle_shelved h) (fun x => ?_) x
  cases x with
  | keyed y => dsimp only; cases b.chest.route y; exacts [idle_call _, idle_ownAt _ _ _ _]
  | streams y n => dsimp only; cases b.chest.flows.lookup (y, n); exacts [idle_call _, .ret _]
  | cover l y v n => dsimp only; cases (b.who v n).bind fun i => b.pads.lookup (l, y, v, i); exacts [idle_cell trivial, .ret _]
  | markHash => dsimp only; split; exacts [by split_ifs <;> exact idle_cell trivial, idle_cell trivial]
  | _ => exact idle_call _
theorem idle_under (i j o R u) : Idle P (b.under i j o R u) := by
  unfold Books.under Chest.under
  split
  · split_ifs
    · exact idle_own _ _ _ _
    · exact (idle_value _).bind fun _ => by cases u <;> exact idle_ask _
  · exact idle_own _ _ _ _
theorem idle_flow (i j h R rid x) : Idle P (b.flow i j h R rid x) :=
  (idle_under _ _ _ _ _).bind fun _ => (idle_ask _).bind fun _ => (idle_padded _ _ _ _ _ _ _).bind fun _ => .ret trivial
theorem idle_mark (i κ l j o v) : Idle P (b.mark i κ l j o v) := idle_under _ _ _ _ _
theorem idle_echo (i κ j o v e) : Idle P (b.echo i κ j o v e) := idle_under _ _ _ _ _
theorem idle_sum (i κ l v S) : Idle P (b.sum i κ l v S) := .map _ (.mapM (fun _ => idle_mark _ _ _ _ _ _) _)
theorem idle_pad (l v S i κ) : Idle P (b.pad l v S i κ) := (idle_sum _ _ _ _ _).bind fun y => by
  cases b.pads.lookup (l, y, v, i); exacts [idle_cell trivial, .ret trivial]
theorem idle_key [Bad] {i κ j rid} (h : i ∈ G.corrupt ∨ j ∈ G.corrupt) : Idle P (b.runKey i κ j rid) := by
  unfold Books.runKey; rw [if_pos h]; exact idle_under _ _ _ _ _
theorem idle_mock [Bad] (i) {F} (x : Wish G) (c : Chest G) (e : c.vault.fallen = F) : Idles P (b.mock i x c) (·.2.vault.fallen = F) := by
  cases x with
  | old κ x =>
    cases x with
    | ora z => simp only [Books.mock]; exact (idle_ora _).fin fun _ => e
    | hash | nonce => simp only [Books.mock]; exact (idle_cell (by trivial)).fin fun _ => e
    | check => simp only [Books.mock]; refine Idle.fin ?_ fun _ => e; split_ifs; exacts [.map _ (idle_echo _ _ _ _ _ _), .ret _]
    | due => simp only [Books.mock]; refine Idle.fin ?_ fun _ => e; split_ifs; exacts [.map _ (idle_sum _ _ _ _ _), .ret _]
    | expects => simp only [Books.mock]; refine Idle.fin ?_ fun _ => e; split_ifs; exacts [.map _ (idle_mark _ _ _ _ _ _), .ret _]
    | pub x =>
      cases x with
      | streams | bindKey | bindSeed | dither => simp only [Books.mock]; exact .ret e
      | _ => simp only [Books.mock]; exact (idle_cell (c := .base _) trivial).fin fun _ => e
    | runKey => simp only [Books.mock]; split_ifs <;> exact .ret e
    | seeds | tag | close => simp only [Books.mock]; exact .ret e
  | cts => simp only [Books.mock]; exact (idle_cell (by trivial)).fin fun _ => e
  | context => simp only [Books.mock]; exact (idle_extra (by trivial)).fin fun _ => e
  | send u t j =>
    simp only [Books.mock, Chest.send]
    cases c.sends.lookup (i, u, t, j)
    exacts [(idle_extra (by trivial)).fin fun _ => by dsimp only; split_ifs <;> exact e, .ret e]
  | wide => simp only [Books.mock]; exact .ret e
  | flow j h rid out R =>
    have e' : ((c.enter D i j h).cast rid R).vault.fallen = F := by
      show (c.enter D i j h).vault.fallen = F
      unfold Chest.enter; split
      · exact e
      · split_ifs <;> exact e
    simp only [Books.mock]
    generalize (c.enter D i j h).cast rid R = c' at e'
    by_cases q : j ∈ G.corrupt ∧ ¬ c'.Noted i j h rid
    · rw [if_pos q]; exact (idle_flow _ _ _ _ _ _).fin fun _ => e'
    · rw [if_neg q]
      refine Idle.fin ?_ fun _ => by unfold Chest.judge; dsimp only; split_ifs <;> exact e'
      cases (c'.judge i j h rid).1; exacts [idle_extra trivial, .ret _]

/-! ## Steps on the books -/
def kern (b : Books D) : Kern G := ⟨b.roots, b.base, b.dealt, b.failed, b.chest.vault.fallen⟩
def Tri (m : Work D α) (b : Books D) (s : St G) (Q : α → Books D → St G → Prop) : Prop := Tr (m.run b) s fun r => Q r.1 r.2
variable {Q : α → Books D → St G → Prop} {R : β → Books D → St G → Prop}
theorem Tri.bind {m : Work D α} {f : α → Work D β} (h : Tri m b s Q) (h' : ∀ a b s, Q a b s → Tri (f a) b s R) : Tri (m >>= f) b s R :=
  Tr.bind h fun r s q => h' r.1 r.2 s q
theorem Tri.mono {Q' : α → Books D → St G → Prop} {m : Work D α} (h : Tri m b s Q) (u : ∀ a b s, Q a b s → Q' a b s) : Tri m b s Q' := Tr.mono h fun _ _ => u _ _ _
theorem Tri.lift {p : Deeds G α} {f : α → Work D β} {I : α → St G → Prop} (h : Tr p s I) (h' : ∀ a s, I a s → Tri (f a) b s R) :
    Tri ((liftM p : Work D α) >>= f) b s R := Tri.bind (Q := fun a b' s => b' = b ∧ I a s) (Tr.bind h fun _ _ q => .ret ⟨rfl, q⟩) fun a _ s q => q.1 ▸ h' a s q.2
theorem Tri.got {f : Books D → Work D β} (h : Tri (f b) b s R) : Tri (get >>= f) b s R := h
theorem Tri.ite {c : Prop} [Decidable c] {m m' : Work D α} (h : Tri m b s Q) (h' : Tri m' b s Q) : Tri (if c then m else m') b s Q := by split_ifs <;> assumption
theorem mapM_lift {A : Type} (l : List A) (f : A → Deeds G α) : (l.mapM fun a => (liftM (f a) : Work D α)) = liftM (l.mapM f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons, ih]; simp only [liftM_bind, liftM_pure]
/-- The step leaves the world, the shelf and the named runs as they are. -/
def Quiet (P : Shelf G → Ghost G → Prop) (k : Kern G) (m : Work D α) : Prop := ∀ b s, kern b = k → P s.u s.γ → Tri m b s fun _ b' s' => kern b' = k ∧ Still' s s'
theorem Quiet.ret (a : α) : Quiet (D := D) P k (pure a) := fun _ _ e _ => Tr.ret ⟨e, .refl⟩
theorem Quiet.bind {m : Work D α} {f : α → Work D β} (h : Quiet P k m) (h' : ∀ a, Quiet P k (f a)) : Quiet P k (m >>= f) :=
  fun b s e u => (h b s e u).bind fun a b s q => (h' a b s q.1 (q.2.carry u)).mono fun _ _ _ r => ⟨r.1, q.2.trans r.2⟩
theorem Quiet.got {f : Books D → Work D β} (h : ∀ b, kern b = k → Quiet P k (f b)) : Quiet P k (get >>= f) := fun b s e => h b e b s e
theorem Quiet.lift {p : Deeds G α} (h : Idle P p) : Quiet (D := D) P k (liftM p) := fun _ s e u => Tr.bind (h s u) fun _ _ q => .ret ⟨e, q.2⟩
theorem Quiet.set {b' : Books D} (h : kern b' = k) : Quiet P k (set b' : Work D _) := fun _ _ _ _ => Tr.ret ⟨h, .refl⟩
theorem Quiet.modify {f : Books D → Books D} (h : ∀ b, kern (f b) = kern b) : Quiet P k (modify f : Work D _) := fun b _ e _ => Tr.ret ⟨(h b).trans e, .refl⟩
theorem Quiet.forIn {A : Type} {f : A → PUnit → Work D (ForInStep PUnit)} (h : ∀ a u, Quiet P k (f a u)) (l : List A) (u) : Quiet P k (forIn l u f) := by
  induction l generalizing u with
  | nil => exact .ret _
  | cons a l ih => rw [List.forIn_cons]; exact (h a u).bind fun | .done _ => .ret _ | .yield _ => ih _
theorem quiet_tagged (i κ v e y) : Quiet P k (tagged (W := D) i κ v e y) := .got fun b h => by
  dsimp only; split_ifs
  exacts [(Quiet.lift (.each fun _ => idle_echo _ _ _ _ _ _)).bind fun _ => (Quiet.set (by exact h)).bind fun _ => .ret _, (Quiet.ret _).bind fun _ => (Quiet.set (by exact h)).bind fun _ => .ret _]
theorem quiet_marking [Bad] (i l v S last x) : Quiet P k (marking (W := D) i l v S last x) := by
  unfold marking
  simp -zeta only [mapM_lift]
  refine .got fun b h => (Quiet.lift (.mapM (fun _ => idle_mark _ _ _ _ _ _) _)).bind fun give => ?_
  extract_lets -underBinder +onlyGivenNames jp
  have rest (u) : Quiet P k (jp u) := .got fun b _ => by
    dsimp only; split_ifs
    · refine (Quiet.lift (.mapM (fun j => ?_) _)).bind fun _ => .ret _
      split_ifs; exacts [idle_cell (by trivial), (idle_mark _ _ _ _ _ _).bind fun _ => idle_cell (by trivial)]
    · exact (Quiet.ret _).bind fun _ => .ret _
  clear_value jp
  split_ifs
  exacts [rest _, (Quiet.set (by exact h)).bind rest]
theorem quiet_opening (l v S j κ m) : Quiet P k (opening (W := D) l v S j κ m) :=
  .got fun _ h => (Quiet.lift (idle_sum _ _ _ _ _)).bind fun _ => (Quiet.lift (idle_cell (by trivial))).bind fun _ => .set (by exact h)
variable [Bad]
def Keeps (m : Work D α) : Prop := ∀ b s, All (kern b) s → Tri m b s fun _ b' s' => All (kern b') s'
theorem Quiet.keeps {m : Work D α} (h : ∀ k, Quiet (fun _ _ => True) k m) : Keeps m := fun b s i => (h _ b s rfl trivial).mono fun _ _ _ q => q.1 ▸ i.still q.2
theorem Keeps.ret (a : α) : Keeps (D := D) (pure a) := fun _ _ h => Tr.ret h
theorem Keeps.bind {m : Work D α} {f : α → Work D β} (h : Keeps m) (h' : ∀ a, Keeps (f a)) : Keeps (m >>= f) := fun b s e => (h b s e).bind h'
theorem Keeps.map {m : Work D α} (f : α → β) (h : Keeps m) : Keeps (f <$> m) := fun b s e => Tr.map _ (h b s e)
theorem Keeps.got {f : Books D → Work D β} (h : ∀ b, Keeps (f b)) : Keeps (get >>= f) := fun b s e => h b b s e
theorem Keeps.idle {p : Deeds G α} (h : Idle (fun _ _ => True) p) : Keeps (D := D) (liftM p) := Quiet.keeps fun _ => .lift h
theorem Keeps.modify {f : Books D → Books D} (h : ∀ b, kern (f b) = kern b) : Keeps (modify f : Work D _) := Quiet.keeps fun _ => .modify h
theorem Keeps.forIn {A : Type} {f : A → PUnit → Work D (ForInStep PUnit)} (h : ∀ a u, Keeps (f a u)) (l : List A) (u) : Keeps (forIn l u f) := by
  induction l generalizing u with
  | nil => exact .ret _
  | cons a l ih => rw [List.forIn_cons]; exact (h a u).bind fun | .done _ => .ret _ | .yield _ => ih _
theorem tr_bound {A : Type} (h : All k s) (x : A → Sown G) (c : A → Fin 64) (l : List A) : Tr (l.mapM fun a => aid (.bindSeed (x a) (c a))) s fun _ => All k :=
  tr_mapM l (fun _ _ i => (tr_bindSeed _ _).mono fun _ _ q => i.grown q.1) h
omit [Bad] in
theorem named_none {A : Type} {n} (f : Fin n → Deeds G (Option A)) {bad : Fin n → Prop} (h : ∀ j, bad j ∧ Idle (fun _ _ => True) (f j) ∨ f j = pure none) :
    Tr (each n f) s fun y s' => Still' s s' ∧ ∀ j, ¬ bad j → y j = none := by
  induction n generalizing s with
  | zero => exact .ret ⟨.refl, nofun⟩
  | succ n ih =>
    have : Tr (f 0) s fun y s' => Still' s s' ∧ (¬ bad 0 → y = none) :=
      (h 0).elim (fun u => (u.2.run s).mono fun _ _ q => ⟨q, fun v => (v u.1).elim⟩) fun u => u ▸ .ret ⟨.refl, fun _ => rfl⟩
    exact this.bind fun _ _ u => (ih _ fun j => h j.succ).bind fun _ _ v => .ret ⟨u.1.trans v.1, Fin.cases u.2 v.2⟩
theorem keeps_starting (a) : Keeps (starting (W := D) a) := fun b s h => Tri.got <| by
  simp only [mapM_lift]
  split_ifs with c
  swap; · exact Tr.ret h
  have n := Option.isNone_iff_eq_none.1 c
  refine Tri.lift (tr_list _ (Option.eq_none_iff_forall_ne_some.2 fun S m => ?_)) fun _ s₁ e => Tri.lift (tr_starts a.t _) fun l s' q =>
    tr_ghost _ (Tr.ret (h.rooted n e (by have := q.1; rwa [show s₁.d = s.d by rw [e]] at this) q.2))
  obtain ⟨_, _, x, -⟩ := h.2.1.listed _ _ m
  cases n.symm.trans x
theorem keeps_first (i a) {named} (nm : ∀ j ∉ G.corrupt, named j = none) : Keeps (firstReply (W := D) i a named) := fun b s h => Tri.got <| by
  split
  swap; · exact Tr.ret h
  rename_i t root e
  split
  swap; · exact Tr.ret h
  rename_i no z
  exact Tri.lift (tr_deal h e (congrArg Prod.snd z) (congrArg Prod.fst z) nm rfl rfl) fun ⟨_, _⟩ _ h => Tr.ret h
theorem keeps_dealing (i a) : Keeps (dealing (W := D) i a) := by
  unfold dealing
  simp -zeta only [mapM_lift]
  refine (keeps_starting _).bind fun _ => .got fun b₀ b s h => Tri.lift (I := fun y s' => Still' s s' ∧ ∀ j ∉ G.corrupt, y j = none) (named_none _ fun j => ?_)
    fun named s' q => ((keeps_first _ _ q.2).bind fun _ => .got fun _ b s h => Tri.lift (tr_bound h (fun _ => _) id _) fun _ s h =>
      ((Keeps.idle (.mapM (fun j => by
        split_ifs with c; exacts [(idle_key (.inr c)).bind fun _ => idle_call _, .of fun _ _ => tr_bindKey _ _]) _)).bind fun _ =>
        (Keeps.modify (by exact fun _ => rfl)).bind fun _ => .ret _) b s h) b s' (h.still q.1)
  split_ifs with c
  · exact .inl ⟨c, (idle_key (.inr c)).bind fun _ => (idle_ask _).bind fun _ => (idle_ask _).bind fun _ => .ret trivial⟩
  · exact .inr rfl
theorem keeps_greeting (i p d) : Keeps (greeting (W := D) i p d) := by
  unfold greeting
  extract_lets -underBinder +onlyGivenNames jp
  have rest (u) : Keeps (jp u) := .got fun _ => (Keeps.modify (by exact fun _ => rfl)).bind fun _ => .ret _
  clear_value jp
  split_ifs
  exacts [(keeps_starting _).bind fun _ => .got fun _ => (keeps_first _ _ fun _ n => if_neg n).bind rest, rest _]
theorem keeps_keyMessage (j x) : Keeps (keyMessage (W := D) j x) := by
  unfold keyMessage
  split_ifs
  · exact .ret _
  refine .got fun _ => (keeps_first _ _ fun _ n => if_neg n).bind fun _ b s h => Tri.got ?_
  split
  swap; · exact Tr.ret h
  rename_i p e
  split_ifs with r
  · exact Tr.ret h
  split
  · exact (Keeps.map _ (.idle (idle_next _ _ _))) b s h
  · exact Tri.got <| Tri.lift (tr_key (x := x.seat.proc.sown j) h e r) fun ⟨_, _⟩ _ q => Tr.ret (q _)
theorem tri_message (j x) (h : All (kern b) s) : Tri (message (W := D) j x) b s fun r b' s' => All (kern b') s' ∧ Can (kern b') s' j x.seat.proc.rid r.1 r.2 := Tri.got <| by
  dsimp only
  refine Tri.ite ?_ ?_
  · exact Tr.map (p := (keyMessage j x).run b) _ (Tr.mono (keeps_keyMessage j x b s h) fun _ _ q => ⟨q, trivial⟩)
  split
  · rename_i keys _ _ e
    have f : ((kern b).failed.lookup (x.seat.proc.rid, j)).isSome := by simp [kern, e]
    refine Tri.lift (I := fun _ => All (kern b)) ?_ fun _ _ h => Tr.ret ⟨h, f⟩
    split_ifs
    swap; · exact .ret h
    refine .map _ (tr_each (fun c s h => ?_) h)
    obtain ⟨-, ⟨p, m, ov⟩, st⟩ := h.1.failed _ _ f
    refine .map _ ((tr_dither fun m => st c _ _ m rfl rfl).mono fun _ _ e => ?_)
    subst e
    exact h.wider { Wider.refl (s := s) with } (fun _ _ m => m.elim (fun e => by cases e; exact .inr (.inr ⟨p, ‹_›, .inr ov⟩)) .inl) { Keep.refl (s := s) with }
  · rename_i p nf e
    split
    · exact Tr.map _ (Tr.bind (tr_next _ _ _) fun _ _ q => .ret ⟨h.still q, trivial⟩)
    exact Tri.lift (tr_bindSeed _ _) fun _ s₁ q => Tri.lift (tr_feed (x := x.seat.proc.sown j) (h.grown q.1) e nf q.2) fun ⟨y, _⟩ _ v => Tr.ret (v _ _ (by cases y <;> simp))
  · exact Tr.ret ⟨h, trivial⟩
theorem keeps_plain (j x) : Keeps (plain (W := D) j x) := fun b s h => (tri_message j x h).bind fun ⟨y, o⟩ b s q =>
  (quiet_tagged (P := fun _ _ => True) _ _ _ _ _ b s rfl trivial).bind fun _ b' s' u => Tri.lift (tr_seeds (y := y) (o := o) (q.1.still u.2) (by
    rcases o with _ | _ | o
    exacts [trivial, q.2, by unfold Can; rw [u.2.1.2.1.1, u.2.1.2.2]; exact q.2])) fun _ _ h => Tr.ret (show All (kern b') _ from u.1 ▸ h)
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
  · by_cases c : j ∈ G.corrupt ∨ i ∈ G.corrupt
    · exact ((idle_key c).run s).mono fun _ _ => h.still
    unfold Books.runKey
    rw [if_neg c]
    split_ifs with f
    swap; · exact .ret h
    have n : i ∉ s.z.falls := fun m => c (.inr ((h.1.now i).2 m))
    refine (tr_showKey fun x y e => ?_).mono fun _ _ ⟨l, e⟩ => ?_
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := pair_cases e
      exacts [((h.1.failed _ _ f).1 _ n).1, ((h.1.failed _ _ f).1 _ n).2]
    · subst e; exact h.wider { Wider.refl (s := s) with } (fun _ _ => .inl) { Keep.refl (s := s) with }
theorem keeps_ending (rid j) : Keeps (ending (W := D) rid j) := fun b s h => Tri.got <| by
  split
  swap; · exact Tr.ret h
  rename_i p e
  refine Tri.lift (tr_abort h e) fun y s₁ ⟨h₁, ov, sh⟩ => ?_
  split
  swap; · exact Tr.ret h₁
  have sh := sh _ _ rfl
  refine Tri.lift (tr_sets sh h₁.1.now) fun _ s₂ ⟨f, st⟩ => Tri.lift (I := fun _ s₃ => Filled s₂ s₃ ∧ ∀ x ∈ p.drawn, p.rounds → ∀ c, (s₃.u.dithers.lookup (x.1, x.2, c)).isSome)
    ?_ fun _ s₃ ⟨f', dt⟩ => Tr.ret ?_
  · rcases z : p.drawn with _ | x
    · exact .ret ⟨⟨[], [], rfl⟩, nofun⟩
    by_cases r : p.rounds
    swap; · simp only [Option.filter_some, r]; exact .ret ⟨⟨[], [], rfl⟩, fun _ _ u => by cases u⟩
    simp only [Option.filter_some, r, if_true, Option.elim]
    refine (tr_dithers ?_).mono fun _ _ q => ⟨q.1, fun _ m _ => by cases m; exact q.2⟩
    obtain ⟨_, _, rfl⟩ := f; exact sh.2 x z r
  have g := f.trans f'
  refine (h₁.wider g.wider (fun _ _ m => .inl ?_) g.keep).fail e ?_ (fun i n => let m := st i fun c => n (g.wider.falls ▸ (h₁.1.now i).1 c)
    ⟨f'.wider.streams _ m.1, f'.wider.streams _ m.2⟩) dt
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
    exact .of fun _ _ => tr_addSeeds _ _ c
theorem keeps_beginning (a v r) : Keeps (beginning (W := D) a v r) := by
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
    (Keeps.idle fun _ _ => (tr_sign _ _ _).mono fun _ _ q => ⟨trivial, q⟩).bind fun _ => (Keeps.modify (by exact fun _ => rfl)).bind fun _ => .ret _
  clear_value jp
  split_ifs
  · exact rest _ b s h
  exact Tri.lift (tr_next _ _ _) fun _ s' u => rest PUnit.unit _ s' ((h.still u).ready e)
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
  exacts [keeps_greeting _ _ _, keeps_dealing _ _, Keeps.bind (by cases key; exacts [.ret _, keeps_storing _ _]) fun _ => .got fun _ => keeps_sealing _ _, keeps_stopping _ _,
    .map _ (Quiet.keeps fun _ => quiet_tagged _ _ _ _ _), keeps_speaking _ _ _ _, .ret _]
theorem keeps_giving (i x) : Keeps (giving (W := D) i x) := fun b s h => Tri.got <|
  Tri.lift (Idles.serve (P := fun _ _ => True) (idle_mock i) _ b.chest rfl s trivial) fun ⟨⟨y, d⟩, c⟩ s' u => by
    refine Tri.bind (Q := fun _ b' s' => All (kern b') s') (Tr.ret ?_) fun _ => show Keeps _ from ?_
    · have := h.still u.2
      rwa [kern, ← u.1] at this
    split
    · split; exacts [.map _ (keeps_truly _ _ _ _ _ _), .ret _]
    · exact .ret _
theorem keeps_stepping (i x) : Keeps (stepping (W := D) i x) := by
  unfold stepping
  split
  · exact .got fun b => (Keeps.idle fun s u => (Idles.serve (P := fun _ _ => True) (idle_mock i) _ b.chest rfl s u).mono fun _ _ q => ⟨trivial, q.2⟩).bind fun _ =>
      (keeps_giving _ _).bind fun _ => .got fun _ => .got fun _ => .ret _
  · exact keeps_giving _ _
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
