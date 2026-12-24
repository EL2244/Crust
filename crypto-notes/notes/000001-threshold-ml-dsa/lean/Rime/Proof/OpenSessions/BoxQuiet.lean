import Rime.Proof.OpenSessions.BoxRel
import Rime.Proof.OpenSessions.Own
noncomputable section
namespace Rime.Sess.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {α : Type} (g : Table ℓ W) (C' : PieceSet (setting ℓ W))
theorem leaves_fixed {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) :
    ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
abbrev Other (ℓ : Line) (W : World ℓ.n) := Option (Tok ℓ W × Option (Cont ℓ))
abbrev Res (x : Req ℓ W) := ((Option x.Rep × Link ℓ W × List (Note (setting ℓ W))) × Bool) × Kept ℓ W
def Ends (s : State ℓ W) (L : Links ℓ W) (l : Parties ℓ × ℕ × ℕ) {x : Req ℓ W} (a : Res x) (r : Res x × Held ℓ) : Prop :=
  a.1.1.1 = r.1.1.1.1 ∧ a.1.1.2.2 = r.1.1.1.2.2 ∧ r.1.2 = a.2.at r.2.1.bound.length ∧
    ∃ y, Core g C' y (after s l a.1.1.2.1 a.1.1.2.2 (s.lost || a.1.2) a.2) (update L l r.1.1.1.2.1) r.2.1
structure Asked (y : ℕ → Ghost ℓ W) (s : State ℓ W) (L : Links ℓ W) (b : Tries.State ℓ) (G : Group (setting ℓ W))
    (E : PieceSet (setting ℓ W) → Pair) (l : Parties ℓ × ℕ × ℕ) (off : Option (Off ℓ)) (o o' : Other ℓ W) : Prop where
  core : Core g C' y s L b
  group : s.group = some G
  share : s.shares l.1 = some E
  link : s.links l = ⟨off, o⟩
  link' : L l = ⟨off, o'⟩
abbrev Runs (s : State ℓ W) (L : Links ℓ W) (l : Parties ℓ × ℕ × ℕ) {x : Req ℓ W} (p : PMF (Res x)) (q : PMF (Res x × Held ℓ)) : Prop :=
  Le p q (Ends g C' s L l) fun a => ¬ a.2.Apart
def Steps (s : State ℓ W) (L : Links ℓ W) (b : Tries.State ℓ) (won : Bool) (G : Group (setting ℓ W)) (E : PieceSet (setting ℓ W) → Pair)
    (l : Parties ℓ × ℕ × ℕ) (off : Option (Off ℓ)) (o o' : Other ℓ W) (free : Bool) (x : Req ℓ W) : Prop :=
  Runs g C' s L l (fixed g (step (left ℓ W) C' G ⟨l.1, s.ks l.1, E⟩ (roomOf s G free) x ⟨off, o⟩ s.kept))
    (lawWith (host g) (step caller C' G ⟨l.1, s.ks l.1, blind C' l.1 E⟩ (roomOf s G free) x ⟨off, o'⟩ (s.kept.at b.bound.length)) (b, won))
variable {g C'} {y : ℕ → Ghost ℓ W} {s : State ℓ W} {L : Links ℓ W} {won free : Bool} {b : Tries.State ℓ} {G : Group (setting ℓ W)}
  {E : PieceSet (setting ℓ W) → Pair} {l : Parties ℓ × ℕ × ℕ} {off : Option (Off ℓ)} {o o' : Other ℓ W} {K : Kept ℓ W}
theorem Asked.body (h : Asked g C' y s L b G E l off o o') : Body g C' G y s L b.bound := h.core.body G h.group
theorem Asked.pairs (h : Asked g C' y s L b G E l off o o') : Pairs g C' G E s.kept b.bound y l.1 o o' := by
  simpa [h.share, h.link, h.link'] using h.body.links l
theorem Asked.quiet (h : Asked g C' y s L b G E l off o o') (a : Ext C' s.kept K) {x : Req ℓ W} {rep : Option x.Rep} {f u u' notes z z'}
    (no : ∀ S ct msg, .bind S ct msg ∉ notes) (link : (u = o ∧ u' = o') ∨ (u' = u ∧ Plain C' l.1 u)) :
    ¬ K.Apart ∨ Ends g C' s L l (((rep, ⟨f, u⟩, notes), z), K) ((((rep, ⟨f, u'⟩, notes), z'), K.at b.bound.length), b, won) := by
  refine (Classical.em _).symm.imp id fun n => ⟨rfl, rfl, rfl, y, h.core.quiet h.group a n.2 (fun S ct msg m => absurd m (no S ct msg)) ?_ rfl ?_⟩
  · rw [contents_quiet no]; exact h.body.few
  · rwa [h.link, h.link']
theorem plain_none (i : Parties ℓ) : Plain C' i none := nofun
theorem Asked.stay (h : Asked g C' y s L b G E l off o o') {x : Req ℓ W} : Runs g C' s L l (x := x) (.pure (((none, ⟨off, o⟩, []), false), s.kept))
    (.pure ((((none, ⟨off, o'⟩, []), false), s.kept.at b.bound.length), b, won)) :=
  Le.pure (h.quiet (Ext.refl _) (fun _ _ _ => List.not_mem_nil) (.inl ⟨rfl, rfl⟩))
theorem Asked.gone (h : Asked g C' y s L b G E l off o o') (a : Ext C' s.kept K) {x : Req ℓ W} :
    Runs g C' s L l (x := x) (.pure (((none, ⟨off, none⟩, []), false), K))
      (.pure ((((none, ⟨off, none⟩, []), false), K.at b.bound.length), b, won)) :=
  Le.pure (h.quiet a (fun _ _ _ => List.not_mem_nil) (.inr ⟨rfl, plain_none _⟩))
theorem runs_ite {x : Req ℓ W} {c : Prop} [Decidable c] {p q : M ℓ W (Low ℓ W) _} {p' q' : M ℓ W (Up ℓ W) _} {K K' t}
    (a : c → Runs g C' s L l (x := x) (fixed g (p K)) (lawWith (host g) (p' K') t))
    (b : ¬ c → Runs g C' s L l (x := x) (fixed g (q K)) (lawWith (host g) (q' K') t)) :
    Runs g C' s L l (x := x) (fixed g ((if c then p else q) K)) (lawWith (host g) ((if c then p' else q') K') t) := by
  split
  · exact a ‹_›
  · exact b ‹_›
theorem grown {p : M ℓ W (Low ℓ W) α} (h : Grows C' p) {K₀ : Kept ℓ W} (a : Ext C' K₀ K) {r} (hr : r ∈ (fixed g (p K)).support) :
    Ext C' K₀ r.2 := leaves_fixed (h K₀ K a) r hr
theorem steps_offer (h : Asked g C' y s L b G E l off o o') : Steps g C' s L b won G E l off o o' free .offer :=
  runs_ite (fun _ => (twin_offer g G _ _ _ _).then fun _ hr =>
    Le.pure (h.quiet (grown (grows_offer G _) (Ext.refl _) hr) (by simp) (.inl ⟨rfl, rfl⟩))) fun _ => h.stay
theorem steps_commit (h : Asked g C' y s L b G E l off o o') (u salt S) : Steps g C' s L b won G E l off o o' free (.commit u salt S) := by
  cases off with
  | none => exact h.stay
  | some f =>
    refine runs_ite (fun _ => (twin_commit g C' G _ _ _ _ _ _ _).then ?_) fun _ => h.stay
    rintro ⟨_ | k, K⟩ hr <;> have a := grown (grows_commit G _ _ _ _) (Ext.refl _) hr
    · exact Le.pure (h.quiet a (by simp) (.inl ⟨rfl, rfl⟩))
    · exact (twin_offer g G _ _ _ _).then fun _ hr => Le.pure (h.quiet (grown (grows_offer G _) a hr) (by simp) (.inr ⟨rfl, nofun⟩))
theorem room_bind (s : State ℓ W) (G free ct) : (roomOf s G free).bind ct = true ↔
    ct ∈ sessionIds (G := setting ℓ W) s.log ∨ #(sessionIds (G := setting ℓ W) s.log) < W.qS := by
  simp only [roomOf, room, under_map, decide_eq_true_eq]
theorem few_bind (h : #(sessionIds (G := setting ℓ W) s.log) ≤ W.qS) {ct} (r : (roomOf s G free).bind ct = true) (i S msg) :
    #(sessionIds (G := setting ℓ W) ([Note.bind S ct msg].map (i, ·) ++ s.log)) ≤ W.qS := by
  rw [contents_bind]; rcases (room_bind ..).1 r with r | r
  · rwa [insert_eq_of_mem r]
  · exact (card_insert_le ..).trans r
theorem mu_logged (G : Group (setting ℓ W)) (msg) {r} (hr : r ∈ (fixed g ((muOf (left ℓ W).f G.pk msg : M ℓ W _ _) K)).support) :
    (.inr (tr g G ++ msg), r.1) ∈ r.2.log := by
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact List.mem_cons_self
theorem ct_logged (gid mu S pick cms sealed) {r} (hr : r ∈ (fixed g (look (left ℓ W) (.ct gid mu S pick cms sealed) K)).support) :
    (.inl (.ct gid mu S pick cms sealed), r.1) ∈ r.2.log :=
  leaves_fixed (P := fun r : Dig × Kept ℓ W => (.inl (.ct gid mu S pick cms sealed), r.1) ∈ r.2.log)
    (Hop.leaves_map _ fun _ => List.mem_cons_self) r hr
end Rime.Sess.Box
