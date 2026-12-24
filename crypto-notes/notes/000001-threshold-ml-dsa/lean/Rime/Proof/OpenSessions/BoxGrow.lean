import Rime.Proof.OpenSessions.BoxEq
import Rime.Proof.OpenSessions.BoxTwin
open Common.Hop
noncomputable section
namespace Rime.Sess.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {α : Type} (C' : PieceSet (setting ℓ W))

def Good (K : Kept ℓ W) : Prop := (∀ p v, K.cells p = some v → (.inl (p.1.pt p.2), p.1.digest v) ∈ K.log ∧ p ∈ K.shown) ∧
  ∀ gid j S sd, K.cells (.cm gid j S, sd) ≠ none → Hidden C' j S
structure Ext (K K' : Kept ℓ W) : Prop where
  log : K.log ⊆ K'.log
  shown : K.shown <:+ K'.shown
  passed : K.passed ⊆ K'.passed
  rows : K'.rows = K.rows
  keep : K'.shown.Nodup → ∀ p ∈ K.shown, K'.cells p = K.cells p
  good : Good C' K → Good C' K'
variable {C'} {K K' K'' : Kept ℓ W}
theorem Ext.refl (K : Kept ℓ W) : Ext C' K K := ⟨fun _ h => h, List.suffix_rfl, fun _ h => h, rfl, fun _ _ _ => rfl, id⟩
theorem Ext.trans (a : Ext C' K K') (b : Ext C' K' K'') : Ext C' K K'' :=
  ⟨fun _ h => b.log (a.log h), a.shown.trans b.shown, fun _ h => b.passed (a.passed h), b.rows.trans a.rows,
    fun n p hp => (b.keep n p (a.shown.subset hp)).trans (a.keep (n.sublist b.shown.sublist) p hp), fun x => b.good (a.good x)⟩
theorem Ext.apart (a : Ext C' K K') (h : K'.Apart) : K.Apart :=
  ⟨fun x hx y hy => h.1 x (a.log hx) y (a.log hy), h.2.sublist a.shown.sublist⟩
theorem ext_note (K : Kept ℓ W) (y d) : Ext C' K (K.note y d) :=
  ⟨fun _ h => List.mem_cons_of_mem _ h, List.suffix_rfl, fun _ h => h, rfl, fun _ _ _ => rfl,
    fun x => ⟨fun p v e => ⟨List.mem_cons_of_mem _ (x.1 p v e).1, (x.1 p v e).2⟩, x.2⟩⟩
theorem ext_next (K : Kept ℓ W) (n) : Ext C' K { K with next := n } :=
  ⟨fun _ h => h, List.suffix_rfl, fun _ h => h, rfl, fun _ _ _ => rfl, id⟩
theorem ext_pass (K : Kept ℓ W) (p) : Ext C' K { K with passed := p :: K.passed } :=
  ⟨fun _ h => h, List.suffix_rfl, fun _ h => List.mem_cons_of_mem _ h, rfl, fun _ _ _ => rfl, id⟩
def wrote (K : Kept ℓ W) (st : Stem ℓ W) (x : Seed) (v : st.Ans) : Kept ℓ W :=
  { K.show st x v with cells := update K.cells (st, x) (some v) }
theorem wrote_self (K : Kept ℓ W) (st x v) : (wrote K st x v).cells (st, x) = some v := by simp [wrote]
theorem wrote_ne (K : Kept ℓ W) {st x} (v) {p : Stem ℓ W × Seed} (h : p ≠ (st, x)) : (wrote K st x v).cells p = K.cells p := by
  simp [wrote, update_of_ne h]
theorem ext_wrote (K : Kept ℓ W) {st : Stem ℓ W} (x v) (h : ∀ gid j S, st = .cm gid j S → Hidden C' j S) :
    Ext C' K (wrote K st x v) := by
  refine ⟨fun _ h => List.mem_cons_of_mem _ h, List.suffix_cons _ _, fun _ h => h, rfl, fun n p hp => ?_, fun a => ⟨fun p u e => ?_, ?_⟩⟩
  · exact wrote_ne K v fun e => (List.nodup_cons.1 n).1 (by rwa [e] at hp)
  · by_cases c : p = (st, x)
    · subst c
      obtain rfl : v = u := Option.some.inj ((wrote_self K st x v).symm.trans e)
      exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · have := a.1 p u ((wrote_ne K v c).symm.trans e)
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
  · intro gid j S sd e
    by_cases c : ((.cm gid j S, sd) : Stem ℓ W × Seed) = (st, x)
    · exact h _ _ _ (congrArg Prod.fst c).symm
    · exact a.2 gid j S sd fun z => e ((wrote_ne K v c).trans z)
variable (C') in
abbrev Grows (p : M ℓ W (Low ℓ W) α) : Prop := ∀ K₀, Post (Ext C' K₀) p fun _ => Ext C' K₀
theorem grows_look (x) : Grows C' (look (left ℓ W) x) := fun _ => Post.look _ _ fun K y d e => e.trans (ext_note K y d)
theorem grows_mu (k msg) : Grows C' (muOf (left ℓ W).f k msg) := fun _ => Post.muOf _ _ _ fun K y d e => e.trans (ext_note K y d)
theorem grows_number (n) : Grows C' (number n) := fun _ K e => e.trans (ext_next K _)
theorem grows_close (st x n) : Grows C' ((left ℓ W).close st x n) := fun _ => Post.up _
theorem grows_show {st : Stem ℓ W} (n v) (h : ∀ gid j S, st = .cm gid j S → Hidden C' j S) : Grows C' ((left ℓ W).show st n v) :=
  fun _ K e x => e.trans (ext_wrote K x v h)
theorem grows_pure (a : α) : Grows C' (pure a) := fun _ => Post.pure fun _ e => e
variable (G : Group (setting ℓ W)) (a : Share (setting ℓ W))
theorem grows_offer : Grows C' (offer (left ℓ W) G a) := fun K =>
  (Post.up _).bind fun _ => (grows_number _ K).bind fun _ =>
    (Post.each fun _ => (grows_close _ _ _ K).bind fun _ => (grows_close _ _ _ K).bind fun _ => grows_pure _ K).bind fun _ =>
      (grows_look _ K).bind fun _ => grows_pure _ K
theorem grows_commit (o salt S) : Grows C' (commit (left ℓ W) C' G a o salt S) := fun K => by
  unfold commit
  refine Post.bind (grows_look _ K) fun tau => ?_
  refine Post.bind (Post.each fun k => Post.ask _ (.nonce tau k)) fun _ => ?_
  refine Post.bind (Post.up _) ?_
  rintro ⟨a, b, c, d⟩
  refine Post.ite (fun _ => (grows_number _ K).bind fun _ => Post.ite (fun _ => ?_) fun _ => ?_) fun _ => grows_pure _ K
  · exact (grows_close _ _ _ K).bind fun _ => grows_pure _ K
  · exact (grows_look _ K).bind fun _ => grows_pure _ K
theorem grows_audit (k : Tok ℓ W) (l : List (Index ℓ)) : Grows C' (l.mapM fun j : Index ℓ =>
    (left ℓ W).show (.ns G.gid a.i j) (k.o.no + 2 * j) ((k.o.cell j).1.1, xorPair (k.pair j) (k.mask j))) :=
  fun K => Post.mapM fun _ _ => grows_show _ _ (fun _ _ _ e => by cases e) K
theorem grows_shows (k pick) : Grows C' (shows (left ℓ W) C' G a k pick) := fun K =>
  Post.ite (fun h => (grows_show _ _ (fun _ _ _ e => by cases e; exact h) K).bind fun _ =>
      (grows_audit G a k _ K).bind fun _ => grows_pure _ K)
    fun _ => (grows_pure _ K).bind fun _ => (grows_audit G a k _ K).bind fun _ => grows_pure _ K
theorem shows_hidden (k : Tok ℓ W) (pick) (h : Hidden C' a.i k.S) (K : Kept ℓ W) :
    Leaves (fun r => Ext C' (wrote K (.cm G.gid a.i k.S) r.1.1 (k.cm, fun j => k.sw j - (k.hv j).wrap)) r.2)
      (shows (left ℓ W) C' G a k pick K) := by
  unfold shows; rw [if_pos h]
  refine leaves_bind (P := fun r : Seed × Kept ℓ W => r.2 = wrote K (.cm G.gid a.i k.S) r.1 (k.cm, fun j => k.sw j - (k.hv j).wrap))
    (fun _ => rfl) ?_
  rintro ⟨x, K₁⟩ e; dsimp only at e; subst e
  exact leaves_bind (grows_audit (C' := C') G a k _ _ _ (Ext.refl _)) fun _ e => e
theorem grows_outcomes (k c fl r) : Grows C' (outcomes (left ℓ W) G a k c fl r) := fun K => by
  refine Post.each fun j => ?_
  rcases r j with _ | ⟨p, _ | _ | _⟩
  · exact grows_pure _ K
  · exact grows_pure _ K
  · exact Post.map (P'' := fun _ => Ext C' K) (grows_show _ _ (fun _ _ _ e => by cases e) K)
  · exact grows_pure _ K
theorem grows_looks (k : Tok ℓ W) (c : Cont ℓ) (sd : Parties ℓ → Seed) : Grows C' (each (M := M ℓ W (Low ℓ W)) ℓ.n fun j =>
    if j ∈ k.S.1 then look (left ℓ W) (.cm G.gid j k.S (sd j)) else pure (c.cms j, 0)) :=
  fun K => Post.each fun _ => Post.ite (fun _ => grows_look _ K) fun _ => grows_pure _ K
theorem grows_step (room x s) : Grows C' (step (left ℓ W) C' G a room x s) := fun K => by
  have pu {β : Type} (b : β) := grows_pure (C' := C') b K
  cases x <;> unfold step <;> dsimp only
  · exact Post.ite (fun _ => (grows_offer G a K).bind fun _ => pu _) fun _ => pu _
  · split
    · refine Post.ite (fun _ => (grows_commit G a _ _ _ K).bind ?_) fun _ => pu _
      rintro (_ | k)
      · exact pu _
      · exact (grows_offer G a K).bind fun _ => pu _
    · exact pu _
  · split
    · refine Post.ite (fun _ => Post.ite (fun _ => (grows_mu _ _ K).bind fun _ => (grows_look _ K).bind fun _ =>
        Post.ite (fun _ => (Post.up _).bind ?_) fun _ => pu _) fun _ => pu _) fun _ => pu _
      rintro (_ | sig)
      · exact pu _
      · refine Post.ite (fun _ => Post.bind (P' := fun _ => Ext C' K) (Post.up _) ?_) fun _ => (pu _).bind ?_ <;> rintro (_ | k)
        exacts [pu _, (grows_shows G a _ _ K).bind fun _ => pu _, pu _, (grows_shows G a _ _ K).bind fun _ => pu _]
    · exact pu _
  · split
    · refine Post.ite (fun _ => (grows_looks G _ _ _ K).bind fun _ => Post.ite (fun _ => ?_) fun _ => pu _) fun _ => pu _
      refine Post.bind (P' := fun _ => Ext C' K) (fun K' e => e.trans (ext_pass K' _)) fun _ => ?_
      refine Post.bind (P' := fun _ => Ext C' K) (Post.each fun _ => Post.ask (left ℓ W) (.floor _ _ _)) fun _ => ?_
      refine (Post.up _).bind fun _ => ?_
      exact Post.ite (fun _ => (grows_outcomes G a _ _ _ _ K).bind fun _ => pu _) fun _ => pu _
    · exact pu _
theorem leaves_ite {Q : Type} {R : Q → Type} {P : α → Prop} {c : Prop} [Decidable c] {p q : Prog Q R α} (a : Leaves P p)
    (b : Leaves P q) : Leaves P (if c then p else q) := by split <;> assumption
def Doom (s : State ℓ W) : Prop := s.lost = true ∨ ¬ s.kept.Apart
theorem doom_stays (x) {s : State ℓ W} (d : Doom s) : Leaves (fun r => Doom r.2) (answer (left ℓ W) C' x s) := by
  cases x with
  | s x => exact leaves_map _ fun _ => d
  | f y => exact leaves_map _ fun _ => d
  | tries => exact leaves_ite (leaves_map _ fun _ => d) d
  | deal img =>
    by_cases h : ∃ x, s.star = some (some x) ∧ s.img = none
    · obtain ⟨x, a, b⟩ := h; rw [answer_deal _ _ _ a b]; exact leaves_map _ fun _ => d
    · rw [answer_deal_none _ _ _ fun x a b => h ⟨x, a, b⟩]; exact d
  | load i E k =>
    by_cases h : ∃ x img, s.star = some (some x) ∧ s.img = some img
    · obtain ⟨x, img, a, b⟩ := h; rw [answer_load _ _ _ _ _ a b]
      refine leaves_ite (leaves_ite (leaves_map _ fun ok => ?_) (.inl rfl)) d
      unfold loaded; dsimp only; split
      · exact d
      · exact .inl rfl
    · rw [answer_load_none _ _ _ _ _ fun x a => Option.eq_none_iff_forall_ne_some.2 fun img b => h ⟨x, img, a, b⟩]; exact d
  | name gid vs =>
    rw [answer_name]; show Doom (s.img.elim s _)
    cases s.img
    · exact d
    · show Doom (named ..); unfold named; split <;> exact d
  | request i l free x =>
    rcases hg : s.group with _ | G
    · rw [answer_request_none _ _ _ _ _ _ (.inl hg)]; exact d
    rcases he : s.shares i with _ | E
    · rw [answer_request_none _ _ _ _ _ _ (.inr he)]; exact d
    rw [answer_request _ _ _ _ _ _ hg he]
    refine leaves_fmap (leaves_mono (grows_step (C' := C') _ _ _ _ _ s.kept _ (Ext.refl _)) fun r e => ?_)
    exact d.imp (fun h => by simp [h]) fun h a => h (e.apart a)
end Rime.Sess.Box
