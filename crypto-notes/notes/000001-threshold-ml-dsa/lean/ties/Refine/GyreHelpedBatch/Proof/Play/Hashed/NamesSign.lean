import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesSignMove
/-! # Each spot is used once: the rounds of signing -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {T T' : Tab c} {B B' : Back c}

variable {t₁ t₂ : Trace c} {w : Where c}

theorem osign_place {z : Holder c} {n h} (e : z.held[z.place n]? = some h) : h.1 = n := by
  obtain ⟨lt, e'⟩ := List.getElem?_eq_some_iff.1 e
  unfold Holder.place at lt e'
  have := List.findIdx_getElem (w := lt)
  rw [e'] at this
  exact @of_decide_eq_true _ (_) this
theorem osign_leaf {α β : Type} {P : β → Prop} {p : Host c α} {f : α → Host c β} (h : Leaves P (p >>= f)) : ∃ a, Leaves P (f a) := by
  induction p with
  | ret a => exact ⟨a, h⟩
  | draw l k ih => exact ih l.support_nonempty.some (h _)
  | ask x k ih => rcases x with y | x; exacts [y.elim, ih (Oracle.law x).support_nonempty.some (h _)]
theorem osign_held (m : Mirror D ω k t B) {i r z n n' S sg a} (hz : k.signers i r = some z) (e : z.held[z.place n]? = some (n', S, sg))
    (ha : k.attempt i r n = some a) : n' = n ∧ (holderKey GyreHelped.expand slots (tableOf ω B.C) B.s i r).isSome ∧
      ∃ d, HeldOk D k B.s i r (n, S, sg) a d := by
  obtain rfl : n' = n := osign_place e
  obtain ⟨-, key, -, hd, -⟩ := (m.good _ (.refl _)).signers.ok i r z hz
  obtain ⟨a', d, H⟩ := hd _ (List.mem_of_getElem? e)
  obtain rfl : a' = a := Option.some.inj (H.named.1.symm.trans ha)
  exact ⟨rfl, key, d, H⟩
theorem osign_share {ok : Oracle c.p lock → Prop} (h : ∀ lab g b j, ok (.stream lab g b j)) (a j named) :
    AsksOnly ok (shareOf (Q := W.Q) (R := W.R) a j named) := by
  have all {n} {f : Fin n → Host c (Share c.N)} (hf : ∀ i, AsksOnly ok (f i)) : AsksOnly ok (each n f) := by
    induction n with
    | zero => trivial
    | succ n ih => exact (hf 0).bind fun _ => (ih fun i => hf _).bind fun _ => trivial
  refine (all fun b => ?_).bind fun _ => trivial
  split_ifs
  exacts [trivial, ⟨h _ _ _ _, fun _ => trivial⟩, trivial]
/-- The tests of a request to a signer. -/
theorem osign_party (o : Once D k t B) (st : Stable k k') {i r fits f v nm bd}
    (g : Go D.u false (serveT (serve ω w) (toParty k (k.signers i r) fits (fun _ => True) f) B) t ((v, k'), B') t₁) (l : Later D.u t t')
    (e : t' = { t₁ with named := nm, bad := bd }) : Once D k' t' B' ∨ ∃ z, k.signers i r = some z ∧ Go D.u false (serveT (serve ω w) (f z) B) t ((v, k'), B') t₁ := by
  unfold toParty at g
  split at g
  · rename_i z hz
    by_cases c : fits
    · rw [if_neg (not_not.2 c), if_pos trivial] at g; exact .inr ⟨z, hz, g⟩
    · rw [if_pos c] at g; obtain ⟨e', rfl, rfl⟩ := serves_pure.1 g; cases e'; exact .inl (osign_idle o l e st)
  · obtain ⟨e', rfl, rfl⟩ := serves_pure.1 g; cases e'; exact .inl (osign_idle o l e st)
variable [Wide]
theorem once_round1 (i r msg b h) : OnceStep D (.inl ⟨.round1 i r msg b, h⟩) := by
  intro ω k B t v k' B' t' m m' st o g nb
  have l : Later D.u t t' := steady_later.step _ _ _ _ _ _ _ g
  obtain ⟨t₀, t₁, g0, g1, l1, -, nm, bd, e⟩ := osign_step g
  obtain rfl : t = t₀ := (go_pure.1 g0).2
  have W := steady_later (u := D.u).whereOf (τ := false) D.zero k (.inl ⟨.round1 i r msg b, h⟩)
  have idle {x} (g : Go D.u false (serveT (serve ω (whereOf D.zero k (.inl ⟨.round1 i r msg b, h⟩))) (pure (x, k)) B) t ((v, k'), B') t₁) : Once D k' t' B' := by
    obtain ⟨e', rfl, rfl⟩ := serves_pure.1 g; cases e'; exact osign_idle o l e st
  rcases osign_party o st g1 l e with done | ⟨z, hz, g2⟩
  · exact done
  unfold round1 at g2
  split at g2
  · exact idle g2
  rename_i n named rd
  split_ifs at g2
  · exact idle g2
  split at g2
  swap; · exact idle g2
  rename_i n' S a hp ha
  obtain ⟨-, -, d, H⟩ := osign_held m hz hp ha
  refine osign_forward m m' st o hz g2 l1 e W fun u t₂ ask g3 l2 up => ?_
  obtain ⟨-, g4⟩ := (go_back rfl rfl).1 g3
  refine osign_asks m' st o (H.named.2.2.mono st) (lk := none) (msg := msg) (.inl ⟨rfl, rfl⟩) ?_ W nofun ask (.refl _) ?_ (fun _ f => .inl f) up g4 (.refl _) l2
  · simp only [whereOf, rd, H.named.2.1]; exact ⟨trivial, trivial, rfl, nofun⟩
  · simp only [Engine.answer, answerWith]
    split
    · split_ifs
      · exact (osign_share (fun _ _ _ _ => .inr (.inl ⟨_, _, _, _, rfl⟩)) _ _ _).bind fun _ => ⟨.inl rfl, fun _ => trivial⟩
      · trivial
    · trivial
theorem once_round2 (i r b h) : OnceStep D (.inl ⟨.round2 i r b, h⟩) := by
  intro ω k B t v k' B' t' m m' st o g nb
  have l : Later D.u t t' := steady_later.step _ _ _ _ _ _ _ g
  obtain ⟨t₀, t₁, g0, g1, l1, -, nm, bd, e⟩ := osign_step g
  obtain rfl : t = t₀ := (go_pure.1 g0).2
  have W := steady_later (u := D.u).whereOf (τ := false) D.zero k (.inl ⟨.round2 i r b, h⟩)
  have idle {x} (g : Go D.u false (serveT (serve ω (whereOf D.zero k (.inl ⟨.round2 i r b, h⟩))) (pure (x, k)) B) t ((v, k'), B') t₁) : Once D k' t' B' := by
    obtain ⟨e', rfl, rfl⟩ := serves_pure.1 g; cases e'; exact osign_idle o l e st
  rcases osign_party o st g1 l e with done | ⟨z, hz, g2⟩
  · exact done
  unfold round2 at g2
  split at g2
  · exact idle g2
  rename_i n e₁ rd
  split at g2
  swap; · exact idle g2
  rename_i n' S msg a hp ha
  obtain ⟨-, -, d, H⟩ := osign_held m hz hp ha
  refine osign_forward m m' st o hz g2 l1 e W fun u t₂ ask g3 l2 up => ?_
  obtain ⟨-, g4⟩ := (go_back rfl rfl).1 g3
  refine osign_asks m' st o (H.named.2.2.mono st) (lk := none) (msg := msg) (.inr (.inl ⟨e₁, rfl, rfl⟩)) ?_ W nofun ask (.refl _) ?_ (fun _ f => .inl f) up g4 (.refl _) l2
  · simp only [whereOf, rd, hz, hp, H.named.2.1]; exact ⟨trivial, trivial, rfl, nofun⟩
  · simp only [Engine.answer, answerWith]
    split
    · rename_i h3 _
      obtain rfl := Option.some.inj (H.stage.1.symm.trans h3)
      split_ifs
      · exact AsksOnly.bind trivial fun _ => (osign_share (fun _ _ _ _ => .inr (.inl ⟨_, _, _, _, rfl⟩)) _ _ _).bind fun _ => ⟨.inl rfl, fun _ => trivial⟩
      · trivial
    · trivial
theorem once_round3 (i r b h) : OnceStep D (.inl ⟨.round3 i r b, h⟩) := by
  intro ω k B t v k' B' t' m m' st o g nb
  have l : Later D.u t t' := steady_later.step _ _ _ _ _ _ _ g
  obtain ⟨t₀, t₁, g0, g1, l1, -, nm, bd, e⟩ := osign_step g
  obtain rfl : t = t₀ := (go_pure.1 g0).2
  have W := steady_later (u := D.u).whereOf (τ := false) D.zero k (.inl ⟨.round3 i r b, h⟩)
  have idle {x} (g : Go D.u false (serveT (serve ω (whereOf D.zero k (.inl ⟨.round3 i r b, h⟩))) (pure (x, k)) B) t ((v, k'), B') t₁) : Once D k' t' B' := by
    obtain ⟨e', rfl, rfl⟩ := serves_pure.1 g; cases e'; exact osign_idle o l e st
  rcases osign_party o st g1 l e with done | ⟨z, hz, g2⟩
  · exact done
  unfold round3 at g2
  split at g2
  · exact idle g2
  rename_i n psi psi' rd
  split at g2
  swap; · exact idle g2
  rename_i n' S msg e₁ a hp ha
  obtain ⟨-, key, d, H⟩ := osign_held m hz hp ha
  refine osign_forward m m' st o hz g2 l1 e W fun u t₂ ask g3 l2 up => ?_
  have run := H.named.2.1
  have nm' := H.named.2.2.mono st
  have hw : let w := whereOf D.zero k (.inl ⟨.round3 i r b, h⟩)
      w.link = linkAt n msg [ofFn psi ++ ofFn psi', ofFn e₁] ∧ w.run = some a.1.rid.run ∧ w.labelIn = pure none ∧
      ∀ y, w.lockIn y = (lockInp · y.2.1 y.2.2) <$> linkAt n msg [ofFn psi ++ ofFn psi', ofFn e₁] := by
    simp only [whereOf, rd, hz, hp, run]; exact ⟨trivial, trivial, rfl, fun _ => trivial⟩
  obtain ⟨nmd, took, -⟩ := H.took
  obtain ⟨⟨sk, rho, tk⟩, hk⟩ := Option.isSome_iff_exists.1 key
  have shape (g) : AsksOnly (fun x => x = .pad3 (a, msg, e₁, psi, psi') ∨ (∃ lab g b j, x = .stream lab g b j) ∨
        ∃ y ∈ some (((a, msg, e₁, psi, psi'), i, g) : GIn c.p lock), x = .g y) (answerAt g (tableOf ω B.C) (.round3 a i psi psi') B.s) ∧
      Leaves (fun y => (y.2.v3 a i).isSome) (answerAt g (tableOf ω B.C) (.round3 a i psi psi') B.s) := by
    simp only [answerAt, took, H.pub, H.stage.1, H.stage.2.1, H.stage.2.2, run, hk, GyreHelped.Stage.msg, GyreHelped.Stage.reply, if_true]
    refine ⟨AsksOnly.bind trivial fun _ => ?_, leaves_bind_all _ fun _ => ?_⟩ <;> split_ifs
    · exact ⟨.inr (.inr ⟨_, rfl, rfl⟩), fun _ => ⟨.inl rfl, fun _ =>
        (osign_share (fun _ _ _ _ => .inr (.inl ⟨_, _, _, _, rfl⟩)) _ _ _).bind fun _ => trivial⟩⟩
    · trivial
    · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => by simp only [pure, Leaves, update_self, Option.isSome_some]
    · simp only [pure, Leaves, update_self, Option.isSome_some]
  obtain ⟨-, g, t₃, g4, cs⟩ := go_third g3
  have l3 : Later D.u t₃ t₂ := steady_later.serve (steady_later.cached W) _ _ _ _ _ g4
  rcases cs with ⟨-, dd, t₄, y, t₅, g5, g6, -, e3⟩ | ⟨no, rfl, rfl⟩
  · rw [hw.1] at g5
    rw [hw.2.1] at g6 e3
    obtain ⟨rfl, ch, pl⟩ := osign_linkAt g5
    obtain ⟨-, rfl⟩ := go_fresh.1 g6
    have l4 : Later D.u (t₄.taken (.hid a.1.rid.run (.val (label "draw", [zeroKey, linkOf D n msg [ofFn psi ++ ofFn psi', ofFn e₁], le 4 i])))) t₃ :=
      e3 ▸ steady_later.bad _ _
    have l5 := (steady_later.taken t₄ _).trans (l4.trans (l3.trans l2))
    have ch' := ch.mono l5.read.subset
    have hi : i ∉ c.Cs := ((m.good _ (.refl _)).signers.ok i r z hz).1
    have u1 := (pl.upto _ _ _ up).takenHid m' ⟨((shaped_own (a := ⟨0, by have := c.valid.2.2.1; omega⟩) (y := [])).1 hi).1, rfl⟩
      (pl.fresh ▸ osign_oldSeed m' st o l.read.subset nm' ch' H.stage.2.2)
      (.inr (.inr (.inr ⟨a, n, S, msg, _, i, nm', ch', rfl, (cached_under g4).2.leaves (shape g).2, rfl⟩)))
    refine osign_asks m' st o nm' (.inr (.inr ⟨e₁, psi, psi', rfl, rfl⟩)) ⟨hw.1, hw.2.1, hw.2.2.1, fun y _ => hw.2.2.2 y⟩ W ?_ ask
      (pl.later.trans ((steady_later.taken t₄ _).trans l4)) (shape g).1 ?_ (by rw [e3]; exact u1.flags _ _) g4 (.refl _) l2
    · rintro _ ⟨⟩
      refine ⟨⟨rfl, rfl, rfl⟩, run ▸ Notes.attempt_mono st ha, fun f => (l3.trans l2).good nb ?_⟩
      rw [e3] at f ⊢
      exact .inr ⟨rfl, u1.clean, f⟩
    · rw [e3]
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      exacts [.inr ⟨_, _, rfl⟩, .inl (pl.fresh ▸ hs)]
  · have quiet : ∃ s', answerAt 0 (tableOf ω B.C) (.round3 a i psi psi') B.s = pure (none, s') := by
      have := not_not.1 no
      simp only [answerAt, took, H.pub, H.stage.1, H.stage.2.1, H.stage.2.2, run, hk, GyreHelped.Stage.msg, GyreHelped.Stage.reply, if_true] at this ⊢
      change Leaves _ (ite _ _ _) at this
      change ∃ s', ite _ _ _ = _
      split_ifs at this ⊢
      · obtain ⟨_, this⟩ := osign_leaf this
        obtain ⟨_, this⟩ := osign_leaf this
        obtain ⟨_, this⟩ := osign_leaf this
        cases this
      · exact ⟨_, rfl⟩
    obtain ⟨s', q⟩ := quiet
    rw [q] at g4
    exact (serves_pure.1 g4).2.2 ▸ up
end Refine.GyreHelpedBatch.Play.Hashed
