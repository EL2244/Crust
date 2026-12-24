import Refine.GlazeNamed.Proof.Carried.Plain
import Refine.GlazeNamed.Proof.Game.Links
import Refine.GlazeNamed.Proof.Game.Ready
import Refine.Glaze.Proof.Honest.Read
/-! # A step of a pool's round -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G} {α : Type}

theorem prog_H (X : Outer) (d i S B f) {l : String} (h : l ≠ "glaze/commit") : (programsFor (Y := Y) X d i S B f).H l = X.H l :=
  funext fun _ => funext fun _ => if_neg fun c => h c.1
theorem prog_digest (X : Outer) (d i S B f) {l : String} (h : l ≠ "glaze/commit") (x) :
    digest (programsFor (Y := Y) X d i S B f).H l x = digest X.H l x := by unfold digest stream; rw [prog_H X d i S B f h]
theorem anyOf_some {P : α → Prop} {a} (h : anyOf P = some a) : P a := by
  unfold anyOf at h
  split at h
  · cases h; exact Exists.choose_spec ‹_›
  · cases h
theorem anyOf_none {P : α → Prop} (h : anyOf P = none) (a) : ¬ P a := fun c => by rw [anyOf, dif_pos ⟨a, c⟩] at h; cases h
theorem feed_via {Q Q' γ : Type} {A : Q → Type} {A' : Q' → Type} (v : ℕ → γ) (h : Q → Q') (e : ∀ x, A' (h x) → A x) (p : Prog Q A α) (n : ℕ) :
    feed v (p.via fun x => .ask (h x) fun r => .ret (e x r)) n = (feed v p n).via fun x => .ask (h x) fun r => .ret (e x r) := by
  induction p generalizing n with
  | ret a => rfl
  | draw p k ih =>
    rw [Prog.via, feed, feed]; split
    · exact ih _ _
    · exact congrArg (Prog.draw p) (funext fun b => ih b n)
  | ask x k ih => exact congrArg (Prog.ask (h x)) (funext fun r => ih _ n)

/-- Steps 2 to 7 on the round id. -/
def roundProg (i : Party Y.ρ) (s : State₂ Y.G) (id : B32) (x : In₂ Y.G) : Calls₂ Y.G (Said₂ Y.G × State₂ Y.G) :=
  (s.2 id).elim (pure (.inner .refused, s)) fun p => do
    let tr ← Common.take 64 <$> call (R := Two (Hashes₂ Y.G) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
    (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x
section
variable (u : Streams.Supply (Γ := Y.G) Y.N) (i : Party Y.ρ) (run : ℕ) (s : State₂ Y.G) (t : Y.Store)
theorem serve_up {σ : Type} (H : (y : ((Bytes ⊕ Ora Y.G ⊕ Ora₂ Y.G) ⊕ Ask₂ Y.G) ⊕ Inner Y.G) → σ → Calls₂ Y.G (Steps.Ans Y.G y × σ))
    (hH : ∀ y t, H (.inl y) t = (·, t) <$> call y) (p : Calls₂ Y.G α) (t : σ) :
    (p.via fun y => call (R := Steps.Ans Y.G) (.inl y)).serve H t = (·, t) <$> p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih =>
    show (H (.inl x) t).bind _ = _
    rw [hH]
    exact congrArg (Prog.ask x) (funext ih)
theorem step₂_round (id x) (h : outer i (.inr x) s = (roundProg i s id x).via fun y => call (R := Steps.Ans Y.G) (.inl y)) :
    Streams.step₂ u i run (.inr x) s t = (·, t) <$> feed u.secrets (roundProg i s id x) 0 := by
  rw [Streams.step₂, h]
  exact (congrArg (Prog.serve _ · t) (feed_via u.secrets Sum.inl (fun _ r => r) _ 0)).trans (serve_up _ (fun _ _ => rfl) _ t)
theorem noDraw_via {p : Calls₂ Y.G α} (h : Common.NoDraw p) : Common.NoDraw (p.via fun y => call (R := Steps.Ans Y.G) (.inl y)) := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask x k ih => exact fun r => ih r (h r)
theorem step₂_ready (id x) (h : Common.NoDraw (roundProg i s id (.pool7 id x))) : Streams.step₂ u i run (.inr (.pool7 id x)) s t =
    roundProg i s id (.pool7 id x) >>= fun r => (fun r => ((.inner r.1.1, r.1.2), r.2)) <$> inner₅ i u run (fun _ => none) (.inr (.ready id)) r.2 t := by
  rw [Streams.step₂]
  show Prog.serve _ (feed u.secrets (((roundProg i s id (.pool7 id x)).via fun y => call (R := Steps.Ans Y.G) (.inl y)) >>= _) 0) t = _
  rw [feed_after _ _ (noDraw_via h), Common.serve_seq, serve_up _ (fun _ _ => rfl)]
  exact Play.assoc _ _ _
end
/-- The digest of the public key on the table. -/
def trAt (g : Y.Tables) (k : Public) : Bytes := Common.take 64 (g (.inl (.inl (.inl k.pk.encode))))
theorem trAt_eq {X φ B} (h : ReadsAll X g φ B) (k : Public) : trAt g k = (Y.numbers X k B).tr := by
  have : str (g (.inl (.inl (.inl k.pk.encode)))) = read (X.shake k.pk.encode) 0 256 := h.gives (.inl (.inl _))
  show (str _).take 64 = _
  rw [this]; exact read_take _ 64 256 (by omega)
theorem ev₂_round (i u os) {s : State₂ Y.G} {id r x k z res} (hr : s.2 id = some r)
    (h : ev₂ g i u os (feed u.secrets (r.next (trAt g s.1.1) s.1.2.2.pair i x) 0) k z = .pure ((res, k), z)) :
    ev₂ g i u os (feed u.secrets (roundProg i s id x) 0) k z =
      .pure ((res.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2)), k), z) := by
  rw [roundProg, hr, Option.elim_some, feed_after _ _ (by exact fun _ => trivial), ev₂_bind, ev₂_map, ev₂_hash, PMF.pure_map, PMF.pure_bind, feed_map, ev₂_map]
  unfold trAt at h
  dsimp only
  rw [h, PMF.pure_map]

section
variable {H : Hash} {i : Party Y.ρ} {S : Finset (Party Y.ρ)} {B : Order Y.G} {t : Notes Y} {s : Y.S.State} {id h r m p}
/-- A pool whose round moved on, where nothing but lines and link changed. -/
theorem Live.next {r'} (L : Live g H i S B t s id h r m p) (early : p.toss = none) (x y z : List Bytes) (l : Link)
    (e' : r'.coins = r.coins ∧ r'.own = r.own ∧ r'.secret = r.secret ∧ r'.checkSecret = r.checkSecret)
    (lines : x = across S (fun j => str (r'.lines j).1) ∧ y = across S (fun j => str (r'.lines j).2.1) ∧ z = across S fun j => str (r'.lines j).2.2)
    (link : Linked p r' l) (sent : ∀ x, l = .tossed x → x.links.length = B.size) (nr : l ≠ .ready) {w} :
    Live g H i S B t ((((s.1.1.1.1, w), s.1.1.2), s.1.2), s.2) id h r' m { p with roots := x, tossCommits := y, checkCommits := z, link := l } := by
  obtain ⟨c, d, f, k⟩ := e'
  refine ⟨L.named, L.lengths, by rw [d, f, k]; exact L.own, L.paths, fun _ => lines, link, sent,
    ⟨L.tag.1, ⟨fun z => (by rw [early] at z; cases z), fun z => (nr z).elim⟩, L.tag.2.2⟩, L.early, L.retired, fun n hn => ?_⟩
  have := L.stages n hn
  show AtStage g H i B _ _ id r' _ _ m _ _ _ n p.state[n]! _
  rw [L.early early n hn] at this ⊢
  revert this
  cases h.stage n <;> simp only [AtStage, imp_self]
  unfold Stored
  rw [c]
  exact fun x => x
theorem Live.at (L : Live g H i S B t s id h r m p) (hi : i ∈ S) : At (G := Y.G) S p.place i := by
  have : i.val ∈ p.set := by rw [L.named.2.1]; exact mem_across.2 ⟨i, hi, rfl⟩
  refine at_of_val (by rw [← across_length (G := Y.G) (S := S) (·.val), ← L.named.2.1, L.named.2.2.1]; exact List.idxOf_lt_length_iff.2 this) ?_
  rw [← L.named.2.1, L.named.2.2.1, getElem!_pos p.set _ (List.idxOf_lt_length_iff.2 this), List.getElem_idxOf]
theorem Live.card (L : Live g H i S B t s id h r m p) : p.set.length = S.card := by
  rw [L.named.2.1, across_length]
theorem Live.coins (L : Live g H i S B t s id h r m p) (early : p.toss = none) : ∀ n < B.size, coin (r.coins n) = p.coins[n]! := by
  intro n hn
  have K0 : 0 < B.K := Nat.pos_of_ne_zero fun z => by simp [Order.size, z] at hn
  have hb : n / B.K < p.blocks := L.named.2.2.2 ▸ Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have := L.stages _ hb
  rw [L.early early _ hb] at this
  have kp : Stored g i B (Y.Δ.shape B.row (Y.Δ.rest s.1.1.1.1.2.2.key S i)) p id r s.1.2 m (n / B.K) := by
    revert this; cases h.stage _ <;> simp [AtStage]
  have := (kp.2 (n % B.K) (Nat.mod_lt _ K0)).1
  rwa [Nat.div_add_mod'] at this
/-- The step of the round for each link. -/
theorem Live.step (L : Live g H i S B t s id h r m p) : r.step = match p.link with
    | .started => 1 | .echoed => 2 | .tossed _ => 3 | .opened _ => 4 | .committed .. => 5 | .settling .. => 6 | .ready => 7 := by
  have := L.link
  cases e : p.link <;> rw [e] at this <;> first | exact this | exact this.1
theorem Live.early' (L : Live g H i S B t s id h r m p) (n : p.link ≠ .ready) : p.toss = none :=
  Option.not_isSome_iff_eq_none.1 fun z => n (L.tag.2.1.1 z)
end

/-- The order of the host's calls on a pool that has started. -/
abbrev unsized (B : Order Y.G) : Order Y.G := { B with blocks := 0 }
/-- What one of the steps 2 to 6 must show on a live pool. -/
def RoundStep (K : Calls Y) (g : Y.Tables) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) (i : Party Y.ρ) (S : Finset (Party Y.ρ))
    (B : Order Y.G) (x : Request) (f : B32 → Pool → Run (Bytes × Pool)) : Prop :=
  (∀ seed σ, textStep K g dealt i S (unsized B) x seed σ = σ.onPool fun p => Run.keep p (f seed p)) ∧
  ∀ t (s : Y.S.State) id h r m seed z, s.1.1.1.1.1 = (dealt i).1 → s.1.1.1.1.2.2.pair = (dealt i).2.2.pair → r.set = S →
    r.order = B → B.size < 2 ^ 16 → let H := (K.X g (unsized B)).H
    (carried K.φ t i S id B x = none → ∀ p, Live g H i S B t s id h r m p → ∃ e, (f seed p).run = some (.error e)) ∧
    ∀ y, carried K.φ t i S id B x = some y → ¬ (y.1 matches .prove ..) ∧
      outer i (.inr y.1) s.1.1.1 = ((roundProg i s.1.1.1 id y.1).via fun y => call (R := Steps.Ans Y.G) (.inl y)) ∧
      let u := supplied g i seed (widths s.1) (.inr y.1)
      ∃ res, ev₂ g i u y.2 (feed u.secrets (r.next (trAt g s.1.1.1.1.1) s.1.1.1.1.2.2.pair i y.1) 0) (s.1.1.2, none) z = .pure ((res, s.1.1.2, none), z) ∧
        (r.step = 8 → res = none) ∧ ∀ p, Live g H i S B t s id h r m p → match res with
          | none => ∃ e, (f seed p).run = some (.error e)
          | some (said, r') => ∃ out p', (f seed p).run = some (.ok (out, p')) ∧ spoken K.φ B (said, none) = some out ∧ r'.set = S ∧ r'.order = B ∧
              ∀ w, Live g H i S B t ((((s.1.1.1.1, w), s.1.1.2), s.1.2), s.2) id h r' m p'
theorem coupled_round (K : Calls Y) {i a} (hi : HasSigner i a) {x : Request} (nr : ¬ (x matches .ready _)) (hx : x.Plain)
    {f : Order Y.G → B32 → Pool → Run (Bytes × Pool)}
    (H : ∀ B, RoundStep K g dealt i a.1 B x (f B)) : Coupled K g pub dealt (.inr (.send i a x)) := by
  refine coupled_plain K hi hx fun s t c sim id B ep seed => ?_
  have P := (sim.signers i a hi).2
  rw [Pooled, ep, (sim.order hi ep).1] at P
  obtain ⟨h, r, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, z⟩ := P
  obtain ⟨H0, H1⟩ := (H B).2 t (c.state i) id h r m seed c.shared ((sim.keys i).2.1.trans (sim.keys i).1.symm) (sim.keys i).2.2.2 a6 a9 a11
  have nt (y) : noted t i id x y = t := if_neg fun c => nr c.1
  have refused (w : ∀ p, (s.signers i a).pool = some p → ∃ e, (f B seed p).run = some (.error e)) :
      ∃ e, textStep K g dealt i a.1 (unsized B) x seed (s.signers i a) = some (.error e, s.signers i a) := by
    rw [(H B).1, Signer.onPool]
    rcases e : (s.signers i a).pool with _ | p
    · exact ⟨_, rfl⟩
    · obtain ⟨a, ha⟩ := w p e
      exact ⟨a, by simp only [Run.keep, ha, Option.map_some, ← e]⟩
  refine ⟨fun e => refused fun p hp => H0 e p (by rwa [hp] at z), fun y e => ?_⟩
  obtain ⟨np, eo, res, ev, dead, live⟩ := H1 y e
  have k2 := (carried_kind hx e).1
  have gs := ev₂_round i _ y.2 a2 ev
  rcases res with _ | ⟨said, r'⟩
  · obtain ⟨w, ha⟩ := refused fun p hp => live p (by rwa [hp] at z)
    refine ⟨.inner .refused, none, (c.state i).1.1.1, (c.state i).1.2, (c.state i).1.1.2, _, _, _, _, ?_, outward_plain _ y np _, ha, rfl, ?_⟩
    · simp only [gameStep, innerStep, Sum.map_inr, Sum.elim_inr]
      rw [step₂_round _ _ _ _ _ id _ eo, ev₂_map, gs, PMF.pure_map]; rfl
    · rw [nt]
      exact sim.onPool hi ep (.inl k2) (.refl _ _) (.refl ..) rfl (sim.signers i a hi).1 (sim.signers i a hi).2
  · rcases ep' : (s.signers i a).pool with _ | p <;> rw [ep'] at z
    · cases dead z.1
    obtain ⟨out, p', e1, e2, e3, e4, e5⟩ := live p z
    refine ⟨said, none, ((c.state i).1.1.1.1, update (c.state i).1.1.1.2 id (some r')), (c.state i).1.2, (c.state i).1.1.2, _, _, .ok out,
      { s.signers i a with pool := some p' }, ?_, outward_plain _ y np _, ?_, e2.symm, ?_⟩
    · simp only [gameStep, innerStep, Sum.map_inr, Sum.elim_inr]
      rw [step₂_round _ _ _ _ _ id _ eo, ev₂_map, gs, PMF.pure_map]; rfl
    · rw [(H B).1, Signer.onPool, ep']; simp only [Run.keep, e1, Option.map_some]
    · rw [nt]
      refine sim.onPool hi ep (.inl k2) (.inner ⟨rfl, rfl, rfl⟩ fun id' n => ⟨rfl, update_of_ne n .., rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩) (.refl ..) rfl
        (sim.signers i a hi).1 ?_
      rw [Pooled, ep, (sim.order hi ep).1]
      exact ⟨h, r', m, a1, update_self .., a3, a4, a5, e3, a7, a8, e4, a10, a11, a12, a13, a14, e5 _⟩

end Refine.Glaze.Play
