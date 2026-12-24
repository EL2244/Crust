import Rime.BoundSessions.Proof.KeyGeneration.ShellFourCorr
import Rime.BoundSessions.Proof.KeyGeneration.ShellFourRun
import Rime.BoundSessions.Proof.KeyGeneration.ShellFourWhole
import Rime.BoundSessions.Proof.KeyGeneration.ShellRunCase
import Rime.Proof.KeyGeneration.ShellFourWhole
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (serve_bind')
end Rime.BoundSessions.Keygen.Shell
namespace Rime.BoundSessions.Keygen.Shell.Four
export Rime.Keygen.Shell.Four (below_at below_off lead_le map_at mem_led mem_sent)
end Rime.BoundSessions.Keygen.Shell.Four
namespace Rime.BoundSessions.Keygen.Shell.On
export Rime.Keygen.Shell.On (Open eo eo_bind eo_pure ev)
end Rime.BoundSessions.Keygen.Shell.On
namespace Rime.BoundSessions.Keygen.Shell.Pl
export Rime.Keygen.Shell.Pl (honest_ld)
end Rime.BoundSessions.Keygen.Shell.Pl
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
namespace Rime.BoundSessions.Keygen.Shell.Four
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.On Rime.BoundSessions.Keygen.Shell.Pl Rime.BoundSessions.Keygen.Shell.One One
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {r w : ℕ}
  {S F : Kept T} {R : Run G} {u : Up T} {b : Box' T} {p : Description G} {D : Data G} {pid : Dig} {α β : Type}
theorem wr_won {x : W T α} {f : α → W T β} {a b'} (h : wr g C' ld x b = some (a, b')) (k : b'.won) :
    ∀ y ∈ (fixed g ((x >>= f).run.serve (answer C' ld 0) b)).support, y.2.won := by
  rw [show (x >>= f).run = x.run >>= fun | some a => (f a).run | none => pure none from rfl, serve_bind', fixed_bind, wr_fixed h, PMF.pure_bind]
  exact won_stays _ _ k
theorem fixed_then {x : W T α} {f : α → W T β} {a b'} (h : wr g C' ld x b = some (a, b')) :
    fixed g ((x >>= f).run.serve (answer C' ld 0) b) = fixed g ((f a).run.serve (answer C' ld 0) b') := by
  rw [show (x >>= f).run = x.run >>= fun | some a => (f a).run | none => pure none from rfl, serve_bind', fixed_bind, wr_fixed h, PMF.pure_bind]
structure Both (g : (z : Ora T ⊕ Cell G) → Below T z) (S F : Kept T) (p : Description G) (D : Data G) (b : Box' T) (m : ℕ) (a : Party G)
    (q : Past G) (s₂ e₂ E z bx x w) : Prop where
  mem : Member g F p D q s₂ e₂ E z bx x w
  (past : F.1.2.past[m]? = some q) (seat : q.i = a) (rs : rsOf S.1 m = q.rs) (sigma : sigmaOf S.1 m = q.sigma)
  has : On.Has g b m q.sigma q.rs
  nth : ∀ k y, nth S.1 m k = some y → q.steps[k]? = some y
theorem both {ms V₁} (hI : Inv g S) (c : Corr g C' ld r S (u, b)) (s : Star g C' ld r S R u b pid V₁) (e : Ext S F) (hF : Inv g F)
    (hp : S.1.1.description = some p) (wh : Whole F.1 ms D) (hm : ∀ j, Honest j → ms j = R.ms j) {a} (ha : Honest a) :
    ∃ q s₂ e₂ E z bx x w, Both g S F p D b (R.ms a) a q s₂ e₂ E z bx x w := by
  obtain ⟨q, h1, h2, s₂, e₂, E, z, bx, x, w, me⟩ := member hF (e.params p hp) wh ha
  obtain ⟨q₀, k, -⟩ := Option.map_eq_some_iff.1 (s.seat a ha)
  rw [hm a ha] at h1
  obtain ⟨q', k', -, a1, a2, -⟩ := e.past _ _ k
  cases h1.symm.trans k'
  have r1 : rsOf S.1 (R.ms a) = q.rs := by simp [rsOf, k, a2]
  have r2 : sigmaOf S.1 (R.ms a) = q.sigma := by simp [sigmaOf, k, a1]
  exact ⟨q, s₂, e₂, E, z, bx, x, w, me, h1, h2, r1, r2, r1 ▸ r2 ▸ made_of hI c k, fun n y h => e.nth k h1 (by simpa [nth, steps, k] using h)⟩
variable {a : Party G} {q : Past G} {s₂ e₂ E z bx x w'}
theorem Both.two (h : Both g S F p D b (R.ms a) a q s₂ e₂ E z bx x w') (s : Star g C' ld r S R u b pid D.V₁) (ha : Honest a)
    (t : (R.three a).isSome) : b.seen = some (fun j => (D.e₂ j).coin, D.rho, D.sid, g (.inl (.a D.rho))) ∧
    (∀ j, a < j → R.rest a j = restAt g C' q.rs a j) ∧
    (∀ j, Honest j → a < j → ∃ y ∈ b.sent a j, y.2.2 = D.V₂ ∧
      at' g (.pair y.2.1 y.2.2 (number a) (number j) y.1) = pairAt (plainly g) a q.sigma D.V₂ j (D.e₂ j).ek) ∧
    (a = ld → ∃ E ims y, b.piece = some (some E) ∧ Hop.eval (reads g a) (piece (T := T) (at' g (.dealDraw q.rs (.seed C'))) D.sid C').run = some E ∧
      b.image = some (D.V₂, ims, y)) := by
  obtain ⟨y, n⟩ := Option.ne_none_iff_exists'.1 fun n => by simp [(s.two' a ha n).1] at t
  have n' := (h.nth 1 y n).symm.trans h.mem.at₄.three.two.nth
  cases n'
  obtain ⟨a1, -, a3, V₂, a4, a5, a6⟩ := s.two a _ _ _ _ _ _ ha n
  have e2 : (fun j => (e₂ j).1) = D.e₂ := funext h.mem.two
  have v2 : V₂ = D.V₂ := by rw [← h.mem.view.2.1, v₂, h.mem.view.1]; exact (Option.some.inj ((eval_view ..).symm.trans a4)).symm
  have sn : b.seen = some (fun j => (D.e₂ j).coin, D.rho, D.sid, g (.inl (.a D.rho))) := by
    have := h.mem.view.2.2; rw [tossOf, h.mem.view.1, show (fun j => (e₂ j).1.coin) = fun j => (D.e₂ j).coin from
      funext fun j => by rw [h.mem.two]] at this
    rw [s.seen, a1, e2]; simp only [Option.map_some, this]; rw [this]
  subst v2
  refine ⟨sn, fun j l => by rw [a3 j, if_pos l, h.rs], fun j hj l => ⟨_, by rw [a5, if_pos ⟨hj, l⟩]; rfl, rfl, ?_⟩, fun k => ?_⟩
  · rw [h.sigma, h.mem.two]; rfl
  · obtain ⟨E, ims, b1, b2, y, -, b3⟩ := a6 k
    exact ⟨E, ims, y, b1, by have := b2 _ sn; rwa [h.rs] at this, b3⟩
theorem pairs_at (fa : Apart mark F.2) (s : Star g C' ld r S R u b pid D.V₁)
    (all : ∀ j, Honest j → ∃ q s₂ e₂ E z bx x w, Both g S F p D b (R.ms j) j q s₂ e₂ E z bx x w)
    (th : ∀ j, Honest j → (R.three j).isSome) (me : Both g S F p D b (R.ms q.i) q.i q s₂ e₂ E z bx x w') (hi : Honest q.i)
    {j} (hj : Honest j) (ne : j ≠ q.i) : ∃ y, b.sent (min q.i j) (max q.i j) = some y ∧
      let v := at' g (.pair y.2.1 y.2.2 (number (min q.i j)) (number (max q.i j)) y.1); pairs g p q D.e₁ e₂ z j = (at' g (.give v), v) := by
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [min_eq_right lt.le, max_eq_left lt.le]
    obtain ⟨qj, _, _, _, _, _, _, _, mj⟩ := all j hj
    obtain ⟨y, y1, -, y2⟩ := (mj.two s hj (th j hj)).2.2.1 _ hi lt
    have := mj.mem.pair fa me.mem (mj.seat ▸ lt)
    rw [mj.seat] at this
    refine ⟨y, y1, ?_⟩
    intro v; rw [show v = _ from y2]
    simp only [pairs, psOf, below_at _ lt, me.mem.view.1, me.mem.view.2.1, this, Option.map_some, Option.getD_some]
  · rw [min_eq_left lt.le, max_eq_right lt.le]
    obtain ⟨y, y1, -, y2⟩ := (me.two s hi (th _ hi)).2.2.1 j hj lt
    refine ⟨y, y1, ?_⟩
    intro v; rw [show v = _ from y2]
    simp only [pairs, psOf, below_off _ lt.le, gave, outs, map_at _ (show j ∈ above q.i by simp [above, lt]), me.mem.view.2.1, me.mem.two,
      Option.map_none, Option.getD_none, Option.map_some, Option.getD_some]
    rfl
theorem case_four : Case fun a => a matches .four .. := by
  intro G T C' ld w g r S u b p R i a e msg next gid sg l F ms D fit hr hI c hR hi hp hm ka _ ev S' hI' ex ex' hF fine cert wh hms a'
  obtain ⟨pid, V₁, hpid, s⟩ := c.run R hR
  have exF := ext_trans ex ex'
  have hl := honest_ld fit
  obtain ⟨q₀, k₀, qi⟩ := hI.record hm
  have len : q₀.steps.length = 3 := by
    rcases (hI.chain hp k₀).alive (a := a) (by simp [hm]) with ⟨-, rfl⟩ | ⟨-, _, _, -, rfl⟩ | ⟨-, _, _, _, _, -, rfl⟩ | ⟨n, -⟩
    · simp at ka
    · simp [inst₂] at ka
    · simp [inst₃] at ka
    · exact n
  have v : Shell.One.Moved S S' (R.ms i) i q₀ next [(a, e, msg, gid)] := ⟨k₀, (List.getElem?_eq_some_iff.1 hm).1, rfl, rfl, c.fresh⟩
  have all (j) (hj : Honest j) := both hI c s exF hF hp wh hms hj
  obtain ⟨q, s₂, e₂, E, z, bx, x, w', me⟩ := all i hi
  have n3 := (ex'.nth v.here me.past (k := 3) (by rw [List.getElem?_append_right len.le, len]; rfl)).symm.trans me.mem.at₄.nth
  cases n3
  have e1 : D.e₁ = R.e₁ := s.began F ms D.gid exF hF fine hr.ne cert D wh
  have v1 : V₁ = D.V₁ := by
    have : pid = at' g (.description p) := by
      have k := c.pid; rw [hpid, if_neg (by intro n; simp [n] at k₀), hp] at k; exact Option.some.inj k
    rw [← me.mem.view.1, e1]; have := s.view; subst pid; exact (Option.some.inj ((eval_view ..).symm.trans this)).symm
  subst v1
  have o3 : nth S.1 (R.ms i) 3 = none := by simp [nth, steps, k₀, len]
  obtain ⟨y2, n2⟩ : ∃ y, nth S.1 (R.ms i) 2 = some y := ⟨q₀.steps[2], by simp [nth, steps, k₀]⟩
  have n2' := (me.nth 2 y2 n2).symm.trans me.mem.at₄.three.nth
  cases n2'
  have th := (s.three i _ _ _ _ _ hi n2).2.1
  obtain ⟨ql, sl, el, El, zl, bl, xl, wl, ml⟩ := all ld hl
  obtain ⟨sn, -, -, pl⟩ := ml.two s hl (th ld hl)
  obtain ⟨Es, ims, yi, p1, p2, p3⟩ := pl rfl
  have o : Open b := ⟨c.lost, c.won⟩
  have t := me.mem.at₄.test
  have nl : dealtBy ld ≠ [] := List.ne_nil_of_mem (mem_led fit.lead)
  have sl' := ml.mem.opened fine.1 (ml.seat ▸ nl); rw [ml.seat] at sl'
  obtain ⟨qi', vw, tw⟩ : q.i = i ∧ v₂ g p D.e₁ e₂ = D.V₂ ∧ tossOf g p D.e₁ e₂ = (D.rho, D.sid) := ⟨me.seat, me.mem.view.2⟩
  subst qi'
  rw [vw] at t
  simp only [a', inst₄, blank, vw, tw] at ev ⊢
  cases n : nth S.1 (R.ms ld) 2 with
  | none =>
    obtain ⟨sh, si⟩ := s.three' n
    refine .inl ?_
    simp only [onRun]
    rw [fixed_then ((text_pub (pub_test _) q.i).trans (by rw [eval_test, if_pos t.1]; rfl)), if_pos sh]
    refine wr_won (a := ()) (b' := { b with won := true }) (wr_op o (.guessSi ((openingOf D.e₄ ld).getD 0)) ?_ rfl) rfl
    have : eo g (siOf ld 0 b D.V₂) = some ((openingOf D.e₄ ld).getD 0) := by
      rw [sl']; simp only [siOf, eo_bind, eo_starOf ml.has s.star hl, Option.bind_some, Nat.reduceLeDiff, if_false, eo_dealOf ml.has]; rfl
    simp only [act, p3, eo_bind, eo_got, Option.bind_some, eo_must g (⟨si, by omega⟩ : b.si = none ∧ 0 < 13), this, eo_must g trivial, eo_pure]
  | some y =>
    have ny := (ml.nth 2 y n).symm.trans ml.mem.at₄.three.nth
    cases ny
    obtain ⟨sh, li, si⟩ := (s.three ld _ _ _ _ _ hl n).2.2 rfl
    have si := si _ _ _ _ _ _ _ _ _ rfl
    rw [ml.mem.view.2.1] at si
    have pr := fun j hj ne => pairs_at (j := j) fine.1 s all th me hi hj ne
    have hP := me.mem.at₄.pub; have hV := me.mem.at₄.view; have hb := me.mem.at₄.box; have hw := me.mem.at₄.secret'
    obtain ⟨y', h, u1, u2⟩ := me.mem.at₄.load
    rw [vw] at hP hV; rw [tw] at hP
    generalize ek : (fun j : Party G => (Shell.pairs g p q D.e₁ e₂ z j).1) = k at *
    generalize eg : (fun j : Party G => ((gots g p q D.e₁ e₂ z)[j.val]?.map (·.1)).getD []) = got at *
    have low (j) (hj : Honest j) (lt : j < q.i) : got j = payloadOf (plainly g) (rsOf S.1 (R.ms j)) j q.i ∧
        R.rest j q.i = restAt g C' (rsOf S.1 (R.ms j)) j q.i := by
      obtain ⟨qj, _, _, _, _, _, _, _, mj⟩ := all j hj
      obtain ⟨-, r1, -⟩ := mj.two s hj (th j hj)
      have := mj.mem.pair fine.1 me.mem (mj.seat ▸ lt)
      rw [mj.seat] at this
      rw [← eg, mj.rs]
      simp only [gots, below_at _ lt, me.mem.view.1, vw, this, Option.map_some, Option.getD_some]
      exact ⟨trivial, r1 _ lt⟩
    have pairs (j) (hj : Honest j) (ne : j ≠ q.i) : ∃ y ∈ b.sent (min q.i j) (max q.i j),
        k j = at' g (.give (at' g (.pair y.2.1 y.2.2 (number (min q.i j)) (number (max q.i j)) y.1))) := by
      obtain ⟨y, y1, y2⟩ := pr j hj ne
      exact ⟨y, y1, by rw [← ek]; exact congrArg Prod.fst y2⟩
    subst hw
    have ld' := loads u2
    rw [unbox_box (hb ▸ u1)] at ld'
    obtain ⟨f1, f2, f3⟩ := s.four' _ hi o3
    have sig : sigOf (reads g q.i) 0 "certify" (at' g (.certify D.gid (number q.i) bx)) (at' g (.draw q.sigma D.V₄ .sig)) = some x ∧ next = none := by
      rw [step_four, eval_reach, if_pos (by exact t), Option.bind_some] at ev
      obtain ⟨_, -, ev⟩ := Option.bind_eq_some_iff.1 ev
      obtain ⟨_, -, ev⟩ := Option.bind_eq_some_iff.1 ev
      obtain ⟨x', ev, e'⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 ev).2
      simp only [Prod.mk.injEq, Message.certification.injEq] at e'
      refine ⟨?_, e'.2.symm⟩
      rw [← e'.1.2.2.2, ← e'.1.2.2.1, ← e'.1.1, me.mem.at₄.gid', ← e'.1.2.1, ← e'.1.1]; exact ev
    obtain ⟨sig, rfl⟩ := sig
    have h0 : ∀ e' ∈ R.e₄, e' = D.e₄ := fun e' he => by
      obtain ⟨j, hj, n⟩ := s.first.2.2.1 e' he
      obtain ⟨y, n⟩ := Option.isSome_iff_exists.1 n
      obtain ⟨qj, _, _, _, _, _, _, _, mj⟩ := all j hj
      cases (mj.nth 3 y n).symm.trans mj.mem.at₄.nth
      exact Option.some.inj (he.symm.trans (s.four j _ _ _ _ _ _ hj n).1)
    have h4 : ∀ y ∈ b.img, y = D.P.img := fun y hy => by
      obtain ⟨j, _, _, P, _, c', rfl⟩ := s.img y hy
      obtain ⟨_, _, _, n⟩ := s.sealed _ _ _ _ _ c'
      obtain ⟨qj, _, _, _, _, _, _, _, mj⟩ := all j (sealed_of s c').1
      cases (mj.nth 3 _ n).symm.trans mj.mem.at₄.nth; rfl
    have h8 : ∀ C ∈ held q.i, if C = C' then seedAt g q.i q.rs got C = at' g (.dealDraw ql.rs (.seed C'))
        else seedAt g q.i q.rs (fun j => if ¬ Honest j then got j else R.rest j q.i) C = seedAt g q.i q.rs got C := fun C hC => by
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (t.2.2.2 C hC)
      have m := mem_sent hj hC
      simp only [seedAt, hj, Option.elim_some]
      by_cases e : j = q.i
      · simp only [if_pos e]; split_ifs with n
        subst n; cases fit.lead.symm.trans hj; rw [← ml.rs, ← me.rs, e]
      have lt := lt_of_le_of_ne (lead_le hj hC) e
      simp only [if_neg e]
      split_ifs with n n'
      · subst n; cases fit.lead.symm.trans hj
        rw [(low _ hl lt).1, payloadOf, List.getD_eq_getElem?_getD, map_at _ m, ml.rs]; rfl
      · rw [(low _ n' lt).1, (low _ n' lt).2, payloadOf, restAt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, map_at _ m, map_at _ m,
          if_neg n]; rfl
      · rfl
    have h9 : ∀ j, j ≠ q.i → if Honest j then eo g (pairKeyOf 0 b (min q.i j) (max q.i j)) = some (at' g (.pairKey (k j)))
        else (if ¬ Honest j then k j else 0) = k j := fun j ne => by
      split_ifs with n
      · obtain ⟨y, y1, y2⟩ := pairs j n ne
        simp only [pairKeyOf, pairOf, Option.mem_def.1 y1, eo_bind, eo_got, Option.bind_some, Nat.reduceLeDiff, if_false, eo_pure, eo_up]
        rw [y2]; rfl
      · rfl
    obtain ⟨k', k1, run⟩ := run_four (C' := C') (p := p) (s' := fun j => if ¬ Honest j then k j else 0)
      (got' := fun j => if ¬ Honest j then got j else R.rest j q.i) o s.star hi hl me.has ml.has t sh h0 p3 li (by rw [si, sl']; rfl) D.P hP h4 p1 sn
      ((eval_pub (pub_piece ..) _ _).trans p2) h8 h9 ld' D.V₄ D.gid hV me.mem.at₄.gid' bx hb f2
      ⟨fun m => c.macs _ m F ms D.gid exF hF fine hr.ne cert rfl, f3⟩
      (fun m => c.pads _ m F ms D.gid exF hF fine hr.ne cert D.V₄ D.P bx ⟨q, hms _ hi ▸ me.past, _, _, x, List.mem_of_getElem? me.mem.at₄.nth⟩ rfl) sig
    refine .inr ⟨_, _, _, by subst ek eg; exact run, corr_cert (h := h) (k := k') c hR ex v len rfl hi rfl rfl fun pid V₁ s => star_cert s ex v len qi rfl hi rfl h0 h4
        ⟨_, _, by rw [sn, hP]; rfl⟩ ⟨y', u1, u2⟩ ⟨ld'.seat, ⟨k', update_self .., k1⟩, me.rs ▸ ld'.root, fun j hj => ?_⟩⟩
    rw [ld'.pair]
    split_ifs with n
    · obtain ⟨y, y1, y2⟩ := pairs j hj n.2
      exact ⟨y, y1, by rw [secret_pair n.1 n.2, y2]⟩
    · rfl
end Rime.BoundSessions.Keygen.Shell.Four
