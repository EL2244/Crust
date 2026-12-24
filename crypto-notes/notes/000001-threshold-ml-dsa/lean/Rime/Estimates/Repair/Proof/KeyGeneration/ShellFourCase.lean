import Rime.Estimates.Repair.Proof.KeyGeneration.ShellFourCorr
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellFourRun
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellFourWhole
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvFacts
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainStar
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunCase
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 400000
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Four
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.On Rime.Estimates.Repair.Still.Keygen.Shell.Pl Rime.Estimates.Repair.Still.Keygen.Shell.One One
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
    (he : R.e₂ = some D.e₂) : b.seen = some (fun j => (D.e₂ j).coin, D.rho, D.sid, g (.inl (.a D.rho))) ∧
    (∀ j, a < j → R.rest a j = restAt g C' q.rs a j) ∧
    (∀ j, Honest j → a < j → ∃ y ∈ b.sent a j, y.2.2 = D.V₂ ∧
      at' g (.pair y.2.1 y.2.2 (number a) (number j) y.1) = pairAt (plainly g) a q.sigma D.V₂ j (D.e₂ j).ek) ∧
    (a = ld → ∃ E ims y, b.piece = some (some E) ∧ Hop.eval (reads g a) (piece (T := T) (at' g (.dealDraw q.rs (.seed C'))) D.sid C').run = some E ∧
      b.image = some (D.V₂, ims, y)) := by
  have e2 : (fun j => (e₂ j).1) = D.e₂ := funext h.mem.two
  have x2 : at' g (.rho D.V₁ fun j => (D.e₂ j).coin) = (D.rho, D.sid) := by
    have := h.mem.view.2.2; rw [tossOf, h.mem.view.1] at this; rw [← this, ← e2]
  have sn : b.seen = some (fun j => (D.e₂ j).coin, D.rho, D.sid, g (.inl (.a D.rho))) := by
    rw [s.seen, he]; simp only [Option.map_some, x2]; rw [x2]
  obtain ⟨V₂, vV, mk⟩ := s.made D.e₂ he
  have v2 : V₂ = D.V₂ := by
    rw [← h.mem.view.2.1, v₂, h.mem.view.1, e2]; exact (Option.some.inj ((eval_view ..).symm.trans vV)).symm
  subst v2
  obtain ⟨m3, parcels, tr, ps, -, -, -, a3, a5, a6⟩ := mk a ha
  refine ⟨sn, fun j l => by rw [a3 j, if_pos l, h.rs], fun j hj l => ⟨_, by rw [a5, if_pos ⟨hj, l⟩]; rfl, rfl, ?_⟩, fun k => ?_⟩
  · rw [h.sigma]; rfl
  · obtain ⟨E, ims, b1, b2, y, -, b3⟩ := a6 k
    simp only [x2] at b2
    exact ⟨E, ims, y, b1, by rwa [h.rs] at b2, b3⟩
theorem case_four : Case fun a => a matches .four .. := by
  intro G T C' ld w g r S u b p R i a e msg next gid sg l F ms D fit hr hI c hR hi hp hm ka _ ev S' hI' ex ex' hF fine cert wh hms a'
  obtain ⟨pid, V₁, hpid, s⟩ := c.run R hR
  have exF := ext_trans ex ex'
  have hl := honest_ld fit
  have cv := covered G C' fit.wide fit.sub
  have hc : C' ∈ cover C' := cv.1.1
  have hcov : ∀ C ∈ cover C', G.W.C ⊆ C.1 := cv.1.2.1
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
  obtain ⟨y1, n1⟩ : ∃ y, nth S.1 (R.ms i) 1 = some y := ⟨q₀.steps[1], by simp [nth, steps, k₀, len]⟩
  have n1' := (me.nth 1 y1 n1).symm.trans me.mem.at₄.three.two.nth
  cases n1'
  have he : R.e₂ = some D.e₂ := by rw [(s.two i _ _ _ _ _ _ hi n1).1]; exact congrArg some (funext me.mem.two)
  obtain ⟨ql, sl, el, El, zl, bl, xl, wl, ml⟩ := all ld hl
  obtain ⟨sn, -, -, pl⟩ := ml.two s hl he
  obtain ⟨Es, ims, yi, p1, p2, p3⟩ := pl rfl
  have o : Open b := ⟨c.lost, c.won⟩
  have t := me.mem.at₄.test
  have nl : dealtBy ld ≠ [] := List.ne_nil_of_mem (mem_led fit.lead)
  obtain ⟨qi', vw, tw⟩ : q.i = i ∧ v₂ g p D.e₁ e₂ = D.V₂ ∧ tossOf g p D.e₁ e₂ = (D.rho, D.sid) := ⟨me.seat, me.mem.view.2⟩
  subst qi'
  rw [vw] at t
  simp only [a', inst₄, blank, vw, tw] at ev ⊢
  cases n : nth S.1 (R.ms ld) 2 with
  | none =>
    obtain ⟨sh, si⟩ := s.three' n
    refine .inl ?_
    have sl' := ml.mem.si; rw [ml.seat, siAt, if_neg nl] at sl'
    simp only [onRun]
    rw [fixed_then ((text_pub (pub_test _) q.i).trans (by rw [eval_test, if_pos t.1]; rfl)), if_pos sh]
    refine wr_won (a := ()) (b' := { b with won := true }) (wr_op o (.guessSi ((D.e₄ ld).getD 0)) ?_ rfl) rfl
    have : eo g (siOf ld 0 b D.V₂) = some ((D.e₄ ld).getD 0) := by
      rw [← sl']; simp only [siOf, eo_bind, eo_starOf ml.has s.star hl, Option.bind_some, Nat.reduceLeDiff, if_false, eo_dealOf ml.has]; rfl
    simp only [act, p3, eo_bind, eo_got, Option.bind_some, eo_must g (⟨si, by omega⟩ : b.si = none ∧ 0 < 13), this, eo_must g trivial, eo_pure]
  | some y =>
    have ny := (ml.nth 2 y n).symm.trans ml.mem.at₄.three.nth
    cases ny
    obtain ⟨sh, si, li⟩ := (s.three ld _ _ _ _ _ hl n).2.2 rfl
    rw [ml.mem.view.2.1, ml.mem.si, ml.seat] at si
    obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.1 ((t.1.2 ld).2 nl)
    obtain ⟨-, -, si', -⟩ := me.two s hi he
    have hP := me.mem.at₄.pub; have hV := me.mem.at₄.view; have hb := me.mem.at₄.box; have hw := me.mem.at₄.secret'
    obtain ⟨y', h, u1, u2⟩ := me.mem.at₄.load
    rw [vw] at hP hV; rw [tw] at hP
    generalize ek : (fun j : Party G => ((gots g p q D.e₁ e₂ z)[j.val]?.map (·.2)).getD (gave g p q D.e₁ e₂ j)) = k at *
    generalize eg : (fun j : Party G => ((gots g p q D.e₁ e₂ z)[j.val]?.map (·.1)).getD []) = got at *
    have low (j) (hj : Honest j) (lt : j < q.i) : got j = payloadOf (plainly g) (rsOf S.1 (R.ms j)) j q.i ∧
        R.rest j q.i = restAt g C' (rsOf S.1 (R.ms j)) j q.i := by
      obtain ⟨qj, _, _, _, _, _, _, _, mj⟩ := all j hj
      obtain ⟨-, r1, -, -⟩ := mj.two s hj he
      have := mj.mem.pair fine.1 me.mem (mj.seat ▸ lt)
      rw [mj.seat] at this
      rw [← eg, mj.rs]
      simp only [gots, below_at _ lt, me.mem.view.1, vw, this, Option.map_some, Option.getD_some]
      exact ⟨trivial, r1 _ lt⟩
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
    have hm' : ∀ a, Honest a → (b.made (R.ms a)).isSome := fun j hj => by
      obtain ⟨_, _, _, _, _, _, _, _, mj⟩ := all j hj
      obtain ⟨_, _, _, h1, -⟩ := mj.has; simp [h1]
    have leadOut {C : PieceSet G} {j : Party G} (hj : dealer C = some j) : j ∉ C.1 := by simpa using List.find?_some hj
    have hh' (j : Party G) (C : PieceSet G) : C ∈ held j ↔ j ∉ C.1 := by simp [held, mem_parts]
    have hh (C : PieceSet G) : C ∈ held q.i ↔ q.i ∉ C.1 := hh' q.i C
    let rsC (C : PieceSet G) : Dig := ((dealer C).map fun j => rsOf S.1 (R.ms j)).getD 0
    have h8 : ∀ C ∈ held q.i, C ∈ cover C' → ∃ a σa, dealer C = some a ∧ Honest a ∧ On.Has g b (R.ms a) σa (rsC C) ∧
        seedHeld g q.i q.rs got C = at' g (.dealDraw (rsC C) (.seed C)) := fun C hC cc => by
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (t.2.2.2 C hC)
      have hon : Honest j := fun k => leadOut hj (hcov C cc k)
      obtain ⟨qj, _, _, _, _, _, _, _, mj⟩ := all j hon
      have hr : rsC C = rsOf S.1 (R.ms j) := by simp only [rsC, hj, Option.map_some, Option.getD_some]
      refine ⟨j, qj.sigma, hj, hon, ?_, ?_⟩
      · rw [hr, mj.rs]; exact mj.has
      · rw [hr]; simp only [seedHeld, hj, Option.elim_some]
        split_ifs with e
        · subst e; rw [me.rs]
        · have lt := lt_of_le_of_ne (lead_le hj hC) e
          rw [(low _ hon lt).1, payloadOf, List.getD_eq_getElem?_getD, map_at _ (mem_sent hj hC)]; rfl
    have h8' : ∀ C ∈ held q.i, C ∉ cover C' →
        seedHeld g q.i q.rs (fun j => if ¬ Honest j then got j else R.rest j q.i) C = seedHeld g q.i q.rs got C := fun C hC cc => by
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (t.2.2.2 C hC)
      have m := mem_sent hj hC
      simp only [seedHeld, hj, Option.elim_some]
      split_ifs with e n
      · rfl
      · have lt := lt_of_le_of_ne (lead_le hj hC) e
        rw [(low _ n lt).1, (low _ n lt).2, payloadOf, restAt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          map_at _ m, map_at _ m, if_neg cc]; rfl
      · rfl
    have g4 : ∀ C ∈ held q.i, C ∉ cover C' → ∀ zz ∈ b.seeds, zz.1 = C → zz.2 = seedHeld g q.i q.rs got C := fun C hC cc zz hz ez => by
      obtain ⟨-, a, ha, sa, ca, ka⟩ := s.seeds zz hz
      rw [ez] at ca ka
      obtain ⟨⟨gid', V', P', bx'⟩, hsv⟩ := Option.isSome_iff_exists.1 sa
      obtain ⟨y3, e3, z3, n3'⟩ := s.sealed a gid' V' P' bx' hsv
      obtain ⟨qa, _, _, _, _, _, _, _, ma⟩ := all a ha
      have na := (ma.nth 3 _ n3').symm.trans ma.mem.at₄.nth
      simp only [Option.some.injEq, Prod.mk.injEq, Message.certification.injEq] at na
      obtain ⟨-, -, ⟨rfl, rfl, rfl, -⟩, rfl⟩ := na
      obtain ⟨-, -, -, -, -, h', z', c1, c2, c3⟩ := s.four a _ _ _ _ _ _ ha n3'
      have l3 := loads c2
      have hCa : C ∈ held qa.i := by rw [ma.seat]; exact (hh' a C).2 ca
      have e1 := At₄.seeds fine.1 me.mem.at₄ ma.mem.at₄ u1 (by rw [ma.seat]; exact c1) hC hCa
      rw [unbox_box (hb ▸ u1), secret_seed hC, ma.seat] at e1
      have e2 : h'.seed C = seedAt b C := by rw [c3.2.2.2.1 C]; unfold seedOf; rw [if_neg ca, if_neg cc]
      have e3 := l3.seed C; rw [if_neg ca] at e3
      rw [← ka, (s.kept a ha sa C).1, if_pos ⟨ca, cc⟩, ← e2, e3, ← e1]
    have h7' : Hop.eval (reads g q.i) (piece (T := T) (at' g (.dealDraw (rsC C') (.seed C'))) D.sid C').run = some Es := by
      have hrs : rsC C' = ql.rs := by simp only [rsC, fit.lead, Option.map_some, Option.getD_some]; exact ml.rs
      rw [hrs]; exact (eval_pub (pub_piece ..) _ _).trans p2
    obtain ⟨k', k1, run⟩ := run_four (C' := C') (p := p) (s' := fun j => if ¬ Honest j then k j else 0)
      (got' := fun j => if ¬ Honest j then got j else R.rest j q.i) o s.star hm' hi me.has hc hcov t sh h0 p3 li (by rw [si, hsv]; rfl) D.P hP h4
      p1 sn rsC h7' h8 h8' ld' D.V₄ D.gid hV me.mem.at₄.gid' bx hb f2
      ⟨fun m => c.macs _ m F ms D.gid exF hF fine hr.ne cert rfl, f3⟩
      (fun m => c.pads _ m F ms D.gid exF hF fine hr.ne cert D.V₄ D.P bx ⟨q, hms _ hi ▸ me.past, _, _, x, List.mem_of_getElem? me.mem.at₄.nth⟩ rfl) g4 sig
    let ls := ((held q.i).filter (· ∉ cover C')).map (fun C => (C, seedHeld g q.i q.rs got C))
    have sb (C) (hC : C ∈ held q.i) (cc : C ∉ cover C') : seedAt { b with seeds := b.seeds ++ ls } C = seedHeld g q.i q.rs got C := by
      have fnd (l' : List (PieceSet G × Key)) (P : Key → Prop) (hl : ∃ y ∈ l', y.1 = C) (hP : ∀ y ∈ l', y.1 = C → P y.2) :
          P (((l'.find? (·.1 = C)).map (·.2)).getD 0) := by
        obtain ⟨y, hy, ey⟩ := hl
        cases hf : l'.find? (·.1 = C) with
        | none => exact absurd (List.find?_eq_none.1 hf y hy) (by simp [ey])
        | some z => exact hP z (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf)
      rw [seedAt_append]; split_ifs with hz
      · exact fnd b.seeds (· = seedHeld g q.i q.rs got C) hz (g4 C hC cc)
      · refine fnd ls (· = seedHeld g q.i q.rs got C) ⟨_, List.mem_map.2 ⟨C, List.mem_filter.2 ⟨hC, by simpa using cc⟩, rfl⟩, rfl⟩ fun y hy ey => ?_
        obtain ⟨C₀, -, rfl⟩ := List.mem_map.1 hy; simp only at ey; subst ey; rfl
    have rs' : rsOf S'.1 = rsOf S.1 := funext v.rs
    refine .inr ⟨_, _, _, by subst ek eg; exact run, corr_cert (h := h) (k := k') (kept := keptOf g C' q.i q.rs got) (ls := ls) c hR ex v len rfl
      hi rfl rfl fun pid V₁ s => star_cert s ex v len qi rfl hi (by rfl) h0 h4 ⟨_, by rw [sn, hP]; rfl⟩ ⟨y', u1, u2⟩ rfl rfl ?_ ?_ ?_⟩
    · refine ⟨ld'.seat, ld'.ks, ⟨k', update_self .., k1⟩, fun C => ?_, ld'.own, by rw [ld'.pair, if_pos rfl],
        fun j hj n => (ld'.pair j).trans (if_neg n)⟩
      rw [ld'.seed C]; unfold seedOf; rw [rs']
      split_ifs with c1 c2
      · rfl
      · rw [secret_seed ((hh C).2 c1)]; obtain ⟨a, σa, hl', -, -, e⟩ := h8 C ((hh C).2 c1) c2
        have hrs : rsC C = rsOf S.1 (R.ms a) := by simp only [rsC, hl', Option.map_some, Option.getD_some]
        rw [e, hrs, hl']; rfl
      · rw [secret_seed ((hh C).2 c1)]; exact (sb C ((hh C).2 c1) c2).symm
    · intro C
      constructor
      swap
      · intro c1 c2
        have m : (C, seedHeld g q.i q.rs got C) ∈ ls := List.mem_map.2 ⟨C, List.mem_filter.2 ⟨(hh C).2 c1, by simpa using c2⟩, rfl⟩
        exact ⟨_, List.mem_append_right _ m, rfl⟩
      unfold keptOf; split_ifs with x1 x2 x2
      · exact (sb C x1.1 x1.2).symm
      · exact absurd ⟨(hh C).1 x1.1, x1.2⟩ x2
      · exact absurd ⟨(hh C).2 x2.1, x2.2⟩ x1
      · rfl
    · intro yy hy
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hy
      have hC' := List.mem_filter.1 hC
      have cn : C ∉ cover C' := of_decide_eq_true hC'.2
      exact ⟨cn, (hh C).1 hC'.1, by simp only [keptOf, if_pos (show C ∈ held q.i ∧ C ∉ cover C' from ⟨hC'.1, cn⟩)]⟩
end Rime.Estimates.Repair.Still.Keygen.Shell.Four
