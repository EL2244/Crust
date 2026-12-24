import Ml87.Glaze.Centred.Proof.Plants.SessionsTurns
-- A copy of `Glaze.Centred.Proof.Plants.SessionsKeys` at the constants of ML-DSA-87.
/-! # Calls under a key, openings and the verdict -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Keyed
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} {test : ℕ → Pair → Prop} {n : Numbers} {Qr : ℕ}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ} {i : Party Γ.ρ} {run : ℕ} {m : Mach π D R} {g : Configs D R} {α : Type}

/-! ## Moves under a key -/
theorem val_game {k w b H} (e : g k = some w) (x : Move (scheme₇ D)) (G) : val (under test C n Qr 5 z u X) early₁ (move k (.inl x)) G (b, g, H) =
    mean (lawWith (ro laws₇) ((model₇ D n.Qa n.Qs Qr).answer x w) H) fun y => G (y.1.1, b, update g k (some y.1.2), y.2) := by
  rw [val_move, e]; exact mean_lawWith_map ..
theorem turn_ask (c x) : Turn D C U test n Qr z u X (.ask c x) := fun m c' g T b y h a => by
  cases x with
  | enrol vk ek =>
    refine .pure ⟨rfl, c', ?_, h.same (fun _ _ _ a => a) (e₂ := ?_)⟩
    · by_cases f : m.register.fixed <;> cases c <;> simp [shade, f]
    · by_cases f : m.register.fixed <;> cases c <;> simp [Mach.after, f]
  | describe => exact .pure ⟨rfl, c', rfl, h.same fun _ _ _ a => a⟩
  | coins kid x =>
    simp only [answer, asking, Nat.reduceLeDiff, if_false, le_refl, if_true, show (shade m c').keyed = m.keyed from rfl, Option.elim_none, register, Functor.map_map]
    rcases key : m.keyed kid with _ | k
    · rw [Option.elim_none, show (shade m c').register.coins kid = _ from h.coins kid key]
      exact .both (.sample _) fun r _ k => ⟨rfl, update c' kid r.2, rfl, (h.same k).own key r.2⟩
    · obtain ⟨-, w, e, p₁, p₂, p₃, p₄⟩ := h.tied kid k key
      intro b g' H G G' _ le
      rw [Option.elim_some, val_seq, val_game e, Model.answer, corrupt_eq (h.plain kid) p₂, if_pos (by exact a), val_map, val_sample, mean_lawWith_map, p₃]
      refine (mean_mono _ fun r _ => ?_).trans (mean_lawWith_sample ..).ge
      refine le_of_le_of_eq (le _ (r.1, shade m c') _ _ (update g k (some { w with shared := r.2 })) _ ⟨rfl, c', rfl, ?_⟩) (val_pure _).symm
      have nm := y.keyed kid (by rw [key]; nofun)
      have := h.moved (w' := { w with shared := r.2 }) key e nm (B := update m.register.coins kid r.2) (S := m.stored) (L := m.logs)
        (fun a f => ⟨update_of_ne f .., rfl, fun _ => rfl⟩) (fun _ a => a) (h.plain kid) rfl ⟨p₁, p₂, (update_self kid r.2 m.register.coins).symm, p₄⟩
      refine this.same (fun _ _ _ a => a) (e₃ := ?_)
      exact fun _ a => .inr a
theorem session_eq (kid) (p : Prog (Hash₇ Γ ⊕ Ask₃ Γ) (Two (Hashes₇ Γ) fun x => x.1.Ans) α) {host : ∀ x, Mach π D R → Code π D R (Two (Hashes₇ Γ) (fun x : Ask₃ Γ => x.1.Ans) x × Mach π D R)}
    (h₁ : ∀ y m, host (.inl y) m = (·, m) <$> offer (.inl y)) (h₂ : ∀ x m, host (.inr x) m = asking C 5 (some i) (.coins kid x) m) : p.serve host m =
      (fun r => (r.1, { m with register := { m.register with coins := update m.register.coins kid r.2 } })) <$>
        (p.serve ((scheme₇ D).link (· ∈ C) i) (m.register.coins kid)).via fun y => offer (.inl y) := by
  rw [via_serve, serve_abs (fun v => ({ m with register := { m.register with coins := update m.register.coins kid v } } : Mach π D R)), update_eq_self]
  rintro (y | y) v
  · simp only [h₁, Scheme.link, via_map, via_call, Functor.map_map]
  · simp only [h₂, Scheme.link, asking, Nat.reduceLeDiff, if_false, Option.elim_none, register, update_self, update_idem, Functor.map_map]; rfl
theorem answer_step (un : Unweighted Γ.Δ) {w : Config (scheme₇ D)} {y d s} (bad : w.log.Corrupt = (· ∈ C)) (st : w.state i = reset d s)
    (go : i ∉ C ∧ (model₇ D n.Qa n.Qs Qr).allows w.log i run y ∧ (y.isLeft → ∀ t, ¬ w.log.Started i run t)) :
    (model₇ D n.Qa n.Qs Qr).answer (.step i run y) w = sample (pure ()) >>= fun _ => (fun r => (some (r.1.1.1, []),
      ⟨w.log.add (.step i run y r.1.1.1 []), update w.state i (reset d r.1.2), r.2⟩)) <$>
      ((scheme₇ D).step i run y () s).serve ((scheme₇ D).link (· ∈ C) i) w.shared := by
  rw [Model.answer, bad, if_pos go, st]
  refine congrArg _ (funext fun _ => ?_)
  rw [step_reset un, step_notes, serve_map, serve_map, _root_.bind_map_left, _root_.bind_map_left, Functor.map_map, ← bind_pure_comp]
  refine congrArg _ (funext fun a => congrArg Prog.ret ?_)
  congr!
theorem fits_sign {kid x o} (a : m.Fits C n Qr (.act i run (.session kid x))) : Plain (D := D) [.step i run x o []] := by
  rintro _ (_ | ⟨_, ⟨⟩⟩)
  rcases x with (_ | _ | _ | _ | _) | _ <;> exact ⟨_, _, _, _, rfl, fun l => (a.2.2.2 l).2⟩
theorem turn_session (un : Unweighted Γ.Δ) (kid x) : Turn D C U test n Qr z u X (.act i run (.session kid x)) := fun m c g T b y h a => by
  have kept := (y.loaded i kid a.2.1).2 i a.1
  obtain ⟨ne, -, k, -, -, key, -⟩ := h.kept i kid kept
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 ne
  obtain ⟨-, w, e, p₁, p₂, p₃, p₄⟩ := h.tied kid k key
  obtain ⟨d, st⟩ := p₄ i a.1
  rw [if_pos kept, hs, Option.getD_some] at st
  have go : i ∉ C ∧ (model₇ D n.Qa n.Qs Qr).allows w.log i run x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t) :=
    ⟨a.1, (allows_iff (w' := m.log kid) p₂).2 a.2.2.1, fun l t b => (a.2.2.2 l).1 t ((started_iff (w' := m.log kid) p₂).1 b)⟩
  simp only [answer, acting, Nat.reduceLeDiff, if_false, le_refl, if_true, show (shade m c).keyed = m.keyed from rfl, key, hs, Option.elim_some]
  intro b g' H G G' _ le
  rw [session_eq kid _ (fun _ _ => rfl) fun _ _ => rfl, val_map, val_map, val_hashes, val_map, val_game e, answer_step un (corrupt_eq (h.plain kid) p₂) st go, mean_lawWith_sample_seq, mean_pure', mean_lawWith_map, p₃]
  refine mean_mono _ fun r _ => le _ _ _ _ _ _ ⟨rfl, c, rfl, ?_⟩
  refine h.moved key e (y.keyed kid (by rw [key]; nofun)) (B := update m.register.coins kid r.1.2) (S := update m.stored i (update (m.stored i) kid (some r.1.1.2)))
    (L := update m.logs kid (.step i run x r.1.1.1.1 [] :: m.logs kid)) (fun a f => ⟨update_of_ne f .., update_of_ne f .., fun l => ?_⟩) (fun l => ?_) ?_ rfl
    ⟨p₁, by simp only [Log.add, update_self, p₂, List.cons_append], (update_self kid r.1.2 m.register.coins).symm, fun l hl => ?_⟩
  · by_cases f' : l = i
    · subst f'; rw [update_self, update_of_ne f]
    · rw [update_of_ne f']
  · by_cases f' : l = i
    · subst f'; simp
    · rw [update_of_ne f']; exact id
  · rw [update_self]; rintro _ (_ | ⟨_, b⟩)
    exacts [fits_sign a _ (.head _), h.plain kid _ b]
  · by_cases f' : l = i
    · subst f'; exact ⟨d, by simp only [update_self, if_pos kept, Option.getD_some]⟩
    · simpa only [update_of_ne f', Log.add] using p₄ l hl
theorem turn_close (few : #C < Γ.ρ.T) (hi : i ∉ C) (kid x A M σ) : Turn D C U test n Qr z u X (.close kid x A M σ) := fun m c g T b y h a => by
  obtain ⟨-, _, k, rc, num, key, tk⟩ := h.kept i kid (a.2.2.1 i hi).1
  cases a.1.symm.trans rc
  obtain ⟨-, w, e, p₁, p₂, -⟩ := h.tied kid k key
  have sd : (x.rho, A) = (X k).1.1 := h.seed _ _ _ a.2.1 num
  simp only [answer, Nat.reduceLeDiff, if_false, le_refl, if_true, show (shade m c).keyed = m.keyed from rfl, key, Option.elim_some]
  intro b g' H G G' _ le
  have v := verdict_eq (w' := m.log kid) (test := test) (Qa := n.Qa) (Qs := n.Qs) (Qr := Qr) (d := (X k).1.2.1) (k := ((X k).1.1, x.t)) (σ := σ) few (h.plain kid)
    (Prod.ext p₁ (by simpa [tAt, e] using tk)) p₂ (sd ▸ a.2.2.2) fun l hl => h.clear _ l k (a.2.2.1 l hl).2 num
  have hs : accepts (fun b => offer (.inl (.inl (.inl b)))) 75 (Public.pk ((X k).1.1, x.t)) M σ =
      (onOracles (accepts (world₃ Γ).hash 75 (Public.pk ((X k).1.1, x.t)) M σ) : Prog (Hash₇ Γ) (Hashes₇ Γ) Prop).via fun y => (offer (.inl y) : Code π D R _) := by
    rw [onOracles, via_via]; symm; exact via_accepts' _ (world₃ Γ).hash ..
  rw [val_map, val_map, val_ext, outside, mean_map, sd, hs, val_hashes]
  rw [← e] at v
  exact (mean_mono _ fun r _ => le (r.1, m) (r.1, shade m c) (b, T) g' g r.2 ⟨rfl, c, rfl, h⟩).trans_eq (congrArg (mean · _) (congrArg (lawWith _ · H) v.symm))

/-! ## Stores and openings -/
theorem turn_store (r lst kid v t) : Turn D C U test n Qr z u X (.act i run (.store r lst kid v t)) := fun m c g T b y h a => by
  obtain ⟨k, num⟩ := Option.ne_none_iff_exists'.1 (y.seed r.sid (by rw [a.2.1.2]; nofun))
  simp only [answer, acting, Nat.reduceLeDiff, Nat.reduceEqDiff, if_false, if_true, true_and, false_and, num, Option.elim_some]
  refine .read _ fun l T₁ k₁ e₁ => .read _ fun d T₂ k₂ e₂ => .pass fun ok => ?_
  cases not_not.1 ok
  by_cases gen : m.Genuine C r
  · rw [if_pos gen]
    refine .pure ⟨rfl, c, rfl, (h.same (k₁.trans k₂)).stored y a.1 num a.2.1 a.2.2.2.1 a.2.2.2.2.1 gen (a.2.2.2.2.2 gen) (k₂ _ rfl _ e₁) e₂ (fun d => ?_) ..⟩
    simp only [keyOf, Nat.reduceLeDiff, if_false, num, Option.elim_some, reset, resetInner, resetVault, fresh, dealt, shift, update_idem, ← h.seed _ _ _ a.2.1.2 num]
  · rw [if_neg gen]
    refine .pure ⟨rfl, c, rfl, h.same (k₁.trans k₂) (e₃ := fun _ a => .inr a) (f₁ := Set.ext fun _ => by simp [Mach.after, gen]) (f₃ := fun l kid' f => ?_)⟩
    by_cases o : kid' = kid
    · subst o; obtain ⟨-, x, -, p, -⟩ := h.kept l _ f; rw [p, a.2.2.2.2.1 x p]; exact update_self ..
    · exact update_of_ne o ..
theorem shift_side {β L} {p : Code π D R α} {k w T} {f : _ → Code π D R β} (e : g k = none) : let y := (signing D).begun (X k).1 w
    Side C z u test n Qr X L p (f (some (y.1, fun i => if i ∈ C then some (y.2.1 i) else none))) (update g k (some ⟨⟨y.1, corrupts C⟩, y.2.1, y.2.2⟩)) T →
    Side C z u test n Qr X L p (move k (.inr w) >>= f) g T := fun h b g' H G G' one le => by
  rw [val_seq, val_move, e, shifting, mean_lawWith_pure]; exact h b g' H G G' one le
theorem naming_side (hi : i ∉ C) {c T b r k} (y : Tidy C m b) (h : Tie C test X m c g T) (mine : m.Mine i r) (new : m.echo r.sid = none) (num : m.number r.sid = some k)
    (op p w) : let s := (signing D).begun (X k).1 w; let m' := { m with echo := update m.echo r.sid (some (r.coms, op)), parts := update m.parts r.sid (some p) }
    (∀ v t, outcome (X k).1.1.2 (m'.ops C r.sid) = some (v, t) → t = s.1.1.2) → (¬ ∃ x ∈ m.asked, x.t = s.1.1.2) →
    Side C z u test n Qr X (fun a a' g' T' => a' = shade a c ∧ Tie C test X a c g' T') (naming C U 5 X r k m') (naming C U 6 X r k (shade m' c))
      (update g k (some ⟨⟨s.1, corrupts C⟩, s.2.1, s.2.2⟩)) T := by
  intro s m' ht na
  simp only [naming, show (shade m' c).ops C r.sid = m'.ops C r.sid from rfl, show (shows C U X k).1 = (X k).1.1 from rfl]
  rcases out : outcome (X k).1.1.2 (m'.ops C r.sid) with _ | ⟨v, t⟩
  · exact .pure ⟨rfl, h.opened y new num _ _ _ (fun _ _ a => a) (fun _ a => a) (fun _ _ a => .inl a) fun _ _ _ _ e => nomatch out.symm.trans e⟩
  refine .read _ fun lst T₁ k₁ e₁ => ?_
  rw [stopIf, if_neg fun a => na ⟨_, a.2, ht v t out⟩, stopIf, if_neg fun a => nomatch a.1]
  refine .read _ fun kid T₂ k₂ e₂ => .pass fun un => .seq ?_ fun _ T₃ k₃ => .seq (.safe _) fun _ T₄ k₄ => .pure ⟨rfl, ?_⟩
  · exact .across fun _ => .ite (.safe _) (.pure _)
  have free {a k'} (e : m.keyed a = some k') : a ≠ kid := by rintro rfl; exact un (y.keyed _ (by rw [e]; nofun))
  refine (h.same (k₁.trans (k₂.trans (k₃.trans k₄)))).opened y new num _ _ _ (fun a _ e => (update_of_ne (free e) ..).trans e) (fun _ a => .inr a) (fun a k' e => ?_)
    fun s' _ _ sd e => ?_
  · by_cases q : a = kid
    · subst q; cases (update_self ..).symm.trans e
      refine .inr ⟨rfl, h.start y hi un .., fun a' e' => by_contra fun q => ?_⟩
      obtain ⟨-, _, f, -⟩ := h.tied a' k ((update_of_ne q ..).symm.trans e')
      exact nomatch f.symm.trans (h.unused y new num)
    · exact .inl ((update_of_ne q ..).symm.trans e)
  · cases out.symm.trans e; cases mine.2.symm.trans sd
    exact ⟨lst, kid, k₄ _ rfl _ (k₃ _ rfl _ (k₂ _ rfl _ e₁)), k₄ _ rfl _ (k₃ _ rfl _ e₂), update_self .., (ht v t out).symm⟩
theorem fixing_side (s : Keys.Sizes Γ.ρ) (sub : C ⊆ U.1) (hi : i ∉ C) {c T b r} (y : Tidy C m b) (h : Tie C test X m c g T) (mine : m.Mine i r) (new : m.echo r.sid = none) :
    Side C z u test n Qr X (fun a a' g' T' => a' = shade a c ∧ Tie C test X a c g' T') (fixing C U 5 X r m) (fixing C U 6 X r (shade m c)) g T := by
  obtain ⟨k, num⟩ := Option.ne_none_iff_exists'.1 (y.seed r.sid (by rw [mine.2]; nofun))
  have sd := h.seed _ _ _ mine.2 num
  simp only [fixing, Nat.reduceLeDiff, if_false, if_true, le_refl, show (shade m c).number = m.number from rfl, num, pure_bind, bind_assoc]
  refine .seq (.safe _) fun T₀ T₁ k₁ => .seq ?_ fun mask T₂ k₂ => ?_
  · exact .across fun _ => .ite (.fetch ..) (.pure _)
  refine shift_side (h.unused y new num) (.alarm rfl fun na => .draw _ fun p hp => ?_)
  have hidden (w) : ((signing D).begun (X k).1 (w - (shows C U X k).2.1)).1.1.2 + image (shows C U X k).1.2 (w - ∑ V, (known U (shows C U X k)).piece V) =
      image (shows C U X k).1.2 ((X k).1.2.1.piece U) := hidden_eq (X k).1 w
  simp only [Option.elim_some, hidden]
  refine naming_side hi y (h.same (k₁.trans k₂)) mine new num _ _ _ (fun v t out => outcome_eq (u := v) (X k).1 s sub _ p (given_sum hi (fun e => if_pos e) hp) ?_) na
  refine .trans (congrArg _ (funext fun l => ?_)) out
  simp only [Mach.ops, update_self, Option.elim_some]; rfl
theorem turn_open (s : Keys.Sizes Γ.ρ) (sub : C ⊆ U.1) (r) : Turn D C U test n Qr z u X (.act i run (.open r)) := fun m c g T b y h a => by
  have rest {m : Mach π D R} {g T} (h : Tie C test X m c g T) : Side C z u test n Qr X (After C test X (.act i run (.open r)))
      (do let s ← sample (Common.unif B32); let y := (m.parts r.sid).elim 0 (· i); (fun _ => ((y.1, y.2, s), m)) <$> write (.commit r.sid i (y.1, y.2, s)) r.com)
      (do let s ← sample (Common.unif B32); let y := (m.parts r.sid).elim 0 (· i); (fun _ => ((y.1, y.2, s), shade m c)) <$> write (.commit r.sid i (y.1, y.2, s)) r.com) g T :=
    .seq (.sample _) fun _ _ k => .both (.safe _) fun _ _ k' => ⟨rfl, c, rfl, by exact h.same (k.trans k')⟩
  simp only [answer, acting, Nat.reduceLeDiff, if_false, show (shade m c).echo = m.echo from rfl]
  split
  · next new => exact (fixing_side s sub a.1 y h a.2.1 new).bind fun _ _ _ _ ⟨e, h'⟩ => e ▸ rest h'
  · exact rest h

end Glaze.Game.Generated.Plants.Keyed
