import Pingo.Game.Inner.Attempts.Keep

/-! # Pingo: the calls that do not reach the game on attempts -/
noncomputable section
namespace Pingo.Game.Attempts
open Classical Finset Function
open Common Coin Relation Ledger
open JointTest (Test)
variable {Γ : Family} {G : Setting Γ} {l : Ledger Γ} {s : St Γ} {u : Sim Γ} {c : G.T.Core} {a r : ℕ} {x : Inner Γ} {t : Fips}

/-- The program calls nothing, and its result has the distribution `μ`. -/
def Shows {Q α : Type} {R : Q → Type} (p : Common.Prog Q R α) (μ : PMF α) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ), lawWith h p s = μ.map (·, s)
namespace Shows
variable {Q α β : Type} {R : Q → Type}
theorem pure (a : α) : Shows (pure a : Common.Prog Q R α) (pure a) := fun _ _ s => (PMF.pure_map (·, s) a).symm
theorem sample (μ : PMF α) : Shows (sample μ : Common.Prog Q R α) μ := fun _ _ _ => rfl
theorem bind {p : Common.Prog Q R α} {μ} {f : α → Common.Prog Q R β} {ν : α → PMF β} (h : Shows p μ) (h' : ∀ a, Shows (f a) (ν a)) :
    Shows (p >>= f) (μ >>= ν) := fun σ g s => by
  rw [lawWith_seq, h, PMF.bind_map]
  exact (congrArg _ (funext fun a => h' a σ g s)).trans (PMF.map_bind ..).symm
theorem map {p : Common.Prog Q R α} {μ} (f : α → β) (h : Shows p μ) : Shows (f <$> p) (f <$> μ) := fun σ g s => by
  rw [lawWith_map, h, PMF.monad_map_eq_map, PMF.map_comp, PMF.map_comp]; rfl
theorem each {n : ℕ} {f : Fin n → Common.Prog Q R α} {ν : Fin n → PMF α} (h : ∀ i, Shows (f i) (ν i)) : Shows (each n f) (each n ν) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun a => (ih fun i => h i.succ).bind fun v => pure _
/-- The distribution of independent draws for each index. -/
def all {ι : Type} [Fintype ι] (ν : ι → PMF α) : PMF (ι → α) :=
  (· ∘ Fintype.equivFin ι) <$> Common.each _ fun n => ν ((Fintype.equivFin ι).symm n)
theorem every {ι : Type} [Fintype ι] {f : ι → Common.Prog Q R α} {ν : ι → PMF α} (h : ∀ i, Shows (f i) (ν i)) :
    Shows (every f) (all ν) := map _ (each fun _ => h _)
theorem elim {γ : Type} (o : Option γ) {p : Common.Prog Q R α} {μ} {f : γ → Common.Prog Q R α} {ν : γ → PMF α} (h : Shows p μ)
    (h' : ∀ a, Shows (f a) (ν a)) : Shows (o.elim p f) (o.elim μ ν) := by cases o; exacts [h, h' _]
theorem ite (P : Prop) [Decidable P] {p p' : Common.Prog Q R α} {μ μ'} (h : Shows p μ) (h' : Shows p' μ') :
    Shows (if P then p else p') (if P then μ else μ') := by split_ifs; exacts [h, h']
end Shows

theorem coupled_support {α β : Type} {Rel : α → β → Prop} {γ : Type} (μ : PMF γ) (f : γ → α) (g : γ → β)
    (h : ∀ v ∈ μ.support, Rel (f v) (g v)) : Coupled Rel 1 0 (μ.map f) (μ.map g) := fun F F' _ e => by
  rw [mean_map, mean_map, one_mul, add_zero]; exact mean_mono μ fun v hv => e _ _ (h v hv)
/-- Both sides draw the answer from one distribution and call nothing. -/
theorem after_shows (μ : PMF x.Ans) (f : x.Ans → St Γ) (g : x.Ans → Sim Γ)
    (h : Shows (stage G.C G.k.pub G.d.2 14 l x s) ((fun y => (y, f y)) <$> μ))
    (h' : Shows (fake (C := G.C) (h := G.h) (some' := G.pos) (G.h.seen G.d) G.k.pub l x u) ((fun y => (y, g y)) <$> μ))
    (K : ∀ y ∈ μ.support, Link G (⟨x, y⟩ :: l) (f y) (g y) c a r) :
    Coupled (After G l x a r) 1 0 (G.left l x s t) (G.right l x u c t) := by
  rw [Setting.left, Setting.right, h, h', PMF.monad_map_eq_map, PMF.monad_map_eq_map, PMF.map_comp, PMF.map_comp]
  exact coupled_support μ _ _ fun y hy => ⟨rfl, rfl, K y hy⟩
/-- The calls that no attempt reads. -/
def Quiet : Inner Γ → Prop
  | .pool .. | .toss .. | .opens .. | .score .. => False
  | _ => True
theorem Link.quiet {T pick y} {s' : St Γ} (K : Link G l s u c a (r + (isAnswer x).toNat)) (ok : l.Allows G.C T pick x) (q : Quiet x)
    (coins : ∀ pid, l.Has (.coins pid) → got (⟨x, y⟩ :: l) (.coins pid) = l.got (.coins pid))
    (same : s' = { s with value := s'.value }) (old : ∀ vw j, l.Has (.respond vw j) → s'.value vw j = s.value vw j)
    (new : ∀ vw j z pid b L, x = .respond vw j → l.scene vw = some z → l.place z.ct = some (pid, b, L) →
      s'.value vw j = modq (JointTest.parts (s.nonce 14 pid b z.k j)).1 +
        scale ((l.scored pid b z.k j).elim 0 (·.1)) (G.d.2 (L.S j) (L.team b)).share) :
    Link G (⟨x, y⟩ :: l) s' u c a r := by
  rw [same]
  exact K.next ok (fun _ _ e => by subst e; exact q) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ K.pick K.key K.lock K.good K.msgs ⟨rfl, rfl⟩ K.fresh
    (fun pid L b k e hb hk => (K.slots pid L b k e hb hk).keep K.legal ok
      ⟨fun _ e => by subst e; exact q, fun _ _ _ _ e => by subst e; exact q.elim, fun _ _ e => by subst e; exact q, coins pid,
        rfl, fun _ => rfl⟩ rfl fun _ => id)
    (fun _ => .inl) K.count (fun vw j _ _ _ _ m _ _ => ⟨old vw j m, rfl⟩) new
theorem Link.still {T pick y} (K : Link G l s u c a (r + (isAnswer x).toNat)) (ok : l.Allows G.C T pick x) (q : Quiet x)
    (coins : ∀ pid, x ≠ .coins pid) (resp : ∀ vw j, x ≠ .respond vw j) : Link G (⟨x, y⟩ :: l) s u c a r :=
  K.quiet ok q (fun pid _ => got_skip (coins pid).symm) rfl (fun _ _ _ => rfl) fun _ _ _ _ _ _ e => (resp _ _ e).elim
/-- A call that changes no state. -/
theorem joined_still (q : Quiet x) (w : weight x = 0) (coins : ∀ pid, x ≠ .coins pid) (resp : ∀ vw j, x ≠ .respond vw j)
    (h : ∀ l s (u : Sim Γ), u.tapes = s.tapes → u.hid = s.hid → u.key = s.key → u.lock = s.locks → ∃ μ : PMF x.Ans,
      Shows (stage G.C G.k.pub G.d.2 14 l x s) ((·, s) <$> μ) ∧
      Shows (fake (C := G.C) (h := G.h) (some' := G.pos) (G.h.seen G.d) G.k.pub l x u) ((·, u) <$> μ)) : Joined G x := by
  intro l s u c a r t K ok
  obtain ⟨μ, h, h'⟩ := h l s u K.tapes K.hid K.key K.lock
  rw [w] at K
  exact after_shows μ _ _ h h' fun y _ => K.still ok q coins resp
theorem shows_pure {Q σ : Type} {R : Q → Type} (y : x.Ans) (s : σ) :
    Shows (pure (y, s) : Common.Prog Q R _) ((·, s) <$> (pure y : PMF x.Ans)) := by rw [map_pure]; exact .pure _
section Calls
variable (G)
theorem joined_unit : ∀ x : Inner Γ, (match x with
    | .leaf .. | .tryLeaf .. | .list .. | .tryTurn .. | .commit .. | .trySd .. | .content .. | .bind .. | .tryGate .. | .view .. => True
    | _ => False) → Joined G x := by
  intro x hx
  cases x <;> first
    | exact hx.elim
    | exact joined_still trivial rfl nofun nofun fun l s u _ _ _ _ => ⟨pure (), shows_pure _ _, shows_pure _ _⟩
theorem joined_unif : ∀ x : Inner Γ, (match x with | .cells .. | .gate .. | .reply .. | .weights .. => True | _ => False) →
    Joined G x := by
  intro x hx
  cases x <;> first
    | exact hx.elim
    | exact joined_still trivial rfl nofun nofun fun l s u _ _ _ _ => ⟨unif _, .map _ (.sample _), .map _ (.sample _)⟩
theorem joined_read (A c) : Joined G (.read A c) := joined_still trivial rfl nofun nofun fun l s u e _ _ _ =>
  ⟨pure (s.tapes A c), shows_pure _ _, e ▸ shows_pure _ _⟩
theorem joined_coin (ct j v) : Joined G (.coin ct j v) := joined_still trivial rfl nofun nofun fun l s u _ _ _ _ =>
  ⟨_, .map _ (.ite _ (.map _ (.sample _)) (.map _ (.sample _))), .map _ (.ite _ (.map _ (.sample _)) (.map _ (.sample _)))⟩
theorem joined_tryKey (vw i v) : Joined G (.tryKey vw i v) := joined_still trivial rfl nofun nofun fun l s u _ _ e e' =>
  ⟨pure _, shows_pure _ _, by simp only [fake, e, e']; exact shows_pure _ _⟩
theorem at_eq {s : St Γ} {u : Sim Γ} (e : u.tapes = s.tapes) (e' : u.hid = s.hid) : u.at G.C = St.at G.C s := by
  funext L; rw [Sim.at, St.at, e, e']
theorem joined_kappa (pid n j) : Joined G (.kappa pid n j) := joined_still trivial rfl nofun nofun fun l s u e e' _ _ =>
  ⟨_, .map _ (.elim _ (.pure _) fun _ => .every fun _ => .sample _), by
    simp only [fake, at_eq G e e']; exact .map _ (.elim _ (.pure _) fun _ => .every fun _ => .sample _)⟩
theorem joined_prove (ct k j) : Joined G (.prove ct k j) := joined_still trivial rfl nofun nofun fun l s u e e' _ _ =>
  ⟨_, .map _ (.elim _ (.pure _) fun _ => (Shows.sample _).bind fun _ => (Shows.every fun _ => .sample _).bind fun _ =>
      (Shows.every fun _ => .map _ (.sample _)).bind fun _ => .pure _), by
    simp only [fake, at_eq G e e']
    exact .map _ (.elim _ (.pure _) fun _ => (Shows.sample _).bind fun _ => (Shows.every fun _ => .sample _).bind fun _ =>
      (Shows.every fun _ => .map _ (.sample _)).bind fun _ => .pure _)⟩
theorem elim_elim {α β γ : Type} (o : Option α) (z : β) (f : α → γ → β) (d : γ) (g : α → γ) :
    o.elim z (fun L => f L (o.elim d g)) = o.elim z fun L => f L (g L) := by cases o <;> rfl
theorem joined_point (lst j) : Joined G (.point lst j) := joined_still trivial rfl nofun nofun fun l s u e e' _ _ => by
  let f (L : Layout Γ) (T : Tapes Γ) : F × Option (Fin (Γ.row.f + 1) → F) :=
    (Γ.places.point (cellsAt T L (.elem (.toss lst))) j,
      if j ∉ L.star G.C then some (Seeds.coeffs Γ.places (cellsAt T L (.elem (.toss lst)))) else none)
  have h : stage G.C G.k.pub G.d.2 14 l (.point lst j) s = pure (((l.listed lst).bind l.layout).elim (0, none) fun L =>
    f L (((l.listed lst).bind l.layout).elim s.tapes (St.at G.C s)), s) := rfl
  have h' : fake (C := G.C) (h := G.h) (some' := G.pos) (G.h.seen G.d) G.k.pub l (.point lst j) u =
    pure (((l.listed lst).bind l.layout).elim (0, none) fun L => f L (u.at G.C L), u) := rfl
  rw [h, h', elim_elim, at_eq G e e']
  exact ⟨pure _, shows_pure (x := .point lst j) _ _, shows_pure (x := .point lst j) _ _⟩
theorem joined_coins (pid) : Joined G (.coins pid) := by
  intro l s u c a r t K ok
  refine after_shows _ _ _ (.map _ (.elim _ (.map _ (.sample _)) fun _ => .pure _)) (.map _ (.elim _ (.map _ (.sample _)) fun _ => .pure _))
    fun y hy => K.quiet ok trivial (fun p m => ?_) rfl (fun _ _ _ => rfl) nofun
  by_cases e : p = pid
  · subst e
    obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 (got_isSome.2 m)
    rw [e] at hy ⊢
    exact got_hit.trans (congrArg some ((PMF.mem_support_pure_iff ..).1 hy))
  · exact got_skip fun q => e (Inner.coins.inj q)
theorem joined_respond (vw j) : Joined G (.respond vw j) := by
  intro l s u c a r t K ok
  obtain ⟨z, e, -, ⟨pid, b, L⟩, f, -⟩ := id ok
  have e : l.scene vw = some z := e
  have f : l.place z.ct = some (pid, b, L) := f
  have n : ¬ l.Has (.respond vw j) := ok.fresh K.legal trivial
  let v := modq (JointTest.parts (s.nonce 14 pid b z.k j)).1 +
    scale ((l.scored pid b z.k j).elim 0 (·.1)) (G.d.2 (L.S j) (L.team b)).share
  refine after_shows (unif _) (fun _ => { s with value := fun w q => if (w, q) = (vw, j) then v else s.value w q }) (fun _ => u) ?_
    (.map _ (.sample _)) fun y _ =>
      K.quiet ok trivial (fun _ _ => got_skip nofun) rfl (fun w q m => if_neg fun h => n (by cases h; exact m)) ?_
  · simp only [stage, responds, e, f, Option.bind_some, Option.map_some, Option.elim_some, Nat.reduceLT, if_false]
    exact .map _ (.sample _)
  · intro w q z' p b' L' h e' f'
    cases h; cases e.symm.trans e'; cases f.symm.trans f'
    exact if_pos rfl
theorem joined_pool (pid L) : Joined G (.pool pid L) := by
  intro l s u c a r t K ok
  refine after_shows (pure ()) (fun _ => s) (fun _ => { u with first := update u.first pid u.next, next := u.next + L.blocks * L.size })
    (shows_pure _ _) (by rw [map_pure]; exact .pure _) fun y _ => ?_
  have no : l.layout pid = none := ok
  have g := K.legal.cons y ok
  have other {p M} (e : l.layout p = some M) : p ≠ pid := fun q => by subst q; cases no.symm.trans e
  have lay {p M} (e : layout (⟨.pool pid L, y⟩ :: l) p = some M) : (p = pid ∧ M = L) ∨ (l.layout p = some M) := by
    rw [layout_hit] at e; split_ifs at e with q
    exacts [.inl ⟨q.symm, (Option.some.inj e).symm⟩, .inr e]
  have pl ct : place (⟨.pool pid L, y⟩ :: l) ct = l.place ct := K.legal.place_pool no ct y
  refine ⟨g, K.tapes, K.hid, K.pick, K.key, K.lock, K.good, K.msgs, fun p M e => ?_, fun p M p' M' e e' ne => ?_,
    fun n h => K.fresh n (le_self_add.trans h), fun p M b k e hb hk => ?_, fun vw e => ?_, K.count, fun vw j z p b M m e f => ?_,
    by have := K.pools; simp only [weight] at this ⊢; omega, K.replies⟩
  · rcases lay e with ⟨rfl, rfl⟩ | e
    · simp
    · simp only [update_of_ne (other e)]; exact (K.room _ _ e).trans le_self_add
  · rcases lay e with ⟨q, -⟩ | f <;> rcases lay e' with ⟨q', -⟩ | f'
    · exact (ne (q.trans q'.symm)).elim
    · simp only [q, update_of_ne (other f'), update_self]; exact .inr (K.room _ _ f')
    · simp only [q', update_of_ne (other f), update_self]; exact .inl (K.room _ _ f)
    · simp only [update_of_ne (other f), update_of_ne (other f')]; exact K.apart _ _ _ _ f f' ne
  · rcases lay e with ⟨rfl, rfl⟩ | e
    · have op j : ¬ Opened (⟨.pool p M, y⟩ :: l) p b j := fun ⟨ct, _, _, f, _⟩ => by
        rw [pl] at f; cases no.symm.trans (place_layout f)
      have sc j : scored (⟨.pool p M, y⟩ :: l) p b k j = none := by_contra fun h => op j (scored_backed g h).2.1
      rw [Test.Core.slot, K.fresh _ (by simp only [number, update_self]; omega), Option.getD_none]
      refine ⟨rfl, ?_, fun j => iff_of_false (fun h => h rfl) (op j), (if_neg ?_).symm,
        fun j => by rw [sc]; rfl, fun j o => (op j o).elim, fun all => ?_, False.elim⟩
      · rw [tossed_other (x := .pool p M) nofun, tossed_eq_none.2 fun v m => ?_]; · rfl
        obtain ⟨_, f, -⟩ := K.legal.backed m; cases no.symm.trans f
      · rintro ⟨ct, _, _, _, f, -⟩; rw [pl] at f; cases no.symm.trans (place_layout f)
      · obtain ⟨q, ac, hq⟩ := exists_honest_active G.facts.row G.facts.few M b
        exact (all q ac hq (sc q)).elim
    · have : number { u with first := update u.first pid u.next, next := u.next + L.blocks * L.size } M p b k = number u M p b k := by
        simp only [number, update_of_ne (other e)]
      rw [this]
      exact (K.slots p M b k e hb hk).keep K.legal ok ⟨nofun, nofun, nofun, fun _ => got_skip nofun, rfl, fun _ => rfl⟩ rfl fun _ => id
  · obtain ⟨z, w, e, f, all⟩ := K.locks vw e
    exact ⟨z, w, ok.scene e, ok.place f, fun p ac hp => (all p ac hp).cons⟩
  · rw [pl] at f
    exact K.value vw j z p b M ((has_cons.1 m).resolve_left nofun) e f
end Calls
end Pingo.Game.Attempts
