import Moulin.Proof.Engine.Bridge
import Moulin.Proof.Engine.TossPlan
import MoulinUnaided.Proof.EngineWitness.EnterReply
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Walk
open Classical Finset MoulinUnaided.Engine.Witness.Enter
open _root_.Common (ofCoins Tab lazy Two)
variable {Z Z' Q β γ σ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type}

/-- The program can return `a` when `O` answers its calls. -/
inductive Walk (O : (z : Z) → V z) : Common.Prog Z V β → β → Prop
  | ret (a : β) : Walk O (.ret a) a
  | draw {δ : Type} {p : PMF δ} {k a} (b : δ) : b ∈ p.support → Walk O (k b) a → Walk O (.draw p k) a
  | ask {z k a} : Walk O (k (O z)) a → Walk O (.ask z k) a
variable {O : (z : Z) → V z} {O' : (z : Z') → V' z}
theorem Walk.pure (a : β) : Walk O (Pure.pure a) a := .ret a
theorem Walk.bind {p : Common.Prog Z V β} {f : β → Common.Prog Z V γ} {a b} (h : Walk O p a) (h' : Walk O (f a) b) :
    Walk O (p >>= f) b := by
  induction h with
  | ret a => exact h'
  | draw b hb _ ih => exact .draw b hb (ih h')
  | ask _ ih => exact .ask (ih h')
theorem Walk.map {p : Common.Prog Z V β} {a} (f : β → γ) (h : Walk O p a) : Walk O (f <$> p) (f a) := h.bind (.pure _)
theorem Walk.call (z : Z) : Walk O (Common.call z) (O z) := .ask (.ret _)
theorem Walk.sample {p : PMF β} {b} (h : b ∈ p.support) : Walk O (Common.sample p) b := .draw b h (.ret b)
theorem Walk.unif [Fintype β] [Nonempty β] (b : β) : Walk O (Common.sample (Common.unif β)) b :=
  .sample (PMF.mem_support_uniformOfFintype b)
theorem Walk.via {p : Common.Prog Z V β} {a} {e : (z : Z) → Common.Prog Z' V' (V z)} (he : ∀ z, Walk O' (e z) (O z))
    (h : Walk O p a) : Walk O' (p.via e) a := by
  induction h with
  | ret a => exact .ret a
  | draw b hb _ ih => exact .draw b hb ih
  | ask _ ih => exact (he _).bind ih
theorem Walk.keep {p : Common.Prog Z V β} {a} {h : (z : Z) → σ → Common.Prog Z' V' (V z × σ)} {s : σ}
    (he : ∀ z, Walk O' (h z s) (O z, s)) (w : Walk O p a) : Walk O' (p.serve h s) (a, s) := by
  induction w with
  | ret a => exact .ret _
  | draw b hb _ ih => exact .draw b hb ih
  | ask _ ih => exact (he _).bind ih
theorem Walk.lazy {ν : (z : Z) → PMF (V z)} (hO : ∀ z, O z ∈ (ν z).support) {p : Common.Prog Z V β} {a} (h : Walk O p a)
    (T : Tab V) (hT : ∀ z v, T z = some v → v = O z) : a ∈ (Common.lazy ν p T).support := by
  induction h generalizing T with
  | ret a => exact (PMF.mem_support_pure_iff _ _).2 rfl
  | draw b hb _ ih => exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih T hT⟩
  | @ask z k a _ ih =>
    cases hz : T z with
    | some v => rw [lazy_ask_some k hz, hT z v hz]; exact ih T hT
    | none =>
      rw [lazy_ask_none k hz]
      refine (PMF.mem_support_bind_iff _ _ _).2 ⟨O z, hO z, ih _ fun z' v h => ?_⟩
      by_cases e : z' = z
      · subst e; rw [Function.update_self] at h; exact (Option.some.inj h).symm
      · rw [Function.update_of_ne e] at h; exact hT z' v h
variable (O) in
def Under (h : (x : Q) → σ → Common.Prog Z V (R x × σ)) (p : Common.Prog Q R β) (s : σ) (a : β) (s' : σ) : Prop :=
  Walk O (p.serve h s) (a, s')
section
variable {h : (x : Q) → σ → Common.Prog Z V (R x × σ)} {s s' s'' : σ}
theorem Under.pure (a : β) : Under O h (Pure.pure a) s a s := .ret _
theorem Under.bind {p : Common.Prog Q R β} {f : β → Common.Prog Q R γ} {a b} (w : Under O h p s a s') (w' : Under O h (f a) s' b s'') :
    Under O h (p >>= f) s b s'' := by
  unfold Under
  rw [Bridge.fserve_bind]
  exact Walk.bind w w'
theorem Under.map {p : Common.Prog Q R β} {a} (f : β → γ) (w : Under O h p s a s') : Under O h (f <$> p) s (f a) s' := w.bind (.pure _)
theorem Under.call {x : Q} {r} (w : Walk O (h x s) (r, s')) : Under O h (Common.call x) s r s' := Walk.bind w (.ret _)
theorem Under.sample {p : PMF β} {b} (hb : b ∈ p.support) : Under O h (Common.sample p) s b s := .draw b hb (.ret _)
theorem Under.cbind {p : Coin.Prog Q R β} {f : β → Coin.Prog Q R γ} {a b} (w : Under O h (ofCoins p) s a s')
    (w' : Under O h (ofCoins (f a)) s' b s'') : Under O h (ofCoins (p >>= f)) s b s'' := ofCoins_bind p f ▸ w.bind w'
theorem Under.cmap {p : Coin.Prog Q R β} {a} (f : β → γ) (w : Under O h (ofCoins p) s a s') : Under O h (ofCoins (f <$> p)) s (f a) s' :=
  w.cbind (.pure _)
theorem Under.unif [Fintype β] [Nonempty β] (b : β) : Under O h (ofCoins (Coin.unif β)) s b s := by
  unfold Coin.unif
  refine .draw ((Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm) b) (PMF.mem_support_uniformOfFintype _) ?_
  simp only [Equiv.symm_apply_apply]
  exact .ret _
end

variable {G : Setup} {F : Face G} {α : Type} {K : After F α} {O : (z : K.Z) → K.V z} {ρ : Rules G} {s : Crs G} {w : World G} {z : K.σ}
variable (K O ρ s) in
def Moves (x : Move F) (w : World G) (z : K.σ) (y : x.Reply) (w' : World G) (z' : K.σ) : Prop :=
  Under O K.around (ofCoins (answer ρ s (real ρ s) x w)) z (y, w') z'
theorem hops {p : PartyProg G β} {r : Stop G β} (h : Enter.Hops p r) : Under O K.around (ofCoins (advance (F := F) false p)) z r z := by
  induction h with
  | ret a => exact .pure _
  | coin i _ ih => exact .draw i (PMF.mem_support_uniformOfFintype i) ih
  | draw x hx _ ih => exact Under.cbind (a := x) (Under.call ((Walk.sample hx).map _)) ih
  | fly m k => exact .pure _
def sight (a : Run G) (r : Stop G (Option (Kept G))) : Seen G :=
  some ((sentOf r).body, fun i => if i ∈ a.dg.1.new ∩ G.C then (sentOf r).dealing (some i) else 0)
theorem settles {c a} {p : Steps G (Kept G)} {r} (h : Enter.Hops p.run r) (hr : r ≠ .inl none) :
    Under O K.around (ofCoins (w.settle (real (F := F) ρ s) c a p)) z
      (sight a r, { w with runs := w.runs.set c (landed a r), tags := tagged a r ++ w.tags }) z := by
  have ha : Under O K.around (ofCoins (advance (decide a.Leads && (real (F := F) ρ s).exact c) p.run)) z r z := by
    rw [show (real (F := F) ρ s).exact c = false from rfl, Bool.and_false]; exact hops h
  rcases r with (_ | kept) | ⟨m, k⟩
  · exact (hr rfl).elim
  · refine ha.cbind ?_
    dsimp only
    rw [if_neg (show ¬ (real (F := F) ρ s).stops a kept from id), show sight a (.inl (some kept)) = some ({}, 0) by
      simp [sight, sentOf, Pi.zero_def]]
    exact .pure _
  · exact ha.cbind (.pure _)
theorem starts {t : Moulin.Engine.Task G} {j r} (ht : t.Ok) (hj : j ∈ t.old \ G.C) (hc : w.runs.length < ρ.nb)
    (hR : (honest t.old).head? = some j → w.runs = [] ∧ 0 < G.R) (h : Enter.Hops (crew (scene ρ s t) j) r) (hr : r ≠ .inl none) :
    ∃ x, let a : Run G := ⟨j, (t, []), x, 0, none, 0, none, none⟩
      Moves K O ρ s (.start j t) w z (sight a r) { w with runs := w.runs ++ [landed a r], tags := tagged a r ++ w.tags } z := by
  have ho := (mem_sdiff.1 hj).1
  rw [crew, if_pos (show j ∈ (scene ρ s t).t.old from ho), liftM_eq, run_lift_bind] at h
  obtain ⟨x, hx, h⟩ := h.quiet_bind (Quiet.drawn j)
  refine ⟨x, ?_⟩
  have hm := settles (K := K) (O := O) (ρ := ρ) (s := s) (z := z) (c := w.runs.length)
    (w := { w with runs := w.runs ++ [⟨j, (t, []), x, 0, none, 0, none, none⟩] }) (a := ⟨j, (t, []), x, 0, none, 0, none, none⟩) h hr
  unfold Moves
  rw [answer, if_pos ⟨ht, mem_sdiff.2 ⟨mem_union_left _ ho, (mem_sdiff.1 hj).2⟩, hc, fun h => by simp [(hR h.1).1, (hR h.1).2]⟩]
  refine Under.cbind (a := .inl x) ?_ (by simpa [real, ho] using hm)
  rw [show (real (F := F) ρ s).exact w.runs.length = false from rfl, Bool.and_false]
  exact hops hx
theorem replies {c a e k} {b : Common G} {held r g giv} (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k)) (hr : a.rest = none)
    (hn : a.dg.2 = [] → b.nonces a.party = .inl c ∧ ∀ j i, b.nonces j = .inl i → i < w.runs.length)
    (hT : ∀ n ∈ e, w.Tagged n a.dg) (h4 : e = some .four → w.fours.lookup a.dg.near = some g)
    (hg : giv = if e = some .one then ∑ i ∈ a.dg.1.old \ G.C, (w.nearTag .one a.dg i).elim 0 (·.dealing a.party) else a.given)
    (hk : Enter.Hops (k ⟨b.body, held, giv, w.coin (e.getD .final) a.dg, if e = some .four then g else 0, none⟩).run r) (hne : r ≠ .inl none) :
    Moves K O ρ s (.reply c b held 0) w z (sight (replied a b giv) r)
      { w with runs := w.runs.set c (landed (replied a b giv) r), tags := tagged (replied a b giv) r ++ w.tags } z := by
  have e2 : (if a.dg.2 = [] then (real (F := F) ρ s).read w a b else a.rest) = none := by
    rw [hr]; exact ite_self _
  have hm := settles (K := K) (O := O) (ρ := ρ) (s := s) (z := z) (c := c) (w := w) (a := replied a b giv) hk hne
  unfold Moves
  simp only [answer, ha, hw]
  rw [if_pos ⟨hn, fun n he => World.Tagged.tests (hT n he) _⟩]
  by_cases h : e = some .four
  · rw [if_pos h, World.four, h4 h]
    rw [if_pos h] at hm
    simp only [pure_bind, zero_add, ← hg, e2]
    exact hw ▸ hm
  · rw [if_neg h]
    rw [if_neg h] at hm
    simp only [pure_bind, zero_add, ← hg, e2]
    exact hw ▸ hm
theorem gates {c a e v y z'} (ha : w.runs[c]? = some a) (hl : a.Leads) (hk : a.kept.isSome) (hp : w.passed = [])
    (hT : w.Tagged .final a.dg) (he : w.entry ρ s a = some e) (hz : Walk O (K.enter v e z) (some y, z')) :
    Moves K O ρ s (.pass c v) w z (some y) { w with passed := c :: w.passed } z' := by
  unfold Moves
  simp only [answer, ha]
  rw [if_pos ⟨hl, hk, by simp [hp], hT⟩]
  refine Under.cmap (a := some y) (fun r : Option F.T => (r, if r.isSome then { w with passed := c :: w.passed } else w)) ?_
  show Under O K.around (ofCoins ((w.entry ρ s a).elim (pure none) fun e => Coin.call (Top.enter v e))) z _ _
  rw [he]
  exact Under.call hz
end MoulinUnaided.Engine.Witness.Walk
