import MoulinMajority.Sealed.Identify.Witness.RunRound
import MoulinMajority.Witness.Runs.MoreJudgeAudit
import MoulinMajority.Witness.Runs.MoreJudgeFly
import Moulin.Proof.Chain.WitLive
/-! # The coordinator up to the commit point -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sealed.Seen hiding Round Early Late Ready Wave
open MoulinMajority.Sessions (types Mac)
open MoulinMajority.Witness (L V)
open Moulin.Proof.Box (Ora)
open Shared.Games Moulin.Proof
variable {G : Setup} {V' : Type} {F : Form G V'} {o : Tables G} {a : Answer G} {z : Request (types G V')} {H : Held G} {σ σ' : Bool} {c c' c'' cf : Config (layered F)}
  {K : Party G × Party G → Dig} {st : Party G → Store G} {dec : Bytes → Inner G} {key : KeyInfo} {n₀ : ℕ} {T : Table G} {r : ℕ → Broadcast G} {N n : ℕ} {β₀ : Bind}
  {h : Record G} {w : Party G → Word G} {x : Party G → Input G V'} {i : Party G} {pub : (types G V').Pub}

variable (o key n₀ T r β₀) in
/-- The further fields of the replies are those that the coordinator can form, and its tests pass. -/
structure Judge : Prop where
  (one : r 1 = {}) (three : r 3 = {}) (more : ∀ n, r (n + 4) = {}) (matrix : o (.inl (.a key.rho)) = 0) (bind : ∀ x y i c, o (.inr (.bindSeed x y i c)) = β₀)
  two : ∃ u : Finset (Fin 64), (#u = (whole G key n₀).audits ∧ ∀ c ∈ u, c.val < (whole G key n₀).candidates) ∧ r 2 = { audited := u.image (·.val), rows := fun _ _ => false }
  zero : ∀ i, (Seen.bodies G key n₀ T r 2 i).toCoordinator = 0
  audit : ∀ (l : RoundLog G) (b : Party G → Message G), (∀ i, (b i).toCoordinator = (Seen.bodies G key n₀ T r 3 i).toCoordinator) →
    (l.audit (whole G key n₀) (V (whole G key n₀) T none' r 2).broadcast b).2
  seeds : ∀ i ∈ (whole G key n₀).rounders, ∀ k ∈ (r 2).audited, ((Seen.bodies G key n₀ T r 3 i).seeds k).isSome
variable (key n₀ T r β₀) in
def Noted (n : ℕ) (h : Record G) : Prop := h.log.rounds.length = n ∧ (2 ≤ n → h.salt = 0 ∧ ∀ i, h.seeds i = (places (whole G key n₀) i).map fun _ => β₀) ∧
  ∀ k, 1 ≤ k → k < n → ∃ y ∈ h.log.rounds[k]?, y.2.broadcast = (V (whole G key n₀) T none' r k).broadcast ∧ ∀ i, (y.1 i).toCoordinator = (Seen.bodies G key n₀ T r k i).toCoordinator
theorem audit_mem {E : Finset (Fin 64) → Prop} {u} (hu : E u) : ({ audited := u.image (·.val), rows := fun _ _ => false } : Broadcast G) ∈ (do
    let u ← given (unif (Finset (Fin 64))) E
    let g ← unif (Fin 40 → Fin 90112 → Bool)
    pure { audited := u.image (·.val), rows := fun i n => g (.ofNat 40 i) (.ofNat 90112 n) } : PMF (Broadcast G)).support :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨u, Witness.More.given_mem (PMF.mem_support_uniformOfFintype _) hu, (PMF.mem_support_bind_iff _ _ _).2
    ⟨fun _ _ => false, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
theorem Goes.ite_bind {α β : Type} {B : Cheaters F} {q : Prop} {_ : Decidable q} {p p' : Coordinator F α} {f : α → Coordinator F β} {h h' h'' s s' s'' v v'}
    (u : Goes o B (if q then p else p') h s v h' s') (u' : Goes o B (f v) h' s' v' h'' s'') : Goes o B (if q then p >>= f else p' >>= f) h s v' h'' s'' := by
  split_ifs at u ⊢ <;> exact u.bind u'
attribute [local irreducible] Goes Plan.engine
theorem early_step (hC : G.corrupt = ∅) (hm : a.mute = ∅) (hδ : ∀ x y z i c, ditherAt i (o (.inr (.dither x y z i c))) = 0) (J : Judge o key n₀ T r β₀) (h0 : n ≠ 0) (kp : Noted key n₀ T r β₀ n h)
    {y} (ca : Carried o K dec h.th n w (Seen.bodies G key n₀ T r n) y) (e : ran o (toAll F 0 x) c = (w, c'))
    (deal : n = 1 → ∀ j, ∃ v, w j = .deal (Seen.bodies G key n₀ T r 1 j) ((places (whole G key n₀) j).map fun _ => β₀) v ∧ v.length = (partners (whole G key n₀) j).length)
    {s k} (af : Witness.after (whole G key n₀) i (L (whole G key n₀) T none' r n) = .send s k) {x'}
    (e' : ran o (relay F dec (whole G key n₀) false (r n) (h.th, w)) c' = (x', c'')) : ∃ x₂ : Party G → Input G V',
      ran o (toAll F 0 x₂) c' = (x'.2, c'') ∧ ∀ P : _ → Prop, (∀ H' h', H'.procs = H.procs → Noted key n₀ T r β₀ (n + 1) h' → h'.th = x'.1 → ∃ res, P res ∧ Ends o a z (early (fun _ _ _ m => some (dec m)) (whole G key n₀) key (fun _ => 0)
        (Witness.after (whole G key n₀) i (L (whole G key n₀) T none' r (n + 1))) h' x₂) H' σ c' res σ' cf) →
      ∃ res, P res ∧ Ends o a z (early (fun _ _ _ m => some (dec m)) (whole G key n₀) key (fun _ => 0) (.send s k) h x) H σ c res σ' cf := by
  set t := whole G key n₀ with ht
  set b := Seen.bodies G key n₀ T r n with hb
  obtain ⟨len, two, past⟩ := kp
  obtain ⟨sp₁, sp₂⟩ := relay_split ca e'
  have tg (d) : taggers t d = univ := taggers_all rfl rfl d
  obtain ⟨h₁, m, sd, sd', hmm, l₁, t₁, s₁, so, op⟩ : ∃ (h₁ : Record G) (m : Party G → Inner G × Option Mark) (sd : Party G → ℕ → Option Pair) (sd' : Party G → Fin 64 → Option Dig),
      (∀ j, m j = (({ b j with seeds := sd j }, sd' j, y j), if n = 1 then none else some (dueAt o K .view h.th univ j))) ∧ h₁.log = h.log ∧ h₁.th = h.th ∧
      (h₁.salt = 0 ∧ ∀ i, h₁.seeds i = (places t i).map fun _ => β₀) ∧ (n ≠ 1 → ∀ j k, (sd' j k).isSome = ((b j).seeds k).isSome) ∧
      ∀ H', ∃ h₂ : Record G, h₂ = { h₁ with no := h₂.no } ∧ Ends o a z (if n = 1 then (Record.dealt t h w).elim (pure ∘ .inl) fun z => (.inr ⟨·, z.2⟩) <$> salted ⟨t, fun _ => 0, z.1, fun j => (z.2 j).1.1⟩
        else (·.map id (h, ·)) <$> h.opened (fun _ _ _ m => some (dec m)) t univ (fun j => j ∉ t.signers ∧ s.step matches .commit) (fun _ => 0) w) H' σ c' (.inr (h₂, m)) σ c' := by
    by_cases u : n = 1
    · subst u
      choose v ev lv using deal rfl
      have y0 (j) : y j = 0 := ((if_pos rfl).mp (ca j)).2
      refine ⟨{ h with seeds := fun j => (places t j).map fun _ => β₀, keys := v, salt := 0 }, fun j => ((b j, fun _ => none, 0), none), fun j => (b j).seeds, fun _ _ => none,
        fun j => by rw [y0]; rfl, rfl, rfl, ⟨rfl, fun _ => rfl⟩, fun u => (u rfl).elim, fun H' => ⟨{ h with seeds := fun j => (places t j).map fun _ => β₀, keys := v, salt := 0, no := H'.salts }, rfl, ?_⟩⟩
      have : Record.dealt t h w = .inr ({ h with seeds := fun j => (places t j).map fun _ => β₀, keys := v }, fun j => ((b j, fun _ => none, 0), none)) := by
        unfold Record.dealt
        dsimp only
        rw [if_neg (sorted_empty fun j => by rw [ev j]; exact ⟨⟨_, _, _, rfl, by simp, lv j⟩, nofun, nofun⟩)]
        simp only [ev, show ∀ j, j ∈ t.parties from mem_univ, if_true]; rfl
      rw [if_pos rfl, this, Sum.elim_inr]
      refine Ends.map (fun u => Sum.inr (u, _)) ?_
      unfold salted
      exact Goes.get.ends.bind fun _ _ => (ask_salt _ 0).ends.bind fun _ _ => (Ends.modify rfl).bind fun _ _ => .pure _
    · have op (H') := ends_opened (a := a) (z := z) (h := H') (σ := σ) (c := c') (t := t) hδ ca u (r := h) rfl
        (last := fun j => j ∉ t.signers ∧ s.step matches .commit) (fun j v => v.1 (mem_univ j)) fun _ => 0
      obtain ⟨sd, sd', -, so, all⟩ := op H
      exact ⟨h, _, sd, sd', fun j => by rw [if_neg u], rfl, rfl, two (by omega), fun _ => so, fun H' => ⟨h, rfl, by rw [if_neg u]; exact (all H').map (Sum.map id (h, ·))⟩⟩
  have br : (replyTo t false (fun j => (m j).1.1) (r n)).broadcast = (V t T none' r n).broadcast := by simp only [hmm]; rfl
  have old (u : 2 ≤ n) : h.log.rounds.getLast?.elim {} (·.2.broadcast) = (V t T none' r (n - 1)).broadcast := by
    obtain ⟨y, e, v, -⟩ := past (n - 1) (by omega) (by omega)
    rw [List.getLast?_eq_getElem?, len, e]; exact v
  refine ⟨_, sp₂, fun P go => ?_⟩
  obtain ⟨H₁, g₁, p₁⟩ := ends_give (a := a) (z := z) (h := H) (σ := σ) hC hm i false e
  obtain ⟨h₂, e₂, H₂, g₂, p₂⟩ := op H₁
  have l₂ : h₂.log = h.log := by rw [e₂]; exact l₁
  obtain ⟨res, pr, H₃, g₃, p₃⟩ := go H₂ { h₂ with th := x'.1, log.rounds := h.log.rounds ++ [(fun j => (m j).1.1, replyTo t false (fun j => (m j).1.1) (r n))] } (p₂.trans p₁)
    ⟨by simp [len], fun _ => by rw [e₂]; exact s₁, fun k u v => by
      rcases (show k < n ∨ k = n by omega) with v | rfl
      · obtain ⟨y, e, v'⟩ := past k u v
        exact ⟨y, by rwa [Option.mem_def, List.getElem?_append_left (len ▸ v)], v'⟩
      · exact ⟨(fun j => (m j).1.1, replyTo t false (fun j => (m j).1.1) (r k)), by rw [Option.mem_def]; nth_rw 2 [← len]; exact List.getElem?_concat_length, br,
          fun i => by simp only [hmm]; rfl⟩⟩ rfl
  have unb (u : n = 3) : Finds o (calm F a z) (Record.unbound t h₂ (h.log.rounds.getLast?.elim {} (·.2.broadcast)).audited m) [] := by
    subst u
    unfold Record.unbound
    refine (Finds.each (v := fun _ _ => true) fun j => ?_).bind (by simp only [Bool.true_eq_false, exists_false, decide_false, List.filter_false]; exact .pure _)
    split_ifs with mj
    swap; · exact .pure _
    refine Finds.each fun k => ?_
    split_ifs with mk
    swap; · exact .pure _
    rw [old (by omega)] at mk
    obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 ((so (by omega) j k).trans (J.seeds j mj k mk))
    obtain ⟨u₀, hu, e₀⟩ := J.two
    have pl : k ∈ places t j := by
      rw [places, if_pos mj]
      obtain ⟨k', m', v⟩ := mem_image.1 (show k.1 ∈ u₀.image (·.val) by have : k.1 ∈ (r 2).audited := mk; rwa [e₀] at this)
      exact List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (v ▸ hu.2 k' m')⟩
    have := (Finds.point (o := o) (B := calm F a z) (.bindSeed u (h₂.nonces j) j k)).map fun y => decide ((h₂.seeds j)[(places t j).idxOf k]? = some y)
    have v : (h₂.seeds j)[(places t j).idxOf k]? = some (o (.inr (.bindSeed u (h₂.nonces j) j k))) := by
      rw [J.bind, show h₂.seeds j = (places t j).map fun _ => β₀ by rw [e₂]; exact s₁.2 j, List.getElem?_map, List.getElem?_idxOf pl]; rfl
    rw [decide_eq_true v] at this
    rw [hmm]; dsimp only; rw [e]; exact this
  have fin : Goes o (calm F a z) (h₂.wrap univ m (replyTo t false (fun j => (m j).1.1) (r n)) >>= fun y =>
      if n = 3 ∧ ¬ (h₂.log.audit t (h.log.rounds.getLast?.elim {} (·.2.broadcast)) fun j => (m j).1.1).2 ∨ n = 2 ∧ ¬ h₂.log.SquaresOk t fun j => (m j).1.1 then
        .inl <$> y.1.disclose t fun _ => 0 else early (fun _ _ _ m => some (dec m)) t key (fun _ => 0)
          (k (replyTo t false (fun j => (m j).1.1) (r n)).broadcast (replyTo t false (fun j => (m j).1.1) (r n)).broadcast.list) y.1 y.2) H₂ (σ, c') res H₃ (σ', cf) := by
    refine (finds_wrap (t := t) rfl (r := h₂) (by rw [e₂]; exact t₁) hmm false (r n) _ _).bind ?_
    dsimp only
    rw [if_neg, br]
    · rwa [Witness.after_succ, af, PartySteps.after_fly_cons, PartySteps.after_nil, sp₁, ← l₂] at g₃
    · rintro (⟨rfl, u⟩ | ⟨-, u⟩)
      · exact u (old (by omega) ▸ J.audit _ _ fun i => by simp only [hmm]; rfl)
      · exact u fun g _ s v => absurd v (Nat.not_lt_zero _)
  refine ⟨res, pr, H₃, ?_, p₃.trans (p₂.trans p₁)⟩
  rw [early]
  simp only [len, tg, show t.slots = 0 from rfl, ne_eq, not_true, false_and, if_false, if_true]
  refine g₁.bind (g₂.ite_bind ?_)
  dsimp only
  have no {q : Coordinator F (Finding G ⊕ PrepResult G × Record G × (Party G → Input G V'))} {f : List (Party G) → Finding G ⊕ _} (u : Goes o (calm F a z) q H₂ (σ, c') res H₃ (σ', cf)) :
      Goes o (calm F a z) (if ¬ ([] : List (Party G)) = [] then pure (f []) else q) H₂ (σ, c') res H₃ (σ', cf) := by rwa [if_neg (by simp)]
  rcases n with _ | _ | _ | _ | n
  · exact (h0 rfl).elim
  · rw [J.one] at fin
    rw [show h₂.salt = 0 by rw [e₂]; exact s₁.1]
    exact (Goes.pure _).bind (Goes.ite_bind (by rw [if_neg (by omega)]; exact .pure []) (no (f := fun l => .inl { blamed := l }) fin))
  · obtain ⟨u, hu, e⟩ := J.two
    rw [e] at fin
    refine Goes.bind (a := { audited := u.image (·.val), rows := fun _ _ => false }) (Goes.drawn (by convert audit_mem (G := G) (E := fun u => #u = t.audits ∧ ∀ c ∈ u, c.val < t.candidates) hu)) ?_
    exact (Goes.ite_bind (by rw [if_neg (by omega)]; exact .pure []) (no (f := fun l => .inl { blamed := l }) fin))
  · have := (Finds.oracles (o := o) (B := calm F a z) (call (Ora.a key.rho))).map fun A => ({ word := ofQ fun k => Moulin.Engine.nth (imageOf A (after (2816 *
      candidateOf t (h.log.rounds.getLast?.elim {} (·.2.broadcast)) (k / 1536)) (h₂.log.roundingSum t))) (k % 1536) } : Broadcast G)
    obtain ⟨y, e, -, v⟩ := past 2 (by omega) (by omega)
    have z0 : h₂.log.roundingSum t = 0 := funext fun n => by simp only [l₂, RoundLog.roundingSum, Option.mem_def.1 e, Option.elim_some, v, J.zero]; simp
    have w0 : (ofQ fun k => Moulin.Engine.nth (imageOf (Hop.eval (fun z => o (.inl z)) (call (Ora.a key.rho))) (after (2816 *
        candidateOf t (h.log.rounds.getLast?.elim {} (·.2.broadcast)) (k / 1536)) (h₂.log.roundingSum t))) (k % 1536)) = 0 := by
      funext k
      simp only [z0, Hop.eval_call, J.matrix, imageOf, ofQ, Moulin.Engine.nth, after, Chain.app_zero]
      split_ifs <;> simp
      rfl
    rw [w0] at this
    rw [J.three] at fin
    exact (this _ _).bind (Goes.ite_bind (by rw [if_pos rfl]; exact unb rfl _ _) (no (f := fun l => .inl { blamed := l }) fin))
  · rw [J.more] at fin
    exact (Goes.pure _).bind (Goes.ite_bind (by rw [if_neg (by omega)]; exact .pure []) (no (f := fun l => .inl { blamed := l }) fin))
end MoulinMajority.Sealed.Identify
