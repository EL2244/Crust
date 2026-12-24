import Stateless.Steps.Proof.Completes
import Stateless.Steps.Proof.Own
import Stateless.Steps.Proof.Signs.Steps
import Stateless.Steps.Proof.Signs.Host
/-! # An honest run signs

On all fixed answers, the session for nonces reports the true rounding of nonce 0 with cookies and directed MACs, the session for
attempts starts on these facts, and its evaluators' own values act as the true ones in steps 6 to 9. -/
noncomputable section
namespace Stateless.Steps
open Classical Finset Function Common Honest
open Stateless.Sessions (Index Item TagKey KeyPiece Pieces label send6 send7 send8 send9 trueValues trueView polys claimOf
  sound9_true)
open Stateless.Sessions.Honest (ok_true takes6 takes7 takes8)

namespace Honest
theorem lists_first {s : Sess} {hi : ℕ} (hs : ∀ ν, s.S.items ν = if ν = 0 then some (0, hi) else none) (i : Item) :
    s.S.Lists i ↔ i.1 = 0 ∧ (i.2 : ℕ) < hi := by
  unfold Sessions.Session.Lists
  rw [hs]
  split_ifs with h <;> simp [h]

theorem list_first {s : Sess} (hs : ∀ ν, s.S.items ν = if ν = 0 then some (0, 1) else none) : s.list = [(0, 0)] :=
  List.perm_singleton.1 ((List.perm_ext_iff_of_nodup Sess.nodup_list (List.nodup_singleton _)).2 fun i => by
    rw [Sess.mem_list, lists_first hs, List.mem_singleton, Prod.ext_iff, Nat.lt_one_iff, Fin.ext_iff (a := i.2)]; rfl)

theorem valid_nonce {s : Sess} (hk : s.kind = .nonces) (hd : s.S.Distinct)
    (hs : ∀ ν, s.S.items ν = if ν = 0 then some (0, 1) else none) : s.Valid := by
  refine ⟨hd, by rw [list_first hs]; exact List.cons_ne_nil _ _, ?_⟩
  rw [hk]
  refine ⟨fun ν r hr => ?_, by rw [list_first hs]; exact Nat.le_of_lt_succ (by norm_num)⟩
  rw [hs] at hr
  split_ifs at hr
  · exact (Option.some.inj hr).symm
  · cases hr

theorem valid_attempts {s : Sess} {hi : ℕ} (hk : s.kind = .attempts) (hd : s.S.Distinct)
    (hs : ∀ ν, s.S.items ν = if ν = 0 then some (0, hi) else none) (h0 : 0 < hi) (h16 : hi ≤ 16) : s.Valid := by
  refine ⟨hd, List.ne_nil_of_mem (Sess.mem_list.2 ((lists_first hs (0, 0)).2 ⟨rfl, h0⟩)), ?_⟩
  rw [hk]
  refine ⟨fun ν r hr => ?_, fun ν ν' h _ => ?_⟩
  · rw [hs] at hr
    split_ifs at hr
    · obtain rfl := Option.some.inj hr; exact ⟨h0, by dsimp only; omega, by dsimp only; omega⟩
    · cases hr
  · rw [hs] at h
    split_ifs at h with e
    · rw [e]; exact Nat.lt_add_left _ (by norm_num)
    · cases h

variable {P : Setup} {Q : Type} {R : Q → Type}
/-- The facts for an evaluator of a second session on the same parties hold, after a session for nonces with one fact `f`. -/
theorem facts_hold (w₀ w : Scene P Q R) (hd : w.dr = w₀.dr) (hl : w.l = w₀.l) (hr : Set.range w₀.s.party = Set.range w.s.party)
    (r : Place → Option (Reply P)) (f : Known) (h0 : r 0 = none)
    (h : ∀ y ≠ 0, ∃ m, r y = some m ∧ m.reports = [w₀.report (w₀.s.party y) f]) {y : Place} (hy : y ≠ 0) :
    ∃ c, factsFrom w₀.s r w.s y = [(f, c)] ∧ ev w.o (holds w.h w.s w.l y (f, c)) = some () := by
  have inj := party_injective w₀.valid.1
  have inj' := party_injective w.valid.1
  have reports (x : Place) : ((List.finRange 3).flatMap fun x' => if w₀.s.party x' = w.s.party x then
      (r x').elim [] (·.reports) else []) = if w.s.party x = w₀.s.party 0 then [] else [w₀.report (w.s.party x) f] := by
    obtain ⟨x', e⟩ : w.s.party x ∈ Set.range w₀.s.party := hr ▸ ⟨x, rfl⟩
    obtain ⟨m₁, e₁, r₁⟩ := h 1 (by decide)
    obtain ⟨m₂, e₂, r₂⟩ := h 2 (by decide)
    simp only [← e, inj.eq_iff, show List.finRange 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_nil, h0, e₁, e₂,
      Option.elim_some, Option.elim_none, r₁, r₂]
    obtain rfl | rfl | rfl := place_cases x' <;> simp
  unfold factsFrom
  dsimp only
  by_cases e : w.s.party y = w₀.s.party 0
  · have n₀ : w.s.party 0 ≠ w.s.party y := inj'.ne hy.symm
    have n₁ : w.s.party (across y) ≠ w.s.party y := inj'.ne (across_ne hy).2.1
    rw [if_neg (by rw [reports y, if_pos e]; simp), reports (across y), if_neg (e ▸ n₁)]
    erw [reports 0]
    rw [if_neg (e ▸ n₀)]
    refine ⟨_, rfl, ?_⟩
    simp only [holds, Scene.report, if_neg n₀.symm, if_neg n₁.symm, ev_bind, ev_lift, w.dr_eq, Option.bind_some, hd]
    rw [hl, ev_need _ (by rfl), Option.bind_some, ev_need _ rfl]
  · rw [if_pos (by rw [reports y, if_neg e]; simp), reports y, if_neg e]
    refine ⟨_, rfl, ?_⟩
    simp only [holds, Scene.report, ev_bind, ev_lift, w.dr_eq, Option.bind_some, hd]
    rw [hl, ev_need _ rfl]
end Honest

/-- **An honest run signs.** -/
theorem honestRunSigns : HonestRunSigns := by
  intro P H expandA a sk J held key F κ s₀ s hi x h1 h2 hkey k₀ k₁ d₀ d₁ hr hmsg i₀ i₁ hx h16 t pk mu h run hsig
  have : IsEmpty (World.plain H expandA).Q := inferInstanceAs (IsEmpty Empty)
  refine pr_aside _ _ _ fun o => ?_
  let v := trueValues H a.2 sk key F κ mu
  let w₀ := Honest.real H a.2 pk t J held key F κ s₀ (valid_nonce k₀ d₀ i₀) (label mu) 0 o
  let w := Honest.real H a.2 pk t J held key F κ s (valid_attempts k₁ d₁ i₁ (by omega) h16) (label mu)
    (fun ν => if ν = 0 then v.g 0 else 0) o
  -- the session for nonces
  obtain ⟨z₀, e₀⟩ := w₀.res_coordinate (fun _ => answer H a.2 pk J h) (fun _ => []) (noted J (label mu) s₀) (s₀.C.E + 4)
    (fun m hm y z => res_answer (congrArg (fun m => label (muOf H pk m)) hmsg) (w₀.ev_start _ _ (.inr k₀)) (Scene.res_reply (w := w₀) computes hm y) z) ⟨∅, ∅, ∅⟩
  have facts {y : Place} (hy : y ≠ 0) := facts_hold w₀ w rfl rfl hr (w₀.reply (w₀.dels (s₀.C.E + 4))) (.rounded 0 (v.g 0))
    (by rw [Scene.reply, ev, w₀.res_late (ds := w₀.dels _) (by rw [Scene.length_dels, Scene.last_zero]; exact Nat.add_lt_add_left (by norm_num) _)]
        rfl)
    (fun y hy => by
      obtain ⟨said, out, ⟨hr, hn, -⟩, e⟩ := Scene.reply_last (w := w₀) computes hy
      refine ⟨_, e, ?_⟩
      have hl : w₀.s.list = [(0, 0)] := list_first i₀
      rw [hn k₀, hl, List.map_singleton, List.map_singleton, hr.g k₀ (x := (0, 0)) (by rw [hl]; exact List.mem_singleton_self _)]
      rfl) hy
  -- steps 6 to 9
  have like {y : Place} (hy : y ≠ 0) (out : Rounded) (ho : w.Right out) :
      Like (ownValues H a.2 pk key F κ (w.ctx y) out) v s.S (s.party y) (s.party (across y)) := by
    have hg (i : Item) (hi : s.S.Lists i) : w.g i.1 = gOf (F (label mu) i.1).1 := by
      rw [((lists_first i₁ i).1 hi).1]; rfl
    refine like_own H a.2 pk sk key F κ (w.ctx y) out hkey ((party_injective d₁).ne (across_ne hy).2.1) rfl hg (fun i hi => ?_)
      fun i hi => w.ctx_tags k₁ y (Sess.mem_list.2 hi)
    rw [ho.w1 k₁ (Sess.mem_list.2 hi), hg i hi]
    rfl
  have hw : ∀ j, v.w1 j = (trueView H a.2 sk F mu j).1 := fun _ => rfl
  have ht : ∀ j, v.total j = polys (trueView H a.2 sk F mu j).2.2 (trueView H a.2 sk F mu j).2.1 := fun _ => rfl
  have hok : ∀ p W j ps, v.ok p W j (claimOf v p W j ps) := ok_true H a.2 sk key F κ mu
  have step {α : Type} {c : Prop} (hc : c) (b : α) : ev o (need c >>= fun _ => pure b) = some b := by
    rw [ev_bind, ev_need _ hc]; rfl
  have ans : w.Answers (send6 v s.S) (send7 H pk t v s.S (send6 v s.S)) (send8 v s.S (send7 H pk t v s.S (send6 v s.S)))
      (send9 H a.2 pk t v s.S (send6 v s.S) (send8 v s.S (send7 H pk t v s.S (send6 v s.S)))) := by
    refine ⟨k₁, fun out ho => (like (y := 2) (by decide) out ho).send6, fun out ho => ?_, fun out ho => ?_, formed8_send8 _ _ _,
      fun out ho => ?_⟩
    · have l := like (y := 1) (by decide) out ho
      exact (step ((l.takes6 _).2 (takes6 hok)) _).trans (congrArg some (l.send7 _))
    · have l := like (y := 2) (by decide) out ho
      exact (step ((l.takes7 _).2 (takes7 hw ht hok)) _).trans (congrArg some (l.send8 d₁.2.2 _))
    · have l := like (y := 1) (by decide) out ho
      exact (step (And.intro ((l.takes8 _ _).2 (takes8 ht hok))
        ((l.sound9 _ _).2 (sound9_true H a sk key F κ s.S ⟨h1, h2⟩))) _).trans (congrArg some (l.send9 _ _))
  -- the session for attempts
  obtain ⟨z₁, e₁⟩ := w.res_coordinate (fun _ => answer H a.2 pk J h) (factsFrom s₀ (w₀.reply (w₀.dels (s₀.C.E + 4))) s)
    (noted J (label mu) s) (s.C.E + 7) (fun m hm y z => by
      by_cases hy : y = 0
      · subst hy
        exact res_answer rfl (w.ev_start _ _ (.inl rfl)) (rounds_dealer _ _ _ _ w.g 0 ▸ ans.res_reply computes hm 0) z
      · obtain ⟨c, e, hc⟩ := facts hy
        refine res_answer rfl ?_ (ans.res_reply computes hm y) z
        erw [e]
        exact w.ev_start_fact hy k₁ i₁ _ _ rfl hc _) (noted J (label mu) s₀ 2 (noted J (label mu) s₀ 1 (noted J (label mu) s₀ 0 z₀)))
  obtain ⟨m, em, hm⟩ := ans.reply_sig computes
  obtain ⟨σ, hσ, hs, hv⟩ := send9_first H a sk J key F κ s.S x ⟨h1, h2⟩ ((lists_first i₁ _).2 ⟨rfl, hx⟩) hsig
  rw [res_bind]
  erw [e₀]
  rw [Option.bind_some]
  dsimp only
  rw [res_bind]
  erw [e₁]
  exact ⟨_, rfl, m, em, σ, hm ▸ hσ, hs, hv, noted_all d₁ z₁⟩
end Stateless.Steps
