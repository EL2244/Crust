import Gyre.Unfiltered.Witness.Play3
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Witness
open Classical

variable {α : Type} {n : ℕ} {A : Mat} {t : Vec 6 Fq} {s1 : Vec 5 Fq} {tr : Bytes}

theorem steps_calls {c : Call → Bool} (hc : c (.step 0) = false) {k : Unit → Coin.Prog Call Call.Reply α} {m : ℕ}
    (hk : (k ()).Calls c m) : ∀ n, (steps n >>= k).Calls c m
  | 0 => hk
  | n + 1 => ⟨by rw [hc]; exact Nat.zero_le _, fun _ => by rw [hc]; exact steps_calls hc hk n⟩

theorem can_be_won : CanBeWon := by
  refine ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, ?_⟩
  rw [← realWith_wins]
  refine realWith_pos (h := fun _ _ => 0) fun rho tr v => ⟨zeros [], St.init 0, .ret _, ?_⟩
  exact (verify_zeros rfl rho []).bind (.ret _)

theorem large_norm : 724481 < infNorm large.z := by
  refine lt_of_lt_of_le ?_ (Finset.le_sup (f := fun i => (large.z i).valMinAbs.natAbs) (Finset.mem_univ 0))
  show 724481 < (724482 : Fq).valMinAbs.natAbs
  have : (724482 : Fq).valMinAbs = 724482 := ZMod.valMinAbs_natCast_of_le_half (a := 724482) (by norm_num)
  rw [this]; norm_num

theorem answers_when_ready : AnswersWhenReady := fun A t s1 tr i m s v s' l => by
  refine ⟨fun hv => ?_, fun ⟨r, hr⟩ => (leaf_ready hr l).1⟩
  by_contra hr
  rw [respond_unready _ m hr] at l
  exact hv (Prod.mk.inj (leaf_pure.1 l)).1

theorem replays_leaf {p : Coin.Prog Call Call.Reply Forgery} {f : Forgery} {s' : St} : ∀ {given : List Bytes} {s : St},
    Replays p given → given ⊆ s.msgs → Leaf (p.serve (respond tr (realFin A t s1)) s) (f, s') →
    f.msg ∈ s'.msgs ∨ 524288 - 196 ≤ infNorm f.z := by
  induction p with
  | ret b =>
    intro given s H hg l
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (leaf_pure.1 l)
    exact H.imp_left fun e => hg e
  | coin n k ih => intro given s H hg l; rw [serve_coin] at l; cases l with | coin i l => exact ih i (H i) hg l
  | ask x k ih =>
    intro given s H hg l
    rw [serve_ask, leaf_bind] at l
    obtain ⟨⟨v, s₁⟩, l₁, l⟩ := l
    have keep := List.Subset.trans hg (leaf_respond l₁).1
    cases x with
    | hash x => exact ih v (H v) keep l
    | step i => exact ih v (H v) keep l
    | message i m =>
      refine ih v (H v) ?_ l
      split_ifs with hv
      · exact keep
      obtain ⟨r, hr⟩ := (answers_when_ready _ _ _ _ _ _ _ _ _ l₁).1 hv
      rw [(leaf_ready hr l₁).2.1]
      exact List.cons_subset_cons _ hg

theorem steps_replays {k : Unit → Coin.Prog Call Call.Reply Forgery} {given : List Bytes} (hk : Replays (k ()) given) :
    ∀ n, Replays (steps n >>= k) given
  | 0 => hk
  | n + 1 => fun _ => steps_replays hk n

theorem replay_loses : ReplayLoses := by
  refine ⟨answers_when_ready, fun 𝒜 H => Pr_zero fun l => ?_, fun f _ _ _ _ => steps_replays (fun v => ?_) 16,
    fun m => realWith_pos (h := fun _ _ => 0) fun rho tr v => ?_⟩
  · obtain ⟨A, _, l⟩ := leaf_bind.1 l
    obtain e | ⟨rho, s1, t, tr, v, f, s, l₁, l⟩ := leaf_game l
    · cases e
    have w := leaf_wins l
    obtain e | e := replays_leaf (H _ _ _ _) (List.nil_subset _) l₁
    · exact w.2 e
    · exact absurd w.1 (not_lt.2 e)
  · show Replays (.ret (if v = [] then large else f)) (if v = [] then [] else [f.msg])
    split_ifs
    · exact .inr (le_trans (by norm_num) large_norm.le)
    · exact .inl List.mem_cons_self
  obtain ⟨s, r, hr, _, hs, u⟩ := ready_under (α := Forgery) (h := fun _ _ => 0) (tr := tr) (realFin 0 0 0)
  obtain ⟨⟨w, s₁⟩, u₁⟩ := Under.total (fun _ _ => 0) (respond tr (realFin 0 0 0) (.message 0 m) s)
  obtain ⟨hw, _, e⟩ := leaf_ready hr u₁.leaf
  refine ⟨zeros m, s₁, u _ _ (u₁.bind ?_), verify_zeros (e.trans hs) rho m⟩
  show Under _ (.ret (if w = [] then large else zeros m, s₁)) _
  rw [if_neg hw]
  exact .ret _

end Gyre.Unfiltered.Witness
