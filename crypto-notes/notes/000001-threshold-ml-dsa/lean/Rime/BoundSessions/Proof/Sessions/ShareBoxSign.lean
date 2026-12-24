import Rime.BoundSessions.Proof.Sessions.ShareBoxSignTie
import Rime.BoundSessions.Proof.Sessions.ShareInv
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Share.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {g : Table ρ W} {j : Bytes → Out} {G : Group (Gs ρ W)}
  {s s' : State ρ W} {t : BS ρ W} {e : Entry ρ W} {b : Sums.Content ρ W}
theorem pads_full (x : Both g G s t e b) (u : Under g G s') (A : s'.kept.Apart) (op : s'.kept.opened = s.kept.opened) {i a c o}
    (m : (i, a, c, o) ∈ s'.kept.signed) (ct : c.ssid = e.ct) (all : ∀ h ∈ b.honest, (b.x h).isSome) : o = full g G e c := by
  obtain ⟨mine, zero, src⟩ := u.signed i a c o m
  funext h
  unfold full
  split_ifs with hS hC
  · exact u.corrupt hC (src h hS)
  · obtain ⟨a', c', m', ct'⟩ := x.bound h (all h (by
      rw [Sums.Content.honest, (x.opened i a c (op ▸ mine) ct).1]; exact mem_sdiff.2 ⟨hS, hC⟩))
    refine u.pad A (src h hS) (.inl ⟨a', c', op ▸ m', ?_, (x.opened h a' c' m' ct').2.2.2⟩)
    rw [← (u.opened h a' c' (op ▸ m')).2.2.2.2.1, (u.content A mine (op ▸ m') (ct.trans ct'.symm)).2.2.2 h hS]
  · exact zero h hS
theorem asked_sign (i l free u sd) : Asked C' g j i l free (.sign u sd) := by
  intro s a t G E k F F' live tie hG hE dead le
  have U := (live.1.named G hG).2.2.2.2
  have idle : F ((none, []), after s i l (s.links (i, l)) [] s.kept) ≤ F' ((none, []), later a a i l (a.links (i, l)) [], t) :=
    le _ _ _ _ fun _ => tie.more i l [] (tie.links _) rfl rfl rfl fun _ => id
  have lk := tie.links (i, l)
  have lU := U.link i l
  generalize s.links (i, l) = L at *
  generalize a.links (i, l) = L' at *
  obtain ⟨off, o⟩ := L
  obtain ⟨off', o'⟩ := L'
  obtain rfl : off' = off := congrArg Prod.fst lk
  have lo : o'.map (fun o => (o.1.1, o.2)) = o.map fun o => (o.1.1, o.2) := by
    have := congrArg (fun x => x.2.map fun y => (y.1, y.2.2.2)) lk
    simpa only [strip, Option.map_map, comp_def] using this
  rcases o with _ | ⟨⟨u₀, tk⟩, _ | c⟩ <;> rcases o' with _ | ⟨⟨u₁, tk'⟩, _ | c'⟩ <;> simp only [Option.map, Option.some.injEq,
    Prod.mk.injEq, reduceCtorEq, and_false] at lo
  · exact (avg_pure ..).trans_le (idle.trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
  · exact (avg_pure ..).trans_le (idle.trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
  obtain ⟨rfl, rfl⟩ := lo
  by_cases hu : u₁ = u
  swap
  · simp only [step, request, hu, if_false]; exact (avg_pure ..).trans_le (idle.trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
  subst hu
  obtain ⟨K₁, K₂, K₃, a₁, a₂, a₃, left⟩ := left_sign g G i E k (roomOf s.base G.gid free) (commits s.base.log) u₁ sd off' tk c' s.kept
  rw [left]
  have gone {K l'} (h : Alike l' s.kept K) :
      F ((none, []), after s i l ⟨off', none⟩ [] K) ≤ F' ((none, []), later a a i l ⟨off', none⟩ [], t) :=
    le _ _ _ _ fun _ => tie.more i l [] rfl h.1 h.2.1 h.2.2.1 fun y m => h.2.2.2 ▸ List.mem_append_right _ m
  by_cases main : Passes g G sd c' s.kept ∧ ∃ k, (picksOf g G sd c' s.kept k).isSome
  swap
  · rw [right_start C' g j G i E k _ u₁ sd off' tk tk' c' s.kept a tie.cells, if_neg main, avg_pure]
    split_ifs with h h'
    · exact absurd ⟨h, h'⟩ main
    · exact (avg_pure ..).trans_le (gone a₂)
    · exact (avg_pure ..).trans_le (gone a₁)
  rw [if_pos main.1, if_pos main.2]
  obtain ⟨-, -, -, unsigned, -, opened⟩ := lU u₁ tk (some c') rfl
  have op := opened c' rfl
  obtain ⟨e, me, ce⟩ := List.mem_map.1 (tie.cover i c'.ssid ⟨tk, c', op, rfl⟩)
  have lt : a.find c'.ssid < a.entries.length := List.findIdx_lt_length_of_exists ⟨e, me, by simpa using ce⟩
  have ct : a.entries[a.find c'.ssid].ct = c'.ssid := of_decide_eq_true (List.findIdx_getElem (w := lt))
  have he := List.getElem?_eq_getElem lt
  have lt' : a.find c'.ssid < t.contents.length := tie.length ▸ lt
  have hb := List.getElem?_eq_getElem lt'
  generalize a.entries[a.find c'.ssid] = e at he ct
  generalize t.contents[a.find c'.ssid] = b at hb
  have both := tie.both G hG _ e b he hb
  obtain ⟨hS, -, hx, -⟩ := both.opened i tk c' op ct.symm
  have unbound (h) (n : b.x h = none) : b.flags h = none := by
    by_contra f
    obtain ⟨a', c'', o', m, q⟩ := both.flags h (Option.isSome_iff_ne_none.2 f)
    simp [(both.opened h a' c'' (U.signed h a' c'' o' m).1 q).2.2.1] at n
  have hf : b.flags i = none := by
    by_contra f
    obtain ⟨a', c'', o', m, q⟩ := both.flags i (Option.isSome_iff_ne_none.2 f)
    obtain ⟨rfl, -⟩ := U.once live.2 (U.signed i a' c'' o' m).1 op (q.trans ct)
    exact unsigned (List.mem_map.2 ⟨_, m, rfl⟩)
  have hE' : t.shares i = some E := by rw [(tie.shares i).1, hE]; rfl
  by_cases hp : ∀ p ∈ b.picks, p = picksOf g G sd c' s.kept
  swap
  · refine (Share.avg_zero _ fun r hr => dead _ _ fun lv => hp fun p q => ?_).trans_le bot_le
    obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨-, ho, hs⟩ := (jobOf g G i E k sd tk c' s.kept).after_same g z K₃
    have := pads_full both (lv.1.named G hG).2.2.2.2 lv.2 (ho.trans a₃.2.1) (i := i) (a := tk) (c := c')
      (o := padsOf g G sd c' s.kept) (by simp [after, hs, a₃.2.2.2]) ct.symm (both.picks p q).1
    rw [(both.picks p q).2 i tk c' op ct.symm, ← this]
  have mem : i ∈ b.honest := by
    rw [Sums.Content.honest, hS]; exact mem_sdiff.2 ⟨(U.opened i tk c' op).2.2.1, (U.opened i tk c' op).2.2.2.1⟩
  have r : Ready g (jobOf g G i E k sd tk c' s.kept) G s t e b := ⟨both, ct, hS, hx, hE', hf, mem,
    fun p q => (hp p q).trans (jobOf_p ..).symm, fun q => by
      obtain ⟨h, m, n⟩ := both.waiting q
      refine ⟨h, mem_erase.2 ⟨fun v => ?_, ?_⟩, unbound h n⟩
      · rw [show h = i from v, hx] at n; cases n
      · rw [Sums.Content.honest, hS] at m; exact m⟩
  rw [right_sign C' g j e G i E k _ u₁ sd off' tk tk' c' s.kept a tie.cells main he hb hx hE' hf hS hp, avg_bind, avg_bind,
    ← jobOf_p g G i E k sd tk c' s.kept]
  refine Share.avg_le_avg _ fun y _ => ?_
  rw [avg_map, avg_map, r.law]
  refine Share.avg_le_avg _ fun z hz => le _ _ _ _ fun _ => ?_
  exact r.tie tie hG he a₃ (other_support hz) l rfl
theorem step_sign (i l free u sd) : Step C' g j (.request i l free (.sign u sd)) := step_request (asked_sign i l free u sd)
end Rime.BoundSessions.Share.Box
