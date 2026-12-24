import MoulinHelped.Proof.AlgShift
import MoulinHelped.Proof.AlgSpread
import MoulinHelped.Proof.Programs.All
import MoulinHelped.Witness.Runs.MoreJudgeEarly
import MoulinHelped.Witness.Runs.RestQuadTable
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped MoulinHelped.Witness Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def hubFields (t : Task G) (c : Party G → ℕ) (u : Finset (Fin 64)) (W : Vals) : ℕ → Broadcast G
  | 0 => { nonces := fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0 }
  | 2 => { audited := u.image (·.val), rows := fun _ _ => false }
  | 3 => { word := W }
  | _ => {}

theorem follows_exist (hG : G.Ok) (g : Oracles) {t : Task G} (ht : t.Ok) (hall : t.parties = univ) {S : Finset (Party G)}
    {key : KeyInfo} {K : Size} (htb : t = .batch S key K) (hK0 : K.slots = 0) (hne : (hon t).Nonempty) {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support) (c : Party G → ℕ) :
    ∃ T r N κ, (∀ A : ℕ → CorruptReply G, (∀ n < N, (A (n + 2)).mute = ∅ ∧ (A (n + 2)).streams = 0 ∧ (A (n + 2)).spoil = (fun _ => ∅) ∧
        (A (n + 2)).said = fun j => .sent (sentAfter t T δ r n j)) → Follows g t key T δ r c A N κ) ∧
      ∀ u : ℕ → Vals, ∃ e : ℕ → Vals, ∀ j ∈ hon t,
        cut (2816, 0) (curve t.f u (G.point j) - κ.out j (own' t T δ j) .keyMask) = curve t.f e (G.point j) := by
  have hn : t.receivers = ∅ := by rw [htb]; rfl
  have hk : t.slots = 0 := by rw [htb]; exact hK0
  have hK : 4 ≤ t.attempts ∧ t.attempts ≤ 32 := by subst htb; obtain ⟨K, k, w, T'⟩ := K; exact ⟨ht.2.2.2.1, ht.2.2.2.2.1⟩
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htb; obtain ⟨K, k, w, T'⟩ := K; show _ ≤ _ + _ + 32 + _ + _; omega
  have hF := planned G hG t ht hk
  obtain ⟨T, hT, -, htot⟩ := exists_totalsC shifts hG t ht hn hF δ fun n => if n < t.plan.signs then 1 else 0
  have hb : ¬ Find.Bad t (Find.totals t (own' t T δ)) := not_bad_of t ht _
    (fun n hn => by rw [htot n (by omega), if_pos hn]; exact one_ne_zero) fun c hc => by rw [htot _ (by omega), if_neg (by omega)]
  let u : Finset (Fin 64) := Iio ⟨t.attempts, by omega⟩
  have hu : #u = t.attempts ∧ ∀ c ∈ u, c.val < 2 * t.attempts :=
    ⟨by simp [u], fun c hc => by have : c.val < t.attempts := Fin.lt_def.1 (mem_Iio.1 hc); omega⟩
  let r₀ := hubFields t c u 0
  let r := hubFields t c u (wordOf t (g (Ora.a key.rho)) (V t T δ r₀ 2).broadcast fun n =>
    ∑ i ∈ t.rounders, ((sentAfter t T δ r₀ 2 i).toCoordinator n).2)
  have hL : L t T δ r 2 = L t T δ r₀ 2 := by
    simp only [L, replies]; rfl
  obtain ⟨N, κ, -, hd, hmin⟩ := batch_first planned hG t ht (by omega) T δ r ⟨by
    show #(u.image (·.val)) = _; rw [card_image_of_injective _ Fin.val_injective, hu.1], fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (show x ∈ u.image (·.val) from hx); exact mem_range.2 (hu.2 y hy)⟩ hb
  have hin : ∀ j, j ∈ t.parties := fun j => hall ▸ mem_univ j
  obtain ⟨i, hi⟩ := id hne
  have h1 : 1 < N := by
    by_contra h
    have hd₀ := hd i (hin i)
    interval_cases N
    · obtain ⟨k, hk1⟩ := after_zero t T δ r i; rw [hk1] at hd₀; cases hd₀
    · obtain ⟨k, hk1⟩ := after_one t T δ r i; rw [hk1] at hd₀; cases hd₀
  refine ⟨T, r, N, κ, fun A hA => ⟨⟨hG, ht⟩, hall, ⟨S, K, hK0, htb⟩, hne, hδ, hT, rfl, rfl, ⟨u, hu, rfl⟩, ?_, fun _ => rfl, h1,
    calm_of_firstC t T δ r hT hn (fun _ => κ) (fun j _ => hd j (hin j)) fun n h j _ => hmin n h j (hin j),
    fun n h j => after_fly_of t T δ r h (hd j (hin j)) (hmin n h j (hin j)), fun j => hd j (hin j), hA⟩, fun v => ?_⟩
  · simp only [sentAfter, V, hL]; rfl
  · obtain ⟨out, r₃, hκ, hout⟩ := done_ended hF hn ((member_done hk).1 (hd i (hin i)))
    obtain ⟨a, ha⟩ := Find.points_onCurve hG ht hn (agree_ownOf t T (dithOf t δ))
    obtain ⟨b, hb⟩ := lined_entry hout r₃ (o := own' t T δ) ⟨a true, fun j _ => ha true j (by simp [Task.dealtTo, hn, hin])⟩ 0 v
    refine ⟨fun m => cutL (2816, 0) (v m - b m .keyMask), fun j hj => ?_⟩
    have hm := congrFun (hb j hj) .keyMask
    simp only [update_of_ne (show Output.keyMask ≠ Output.pad by simp), update_of_ne (show Output.keyMask ≠ Output.key by simp),
      Pi.single_zero, Pi.zero_apply, add_zero] at hm
    rw [hκ, hm, ← map_curve]
    show cutL (2816, 0) _ = _
    congr 1
    simp only [curve, Finset.sum_apply, Pi.smul_apply, smul_sub, ← Finset.sum_sub_distrib]

variable {g : Oracles} {key : KeyInfo} {δ : Row → ℕ → Pair} {T : Table G} {r : ℕ → Broadcast G} {A : ℕ → CorruptReply G} {N : ℕ} {κ : PrepResult G}

theorem batch_misfit {S : List (Party G)} {K : Size} {t : Task G} (htb : t = .batch S.toFinset key K) (hK0 : K.slots = 0) (w₀ : World G)
    (F : Follows g t key T δ r (slot t w₀.runs.length) A N κ) (xs : List (Move G)) (i : Party G) (n : ℕ) (s : State G)
    (hs : ∀ j ∈ hon t, (later G g).takes t j (s, false) = true) (hnb : w₀.runs.length + G.n ≤ G.maxRuns)
    (hcap : w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) (hun : w₀.tables.lookup (rid₀ t T δ r) = none)
    (hP : ∀ y ∈ w₀.committed, y.2 = 0) (m : CoordRuns G) (x : Party G → Vals) (hm : (A (N + 2)).mute = ∅)
    (hlie : ∀ j ∈ G.corrupt, (A (N + 2)).said j = .sent { toCoordinator := x j })
    (hx : ∀ j ∈ hon t, x j = cut (2816, 0) ((s.share t j).getD 0 - κ.out j (own' t T δ j) .keyMask))
    (hf : fit G.point t.parties t.f x = none) :
    ∃ m' z', Goes g (listed xs A) (batch S i key K n) m ((2 : ℕ), (w₀, s)) (some { misfit := some x }, false) m'
      ((N + 3 : ℕ), z') ∧ z'.2.reports = s.reports := by
  obtain ⟨h, v, c', m₁, w₁, hg, hst, hc, hw, hP₁⟩ := F.early xs i w₀ s rfl hs hnb hcap hnamed hun m
  obtain ⟨n', rfl⟩ : ∃ n', N = n' + 1 := ⟨N - 1, by have := F.long; omega⟩
  obtain ⟨y, a, m₂, z', hg₂, hC, hH, hrep⟩ := gather_pass g t T δ r xs A (n' + 2) hm F.dith F.apart htb hK0 hc
    (by have := F.long; omega) F.calm (fun j _ => F.done j) hw (hP₁ ▸ hP) s v hst.view false m₁
  have hy : ∀ j, ∃ b, y j = .sent b ∧ b.toCoordinator = x j := fun j => by
    by_cases hj : j ∈ G.corrupt
    · exact ⟨_, (hC j hj).trans (hlie j hj), rfl⟩
    · have hj' : j ∈ hon t := mem_sdiff.2 ⟨F.all ▸ mem_univ j, hj⟩
      rw [hx j hj']; exact hH j hj'
  have hxy : (fun j => (y j).body.toCoordinator) = x := funext fun j => by obtain ⟨b, e, hb⟩ := hy j; rw [e, ← hb]; rfl
  refine ⟨m₂, z', ?_, hrep⟩
  unfold batch
  subst htb
  refine hg.bind ?_
  dsimp only
  rw [Task.after_plain (t := Task.batch S.toFinset key K) hK0, hst.last, ← hxy]
  refine Goes.bind (late_misfit _ i (a := A (n' + 2 + 1)) rfl rfl hg₂ (fun j _ => (hy j).imp fun _ h => h.1) (hxy ▸ hf)) ?_
  exact Goes.pure _ _ _
end MoulinHelped.Witness.More
