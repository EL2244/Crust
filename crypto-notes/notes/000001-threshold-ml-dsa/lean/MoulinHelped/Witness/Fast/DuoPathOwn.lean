import MoulinHelped.Proof.Programs.All
import MoulinHelped.Witness.Runs.BatchNfKeep
import MoulinHelped.Witness.Runs.Find2Calm
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon own' L D entryAt keepB passedAfter)
variable {G : Setup}

theorem cut_curveC (n : ℕ × ℕ) (f : ℕ) (c : ℕ → Vals) (e : ℕ) : cut n (curve f c e) = curve f (fun k => cut n (c k)) e := by
  funext i
  simp only [cut, curve, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul] <;> split_ifs <;> simp

theorem share_curveC {S : Finset (Party G)} {key : KeyInfo} {K : Size} {t : Task G} (htb : t = .batch S key K) {s : State G}
    {u : ℕ → Vals} {f : ℕ} (hrec : ∀ j ∈ hon t, ∃ v, (j, key, v) ∈ s.stored)
    (hline : ∀ x ∈ s.stored, x.2.1 = key → x.2.2 = curve f u (G.point x.1)) :
    ∀ j ∈ hon t, (s.share t j).getD 0 = curve f u (G.point j) := by
  intro j hj
  obtain ⟨v, hv⟩ := hrec j hj
  have hsome : (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome := List.find?_isSome.2 ⟨_, hv, by simp⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
  have hym := List.mem_of_find?_eq_some hy
  have hyp := List.find?_some hy
  simp only [decide_eq_true_eq] at hyp
  obtain ⟨hy1, hy2⟩ := hyp
  have hjo : j ∈ t.parties := (mem_sdiff.1 hj).1
  subst htb
  simp only [State.share, if_pos hjo, hy, Option.map_some, Option.getD_some]
  rw [hline y hym hy2, hy1]

theorem keep_linedC (hG : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {K : Size} (t : Task G) (htb : t = .batch S key K)
    (ht : t.Ok) (hk : K.slots = 0) {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G}
    (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) {N : ℕ} (hN : 1 < N) {κ : PrepResult G}
    (hd : ∀ j ∈ t.parties, Witness.after t j (L t T δ r N) = .done κ) {P : List (SessionId G × (Party G → OutputShares))}
    (hP0 : ∀ y ∈ P, y.2 = 0) {s : State G} {u : ℕ → Vals}
    (hsh : ∀ j ∈ hon t, (s.share t j).getD 0 = curve t.f u (G.point j)) :
    Lined t (keepB T δ r S key K P (N - 1) (fun _ => κ) s) := by
  subst htb
  have htk : (Task.batch S key K : Task G).slots = 0 := hk
  obtain ⟨i₀, hi₀⟩ := ht.2.1
  obtain ⟨out, r₃, hκ, hout⟩ := done_ended (planned G hG _ ht htk) rfl ((member_done htk).1 (hd i₀ hi₀))
  have hown : ∀ j, ownT T (runAt (.batch S key K) T δ r (N - 1 + 1) j) = own' (.batch S key K) T δ j :=
    fun j => own_ge_twoC _ T δ r hT (by omega) j htk
  obtain ⟨c, hc⟩ := Find.points_onCurve hG ht rfl (agree_ownOf (.batch S key K) T (dithOf _ δ))
  have hpts : ∃ c : ℕ → Vals, ∀ j ∈ (Task.batch S key K : Task G).parties \ G.corrupt,
      (Task.batch S key K : Task G).plan.points (.batch S key K) j (own' (.batch S key K) T δ j) true =
        curve (Task.batch S key K : Task G).f c (G.point j) :=
    ⟨c true, fun j hj => hc true j (by simp [Task.dealtTo, Task.receivers, Task.parties]; exact (mem_sdiff.1 hj).1)⟩
  obtain ⟨cK, hcK⟩ := lined_entry hout r₃ hpts (fun j => padOver j ((Task.batch S key K : Task G).padSet j)
    (own' (.batch S key K) T δ j).streams .online) (fun m => cut (2944, 1280) (u m))
  refine ⟨cK, fun j hj => ?_⟩
  have e : keepB T δ r S key K P (N - 1) (fun _ => κ) s j = Function.update
      (((Task.batch S key K : Task G).plan.ended (.batch S key K) out r₃).out j (own' (.batch S key K) T δ j) +
        Pi.single .pad (padOver j ((Task.batch S key K : Task G).padSet j) (own' (.batch S key K) T δ j).streams .online)) .key
      (curve (Task.batch S key K : Task G).f (fun m => cut (2944, 1280) (u m)) (G.point j)) := by
    simp only [keepB, entryAt, hown, passed_zero hP0, Pi.zero_apply, add_zero, hsh j hj, cut_curveC, hκ]
  rw [e]; exact hcK j hj

def ownC (o : Party G → OutputShares) (f : ℕ) (c : ℕ → OutputShares) (j : Party G) : OutputShares := if j ∈ G.corrupt then curve f c (G.point j) else o j

theorem ownC_key_m (t : Task G) {o : Party G → OutputShares} {c : ℕ → OutputShares}
    (hc : ∀ j ∈ t.parties \ G.corrupt, Function.update (o j) .pad 0 = curve t.f c (G.point j)) :
    ∀ j ∈ t.parties, ownC o t.f c j .key - ownC o t.f c j .keyMask = curve t.f (fun k => c k .key - c k .keyMask) (G.point j) := by
  intro j hj
  have e : ∀ x, x ≠ Output.pad → ownC o t.f c j x = curve t.f c (G.point j) x := by
    intro x hx
    unfold ownC
    split_ifs with hC
    · rfl
    · have := congrFun (hc j (mem_sdiff.2 ⟨hj, hC⟩)) x
      rwa [Function.update_of_ne hx] at this
  rw [e .key (by intro h; cases h), e .keyMask (by intro h; cases h)]
  simp only [curve, Finset.sum_apply, Pi.smul_apply, ← Finset.sum_sub_distrib, smul_sub]
end MoulinHelped.Fast.Witness
