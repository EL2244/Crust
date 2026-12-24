import MoulinMajority.Sealed.Adaptive.Keys.Witness.CourseSteps
import MoulinMajority.Sealed.Keys.Witness.Once
import MoulinMajority.Witness.NonzeroKeyBeside.Key
/-! # The course of a key generation in a committee of any size, on the static types -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval)
open MoulinMajority.Sessions (Memory)
open MoulinMajority.Sealed.Seen (needsAt tagsAt)
open Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora)
variable {G : Setup}

/-- After d replies the parties of t hold memories that meet P d and have sent the messages b d with tags for E d. The next reply is spread if sp d holds, and on it they store z d. -/
structure Course (t : Task G) (rid : Dig) (g : Oracles) (T : Table G) (last : ℕ) (sp : ℕ → Bool) (v : Party G → Vals) (P : ℕ → Party G → Memory G → Prop)
    (b : ℕ → Party G → Message G) (E : ℕ → Party G → Finset (Party G)) (z : ℕ → Party G → Option (KeyInfo × Vals)) : Prop where
  first : ∀ j ∈ everyone t, ∃ K₀ x k, t.plan.party t j = .send {} K₀ ∧ K₀ {} 0 = .send x k ∧ P 1 j { batch := some (Sealed.Seen.dealt t T j x k) } ∧
    b 1 j = x.body ⟨fun i => (T j i, T i j), 0, 0⟩
  quiet : ∀ j, E 1 j = ∅
  out : ∀ d, ∀ j ∉ everyone t, b d j = {} ∧ E d j = ∅
  waits : ∀ d i m, P d i m → ({ t := t, source := (0, 0), nonce := 0, memory := m } : Proc G).waits
  step : ∀ o : Tables G, ora o = g → ∀ d, 1 ≤ d → d < last → ∀ th, ∀ i ∈ everyone t, ∀ m, P d i m → ∃ m', (∀ th',
    eval (needsAt (inner o) i (bare G i) rid th th') (replied i t m (v i) rid 0 (joint t (everyone t) (sp d) (b d)) (handedTo t (sp d) (b d) i)
      fun j => tagsAt (inner o) 0 th (E d) (b d) j i) = ((.sent (b (d + 1) i), tagsAt (inner o) 0 th' (E (d + 1)) (b (d + 1)) i), m', z d i)) ∧
    m'.batch.isSome ∧ Slim (b (d + 1) i) ∧ P (d + 1) i m'
open MoulinMajority.Witness hiding honest Keys Ready Signs Hands Stored Named in
/-- The points of all dealt values under T' are those under T, moved by one vector for each deal. -/
def Moves (t : Task G) (δ : Row → ℕ → Pair) (T T' : Table G) : Prop := ∀ k, ∃ v : Vals, ∀ j ∈ t.holders k, t.plan.points t j (own' t T' δ j) k = t.plan.points t j (own' t T δ j) k + v
open MoulinMajority.Witness hiding honest Keys Ready Signs Hands Stored Named in
theorem moved_table (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (ht : t.Ok) (hn : t.receivers = ∅) (hF : t.plan.Fits t) (δ) (T : Table G) (b : Bool) (e : ℕ → Moulin.Fp) :
    ∃ T' : Table G, (∀ i j u, u ≠ .point b → u ≠ .deal b → T' i j u = T i j u) ∧ Moves t δ T T' ∧ (∀ n, Find.totals t (own' t T' δ) (!b) n = Find.totals t (own' t T δ) (!b) n) ∧
      ∀ n < (t.plan.count t b).1, Find.totals t (own' t T' δ) b n = Find.totals t (own' t T δ) b n + e n := by
  obtain ⟨shift, hu, hmove⟩ := shifts G t b hG ht
  let v : Vals := fun n => (e n, 0)
  let S : SessionView G := ⟨t, t.plan, fun j => (⟨fun _ => none, (own' t T δ j).received, ∅⟩, dithOf t δ j)⟩
  obtain ⟨hpts, -⟩ := hmove S rfl hF (fun i _ j _ _ => ⟨rfl, rfl⟩) T v
  have out (j) : j ∉ G.corrupt := hC ▸ notMem_empty j
  have same (i j u) (h₁ : u ≠ .point b) (h₂ : u ≠ .deal b) : (T + shift v) i j u = T i j u := (congrArg (T i j u + ·) (hu v i j u h₁ h₂)).trans (add_zero _)
  have str (X j) : (own' t X δ j).streams = (S.holds X j).streams := by funext i; simp [SessionView.holds, own', ownOf, S, out i]
  have hand (j) : (own' t (T + shift v) δ j).received b = (own' t T δ j).received b := funext fun i => by
    show t.plan.entry t i (own' t (T + shift v) δ i) b j = t.plan.entry t i (own' t T δ i) b j
    rw [entry_congr t t.plan i (str _ i), (hpts i (out i)).1, entry_congr t t.plan i (str _ i)]
  have land : t.land b = t.committee := by
    cases t with
    | reshare S key ρ => exact absurd hn (nonempty_iff_ne_empty.1 ht.2.2.2.2.2)
    | _ => rfl
  have this (j) (m : j ∈ t.holders b) : t.plan.points t j (own' t (T + shift v) δ j) b = t.plan.points t j (own' t T δ j) b + vanishing t.committee j • cut (t.plan.count t b) v := by
    rw [points_congr' t t.plan j (o' := S.holds (T + shift v) j) b (fun i u _ => by rw [str]; exact ⟨rfl, rfl⟩) (hand j), (hpts j (out j)).2 m, land,
      points_congr' t t.plan j (o := S.holds T j) (o' := own' t T δ j) b (fun i u _ => by rw [str]; exact ⟨rfl, rfl⟩) rfl]
  have other (j) : t.plan.points t j (own' t (T + shift v) δ j) (!b) = t.plan.points t j (own' t T δ j) (!b) := by
    have hf (j i : Party G) (u : Use) (w : u = .point (!b) ∨ u = .deal (!b)) : ((own' t (T + shift v) δ j).streams i).1 u = ((own' t T δ j).streams i).1 u ∧
        ((own' t (T + shift v) δ j).streams i).2 u = ((own' t T δ j).streams i).2 u := by
      rcases w with rfl | rfl <;> exact ⟨same _ _ _ (by simp) (by simp), same _ _ _ (by simp) (by simp)⟩
    exact points_congr' t t.plan j _ (hf j) (funext fun i => congrFun (entry_congr' t t.plan i (o := own' t (T + shift v) δ i) (o' := own' t T δ i) _ fun l u h => (hf i l u h).1) j)
  refine ⟨T + shift v, same, fun k => ?_, fun n => by simp only [Find.totals, other], fun n lt => ?_⟩
  · by_cases u : k = b
    · exact ⟨cut (t.plan.count t b) v, fun j m => by subst u; rw [this j m, vanishing, hC, inter_empty, prod_empty, one_smul]⟩
    · exact ⟨0, fun j _ => by rw [add_zero, Bool.eq_not_of_ne u, other]⟩
  · have sub : t.core b ⊆ G.members t.committee := fun j m => ht.1 (((Find.seats_facts hG ht hn).2.2.2.2 b).2.2.2.1 j (List.mem_toFinset.1 (core_sub t b m)))
    simp only [Find.totals]
    rw [through_congr' G.point fun j m => this j (List.mem_toFinset.1 (core_sub t b m)), through_add_fn, through_Z_smul hG sub (Find.core_card hG ht hn b).ge]
    simp [cut, lt, v]
open MoulinMajority.Witness hiding honest Keys Ready Signs Hands Stored Named in open MoulinMajority.Witness.More MoulinMajority.Witness.Keyed in
/-- The data of a key generation on the key s, near the streams B. -/
theorem key_data (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (htm : t = .keygen 0) (ht : t.Ok) (g : Oracles) {s : Pair} (hs : InRange s) (hb' : bits t.row s = (true, true)) (B : Table G) :
    ∃ (T : Table G) (δ : _) (r : ℕ → Broadcast G) (N : ℕ) (κ : PrepResult G) (key : KeyInfo) (u : Party G → OutputShares) (c : ℕ → Vals), let D₀ := D t T δ r N
      ((∀ i j n, T i j (.opening n) = B i j (.opening n)) ∧ Moves t δ B T) ∧ 2 ≤ N ∧ N ≤ 30 ∧ Calm t T δ r N ∧ (∀ n ≠ 0, r n = {}) ∧ (r 0).sid = 0 ∧ (∀ j ∈ t.parties, Witness.after t j (L t T δ r N) = .done κ) ∧
      (∀ j ∈ t.parties, u j = κ.out j (own' t T δ j) + Pi.single .pad (padOver j t.parties (own' t T δ j).streams .online) ∧ u j .wideMask = 0 ∧
        u j .pad = 0) ∧ (∀ j ∉ t.parties, u j = 0) ∧
      LCalm g t t.parties u (keyQ t D₀) 5 ∧ key.committee = t.committee ∧ Common.image (g (Ora.a key.rho)) s = key.t ∧ c 0 = keyAndGram t.row s ∧
      ∀ j ∈ t.parties, firstStore (u j) (lateAt g t t.parties u (keyQ t D₀) 4 j).1 = some (key, curve t.f c (G.point j)) := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have htr : t.attempts = 0 := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  have hF := planned G hG t ht hk
  have hsig : t.plan.signs = 30984 := by rw [htm]; rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  let B' : Table G := fun i j u => if u = .online then 0 else B i j u
  obtain ⟨T₀, s₀, m₀, -, hT₀⟩ := moved_table hG hC t ht hn hF δ B' false fun n => (if n < t.plan.signs then sgKey s n else 0) - Find.totals t (own' t B' δ) false n
  simp only [add_sub_cancel] at hT₀
  obtain ⟨T, same, m₁, d, e₁⟩ := moved_table hG hC t ht hn hF δ T₀ true fun k => if 33 ≤ k ∧ k < 5665 then sgKey s (30984 + (k - 33)) - Find.totals t (own' t T₀ δ) true k else 0
  replace d : ∀ n, Find.totals t (own' t T δ) false n = Find.totals t (own' t T₀ δ) false n := d
  have hT (j c) (m : c ∈ G.corrupt) : T j c = 0 ∧ T c j = 0 := absurd (hC ▸ m) (notMem_empty c)
  have hsg (n) (lt : n < 36616) : seen (Find.totals t (own' t T δ)) n = sgKey s n := by
    by_cases h : n < 30984
    · rw [seen_sign _ h, d, hT₀ n (by omega), if_pos (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 30984 + j := ⟨n - 30984, by omega⟩
      have hc : 5665 ≤ (t.plan.count t true).1 := by subst htm; show 5665 ≤ _ + _; show 5665 ≤ 10147 + _; omega
      rw [seen_cube, e₁ _ (by omega), if_pos (by omega), Nat.add_sub_cancel_left, add_sub_cancel]
  have hlate (i j) : T i j .online = 0 := (same i j .online nofun nofun).trans (s₀ i j .online nofun nofun)
  have near : (∀ i j n, T i j (.opening n) = B i j (.opening n)) ∧ Moves t δ B T := ⟨fun i j n => (same i j (.opening n) nofun nofun).trans (s₀ i j (.opening n) nofun nofun), fun k =>
    let ⟨v, a⟩ := m₀ k; let ⟨w, b⟩ := m₁ k; ⟨v + w, fun j m => by rw [b j m, a j m, add_assoc]; rfl⟩⟩
  have hb : ¬ Find.Bad t (Find.totals t (own' t T δ)) := bad_congr d (not_bad_of t ht _
    (fun n h => by rw [hT₀ n (by omega), if_pos h]; exact sgKey_ne n) fun c hc => by rw [hT₀ _ (by omega), if_neg (by omega)])
  let r : ℕ → Broadcast G := fun _ => {}
  have haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts) := by rw [htr]; exact ⟨rfl, empty_subset _⟩
  obtain ⟨N, κ, hN, h30, hd, hmin⟩ := first_new planned hG t ht hn T δ r haud hb (program_sure_key t 0 htm _ hsg)
  obtain ⟨i, hi⟩ := ht.2.1
  have pad (j) : padOver j t.parties (own' t T δ j).streams .online = 0 := padOver_late j _ _ fun i => ⟨hlate j i, hlate i j⟩
  let u (j) : OutputShares := if j ∈ t.parties then κ.out j (own' t T δ j) + Pi.single .pad (padOver j t.parties (own' t T δ j).streams .online) else 0
  have hz : KeyKeep t u s := key_out (i := i) hG htm ht (agree_ownOf t T (dithOf t δ)) (replies_true t (own' t T δ) r fun _ => haud) (hd i hi) hs hb' hsg
    (sum_eq_zero fun j _ => pad j) fun j m => if_pos m
  have flat (j) (m : j ∈ t.parties) : u j .pad = 0 := by
    obtain ⟨r₂, out, -, rfl, -, -, gives, -⟩ := pass_sem planned hG ht hn (agree_ownOf t T (dithOf t δ)) (replies_true t (own' t T δ) r fun _ => haud) (hd i hi)
    have hp : out.shared .pad = 0 := (gives (fun out => out.shared .wideMask = 0 ∧ out.shared .pad = 0) (by subst htm; exact making_bare _ _ _)).2
    have h0 : (t.plan.ended t out r₂).out j (own' t T δ j) .pad = 0 := funext fun k => by
      show (t.plan.eval t j (own' t T δ j) (out.shared .pad k), (0 : Fq)) = 0
      rw [hp]; rfl
    simp only [u, if_pos m, Pi.add_apply, h0, Pi.single_eq_same, pad, add_zero]
  obtain ⟨hnf, key, home, img, hst, -⟩ := key_stored g t t.parties u (D t T δ r N) hG ht hk ⟨i, hi⟩ hs hz
  obtain ⟨c, hc0, hc⟩ := key_shared g t t.parties u (D t T δ r N) hG ht hk hs hz
  refine ⟨T, δ, r, N, κ, key, u, c, near, hN, h30, calm_of_first t T δ r hC hn (fun _ => κ) hd hmin, fun _ _ => rfl, rfl, hd, fun j m => ⟨if_pos m, hz.wide j m, flat j m⟩,
    fun j m => if_neg m, lcalm_key t g _ _ 5 (fun n hn j _ => fly_of_nofail t g _ _ _ hn j (hnf n hn j)) fun n _ i _ j _ _ _ _ _ hi hj => align_key t g _ _ _ n i j hi hj,
    home, img, hc0, fun j m => ?_⟩
  obtain ⟨sh, w⟩ := hst j
  rw [(once_late g t _ u _ j (u j) 4).2 _ _ w, store_share _ _ _ _ _ w, hc j m]
/-- Each key that passes the key test has such a course, at each table for H and near all streams B. -/
theorem key_course (hG : G.Ok) (hC : G.corrupt = ∅) (ne : (G.members 0).Nonempty) (g : Oracles) {s : Pair} (hs : InRange s) (hb : bits (G.params 0).row s = (true, true)) (B : Table G) :
    ∃ (T : Table G) (N : ℕ) (key : KeyInfo) (c : ℕ → Vals) (P : _) (b : _) (E : _) (z : _),
      ((∀ i j n, T i j (.opening n) = B i j (.opening n)) ∧ ∃ δ, Moves (born G) δ B T) ∧ 2 ≤ N ∧ N ≤ 30 ∧
      Course (born G) 0 g T (N + 4) (fun d => d = N + 2) 0 P b E z ∧ key.committee = 0 ∧ Common.image (g (Ora.a key.rho)) s = key.t ∧
      c 0 = keyAndGram (G.params 0).row s ∧ ∀ d, 1 ≤ d → d < N + 4 → ∀ j ∈ G.members 0, z d j = if d = N + 3 then some (key, curve (G.f 0) c (G.point j)) else none := by
  let t := born G
  have ok : t.Ok := ⟨subset_rfl, ne, ((hG.2 0).2.2.resolve_left ne.ne_empty).2.1, trivial⟩
  obtain ⟨T, δ, r, N, κ, key, u, c, near, two, few, calm, bare', sid, done, hu, out, late, home, img, zero, last⟩ := key_data hG hC t rfl ok g hs hb B
  let D₀ := Witness.D t T δ r N
  let q (n) := Witness.lq g t t.parties u (Witness.keyQ t D₀) n
  have steady : Steady T δ r N := ⟨hC, calm, bare', fun i => each_mono (each_engine _ i _ (planned G hG _ ok rfl) (Nat.zero_le 64)) fun _ => slim_of_narrow⟩
  have brief (j) (m : j ∈ t.parties) : Brief (u j) := by
    obtain ⟨γ, e⟩ := after_engine (T := T) (δ := δ) (r := r) (n := N) two j
    have := yields_after (yields_engine j 0) γ
    rw [← e, done j m] at this
    simpa [Brief, (hu j m).1] using this j (Witness.own' t T δ j)
  have sid' : (D₀.reply 1).sid = 0 := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have := Witness.L_head t T δ r n
    simp only [D₀, Witness.D, Transcript.reply, List.reverse_reverse, Nat.sub_self, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, this]
    exact sid
  refine ⟨T, N, key, c, fun d => if d < N then Early T δ r d else Holding u (q (d - N)),
    fun d => within (everyone t) {} (if d < N then bodies T δ r d else fun j => Sealed.Seen.bodyOf (q (d - N) j) (u j)),
    fun d => within (everyone t) ∅ (if d < N then tagSets T δ r d else fun j => Sealed.Seen.echoOf (q (d - N) j)),
    fun d j => if d < N then none else firstStore (u j) (Witness.lateAt g t t.parties u (Witness.keyQ t D₀) (d - N + 1) j).1, ⟨near.1, δ, near.2⟩, two, few,
    ⟨fun j m => ?_, fun j => ?_, fun d j m => ⟨if_neg m, if_neg m⟩, fun d i m v => ?_, fun o e d pos lt th i mi m v => ?_⟩, home, img, zero, fun d _ lt j m => ?_⟩
  · obtain ⟨k, ek⟩ := Witness.after_one t T δ r j rfl
    refine ⟨_, _, k, rfl, ek, ?_, ?_⟩
    · rw [if_pos (show 1 < N by omega)]; exact ⟨_, _, k, rfl, rfl, rfl, rfl, ek, rfl, rfl⟩
    · simp only [within, if_pos m, if_pos (show 1 < N by omega), bodies, Witness.nextBody, t, ek]; rfl
  · obtain ⟨k, ek⟩ := Witness.after_one t T δ r j rfl
    simp only [within, if_pos (show 1 < N by omega), tagSets, Sealed.Seen.echoOf, t, ek, ite_self]
  · split_ifs at v
    · exact v.waits
    · obtain ⟨a, s, k, -, hp, -, -, -, hon⟩ := v
      simp [Proc.waits, hp, hon.1]
  · subst e
    have mi' : i ∈ t.parties := all_born ▸ mi
    rcases lt_trichotomy (d + 1) N with h | rfl | h
    · rw [if_pos (show d < N by omega)] at v
      simp only [if_pos h, if_pos (show d < N by omega), decide_eq_false (show d ≠ N + 2 by omega)]
      exact before_any steady (by omega) h mi v
    · rw [if_pos (Nat.lt_succ_self d)] at v
      simp only [if_pos (Nat.lt_succ_self d), lt_irrefl, if_false, Nat.sub_self, decide_eq_false (show d ≠ d + 1 + 2 by omega)]
      exact commit_any steady (by omega) mi (done i mi') (hu i mi').1 sid' (brief i mi') v
    · obtain ⟨n, rfl⟩ : ∃ n, d = N + n := ⟨d - N, by omega⟩
      rw [if_neg (by omega), Nat.add_sub_cancel_left] at v
      simp only [if_neg (show ¬ N + n < N by omega), if_neg (show ¬ N + n + 1 < N by omega), Nat.add_sub_cancel_left, show N + n + 1 - N = n + 1 by omega]
      refine late_any late (by omega) mi (brief i mi') out (fun j m => (hu j m).2) ?_ v
      have (j s k') (v : stage o u D₀ n j = .send s k') : s.spread = decide (N + n = N + 2) := by
        have : Witness.Kinds ((Witness.keyKinds t).drop n) (stage o u D₀ n j) := Witness.kinds_lq t (ora o) t.parties u D₀ n j
        rw [v] at this
        obtain ⟨_, _, _, e, -, v, -⟩ := this
        have : n < 4 := by omega
        interval_cases n <;> cases e <;> simpa using v
      obtain ⟨s, k', v, -⟩ := late.fly n (by omega) i mi'
      rw [← this _ _ _ v, Bool.eq_iff_iff, decide_eq_true_eq]
      exact ⟨fun w => ⟨i, mi', s, k', v, w⟩, fun ⟨j, _, s', k, v', w⟩ => (this _ _ _ v).trans ((this _ _ _ v').symm.trans w)⟩
  · dsimp only
    split_ifs with h h' h'
    · omega
    · rfl
    · subst h'; rw [show N + 3 - N + 1 = 4 by omega]; exact last j m
    · exact (unstored_late g t _ u D₀ j (u j) (d - N + 1) (2 - (d - N)) (by omega)).2
end MoulinMajority.Sealed.Keys.Seen
