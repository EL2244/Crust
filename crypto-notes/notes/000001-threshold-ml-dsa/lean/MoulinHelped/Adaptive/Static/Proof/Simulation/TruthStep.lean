-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.TruthStep`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.ShapeLin
import MoulinHelped.Adaptive.Static.Proof.Simulation.ShapeSent
import MoulinHelped.Adaptive.Static.Proof.Simulation.TruthAlg
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} {g : Oracles} {C : Crowd G} {i : Party G} {d : Transcript G} {l : Party G → Vals}

theorem Crowd.flow_batch {S key K} (h : C.t = .batch S key K) : C.flow g i d =
    let p := C.pool g key; let ts := C.ts d; let word := (C.base.reply 4).word; let t := C.t; let A := g (.a key.rho)
    match C.at d with
    | 0 => some <$> openMaskedKey t i key word C.told
    | 1 => some <$> (spreadRest t i (2816, 0) (codeword t.f C.diff (G.point i)) 0 >>= loadEnd t key word C.told)
    | 2 => some <$> loadEnd t key word C.told (C.diff, 0)
    | n => noPool <| match n with
      | 3 => signing t i p ts (C.msg d)
      | 4 => openBatched t i (0, 1536 * ts.length) (signW A ts) 0 (.w A (p.on ts)) >>= signGv t i p ts (C.mu g d key)
      | 5 => spreadRest t i (0, 1536 * ts.length) (codeword t.f (C.w g d key) (G.point i)) 0 >>= signGv t i p ts (C.mu g d key)
      | 6 => signGv t i p ts (C.mu g d key) (C.w g d key, 0)
      | 7 => signAcc t i (C.c g d key) (C.live g d key) (C.gv g d key)
      | 8 => signEnd (C.c g d key) (C.live g d key) (C.acc g d key)
      | _ => .fail := by
  unfold Crowd.flow; generalize C.t = t at h; subst h; rfl

def Crowd.True (g : Oracles) (C : Crowd G) (i : Party G) (d : Transcript G) (f : Outgoing G OutputShares) (l : Party G → Vals) : Prop :=
  ∀ j ∈ f.echo \ G.corrupt, (j = i → f.lists) → l j = ((C.sent g j d).body (C.E j)).entry i
theorem Crowd.True.list {s e : Finset (Party G)} {x : Party G → OutputShares → Vals} {step} (h : C.True g i d (upList i s e (x i) step) l)
    (hs : ∀ j, C.sent g j d = upList j s e (x j) step) : ∀ j ∈ e \ G.corrupt, j ∈ s → l j = x j (C.E j) := fun j hj hj' => by
  rw [h j hj (fun e => by subst e; exact decide_eq_true hj'), hs]; exact if_pos hj'
theorem Crowd.True.spread {n x step} (h : C.True g i d (spreadSent C.t n x step) l) (hi : i ∈ C.t.parties)
    (hs : ∀ j, C.sent g j d = spreadSent C.t n x step) :
    ∀ j ∈ C.t.parties \ G.corrupt, l j = codeword C.t.f (cut n (x (C.E j))) (G.point i) := fun j hj => by
  rw [h j hj (fun _ => rfl), hs]; exact if_pos hi
theorem cut_cut_self (n : ℕ × ℕ) (v : Vals) : cut n (cut n v) = cut n v := by rw [cut_cut, min_self, min_self]
theorem fitThen_or {β : Type} {s f} {k : (ℕ → Vals) → PostCommit G β} {P : PostCommit G β → Prop}
    (h : ∀ c, fit G.point s f l = some c → k c = .fail ∨ P (k c)) : fitThen s f l k = .fail ∨ P (fitThen s f l k) := by
  unfold fitThen; cases e : fit G.point s f l
  exacts [.inl rfl, h _ e]

theorem Crowd.aff_entry (C : Crowd G) (d : Transcript G) (k : ℕ) : ∃ L, Aff (C.entry d k) L := by
  obtain ⟨L, r⟩ : ∃ L, Aff (C.record d) L := by
    unfold Crowd.record; cases C.t
    exacts [⟨_, aff_keyTagged _⟩, ⟨_, aff_keyTagged _⟩, ⟨_, aff_handHeld _⟩]
  have m : Lin (C.more C.r) := by
    unfold Crowd.more; cases C.t
    exacts [.zero, .zero, lin_handFit _]
  unfold Crowd.entry; split
  exacts [⟨_, (lin_entryCoin _).aff⟩, ⟨_, aff_entryKey r m.aff⟩, ⟨_, aff_entryGap r _ _⟩, ⟨_, aff_entryTest _ _⟩]
section
variable {d' : Transcript G} (e : C.rep d' 1 = C.rep d 1)
include e
theorem Crowd.record_of : C.record d' = C.record d ∧ C.sums d' = C.sums d := by unfold Crowd.record Crowd.sums; rw [e]; exact ⟨rfl, rfl⟩
theorem Crowd.values_of : C.l d' = C.l d ∧ C.y d' = C.y d ∧ C.z d' = C.z d := by
  simp only [Crowd.l, Crowd.y, Crowd.z, (Crowd.record_of e).1, (Crowd.record_of e).2, and_self]
theorem Crowd.entry_of (k : ℕ) : C.entry d' k = C.entry d k := by
  unfold Crowd.entry; simp only [(Crowd.record_of e).1, (Crowd.record_of e).2, (Crowd.values_of e).1, (Crowd.values_of e).2.1]
theorem Crowd.testing_of (k : ℕ) : C.testing i d' k = C.testing i d k ∧ C.ending g d' = C.ending g d := by
  unfold Crowd.testing Crowd.ending
  simp only [(Crowd.record_of e).1, (Crowd.record_of e).2, (Crowd.values_of e).1, (Crowd.values_of e).2.1, (Crowd.values_of e).2.2, and_self]
end
theorem Crowd.lag_pos (k : ℕ) (h : 2 ≤ k) : 1 ≤ C.lag k ∧ C.lag (k + 1) = C.lag k + 1 := by unfold Crowd.lag; split <;> omega
theorem Crowd.lag_inj {k k' : ℕ} (h : 2 ≤ k) (h' : 2 ≤ k') (e : C.lag k = C.lag k') : k = k' := by
  unfold Crowd.lag at e; split at e <;> omega
theorem Crowd.flow_test (h : ¬ C.t matches .batch ..) {k : ℕ} (hk : k ∈ Icc 3 6) (hn : C.at d = C.lag k) :
    C.flow g i d = noPool (C.testing i d k >>= fun _ => C.ending g d) := by
  obtain ⟨h3, h6⟩ := mem_Icc.1 hk
  rcases Crowd.plain_cases h with ⟨ρ, h⟩ | ⟨S, key, ρ, h⟩
  · rw [Crowd.flow_make h, hn, Crowd.lag_make h]; interval_cases k <;> rfl
  · rw [Crowd.flow_hand h, hn, Crowd.lag_hand h]; interval_cases k <;> rfl
theorem Crowd.flow_report (h : ¬ C.t matches .batch ..) (hn : C.at d = C.lag 7) : C.flow g i d = noPool (ask (.report (C.writes g))) := by
  rcases Crowd.plain_cases h with ⟨ρ, h⟩ | ⟨S, key, ρ, h⟩
  · rw [Crowd.flow_make h, hn, Crowd.lag_make h]; rfl
  · rw [Crowd.flow_hand h, hn, Crowd.lag_hand h]; rfl
def Crowd.Row (C : Crowd G) (i : Party G) (d : Transcript G) : Prop := ∀ k ∈ Icc 2 5, ¬ C.t matches .batch .. → C.lag k = C.at d →
  i ∈ C.t.testers ∧ ∃ c, ∀ j ∈ C.t.testers \ G.corrupt, C.entry d k (C.E j) = curve (C.t.degree true) c (G.point j)
theorem Crowd.row_low {ρ} (h : C.t = .keygen ρ) (hn : C.at d < 4) : C.Row i d := fun k hk _ e => by
  rw [Crowd.lag_make h] at e; have := (mem_Icc.1 hk).1; omega
theorem Crowd.row_batch {S key K} (h : C.t = .batch S key K) : C.Row i d := fun _ _ nb _ => absurd (by simp [h]) nb

variable {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} {as : List Ask}
theorem Crowd.Does.next (hG : G.Ok) (ok : C.t.Ok) (u : C.Under d) (hi : i ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt)
    (tester : ¬ C.t matches .batch .. → C.lag 2 < C.at d → i ∈ C.t.testers)
    (D : C.Does g i d (.send f k) as) (tr : C.True g i d f l) (r : Broadcast G) : k r l = .fail ∨
      k r l = C.flow g i ⟨d.task, r :: d.past⟩ ∧ C.Row i d := by
  have nx := u.at_cons r
  have r0 := u.rep_cons r
  have r1 : 1 ≤ C.at d → C.rep ⟨d.task, r :: d.past⟩ 1 = C.rep d 1 := fun h => (Crowd.rep_pre (d.pre_cons r) h le_rfl).symm
  have r3 : 3 ≤ C.at d → C.rep ⟨d.task, r :: d.past⟩ 3 = C.rep d 3 := fun h => (Crowd.rep_pre (d.pre_cons r) h (by omega)).symm
  have old : C.t.receivers = ∅ → i ∈ C.t.parties := fun e => by simpa [e] using (mem_sdiff.1 hi).1
  generalize (⟨d.task, r :: d.past⟩ : Transcript G) = d' at nx r0 r1 r3
  cases D with
  | key0 h hn => exact .inr ⟨by rw [hn] at nx r0; rw [Crowd.flow_make h, nx, show C.rep d' 1 = r from r0]; rfl, Crowd.row_low h (by omega)⟩
  | key1 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, Crowd.row_low h (by omega)⟩
    rw [Crowd.flow_make h, nx, hn, r1 hn.ge, fit_total hG ok (by rw [h]; rfl) hc (.name .seedCoin) fun j hj => tr.list (x := fun _ => (· .seedCoin))
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1]; rfl
  | key2 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, Crowd.row_low h (by omega)⟩
    rw [Crowd.flow_make h, nx, hn, r1 (by omega), fit_total hG ok (by rw [h]; rfl) hc (((lin_tzPoints _).cut _).symbols _ _) (tr.spread
      (old (by rw [h]; rfl)) fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl)]; rfl
  | key3 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, Crowd.row_low h (by omega)⟩
    rw [Crowd.flow_make h, nx, hn, r1 (by omega), fit_rest hG ok (by rw [h]; rfl) hc (lin_keyMore (C.W g)) _ (C.Tz g) fun j hj => tr.list
      (x := fun j o => cat (blocks C.t (1536, 0)) (codeword C.t.f (C.Tz g) (G.point j)) (keyMore (C.W g) o))
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1,
      show cut (1536, 0) (C.Tz g) = C.Tz g from cut_cut_self ..]; rfl
  | @tag n h hk hn b =>
    obtain ⟨h2, h5⟩ := mem_Icc.1 hk
    have lag := C.lag_pos n h2
    have e := r1 (by omega)
    have en := tr.list (x := fun _ => C.entry d n) fun j => (Crowd.sent_tag h hk hn).1
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ?_
    have fits : ∀ j ∈ C.t.testers \ G.corrupt, C.entry d n (C.E j) = curve (C.t.degree true) c (G.point j) := fun j hj =>
      (en j hj (mem_sdiff.1 hj).1).symm.trans (fit_spec hc j (mem_sdiff.1 hj).1)
    obtain ⟨L, aff⟩ := C.aff_entry d n
    refine ⟨?_, fun n' hn' _ e' => ?_⟩
    · rw [Crowd.flow_test h (k := n + 1) (mem_Icc.2 ⟨by omega, by omega⟩) (by omega), (Crowd.testing_of (g := g) e _).1,
        (Crowd.testing_of (i := i) e 0).2, aff_total hG ok aff fits]
      interval_cases n <;> rfl
    · obtain rfl := Crowd.lag_inj (mem_Icc.1 hn').1 h2 (e'.trans hn)
      refine ⟨?_, c, fits⟩
      rcases h2.eq_or_lt with rfl | lt
      · have b := b rfl
        unfold Crowd.Begins at b
        rcases Crowd.plain_cases h with ⟨ρ, h⟩ | ⟨S, key, ρ, h⟩
        · have := old (by rw [h]; rfl); rw [h] at this ⊢; rwa [testers_make]
        · rw [h] at b ⊢; rwa [Task.testers, if_neg (ne_empty_of_mem b)]
      · exact tester h (by rw [hn]; unfold Crowd.lag; split <;> omega)
  | store h hn _ =>
    refine .inr ⟨(Crowd.flow_report h (by have : C.lag 7 = C.lag 6 + 1 := (C.lag_pos 6 (by decide)).2; omega)).symm, fun n hn' _ e => ?_⟩
    have := Crowd.lag_inj (mem_Icc.1 hn').1 (by decide) (e.trans hn); have := (mem_Icc.1 hn').2; omega
  | load0 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, Crowd.row_batch h⟩
    rw [Crowd.flow_batch h, nx, hn, fit_total hG ok (by rw [h]; rfl) hc ((((Lin.name .key).sub (.name .keyMask)).cut _).symbols _ _) (tr.spread
      (old (by rw [h]; rfl)) fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl)]; rfl
  | load1 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, Crowd.row_batch h⟩
    rw [Crowd.flow_batch h, nx, hn, fit_rest (E := C.E) hG ok (by rw [h]; rfl) hc .zero _ C.diff fun j hj => tr.list
      (x := fun j o => cat (blocks C.t (2816, 0)) (codeword C.t.f C.diff (G.point j)) ((0 : OutputShares → Vals) o))
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1,
      show cut (2816, 0) C.diff = C.diff from cut_cut_self ..]; rfl
  | wave3 h hn =>
    exact .inr ⟨by rw [Crowd.flow_batch h, nx, hn, Crowd.ts_congr (r3 hn.ge), Crowd.mu_congr g _ (r3 hn.ge)]; rfl, Crowd.row_batch h⟩
  | wave4 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, Crowd.row_batch h⟩
    have e := r3 (by omega)
    rw [Crowd.flow_batch h, nx, hn, Crowd.ts_congr e, Crowd.mu_congr g _ e, Crowd.w_congr g _ e,
      fit_total hG ok (by rw [h]; rfl) hc (((lin_signW _ _).cut _).symbols _ _) (tr.spread
      (old (by rw [h]; rfl)) fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl)]; rfl
  | @wave5 _ key _ h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, Crowd.row_batch h⟩
    have e := r3 (by omega)
    rw [Crowd.flow_batch h, nx, hn, Crowd.ts_congr e, Crowd.mu_congr g _ e, Crowd.w_congr g _ e,
      fit_rest (E := C.E) hG ok (by rw [h]; rfl) hc .zero _ (C.w g d key) fun j hj => tr.list (x := fun j o =>
        cat (blocks C.t (0, 1536 * (C.ts d).length)) (codeword C.t.f (C.w g d key) (G.point j)) ((0 : OutputShares → Vals) o))
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1,
      show cut (0, 1536 * (C.ts d).length) (C.w g d key) = C.w g d key from cut_cut_self ..]; rfl
  | wave6 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, Crowd.row_batch h⟩
    have e := r3 (by omega)
    rw [Crowd.flow_batch h, nx, hn, Crowd.c_congr g _ e, Crowd.live_congr g _ e, Crowd.gv_congr g _ e,
      fit_total hG ok (by rw [h]; rfl) hc (lin_gvPoints ..) fun j hj => tr.list (x := fun _ => gvPoints _ _ _ _)
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1]; rfl
  | wave7 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, Crowd.row_batch h⟩
    have e := r3 (by omega)
    rw [Crowd.flow_batch h, nx, hn, Crowd.c_congr g _ e, Crowd.live_congr g _ e, Crowd.acc_congr g _ e,
      fit_total hG ok (by rw [h]; rfl) hc (lin_accPoints ..) fun j hj => tr.list (x := fun _ => accPoints _ _ _)
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1]; rfl
  | wave8 => exact .inl rfl
  | hand0 h hn =>
    refine .inr ⟨by rw [hn] at nx r0; rw [Crowd.flow_hand h, nx, show C.rep d' 1 = r from r0]; rfl, fun n hn' _ e => ?_⟩
    have := C.lag_pos n (mem_Icc.1 hn').1; omega
end MoulinHelped.Adaptive
