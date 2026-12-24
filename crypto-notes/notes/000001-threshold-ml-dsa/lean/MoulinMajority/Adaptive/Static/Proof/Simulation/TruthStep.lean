-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.TruthStep`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.ShapeSent
import MoulinMajority.Adaptive.Static.Proof.Simulation.TruthAlg
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} {g : Oracles} {C : Crowd G} {i : Party G} {d : Transcript G} {l : Party G → Vals}

theorem Crowd.flow_make {ρ} (h : C.t = .keygen ρ) : C.flow g i d = noPool (match C.at d with
    | 0 => keygenFinish C.t i C.rid C.no C.of
    | 1 => openChecked C.t i (· .seedCoin) >>= keyMid C.t i C.rid C.no C.of (C.rep d 1).sum
    | 2 => keyMid C.t i C.rid C.no C.of (C.rep d 1).sum (C.tot .seedCoin)
    | 3 => spreadRest C.t i (1536, 0) (codeword C.t.f (C.Tz g) (G.point i)) (keyMore (C.W g)) >>=
        keyEnd C.t C.no C.of (C.rep d 1).sum C.ω (C.W g)
    | 4 => keyEnd C.t C.no C.of (C.rep d 1).sum C.ω (C.W g) (C.Tz g, keyMore (C.W g) C.tot)
    | 5 => ask (.report (C.made g))
    | _ => .fail) := by
  unfold Crowd.flow Crowd.made; generalize C.t = t at h; subst h; rfl
theorem Crowd.flow_hand {S key ρ} (h : C.t = .reshare S key ρ) : C.flow g i d = noPool (match C.at d with
    | 0 => resharing C.t i key ρ C.no
    | 1 => handCoin C.t i key ρ C.no (C.rep d 1).sum
    | 2 => handRows C.t i key ρ C.no (C.rep d 1).sum C.r
    | 3 => storing C.t.receivers (C.moved key ρ) (handShare (C.rep d 1).sum)
    | 4 => ask (.report (C.moved key ρ))
    | _ => .fail) := by
  unfold Crowd.flow Crowd.moved; generalize C.t = t at h; subst h; rfl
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

variable {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} {as : List Ask}
theorem Crowd.Does.next (hG : G.Ok) (ok : C.t.Ok) (u : C.Under d) (hi : i ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt)
    (D : C.Does g i d (.send f k) as) (tr : C.True g i d f l) (r : Broadcast G) : k r l = .fail ∨
      k r l = C.flow g i ⟨d.task, r :: d.past⟩ ∧ ∀ S key ρ, C.t = .reshare S key ρ → C.at d = 2 → i ∈ C.t.receivers ∧ C.Rows ρ (C.rep d 1).sum := by
  have nx := u.at_cons r
  have r0 := u.rep_cons r
  have r1 : 1 ≤ C.at d → C.rep ⟨d.task, r :: d.past⟩ 1 = C.rep d 1 := fun h => (Crowd.rep_pre (d.pre_cons r) h le_rfl).symm
  have r3 : 3 ≤ C.at d → C.rep ⟨d.task, r :: d.past⟩ 3 = C.rep d 3 := fun h => (Crowd.rep_pre (d.pre_cons r) h (by omega)).symm
  have old : C.t.receivers = ∅ → i ∈ C.t.parties := fun e => by simpa [e] using (mem_sdiff.1 hi).1
  generalize (⟨d.task, r :: d.past⟩ : Transcript G) = d' at nx r0 r1 r3
  cases D with
  | key0 h hn => rw [hn] at nx r0; exact .inr ⟨by rw [Crowd.flow_make h, nx, show C.rep d' 1 = r from r0]; rfl, by simp [h]⟩
  | key1 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, by simp [h]⟩
    rw [Crowd.flow_make h, nx, hn, r1 hn.ge, fit_total hG ok hc (.name .seedCoin) fun j hj => tr.list (x := fun _ => (· .seedCoin))
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1]; rfl
  | key2 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, by simp [h]⟩
    rw [Crowd.flow_make h, nx, hn, r1 (by omega), fit_total hG ok hc (((lin_tzPoints _).cut _).symbols _ _) (tr.spread
      (old (by rw [h]; rfl)) fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl)]; rfl
  | key3 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, by simp [h]⟩
    rw [Crowd.flow_make h, nx, hn, r1 (by omega), fit_rest hG ok hc (lin_keyMore (C.W g)) _ (C.Tz g) fun j hj => tr.list
      (x := fun j o => cat (blocks C.t (1536, 0)) (codeword C.t.f (C.Tz g) (G.point j)) (keyMore (C.W g) o))
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1,
      show cut (1536, 0) (C.Tz g) = C.Tz g from cut_cut_self ..]; rfl
  | key4 h hn => exact .inr ⟨by rw [Crowd.flow_make h, nx, hn]; rfl, by simp [h]⟩
  | load0 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, by simp [h]⟩
    rw [Crowd.flow_batch h, nx, hn, fit_total hG ok hc ((((Lin.name .key).sub (.name .keyMask)).cut _).symbols _ _) (tr.spread
      (old (by rw [h]; rfl)) fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl)]; rfl
  | load1 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, by simp [h]⟩
    rw [Crowd.flow_batch h, nx, hn, fit_rest (E := C.E) hG ok hc .zero _ C.diff fun j hj => tr.list
      (x := fun j o => cat (blocks C.t (2816, 0)) (codeword C.t.f C.diff (G.point j)) ((0 : OutputShares → Vals) o))
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1,
      show cut (2816, 0) C.diff = C.diff from cut_cut_self ..]; rfl
  | wave3 h hn =>
    exact .inr ⟨by rw [Crowd.flow_batch h, nx, hn, Crowd.ts_congr (r3 hn.ge), Crowd.mu_congr g _ (r3 hn.ge)]; rfl, by simp [h]⟩
  | wave4 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, by simp [h]⟩
    have e := r3 (by omega)
    rw [Crowd.flow_batch h, nx, hn, Crowd.ts_congr e, Crowd.mu_congr g _ e, Crowd.w_congr g _ e,
      fit_total hG ok hc (((lin_signW _ _).cut _).symbols _ _) (tr.spread
      (old (by rw [h]; rfl)) fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl)]; rfl
  | @wave5 _ key _ h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, by simp [h]⟩
    have e := r3 (by omega)
    rw [Crowd.flow_batch h, nx, hn, Crowd.ts_congr e, Crowd.mu_congr g _ e, Crowd.w_congr g _ e,
      fit_rest (E := C.E) hG ok hc .zero _ (C.w g d key) fun j hj => tr.list (x := fun j o =>
        cat (blocks C.t (0, 1536 * (C.ts d).length)) (codeword C.t.f (C.w g d key) (G.point j)) ((0 : OutputShares → Vals) o))
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1,
      show cut (0, 1536 * (C.ts d).length) (C.w g d key) = C.w g d key from cut_cut_self ..]; rfl
  | wave6 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, by simp [h]⟩
    have e := r3 (by omega)
    rw [Crowd.flow_batch h, nx, hn, Crowd.c_congr g _ e, Crowd.live_congr g _ e, Crowd.gv_congr g _ e,
      fit_total hG ok hc (lin_gvPoints ..) fun j hj => tr.list (x := fun _ => gvPoints _ _ _ _)
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1]; rfl
  | wave7 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, by simp [h]⟩
    have e := r3 (by omega)
    rw [Crowd.flow_batch h, nx, hn, Crowd.c_congr g _ e, Crowd.live_congr g _ e, Crowd.acc_congr g _ e,
      fit_total hG ok hc (lin_accPoints ..) fun j hj => tr.list (x := fun _ => accPoints _ _ _)
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1]; rfl
  | wave8 => exact .inl rfl
  | hand0 h hn => exact .inr ⟨by rw [hn] at nx r0; rw [Crowd.flow_hand h, nx, show C.rep d' 1 = r from r0]; rfl, by simp [hn]⟩
  | hand1 h hn =>
    refine fitThen_or (P := fun p => p = _ ∧ _) fun c hc => .inr ⟨?_, by simp [hn]⟩
    rw [Crowd.flow_hand h, nx, hn, r1 hn.ge, fit_total hG ok hc (.name .checkCoin) fun j hj => tr.list (x := fun _ => (· .checkCoin))
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1]; rfl
  | @hand2 S key ρ h hn =>
    have en := tr.list (x := fun j o => ResharingField.fitSum (2944, 1280) C.r (handHeld C.t j o))
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl)
    show (if _ then _ else _) = _ ∨ (if _ then _ else _) = _ ∧ _
    split_ifs with new
    · refine fitThen_or (P := fun p => p = _ ∧ _) fun x hx => fitThen_or (P := fun p => p = _ ∧ _) fun y hy => ?_
      split_ifs with t30
      · refine .inr ⟨by rw [Crowd.flow_hand h, nx, hn, r1 (by omega)]; rfl, fun S' key' ρ' h' _ => ⟨new, ?_⟩⟩
        obtain rfl : ρ = ρ' := by rw [h] at h'; cases h'; rfl
        refine ⟨y, fun j hj => ?_, ?_⟩
        · have hj' := mem_sdiff.1 hj
          rw [← fit_spec hy j hj'.1, en j (mem_sdiff.2 ⟨mem_union_right _ hj'.1, hj'.2⟩) (mem_union_right _ hj'.1), handHeld,
            if_neg (disjoint_right.1 (disjoint_old_new ok) hj'.1)]
        · rw [← t30, fit_total hG ok hx (((Lin.name .key).cat (2944, 1280) (.name .blind)).fitSum (2944, 1280) C.r) fun j hj => by
            have hj' := mem_sdiff.1 hj
            rw [en j (mem_sdiff.2 ⟨mem_union_left _ hj'.1, hj'.2⟩) (mem_union_left _ hj'.1), handHeld, if_pos hj'.1]]
          rfl
      · exact .inl rfl
    · exact .inl rfl
  | hand3 h hn => exact .inr ⟨by rw [Crowd.flow_hand h, nx, hn]; rfl, by simp [hn]⟩
end MoulinMajority.Adaptive
