import MoulinHelped.Adaptive.Proof.LinkAheadWave
/-! # The hook of the simulator with notes keeps the relation -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p q : Passed' G} {γ : Gap G} {n : Notes G}
  {l : List Box.KeyState} {C : Crowd G} {key : KeyInfo} {σ V : OutputShares} {S : Finset (Party G)} {K : Size} {y : Moved G}
  {π : Party G → Vals}

/-- The notes after the move V in session number no, whose record is y. -/
def noteMove (n : Notes G) (no : ℕ) (y : Moved G) (V : OutputShares) : Notes G :=
  { n with moved := n.moved.set no { y with total := y.total + V, secret := y.secret + V } }
omit [Side] in
theorem ahead_batch {a : OnlineRun G} (h : a.transcript.task = .batch S key K) (hy : n.moved[a.own.1]? = some y) (x : Step) (s : State G) :
    onBox G g (Sim.ahead a x s n) l = (onBox G g (each 32 fun τ : Fin 32 => one a.transcript.task.row key a.own.1
      (a.transcript.past.getD 1 {}).request.1 (a.transcript.past.getD 1 {}).request.2 y.secret (g (.a key.rho)) x τ) l).map fun r =>
        ((s.raised a.own.1 key.committee (∑ τ, r.1 τ), noteMove n a.own.1 y (∑ τ, r.1 τ)), r.2) := by
  obtain ⟨j, ⟨t, past⟩, ⟨no, own⟩, log, wait, kept⟩ := a
  obtain rfl : t = _ := h
  have up (V : OutputShares) : (s.runs.map fun b => if b.own.1 = no then { b with own := (b.own.1, b.own.2 + vanishing key.committee b.party • V) } else b) =
      (s.raised no key.committee V).runs := List.map_congr_left fun b _ => if_ctx_congr Iff.rfl (fun e => by rw [e]) fun _ => rfl
  dsimp only at hy
  cases x <;> simp only [Sim.ahead, hy, Sim.step, onBox_bind, onBox_pure, onBox_boxed, PMF.pure_bind, up, Up.fixed_call, PMF.pure_map,
    Bool.false_eq_true, if_false, if_true, PMF.bind_bind] <;> rfl
omit [Side] in
theorem raised_eq (s₁ : State G) {no ρ : ℕ} (e : γ no = fun j => vanishing ρ j • σ + Pi.single .pad (π j)) : s₁.raised no ρ V =
    { s₁ with runs := s₁.runs.map (·.less (gain γ (γ.set no fun j => vanishing ρ j • (σ - V) + Pi.single .pad (π j)))) } := by
  unfold State.raised
  congr 1
  refine List.map_congr_left fun b _ => ?_
  unfold OnlineRun.less gain
  dsimp only
  split_ifs with c
  · rw [Pi.sub_apply, c, set_self, e, Pi.sub_apply, add_sub_add_right_eq_sub, smul_sub, sub_sub_cancel_left, sub_neg_eq_add]
  · rw [Pi.sub_apply, set_ne c, sub_self, Pi.zero_apply, sub_zero]
omit [Side] in
/-- The secret of a gap in a batch, at each place but the pad. -/
theorem near_gap (hG : G.Ok) (ok : C.t.Ok) (ht : C.t = .batch S key K) {o : OutputShares} :
    Near (o + secretOf C.t.parties C.t.f fun j => vanishing key.committee j • σ + Pi.single .pad (π j)) C.tot ↔ Near (o + σ) C.tot := by
  have Z (x : Output) (hx : x ≠ .pad) : (o + secretOf C.t.parties C.t.f fun j => vanishing key.committee j • σ + Pi.single .pad (π j)) x = (o + σ) x := by
    have z := total_Z hG ok.1 (honest_count hG ok.1 (f_bounds hG ok (by rw [ht]; rfl)).2) σ
    rw [show C.t.committee = key.committee by rw [ht]; rfl] at z
    rw [Pi.add_apply, Pi.add_apply, ← congrFun z x, Task.f, show C.t.committee = key.committee by rw [ht]; rfl]
    exact congrArg _ (total_congr fun j _ => by rw [Pi.add_apply, Pi.single_eq_of_ne hx, add_zero])
  have r (x : Output) (hx : Read x) : x ≠ .pad := by rintro rfl; rcases hx with ⟨_, h | h | h⟩ | h <;> cases h
  exact and_congr (forall₂_congr fun x hx => by rw [Z x (r x hx)]) (forall₂_congr fun i _ => by rw [Z .key nofun])
omit [Side] in
theorem Noted.move {l' : List Box.KeyState} (N : Noted g w s ds p q γ n l) (r : Rises (G := G) l l') (hG : G.Ok) (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C) (ht : C.t = .batch S key K)
    (e : γ C.no = fun j => vanishing key.committee j • σ + Pi.single .pad (π j)) (hy : n.moved[C.no]? = some y)
    (all : V = 0 ∨ ∀ j ∈ C.t.parties \ G.corrupt, ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = C.no) :
    Noted g w s ds p q (γ.set C.no fun j => vanishing key.committee j • (σ - V) + Pi.single .pad (π j)) (noteMove n C.no y V) l' := by
  refine ⟨N.rids, List.length_set.trans N.len, fun C' hC' => ?_, N.sided.rise rfl r ⟨rfl, rfl⟩, N.sent, N.sums, N.extra⟩
  obtain ⟨y', hy', ω, hω, x, hx, x', hx', R⟩ := N.recs C' hC'
  by_cases c : C'.no = C.no
  swap
  · exact ⟨y', (List.getElem?_set_ne (Ne.symm c)).trans hy', ω, hω, x, hx, x', hx', by rwa [set_ne c]⟩
  obtain rfl := Option.some.inj ((c ▸ crowd_at hC').symm.trans hC)
  obtain rfl := Option.some.inj (Eq.trans (Eq.symm hy') hy)
  have ok := W.tidy.ok hC
  refine ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hy').1, ω, hω, x, hx, x', hx', fun j hj hb => ?_, fun hb => ?_⟩
  · rcases all with rfl | all
    · rw [add_zero]; exact R.due j hj hb
    · obtain ⟨b, h1, h2, h3⟩ := all j (by rw [ht] at hj ⊢; simpa [Task.receivers] using hj)
      exact absurd h3 (hb b h1 h2)
  · have := R.secret hb
    rw [e, near_gap hG ok ht] at this
    rw [set_self, near_gap hG ok ht]
    show Near (y'.secret + V + (σ - V)) _
    rwa [add_add_sub_cancel]

omit [Side] in
theorem aheads : Aheads := by
  intro _ G g w s ds p q γ n l C i j d a f k hG W J N hC re hf hd hn
  by_cases hb : C.t matches .batch ..
  swap
  · refine ⟨γ, n, l, fun s₁ => ?_, ⟨fun _ => rfl, rfl, rfl⟩, J, N, fun _ S key K ht => absurd (by rw [ht]) hb⟩
    rw [ahead_other n (by rwa [hd, re.under.t]), List.map_congr_left (g := id) fun b _ => less_self b γ, List.map_id]; rfl
  obtain ⟨S, key, K, ht⟩ : ∃ S key K, C.t = .batch S key K := by
    rcases ht : C.t with _ | _ | _ <;> rw [ht] at hb
    exacts [absurd hb Bool.false_ne_true, ⟨_, _, _, rfl⟩, absurd hb Bool.false_ne_true]
  obtain ⟨σ, π, e, H⟩ := J.batch hC ht
  obtain ⟨y, hy, ω, -, x, -, x', -, R⟩ := N.recs C (List.mem_of_getElem? hC)
  have M : Midway g w s ds p γ l C key σ π 0 l := by
    unfold Midway; rw [sub_zero, ← e, set_same]; exact ⟨J, H, .refl⟩
  have ta : a.transcript.task = C.t := hd ▸ re.under.t
  let P := 4 ≤ C.at d → ∃ b ∈ s.runs, b.party = i ∧ b.own.1 = C.no ∧ ∃ r, d = ⟨b.transcript.task, r :: b.transcript.past⟩
  let call (τ : ℕ) := one C.t.row key C.no (d.past.getD 1 {}).request.1 (d.past.getD 1 {}).request.2 y.secret (g (.a key.rho)) f.step τ
  suffices h : (∀ τ < 32, ∀ V l₁, Midway g w s ds p γ l C key σ π V l₁ → V (.nonce τ) = 0 →
      Steps g w s ds p γ l C key σ π (fun τ n => P → Needs g C d key τ n) τ V l₁ (call τ)) ∧ (f.step = .other ∨ 4 ≤ C.at d) by
    obtain ⟨v, l', e', M', m⟩ := before_loop M _ h.1
    refine ⟨γ.set C.no fun j => vanishing key.committee j • (σ - ∑ τ, v τ) + Pi.single .pad (π j), noteMove n C.no y (∑ τ, v τ), l', fun s₁ => ?_,
      ⟨M'.2.2.2.1, rfl, rfl⟩, M'.1, N.move M'.2.2 hG W hC ht e hy (h.2.imp (fun o => ?_) fun h4 j hj =>
        let ⟨b, h1, h2, h3, _⟩ := all_in W hC ht re h4 j hj; ⟨b, h1, h2, h3⟩),
      fun last S' key' K' ht' τ k hk T hT => ?_⟩
    · rw [ahead_batch (ta.trans ht) (hn ▸ hy), ta, hd, hn, e', PMF.pure_map, raised_eq s₁ e]
    · obtain ⟨v₀, l₀, e₀, z⟩ := onBox_loop (G := G) (g := g) 32 (fun τ : Fin 32 => call τ) (fun _ V _ => V = 0) 0 l rfl
        fun τ V l₁ z => ⟨0, l₁, by simp only [call, o]; rfl, by rw [z, add_zero]⟩
      have : (v, l') ∈ (PMF.pure (v₀, l₀)).support := by rw [← e₀, e']; exact (PMF.mem_support_pure_iff ..).2 rfl
      obtain ⟨rfl, -⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 this)
      rwa [zero_add] at z
    · obtain ⟨-, rfl, -⟩ := Task.batch.inj (ht.symm.trans ht')
      by_cases c : τ < 32
      · exact m τ c k hk T hT last
      · have no (h3 : 3 ≤ C.at d) (h : τ ∈ C.ts d) : False := c (told_lt W.tidy hC (told_of_ts ht re h h3))
        exact ⟨fun a b => (no (by omega) b).elim, fun a b => (no (by omega) (live_ts b)).elim,
          fun a b => (no (by omega) (live_ts b)).elim⟩
  have same {A B : KeyInfo} {S' K'} (h : C.t = .batch S' B K') (hA : A = key := by rfl) : B = A := hA ▸ (Task.batch.inj (h.symm.trans ht)).2.1
  have h := Crowd.does_fly hf
  generalize (C.flow g j d).asks g = z at h
  cases h with
  | wave4 ht' h4 =>
    obtain rfl := (same ht').symm
    refine ⟨fun τ h32 V l₁ M z => ?_, .inr h4.ge⟩
    simp only [call]
    rw [re.under.opening h4]
    refine steps_open hG W hC ht re M h4 h32 z ?_ P fun last => last h4.ge
    have := R.secret hb
    rw [e, near_gap hG (W.tidy.ok hC) ht] at this
    exact eq_sub_of_add_eq (this.1 (.nonce τ) (.inl ⟨τ, .inl rfl⟩))
  | wave6 ht' h6 => obtain rfl := (same ht').symm; exact ⟨fun τ _ V l₁ M _ => steps_weaken (steps_gv hG W hC ht re M h6 [] [] 0) P, .inr (by omega)⟩
  | wave7 ht' h7 => obtain rfl := (same ht').symm; exact ⟨fun τ _ V l₁ M _ => steps_weaken (steps_done hG W hC ht re M h7 [] [] 0 (g (.a key.rho))) P, .inr (by omega)⟩
  | load0 _ h | load1 _ h | wave3 _ h | wave5 _ h | wave8 _ h =>
    exact ⟨fun τ _ V l₁ M _ => steps_none M rfl fun _ _ _ _ _ => ⟨by omega, by omega, by omega⟩, .inl rfl⟩
  | key0 h | key1 h | key2 h | key3 h | hand0 h => cases ht.symm.trans h
  | tag h | store h => exact absurd hb h
end MoulinHelped.Adaptive.Link
