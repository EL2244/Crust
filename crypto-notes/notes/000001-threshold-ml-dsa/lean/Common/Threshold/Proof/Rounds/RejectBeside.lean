import Common.Threshold.Proof.Rounds.RejectObey
import Common.Threshold.Proof.Rounds.RejectUpper
/-! # Signers with rejection: the sessions sign, and the controls lose -/
noncomputable section
namespace Common.Threshold.Rounds.Reject
open Classical Finset Function Common Common.Threshold.Witness Frost
open scoped ENNReal
variable {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] {N : ℕ}
variable {Φ : Setting F G N} {bad : Finset F} {ex : Bool} {g : Hash F G N → F} {K : ℕ} {name} {s : ℕ}
  {pub : G × (Fin N → G)} {P C : Finset (Fin N)} {r : Request (types F G N)} {k : ℕ}
  {M : Model (scheme Φ bad ex)} {l : List (Record (scheme Φ bad ex))} {z : Place (scheme Φ bad ex)}
  {next : G × (Fin N → G) → List (Record (scheme Φ bad ex)) → Task (types F G N)}
local notation "𝕂" => coordinator Φ bad ex K name

theorem act_first {i : Fin N} {run n} {st : Store F G N} (key : st.key = pub.1) (hr : r.share = Φ.holding pub.1) (hi : i ∈ r.signers) :
    (act Φ bad ex g i run (.inl (.sign r)) n st).1.1 = .token (Φ.token n.1) (n.2 • Φ.b) ∧
      (act Φ bad ex g i run (.inl (.sign r)) n st).2.slot run = some (r, n.1, n.2) := by simp [act, key, hr, hi]
omit [Fintype F] in
theorem excused_rej {U : G} {v : F} {o} (h : Excused Φ bad ex U v o) : Rej o := by
  rcases o with _ | _ | _ | _ | _ <;> first | exact h.elim | exact ⟨_, rfl, trivial⟩
/-- The reply of honest code in the second round is a rejection that is accepted, or a share that passes. -/
theorem second_honest {c : Fin N} {run n v d u} {st : Store F G N} {D : Fin N → (G × G) × G} (q : st.slot run = some (r, d, u))
    (eD : D c = (Φ.token d, u • Φ.b)) (sh : st.share • Φ.b = pub.2 c) :
    let r' := { r with aux := fun c => (D c).1 }; let o := some (act Φ bad ex g c run (.inr (r'.aux, v)) n st).1.1
    (Rej o ↔ (if ex then u + v c else n.2) ∈ bad) ∧ (Rej o → Excused Φ bad ex (D c).2 (v c) o) ∧
      (¬ Rej o → ∃ x, o = some (.share x) ∧ Φ.Passes r' (chal g r') c (pub.2 c) x) := by
  intro r' o
  have tok : r'.aux c = Φ.token d := by simp [r', eD]
  simp only [o]
  rw [act_second q tok]
  by_cases h : (if ex then u + v c else n.2) ∈ bad
  · rw [if_pos h]
    have j : Rej (some (Reply.reject (G := G) (if ex then some u else none))) := ⟨_, rfl, trivial⟩
    exact ⟨iff_of_true j h, fun _ q => by subst q; exact ⟨u, rfl, by rw [eD], h⟩, fun q => absurd j q⟩
  · rw [if_neg h]
    have j : ∀ x : F, ¬ Rej (some (Reply.share (G := G) x)) := fun x ⟨_, e, q⟩ => by cases e; exact q
    exact ⟨iff_of_false (j _) h, fun q => absurd q (j _), fun _ => ⟨_, rfl, passes_honest r' _ c tok sh⟩⟩
theorem outcome_calm {U v o x} (h : ∀ c ∈ r.signers, Excused Φ bad ex (U c) (v c) (o c) ∨
      ∃ z, o c = some (.share z) ∧ Φ.Passes r x c (pub.2 c) z) : outcome Φ bad ex pub r U v o x =
    if {c ∈ r.signers | Excused Φ bad ex (U c) (v c) (o c)} = ∅ then .inl { sig := some (x.2.1, ∑ c ∈ r.signers, shareOf (o c)) }
    else .inr {c ∈ r.signers | Excused Φ bad ex (U c) (v c) (o c)} := by
  unfold outcome
  dsimp only
  rw [if_neg (not_not.2 (Finset.filter_eq_empty_iff.2 fun c hc => not_not.2 ((h c (mem_sdiff.1 hc).1).resolve_left fun q =>
    (mem_sdiff.1 hc).2 (mem_filter.2 ⟨(mem_sdiff.1 hc).1, q⟩))))]
variable (C pub l) in
/-- The cheaters' state in a session with the task `t`. -/
def Seat (t : Task (types F G N)) (b : (G × (Fin N → G)) × (Fin N → Option (Store F G N)) × List (Fin N)) (z : Place (scheme Φ bad ex)) : Prop :=
  b.1 = pub ∧ b.2.2 = t.parties.toList ∧ Calm C pub l b.2.1 z

/-- The requests of one round. -/
abbrev askTo (Q : Finset (Fin N)) (x : Input (scheme Φ bad ex)) : Fin N → Option (Input (scheme Φ bad ex)) :=
  fun c => if c ∈ Q then some x else none
variable (g K name s M l next) in
/-- The law of a round beside obedient cheaters. -/
def law (t : Task (types F G N)) (ask : Fin N → Option (Input (scheme Φ bad ex))) (pub : G × (Fin N → G))
    (held : Fin N → Option (Store F G N)) (z : Place (scheme Φ bad ex)) :=
  guarded g 𝕂 s M (z.2.1.flatten ++ l.flatMap (·.frames)) ((obedient s next).answer (sent 𝕂 s t l ask z.2.1) (pub, held, t.parties.toList))
    (opened 𝕂 s t l ask z.2.1 z.1) z.2.2
variable (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) {held : Fin N → Option (Store F G N)}
include free
/-- The first round beside cheaters that change no token. -/
theorem first_round (hr : r.share = Φ.holding pub.1) (hP : r.signers ⊆ P) (h : Inv K name s l pub k z) (calm : Calm C pub l held z) {y}
    (hy : y ∈ (law g K name s M l next (.sign r.share P r.msg) (askTo r.signers (Nat.pair s k, .inl (.sign r))) pub held z).support)
    {said} (same : ∀ c ∉ C, said c = y.1.1.1 c) (some' : ∀ c, (y.1.1.1 c).isSome → (said c).isSome)
    (tok : ∀ c D U, y.1.1.1 c = some (.token D U) → said c = some (.token D U)) :
    let z₁ := after 𝕂 s (.sign r.share P r.msg) l (askTo r.signers (Nat.pair s k, .inl (.sign r))) z.2.1 y.1.2 said y.2
    y.1.1.2 = (pub, y.1.1.2.2.1, (Task.sign r.share P r.msg).parties.toList) ∧ Inv K name s l pub (k + 1) z₁ ∧
      Calm C pub l y.1.1.2.2.1 z₁ ∧ ∃ n : Fin N → (F × F) × F, ∀ c ∈ r.signers,
        heard 𝕂 s (.sign r.share P r.msg) l (askTo r.signers (Nat.pair s k, .inl (.sign r))) z.2.1 y.1.2 said c =
          some (.token (Φ.token (n c).1) ((n c).2 • Φ.b)) ∧
        (virt y.1.1.2.2.1 z₁.2.2 c).slot (Nat.pair s k) = some (r, (n c).1, (n c).2) := by
  obtain ⟨b₁, calm₁, a₁⟩ := calm.round free h (by rintro _ ⟨⟩; exact ⟨r, rfl⟩) (fun c hc => sent_first hr h hc hP) hy same some'
  refine ⟨b₁, h.round (Nat.le_succ k) (by intro c x e; unfold askTo at e; split_ifs at e; cases e; rfl) (plays_of_guarded _ _ _ y hy), calm₁,
    Classical.axiomOfChoice (r := fun (c : Fin N) (n : (F × F) × F) => c ∈ r.signers → _ = some (Reply.token (Φ.token n.1) (n.2 • Φ.b)) ∧
      _ = some (r, n.1, n.2)) fun c => ?_⟩
  by_cases hc : c ∈ r.signers
  · obtain ⟨e, n, e₁, e₂⟩ := a₁ c hc
    have := act_first (bad := bad) (ex := ex) (g := g) (run := Nat.pair s k) (n := n) (calm.keys c).1 hr hc
    exact ⟨n, fun _ => ⟨e.trans (tok _ _ _ (e₁.trans (congrArg some this.1))), (congrArg (·.slot (Nat.pair s k)) e₂).trans this.2⟩⟩
  · exact ⟨0, fun q => absurd q hc⟩
variable {n : Fin N → (F × F) × F} {D : Fin N → (G × G) × G} {k' : ℕ}
/-- The second round beside cheaters that change only replies of corrupt parties. -/
theorem second_round (hP : r.signers ⊆ P) (h : Inv K name s l pub (k + 1) z) (calm : Calm C pub l held z)
    (slot : ∀ c ∈ r.signers, (virt held z.2.2 c).slot (Nat.pair s k) = some (r, (n c).1, (n c).2))
    (eD : ∀ c ∈ r.signers, D c = (Φ.token (n c).1, (n c).2 • Φ.b)) {v y}
    (hy : y ∈ (law g K name s M l next (.sign r.share P r.msg) (askTo r.signers (Nat.pair s k, .inr (fun c => (D c).1, v))) pub held z).support)
    {said} (same : ∀ c ∉ C, said c = y.1.1.1 c) (some' : ∀ c, (y.1.1.1 c).isSome → (said c).isSome) :
    let z₂ := after 𝕂 s (.sign r.share P r.msg) l (askTo r.signers (Nat.pair s k, .inr (fun c => (D c).1, v))) z.2.1 y.1.2 said y.2
    let r' := { r with aux := fun c => (D c).1 }
    y.1.1.2 = (pub, y.1.1.2.2.1, (Task.sign r.share P r.msg).parties.toList) ∧ Calm C pub l y.1.1.2.2.1 z₂ ∧ ∀ c ∈ r.signers,
      heard 𝕂 s (.sign r.share P r.msg) l (askTo r.signers (Nat.pair s k, .inr (fun c => (D c).1, v))) z.2.1 y.1.2 said c = said c ∧
      (ex → (Rej (y.1.1.1 c) ↔ (n c).2 + v c ∈ bad)) ∧ (Rej (y.1.1.1 c) → Excused Φ bad ex (D c).2 (v c) (y.1.1.1 c)) ∧
      (¬ Rej (y.1.1.1 c) → ∃ x, y.1.1.1 c = some (.share x) ∧ Φ.Passes r' (chal g r') c (pub.2 c) x) := by
  obtain ⟨b₂, calm₂, a₂⟩ := calm.round free h (fun _ e => by cases e) (fun c hc => sent_second hc hP) hy same some'
  refine ⟨b₂, calm₂, fun c hc => ?_⟩
  obtain ⟨e, m, e', -⟩ := a₂ c hc
  have := second_honest (g := g) (ex := ex) (bad := bad) (n := m) (v := v) (slot c hc) (eD c hc) (calm.keys c).2
  rw [e']
  exact ⟨e, fun q => this.1.trans (by rw [if_pos q]), this.2⟩
omit free in
theorem sent_askTo (hP : r.signers ⊆ P) {y rs} (d) : sent 𝕂 s (.sign r.share P r.msg) l (askTo r.signers (Nat.pair s k, .inr y)) rs d =
    askTo r.signers (Nat.pair s k, .inr y) d := by
  by_cases hd : d ∈ r.signers
  · rw [sent_second hd hP]; exact (if_pos hd).symm
  · simp [sent, askTo, hd]
omit free in
/-- With no excuses, all signers accept with the product of their chances. -/
theorem second_law_coins {M : Model (scheme Φ bad false)} {l next} {z : Place (scheme Φ bad false)}
    (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) (hP : r.signers ⊆ P)
    (h : Inv K name s l pub (k + 1) z) (calm : Calm C pub l held z)
    (slot : ∀ c ∈ r.signers, (virt held z.2.2 c).slot (Nat.pair s k) = some (r, (n c).1, (n c).2))
    (eD : ∀ c ∈ r.signers, D c = (Φ.token (n c).1, (n c).2 • Φ.b)) (v) :
    mean (law g K name s M l next (.sign r.share P r.msg) (askTo r.signers (Nat.pair s k, .inr (fun c => (D c).1, v))) pub held z)
      (fun y => ind (∀ c ∈ r.signers, ¬ Rej (y.1.1.1 c))) = .ofReal ((1 - rate bad) ^ #r.signers) := by
  have sq := funext (sent_askTo (K := K) (name := name) (s := s) (l := l) (k := k) hP (y := (fun c => (D c).1, v)) (rs := z.2.1))
  have ex' : ∀ {d x}, x ∈ askTo (Φ := Φ) (bad := bad) (ex := false) r.signers (Nat.pair s k, .inr (fun c => (D c).1, v)) d →
      d ∈ r.signers ∧ x = (Nat.pair s k, .inr (fun c => (D c).1, v)) := fun hx => by
    simp only [Option.mem_def, askTo] at hx; split_ifs at hx with q; exact ⟨q, (Option.some.inj hx).symm⟩
  have := fold_law (g := g) (K := K) (name := name) (past := z.2.1.flatten ++ l.flatMap (·.frames)) free
    (ask := askTo r.signers (Nat.pair s k, .inr (fun c => (D c).1, v))) _ (Finset.nodup_toList (Task.sign r.share P r.msg).parties)
    ⟨fun _ => none, held, opened (coordinator Φ bad false K name) s (.sign r.share P r.msg) l
      (askTo r.signers (Nat.pair s k, .inr (fun c => (D c).1, v))) z.2.1 z.1, z.2.2⟩ calm.held_iff
    (fun d _ x hx => by
      obtain ⟨a, rfl⟩ := ex' hx
      exact ⟨by simp, opened_sent (sent_second a hP), fun _ _ w => nomatch w⟩) (q := .ofReal (1 - rate bad))
    (fun d _ x hx => by
      obtain ⟨a, rfl⟩ := ex' hx
      rw [← mean_good 0, ← mean_coins (Φ := Φ) (bad := bad) (ex := false)]
      exact mean_congr _ fun m _ => ind_congr (not_congr ((second_honest (g := g) (ex := false) (bad := bad) (n := m) (v := v)
        (slot d a) (eD d a) (calm.keys d).2).1.trans (by simp))))
    (fun d x hx => by obtain ⟨-, rfl⟩ := ex' hx; rfl)
  have cnt : (Task.sign r.share P r.msg).parties.toList.countP (fun d => (askTo (Φ := Φ) (bad := bad) (ex := false) r.signers
      (Nat.pair s k, .inr (fun c => (D c).1, v)) d).isSome) = #r.signers := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
    congr 1; ext d
    have := @hP d
    by_cases hd : d ∈ r.signers <;> simp_all [askTo, Task.parties, Task.old, Task.new]
  rw [cnt, ← ENNReal.ofReal_pow (sub_nonneg.2 rate_mem.2), h.keys.1] at this
  rw [← this, law, sq]
  refine (congrArg (mean · _) (guarded_bind_eq (List.foldlM _ _ _) _ _ _)).trans ((mean_bind _ _ _).trans
    (mean_congr _ fun y _ => (mean_pure _ _).trans (ind_congr ⟨fun q d _ w => q d ?_, fun q d hd => q d ?_ ?_⟩)))
  · by_contra hd; simp [askTo, hd] at w
  · simpa [Task.parties, Task.old, Task.new] using hP hd
  · simp [askTo, hd]
theorem second_law (hP : r.signers ⊆ P) (h : Inv K name s l pub (k + 1) z) (calm : Calm C pub l held z)
    (slot : ∀ c ∈ r.signers, (virt held z.2.2 c).slot (Nat.pair s k) = some (r, (n c).1, (n c).2))
    (eD : ∀ c ∈ r.signers, D c = (Φ.token (n c).1, (n c).2 • Φ.b)) :
    mean (unif (Fin N → F)) (fun v => mean (law g K name s M l next (.sign r.share P r.msg)
      (askTo r.signers (Nat.pair s k, .inr (fun c => (D c).1, v))) pub held z) fun y => ind (∀ c ∈ r.signers, ¬ Rej (y.1.1.1 c))) =
      .ofReal ((1 - rate bad) ^ #r.signers) := by
  cases ex with
  | true =>
    have := rest_eq (mean_ind_add_not _ _) (rejected_nonneg _) (mean_some_bad (bad := bad) r.signers fun c => (n c).2)
    rw [sub_sub_cancel] at this
    rw [← this]
    refine mean_congr _ fun v _ => (mean_congr _ fun y hy => ind_congr ?_).trans (mean_const _ _)
    have := (second_round free hP h calm slot eD hy (said := y.1.1.1) (fun _ _ => rfl) fun _ => id).2.2
    exact ⟨fun q ⟨c, a, b⟩ => q c a (((this c a).2.1 rfl).2 b), fun q c a b => q ⟨c, a, ((this c a).2.1 rfl).1 b⟩⟩
  | false => exact (mean_congr _ fun v _ => second_law_coins free hP h calm slot eD v).trans (mean_const _ _)
omit free in
variable (Φ bad ex pub r D) in
/-- The second half of an attempt. -/
def tail (run : ℕ) : Lead Φ bad ex (Verdict (types F G N) ⊕ Finset (Fin N)) := do
  let v ← sample (unif (Fin N → F))
  let o' ← round Φ bad ex r.signers run (.inr (fun c => (D c).1, v))
  outcome Φ bad ex pub { r with aux := fun c => (D c).1 } (fun c => (D c).2) v o' <$>
    (challenge { r with aux := fun c => (D c).1 }).via fun x => call (Act.oracle x)
omit free in
theorem attempt_eq (run : ℕ) : attempt Φ bad ex pub r run = round Φ bad ex r.signers run (.inl (.sign r)) >>= fun o =>
    if ∃ c ∈ r.signers, tokenOf (o c) = none then pure (.inl { found := silent {c ∈ r.signers | tokenOf (o c) = none} })
    else tail Φ bad ex pub r (fun c => (tokenOf (o c)).getD 0) run := rfl
omit free in
theorem beside_tail {t B b φ run} : beside g 𝕂 M t l B (tail Φ bad ex pub r D run) b z φ = mean (unif (Fin N → F)) fun v =>
    beside g 𝕂 M t l B (round Φ bad ex r.signers run (.inr (fun c => (D c).1, v))) b z fun o b z =>
      φ (outcome Φ bad ex pub { r with aux := fun c => (D c).1 } (fun c => (D c).2) v o (chal g { r with aux := fun c => (D c).1 })) b z := by
  refine mean_congr _ fun v _ => (beside_bind (round Φ bad ex r.signers run _) _ _ _ _).trans (congrArg _ ?_)
  funext o b z
  rw [Pg.map_eq, beside_bind, beside_oracles, chal_law, mean_pure]; rfl
theorem tail_beside (hP : r.signers ⊆ P) (h : Inv K name s l pub (k + 1) z) (calm : Calm C pub l held z)
    (slot : ∀ c ∈ r.signers, (virt held z.2.2 c).slot (Nat.pair s k) = some (r, (n c).1, (n c).2))
    (eD : ∀ c ∈ r.signers, D c = (Φ.token (n c).1, (n c).2 • Φ.b)) {φ} {e₁ e₂ : ℝ≥0∞}
    (h₁ : ∀ v b z, Seat pub C l (.sign r.share P r.msg) b z → v.found = [] → φ (.inl v) b z ≤ e₁)
    (h₂ : ∀ out b z, Seat pub C l (.sign r.share P r.msg) b z → φ (.inr out) b z ≤ e₂) :
    beside g 𝕂 M (.sign r.share P r.msg) l (obedient s next) (tail Φ bad ex pub r D (Nat.pair s k))
      (pub, held, (Task.sign r.share P r.msg).parties.toList) z φ ≤
      .ofReal ((1 - rate bad) ^ #r.signers) * e₁ + .ofReal (1 - (1 - rate bad) ^ #r.signers) * e₂ := by
  have none' := second_law (g := g) (next := next) free hP h calm slot eD
  have some' := rest_eq (b := mean (unif (Fin N → F)) fun v => mean (law g K name s M l next (.sign r.share P r.msg)
      (askTo r.signers (Nat.pair s k, .inr (fun c => (D c).1, v))) pub held z) fun y => ind (¬ ∀ c ∈ r.signers, ¬ Rej (y.1.1.1 c)))
    (by rw [← mean_add]; simp only [← mean_add, ind_add_ind_not, mean_const]) (pow_nonneg (sub_nonneg.2 rate_mem.2) _) none'
  refine beside_tail.le.trans ?_
  rw [← none', ← some', ← mean_mul_const, ← mean_mul_const, ← mean_add]
  refine mean_mono _ fun v _ => ?_
  rw [← mean_mul_const, ← mean_mul_const, ← mean_add]
  refine mean_mono (law g K name s M l next (.sign r.share P r.msg) (askTo r.signers (Nat.pair s k, .inr (fun c => (D c).1, v))) pub held z)
    fun y hy => ?_
  obtain ⟨b₂, calm₂, each'⟩ := second_round free hP h calm slot eD hy (said := y.1.1.1) (fun _ _ => rfl) fun _ => id
  have seat₂ : Seat pub C l (.sign r.share P r.msg) y.1.1.2 _ := ⟨congrArg (·.1) b₂, congrArg (·.2.2) b₂, calm₂⟩
  show φ (outcome Φ bad ex pub _ _ v (heard 𝕂 s (.sign r.share P r.msg) l (askTo r.signers (Nat.pair s k, .inr (fun c => (D c).1, v)))
    z.2.1 y.1.2 y.1.1.1) _) y.1.1.2 (after 𝕂 s (.sign r.share P r.msg) l (askTo r.signers (Nat.pair s k, .inr (fun c => (D c).1, v)))
    z.2.1 y.1.2 y.1.1.1 y.2) ≤ _
  generalize after _ _ _ l _ z.2.1 y.1.2 y.1.1.1 y.2 = z₂ at seat₂ ⊢
  generalize heard _ _ _ l _ z.2.1 y.1.2 y.1.1.1 = o' at each' ⊢
  rw [outcome_calm fun c hc => by
    rw [(each' c hc).1]; exact (Classical.em (Rej (y.1.1.1 c))).imp (each' c hc).2.2.1 (each' c hc).2.2.2]
  split_ifs with e
  · rw [ind_pos fun c hc q => Finset.filter_eq_empty_iff.1 e hc (by rw [(each' c hc).1]; exact (each' c hc).2.2.1 q), one_mul]
    exact (h₁ _ _ _ seat₂ rfl).trans le_self_add
  · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 e
    obtain ⟨x, w⟩ := mem_filter.1 hc
    rw [ind_pos (p := ¬ _) fun q => q c x (by rw [← (each' c x).1]; exact excused_rej w), one_mul]
    exact (h₂ _ _ _ seat₂).trans le_add_self
theorem attempt_calm (hr : r.share = Φ.holding pub.1) (hP : r.signers ⊆ P) (h : Inv K name s l pub k z) (calm : Calm C pub l held z)
    {φ} {e₁ e₂ : ℝ≥0∞} (h₁ : ∀ v b z, Seat pub C l (.sign r.share P r.msg) b z → v.found = [] → φ (.inl v) b z ≤ e₁)
    (h₂ : ∀ out b z, Seat pub C l (.sign r.share P r.msg) b z → φ (.inr out) b z ≤ e₂) :
    beside g 𝕂 M (.sign r.share P r.msg) l (obedient s next) (attempt Φ bad ex pub r (Nat.pair s k))
      (pub, held, (Task.sign r.share P r.msg).parties.toList) z φ ≤
      .ofReal ((1 - rate bad) ^ #r.signers) * e₁ + .ofReal (1 - (1 - rate bad) ^ #r.signers) * e₂ := by
  refine ((congrArg (beside g 𝕂 M _ l _ · _ z φ) (attempt_eq _)).trans (beside_bind (round Φ bad ex r.signers _ _) _ _ _ _)).le.trans ?_
  refine mean_le (law g K name s M l next (.sign r.share P r.msg) (askTo r.signers (Nat.pair s k, .inl (.sign r))) pub held z)
    fun y₁ hy₁ => ?_
  obtain ⟨b₁, I₁, calm₁, n, first⟩ := first_round free hr hP h calm hy₁ (said := y₁.1.1.1) (fun _ _ => rfl) (fun _ => id) fun _ _ _ => id
  have key : ∀ (o : Fin N → Option (Reply F G)) b z₁ held₁, b = (pub, held₁, (Task.sign r.share P r.msg).parties.toList) → Inv K name s l pub (k + 1) z₁ →
      Calm C pub l held₁ z₁ → (∀ c ∈ r.signers, o c = some (Reply.token (Φ.token (n c).1) ((n c).2 • Φ.b)) ∧
        (virt held₁ z₁.2.2 c).slot (Nat.pair s k) = some (r, (n c).1, (n c).2)) →
      beside g 𝕂 M (.sign r.share P r.msg) l (obedient s next) (if ∃ c ∈ r.signers, tokenOf (o c) = none then
        pure (.inl { found := silent {c ∈ r.signers | tokenOf (o c) = none} })
        else tail Φ bad ex pub r (fun c => (tokenOf (o c)).getD 0) (Nat.pair s k)) b z₁ φ ≤
      .ofReal ((1 - rate bad) ^ #r.signers) * e₁ + .ofReal (1 - (1 - rate bad) ^ #r.signers) * e₂ := by
    rintro o _ z₁ held₁ rfl I₁ calm₁ first
    rw [if_neg fun ⟨c, a, q⟩ => by rw [(first c a).1] at q; cases q]
    exact tail_beside free hP I₁ calm₁ (fun c hc => (first c hc).2) (fun c hc => by rw [(first c hc).1]; rfl) h₁ h₂
  exact key _ _ _ _ b₁ I₁ calm₁ first
/-- **One attempt beside obedient cheaters.** It signs with no finding if no signer rejects. -/
theorem attempt_beside (hp : Dealt Φ pub) (hr : r.share = Φ.holding pub.1)
    (hP : r.signers ⊆ P) (hT : Φ.T ≤ #r.signers) (h : Inv K name s l pub k z) {b} (seat : Seat pub C l (.sign r.share P r.msg) b z)
    {φ} {e₁ e₂ : ℝ≥0∞} (h₁ : ∀ v b z, Inv K name s l pub (k + 1) z → Seat pub C l (.sign r.share P r.msg) b z → v.found = [] →
      Fine g pub r v z → φ (.inl v) b z ≤ e₁)
    (h₂ : ∀ out b z, Inv K name s l pub (k + 1) z → Seat pub C l (.sign r.share P r.msg) b z → out ≠ ∅ ∧ out ⊆ r.signers →
      φ (.inr out) b z ≤ e₂) :
    beside g 𝕂 M (.sign r.share P r.msg) l (obedient s next) (attempt Φ bad ex pub r (Nat.pair s k)) b z φ ≤
      .ofReal ((1 - rate bad) ^ #r.signers) * e₁ + .ofReal (1 - (1 - rate bad) ^ #r.signers) * e₂ := by
  refine (Leads.beside_le (B := obedient s next) (attempt_leads (s := (obedient (S := scheme Φ bad ex) s next).name) free hp hr hP hT h)).trans ?_
  obtain ⟨p, held, t⟩ := b
  obtain ⟨e, rfl, calm⟩ : p = pub ∧ t = _ ∧ Calm C pub l held z := seat
  subst p
  refine attempt_calm free hr hP h calm (fun v b z a e => ?_) fun out b z a => ?_
  · split_ifs with sp
    exacts [h₁ _ _ _ sp.1 a e sp.2, zero_le]
  · split_ifs with sp
    exacts [h₂ _ _ _ sp.1 a sp.2, zero_le]
end Common.Threshold.Rounds.Reject
