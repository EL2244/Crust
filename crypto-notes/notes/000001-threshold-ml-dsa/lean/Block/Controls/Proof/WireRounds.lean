import Block.Controls.Proof.WireMoves
/-! # Rounds and checks of the relay on real messages -/
noncomputable section
namespace Block.Controls.Wire
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle Suite
open MoulinUnaided hiding Functions suite wireForgery
open Block.Wire (Functions suite wireForgery)
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)

variable {f : Functions} {g : Table} {β Ω : Type} {c : Cfg f} {cmds notes} {m m' m'' : Machine} {l l₁ : (suite f).Local}
  {w : Machine × (suite f).Local} {z z' : Prep × Pair} {T : Tabs f} {i n j : ℕ} {x : Command τ ⊕ In} {e : (suite f).Proof} {p : Place}
  {h : (suite f).Hist} {μ : PMF Ω}
theorem must_round {o nt v P} {k : _ → Net f β} (A : At c cmds notes i (m, l) w (z, T)) (M : May cmds i n x) (hp : Owns i p) (N : Plain T)
    (U : Unused l j n) (rk : rankOf p = j) (hh : l.hist n = h)
    (r : RunW g i False (.none : (suite f).Proof) (m.step i n x) z [] = .pure (((o, nt), m'), z', [.send p.at v]))
    (fin : ∀ c' l' ms, Unused l' (j + 1) n → l'.hist n = h → At c' (begun cmds i n x) (nt.map (i, n, ·) ++ notes) i (m', l') w (z', T) →
      Must g (k (((o.map (·.2.2)).getD 0, ms), v)) c' P) : Must g (round i n x .none p h >>= k) c P := by
  rw [round, LawfulMonad.bind_assoc]
  refine must_go A M (fun _ => rfl) hear_none r fun b hb c' A => ?_
  obtain ⟨a, ha, rfl⟩ := emit_one hb
  obtain ⟨e₁, e₂⟩ := emit_send (g := g) (e := .none) hp N U rk v
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (e₁ ▸ ha)
  simp only [List.getLast?_singleton, pure_bind, hh, add_sub_cancel_right]
  exact fin _ _ _ e₂ hh A
/-- A round whose step first does the act `y`. -/
theorem must_round₂ {ok o nt v y P} {Q : List (suite f).Msg → Tabs f → Prop} {k : _ → Net f β} (A : At c cmds notes i (m, l) w (z, T))
    (M : May cmds i n x) (he : x.isLeft → e = .none) (hp : Owns i p) (N : Plain T) (rk : rankOf p = j) (hr : code g i (hear i l e) T = .pure ((ok, l₁), T))
    (r : RunW g i ok e (m.step i n x) z [] = .pure (((o, nt), m'), z', [y, .send p.at v]))
    (hy : ∀ a ∈ (code g i (emit i n e l₁ y) T).support, Grows T a.2 ∧ Unused a.1.2 j n ∧ a.1.2.hist n = h ∧ ∀ ms, Q (a.1.1 :: ms) a.2)
    (fin : ∀ c' l' ms T', Plain T' → Unused l' (j + 1) n → l'.hist n = h → Q ms T' →
      At c' (begun cmds i n x) (nt.map (i, n, ·) ++ notes) i (m', l') w (z', T') → Must g (k (((o.map (·.2.2)).getD 0, ms), v)) c' P) :
    Must g (round i n x e p h >>= k) c P := by
  rw [round, LawfulMonad.bind_assoc]
  refine must_go A M he hr r fun b hb c' A => ?_
  obtain ⟨a, ha, a', ha', rfl⟩ := emit_two hb
  obtain ⟨gr, U, hh, q⟩ := hy a ha
  obtain ⟨e₁, e₂⟩ := emit_send (g := g) (e := e) hp (N.grow gr) U rk v
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (e₁ ▸ ha')
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, pure_bind, hh, add_sub_cancel_right]
  exact fin _ _ _ _ (N.grow gr) e₂ hh (q _) A
theorem mix_round {m' : Ω → Machine} {Q : Ω → Prep × Pair → Prop} {v : Ω → Val} (A : At c cmds notes i (m, l) w (z, T)) (M : May cmds i n x)
    (hp : Owns i p) (N : Plain T) (U : Unused l j n) (rk : rankOf p = j) (hh : l.hist n = h)
    (r : Mixes (RunW g i False (.none : (suite f).Proof) (m.step i n x) z []) μ fun ω r =>
      ∃ z', Q ω z' ∧ r = (((none, []), m' ω), z', [.send p.at (v ω)])) :
    Mix g μ (round i n x .none p h) c fun ω o c' => ∃ ms l' z', o = some ((0, ms), v ω) ∧ Unused l' (j + 1) n ∧ l'.hist n = h ∧ Q ω z' ∧
      At c' (begun cmds i n x) notes i (m' ω, l') w (z', T) := by
  refine Mix.must ?_
  rw [Mix, law_go A M (fun _ => rfl) hear_none]
  refine Mixes.then (r.mono fun ω _ _ ⟨z', q, e⟩ b hb => ?_)
  subst e
  obtain ⟨b', hb', rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  obtain ⟨a, ha, rfl⟩ := emit_one hb'
  obtain ⟨e₁, e₂⟩ := emit_send (g := g) (e := .none) hp N U rk (v ω)
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (e₁ ▸ ha)
  simp only [Option.elim_some, List.getLast?_singleton, hh, add_sub_cancel_right]
  exact Must.pure ⟨_, _, _, rfl, e₂, hh, q, A.next M (((none, []), m' ω), z', _) _⟩
theorem dec_enc (d : F) : partialInv shareBits (shareBits d) = some d := partialInv_left shareBits_injective d
theorem must_hash {m a j r P} {k : _ → Net f β} (A : At c cmds notes i m w (z, T)) (fin : ∀ y T', Grows T T' → T'.1.G (a, j, r) = some y →
    ∀ c', At c' cmds notes i m w (z, T') → Must g (k y) c' P) :
    Must g (OptionT.mk (call (Move.ideal (S := Real (protocol caps) (suite f)) none (.inr (.G a j r)))) >>= k) c P := fun res hres => by
  rw [law_bind] at hres
  obtain ⟨_, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hres
  change _ ∈ (law g (move (.ideal none (.inr (.G _ _ _))) >>= fun r => OptionT.mk (pure r)) c).support at hy
  rw [law_bind, law_ideal, A.corrupt, A.shared, PMF.bind_map] at hy
  obtain ⟨u, hu, hy'⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy'
  obtain ⟨⟨y₁, T₂⟩, hu', rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map g _ _ ▸ hu)
  exact fin y₁ T₂ (mem_hash hu').1 (mem_hash hu').2 _ (A.shared' _) res hr
theorem must_vow {y P} {k : _ → Net f β} (A : At c cmds notes i (m, l) w (z, T)) (hp : Owns i p) (N : Plain T) (U : Unused l j n)
    (rk : rankOf p = j) (a : p.attempt = none) (hh : l.hist n = h)
    (r : RunW g i False (.none : (suite f).Proof) (m.step i n (.inr y)) z [] = .pure (((none, []), m'), z, [.commit p.at 0]))
    (r' : m'.step i n (.inr .committed) = m'.given (act (.release p.at)) m''.quiet)
    (fin : ∀ c' l' T' e h', Plain T' → Ready g i n p.at l' T' e h' (j + 1) → At c' cmds notes i (m'', l') w (z, T') → Must g (k (e, h')) c' P) :
    Must g (vow i n y p h >>= k) c P := by
  have S : p.at.2 = {i, i + 1} := hp.2.1
  have S' : p.task.S = {i, i + 1} := hp.2.1
  rw [vow, LawfulMonad.bind_assoc]
  refine must_go A .inr nofun hear_none r fun b hb c' A => ?_
  obtain ⟨_, ha, rfl⟩ := emit_one hb
  obtain ⟨ρ, y₀, ts, g₁, G₀, e⟩ := mem_commit hp N U rk a ha
  simp only [e, hh, LawfulMonad.bind_assoc] at A ⊢
  refine must_hash A fun y₁ T₂ g₂ G₁ c' A => ?_
  replace G₀ := g₂.2.1 _ _ G₀
  have N := (N.grow g₁).grow g₂
  set c₀ : (suite f).Com := (y₀.1, y₀.2 + shareBits (0 + (stream (f := f) (.check, i, i + 1, p.at, h)).2.1))
  set L : ℕ → (suite f).Com := fun k => if k = i then c₀ else (y₁.1, y₁.2 + shareBits (-(stream (f := f) (.check, i, i + 1, p.at, h)).2.1)) with hL
  set e₁ : (suite f).Proof := .commitments p.at L fun k => (stream (f := f) (.commitment (L k), k, i, p.at, h)).2.2
  obtain ⟨u₁, u₂, u₃, u₄, -⟩ := U.1 p.at rk.ge
  set l₁ := l.vow n p.at c₀ ρ
  have own : l₁.own p.at = some (h, c₀, ρ) := by simp [l₁, Local.vow, hh]
  set l₂ : (suite f).Local := { l₁ with dead := fun b => l₁.dead b ∨ b = p.at ∧ ¬ True }
  have hr : code g i (hear i l₁ e₁) T₂ = .pure ((True, l₂), T₂) := by
    simp only [hear, e₁, own]
    rw [if_neg (by simpa [l₁, Local.vow, u₃] using u₄), code_then (tagged_pair hp.1 N S rfl)]
    simp only [hL, if_true, and_self]; rfl
  refine must_go A .inr nofun hr (nt := []) (o := none) (m' := m'') (z' := z) (acts := [.release p.at])
    (by rw [r']; exact (run_release (by simp [answer, e₁, Proof.releases])).trans (by simp [answer, e₁, Proof.releases]; rfl)) fun b hb c' A => ?_
  obtain ⟨_, ha, rfl⟩ := emit_one hb
  set l₃ := l₂.after i n e₁ (.release p.at : Act rounds Val F) with hl₃
  have e₃ : l₃ = { l₂ with got := update l₂.got p.at (some L), hist := update l₂.hist n (h ++ [.inl (listOf p.at.2 L)]) } := by
    simp only [hl₃, Local.after, show l₂.own p.at = _ from own, e₁]
  simp only [emit, show l₂.own p.at = _ from own, S] at ha
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (code_map (tags_pair (g := g) hp.1 N _ _) _ ▸ ha)
  simp only [pure_bind]
  set R : ℕ → (suite f).Rnd := fun k => if k = i then ρ else default with hR
  have basis : l₃.basis i p.at R = some (h, L) := by
    rw [Local.basis, if_neg (not_lt.2 (le_of_eq_of_le (congrArg card (by ext; simp)) hp.member.2)), e₃]
    simp [show l₂.own p.at = _ from own, hR]
  have ne {b : rounds.At} (hb : j + 1 ≤ rankOf b.1) : b ≠ p.at := fun e => by rw [e] at hb; exact absurd (rk ▸ hb : rankOf p + 1 ≤ rankOf p) (by omega)
  let l₄ : (suite f).Local := { l₃ with dead := fun b => l₃.dead b ∨ b = p.at ∧ ¬ True }
  have basis' : l₄.basis i p.at R = some (h, L) := basis
  refine fin _ l₃ _ _ _ N ⟨rfl, l₄, ?_, ?_, fun b hb => ?_, fun m hm => ?_⟩ A
  · simp only [hear, basis]
    rw [if_neg (by simpa [e₃, l₂, l₁, Local.vow] using u₄), S', ← S, code_then (tagged_pair hp.1 N S rfl), S, sort_pair, List.mapM_cons,
      List.mapM_cons, List.mapM_nil]
    refine (code_then ((code_then (code_map (hash_old (y := y₀) (by simp only [hR, if_true]; exact G₀)) _) _).trans
      ((code_then ((code_then (code_map (hash_old (y := y₁) (by simp only [hR, Nat.add_one_ne_self, if_false]; exact G₁)) _) _).trans rfl) _).trans rfl)) _).trans ?_
    simp [hL, c₀, dec_enc, l₄]; rfl
  · simp only [Local.after, basis', update_self, S', S, List.append_assoc]; rfl
  · obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := U.1 b (by omega)
    simp only [Local.after, basis']
    simp only [l₄, e₃, l₂, l₁, Local.vow, update_of_ne (ne hb), v₁, v₂, v₃, v₄,
      not_true, and_false, or_self, not_false_eq_true, true_and]
    refine fun e u => u.elim (v₅ e) fun u => ?_
    have h₁ := congrArg Prod.fst u; have h₂ := congrArg Prod.snd u
    simp only [rankOf, e, a, Place.at] at hb rk h₁ h₂; omega
  · simp only [Local.after, basis']; simp only [l₄, e₃, update_of_ne hm.ne']; exact U.2 m hm
/-- A step that passes a check and sends nothing more. -/
theorem must_pass {o nt a P} {k : _ → Net f β} {Q : List (suite f).Msg → (suite f).Local → Tabs f → Prop} (A : At c cmds notes i (m, l) w (z, T))
    {y} (R : Ready g i n a l T e h j) (r : ∀ t : Said, (answer True e (.passes a) []).1 → (answer True e (.passes a) []).2 = t →
      RunW g i True e (m.step i n (.inr y)) z [] = .pure (((o, nt), m'), z', t))
    (hy : ∀ l₁, ∀ b ∈ (code g i (emit i n e l₁ (.passes a)) T).support, b.1.2 = l₁.after i n e (.passes a : Act rounds Val F) ∧ Q [b.1.1] b.1.2 b.2)
    (fin : ∀ c' l' ms T', Unused l' j n → l'.hist n = h → Q ms l' T' → At c' cmds (nt.map (i, n, ·) ++ notes) i (m', l') w (z', T') →
      Must g (k ((o.map (·.2.2)).getD 0, ms)) c' P) : Must g (go i n (.inr y) e >>= k) c P := by
  obtain ⟨ps, l₁, hr, hh, U⟩ := R
  refine must_go A .inr nofun hr (r [.passes a] (by simp [answer, ps]) (by simp [answer, ps])) fun b hb c' A => ?_
  obtain ⟨b', hb', rfl⟩ := emit_one hb
  obtain ⟨e₁, q⟩ := hy _ b' hb'
  exact fin _ _ _ _ (e₁ ▸ U) (e₁ ▸ hh) q A
end Block.Controls.Wire
