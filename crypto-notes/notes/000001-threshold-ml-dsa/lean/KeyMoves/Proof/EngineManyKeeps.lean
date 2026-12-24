import KeyMoves.Proof.EngineManyDown

/-! # What a move through the translators keeps, and its run beside a second host -/
noncomputable section
namespace KeyMoves.OnEngine.Team
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Costs coupled_seq)
open MoulinTables (Book Vault Call KeyTest)
open MoulinTables.Wire (Desk Notes)
open MoulinTables.Run.Frame (Copy ideal')
open MoulinTables.Wire.Ends (costs_fake)
variable (t : Team) (Q : ℕ) {key : KeyOnly.Key} (g : Bytes → Out) (hk : KeyTest key.2)

/-- How attempts and their count move. -/
def Moved (c c' : Core) : (x : t.Move) → t.Reply x → Prop
  | .commit _ a, r => c.Commits c' a r.isSome
  | _, _ => c.Same c'
def Twin (d : Desk t.F.R × Notes t.F.R) (u : t.Under) : Prop := core d.1.book = core u.1.1 ∧ (core u.1.1).Fine
include hk
theorem relay_law (y) (d) (u : t.Under) (h : t.Twin d u) : ∀ r ∈ (lawWith (t.lawDown Q key g) ((MoulinTables.Wire.relay t.C t.C'.1 Q y d).via t.emb) u).support,
    t.Twin r.1.2 r.2 ∧ Grows (core u.1.1) (core r.2.1.1) y r.1.1 := by
  intro r hr
  rw [lawWith_via] at hr
  have := relay_keeps t.C t.C'.1 Q (G := fun z s => lawWith (t.lawDown Q key g) (t.emb z) s) (bk := fun u : t.Under => u.1.1) ?_ ?_ y d.1 d.2 u h.1 h.2 r hr
  · exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  · intro y s r hr
    simp only [emb, ask, lawWith_call, lawDown_book] at hr
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact bookAt_core hk y s.1 o ho
  · rintro ((z | z) | z) s hz r hr
    · simp only [emb, ask, lawWith_call, lawDown_hash] at hr
      cases (PMF.mem_support_pure_iff ..).1 hr; rfl
    · exact (hz z rfl).elim
    · simp only [emb, ask, lawWith_call, lawDown_own] at hr
      obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      rfl
theorem down_keeps (x : t.Move) (s : t.Below) (u : t.Under) (h : t.Twin s.2 u) : ∀ r ∈ (lawWith (t.lawDown Q key g) (t.down Q x s) u).support,
    t.Twin r.1.2.2 r.2 ∧ t.Moved (core u.1.1) (core r.2.1.1) x r.1.1 := by
  intro r hr
  by_cases hx : ∀ j a, x ≠ .commit j a
  · rw [down_eq, lawWith_map, lawWith_serve, PMF.map_comp] at hr
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have := inv_zero (I := fun z : _ × t.Under => t.Twin z.1 z.2 ∧ (core u.1.1).Same (core z.2.1.1)) ?_ (t.calm_relay hx s.1.1 s.1.2)
      (s := (s.2, u)) ⟨h, rfl, rfl⟩ o ho
    · exact ⟨this.1, by cases x <;> first | exact this.2 | exact (hx _ _ rfl).elim⟩
    rintro ((z | y) | z) ⟨d, v⟩ hz ⟨a, b⟩ r hr
    all_goals obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    · simp only [relays, ask, lawWith_map, lawWith_call, lawDown_hash, PMF.pure_map] at ho
      cases (PMF.mem_support_pure_iff ..).1 ho; exact ⟨a, b⟩
    · obtain ⟨c, e⟩ := t.relay_law Q g hk y d v a o ho
      have e' : (core v.1.1).Same (core o.2.1.1) := by
        cases y with
        | commit => cases hz
        | call x _ => cases x <;> first | exact e | exact e.1
        | _ => exact e
      exact ⟨c, e'.1.trans b.1, e'.2.trans b.2⟩
    · simp only [relays, ask, lawWith_map, lawWith_call, lawDown_own, PMF.map_comp] at ho
      obtain ⟨o', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
      exact ⟨a, b⟩
  · obtain ⟨j, a, rfl⟩ : ∃ j a, x = .commit j a := by simpa using hx
    rw [down_commit] at hr
    obtain ⟨o, ho, rfl⟩ := mem_lawWith_map.1 hr
    exact t.relay_law Q g hk _ _ u h o ho
/-- The call for the key reads its named points at the public key alone. -/
theorem down_key (a b b') (e : ∀ k, b (some k) = b' (some k)) (s : t.Below) (u : t.Under) (h : t.Twin s.2 u) :
    lawWith (t.lawDown Q key g) (t.down Q (.key a b) s) u = lawWith (t.lawDown Q key g) (t.down Q (.key a b') s) u := by
  simp only [down_eq, through, serve_map, serve_call, copies, Copy.move, Functor.map_map]
  split
  · rfl
  · simp only [ideal', MoulinTables.Run.Frame.relay, serve_seq, serve_map, serve_call, relays, lawWith_map, lawWith_seq, PMF.bind_map]
    refine congrArg (PMF.map _) (bind_congr_support _ fun r hr => ?_)
    obtain ⟨k, ek⟩ := Option.ne_none_iff_exists'.1 (t.relay_law Q g hk (.call .key fun _ => {}) _ u h r hr).2.2
    simp only [comp_apply, ek, e]
omit hk in
/-- Hosts that agree on all calls but Commit, and on the first call if it is a Commit. -/
theorem down_coupled {τ : Type} {G : (c : t.DownCall) → τ → PMF (t.DownReply c × τ)} {Rel : t.Under → τ → Prop}
    (calm : ∀ c s z, Sum.elim t.onBook (fun _ => 0) c = 0 → Rel s z → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (t.lawDown Q key g c s) (G c z))
    (x : t.Move) (s : t.Below) {u z} (h : Rel u z) (first : ∀ j a v, x = .commit j a →
      Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (t.lawDown Q key g (.inl (.inr (.commit a v))) u) (G (.inl (.inr (.commit a v))) z)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (lawWith (t.lawDown Q key g) (t.down Q x s) u) (lawWith G (t.down Q x s) z) := by
  by_cases hx : ∀ j a, x ≠ .commit j a
  · exact coupled_zero calm (t.calm_book Q hx s) h
  obtain ⟨j, a, rfl⟩ : ∃ j a, x = .commit j a := by simpa using hx
  obtain ⟨s, W, M⟩ := s
  rw [down_commit, lawWith_map, lawWith_map]
  refine Coupled.map ((?_ : Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 _ _).mono (fun r r' e => ⟨by rw [e.1], e.2⟩) le_rfl le_rfl)
  simp only [MoulinTables.Wire.relay]
  split
  swap
  · exact Coupled.pure ⟨rfl, h⟩
  rw [via_bind, lawWith_seq, lawWith_seq]
  simp only [MoulinTables.Wire.pass, via_call, emb, ask, lawWith_call]
  refine coupled_seq (first j a _ rfl) ?_
  rintro ⟨e, u'⟩ ⟨_, z'⟩ ⟨rfl, h'⟩
  refine coupled_zero calm (t.calm_emb (Costs.bind (a := 0) (b := 0) (t.calm_copy Q ..) (fun o => ?_) le_rfl)) h'
  refine Costs.ite (Costs.bind (a := 0) (b := 0) (costs_fake ..) (fun _ => ?_) le_rfl) ?_ <;> trivial

end KeyMoves.OnEngine.Team
