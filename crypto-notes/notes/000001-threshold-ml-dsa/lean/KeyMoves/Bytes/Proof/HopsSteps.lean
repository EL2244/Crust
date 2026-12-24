import KeyMoves.Bytes.Proof.HopsLogic
import KeyMoves.Proof.StepsAll

/-! # Each step keeps the own leaves true, signs no dispute on a leaf that opens, and so asks for no coins of a slot -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} (Γ : Ground F)

/-- Each own leaf toward an honest place holds the keys that this place gets from its ciphertext. -/
def Good (p n : ℕ) (v : Invite (On T)) (out : Role → Option (Leaf (On T))) : Prop := ∀ l a, out l = some a → ∀ q, owner Γ.P F (v.side l.new) l.index = some q →
  (a.half, a.tagKey) = halvesV Γ.G (openV Γ.keys q a.ct) v (0, strV Γ.G (.own 0 p n)) a.src a.dst a.ct
def Fine (pl : Place → Local (On T)) : Prop := ∀ p n r, (pl p).runs n = some r → Good Γ p n r.invite r.out
variable {Γ} {pl : Place → Local (On T)} {p n : ℕ} {x : Local (On T)} {st : State (On T)}
theorem Fine.put (h : Fine Γ pl) (hx : ∀ n r, x.runs n = some r → Good Γ p n r.invite r.out) : Fine Γ (update pl p x) := fun q m r e => by
  by_cases a : q = p
  · subst a; rw [update_self] at e; exact hx m r e
  · rw [update_of_ne a] at e; exact h q m r e
theorem Fine.same (h : Fine Γ pl) (hx : x.runs = (pl p).runs) : Fine Γ (update pl p x) := h.put fun n r e => h p n r (hx ▸ e)
theorem Fine.none (h : Fine Γ pl) (hx : x.runs = fun _ => none) : Fine Γ (update pl p x) := h.put fun n r e => by rw [hx] at e; cases e
theorem Fine.set (h : Fine Γ pl) {r} (hx : x.runs = update (pl p).runs n r) (hr : ∀ r' ∈ r, Good Γ p n r'.invite r'.out) : Fine Γ (update pl p x) :=
  h.put fun m r' e => by
    rw [hx] at e
    by_cases a : m = n
    · subst a; rw [update_self] at e; exact hr r' e
    · rw [update_of_ne a] at e; exact h p m r' e
theorem Fine.run (h : Fine Γ pl) {r} (hx : x.runs = update (pl p).runs n (some r)) (hr : Good Γ p n r.invite r.out) : Fine Γ (update pl p x) :=
  h.set hx fun _ e => Option.some.inj e ▸ hr
theorem Fine.drop (h : Fine Γ pl) (hx : x.runs = update (pl p).runs n Option.none) : Fine Γ (update pl p x) := h.set hx nofun

section
variable (h : Fine Γ st.place)
include h
theorem sure_run (s) : Sure Γ (run st p n s) fun r => Good Γ p n r.invite r.out :=
  .seq (calm_seat ..) fun _ => .bind (.need _) fun r e => .seq (calm_guard _) fun _ => .pure (h p n r e)
theorem sure_rowsRun (s) : Sure Γ (rowsRun st p n s) fun y => Good Γ p n y.1.invite y.1.out := .bind (sure_run h s) fun r e => by
  split
  exacts [.pure e, .failure]
theorem sure_setupRun (s) : Sure Γ (setupRun st p n s) fun y => Good Γ p n y.1.invite y.1.out := .bind (sure_run h s) fun r e => by
  split
  exacts [.pure e, .failure]
theorem sure_keepRow (K j row s) : Sure Γ (keepRow st p K j row s) fun r => Fine Γ r.2.2.place :=
  .seq (calm_hash _) fun _ => .seq (calm_guard _) fun _ => .pure (h.same rfl)
theorem sure_hold (ev K kid Q w) : Sure Γ (hold st ev p K kid Q w) fun r => Fine Γ r.2.2.place :=
  .seq (calm_all _ fun _ => calm_signed ..) fun _ => .pure (h.same rfl)

omit h in
theorem sure_leaves (ok : Opens Γ.keys Γ.coins) (hp : p < F.n) (K v me) (num : Role → ℕ) : Sure Γ ((Invite.peers v me).mapM fun l => do
    let (ct, s) ← encaps Γ.P p K (v.side l.new) l.index (num l); let y ← halves s v (0, strV Γ.G (.own 0 p n)) me l ct
    pure (l, (⟨me, l, num l, ct, y.1, y.2⟩ : Leaf (On T)))) fun leaves => Good Γ p n v (leaves.lookup ·) := by
  refine (Sure.mapM (R := fun l y => y.1 = l ∧ ∀ q, owner Γ.P F (v.side l.new) l.index = some q → (y.2.half, y.2.tagKey) =
    halvesV Γ.G (openV Γ.keys q y.2.ct) v (0, strV Γ.G (.own 0 p n)) y.2.src y.2.dst y.2.ct) fun l _ =>
      .bind (sure_encaps ..) fun ⟨ct, s⟩ e => .bind (sure_halves ..) fun y hy => .pure ⟨rfl, fun q hq => ?_⟩).mono fun leaves all l a e => ?_
  · obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 e
    obtain ⟨_, -, rfl, g⟩ := forall₂_right all (y := (l, a)) (by simp); exact g
  · obtain rfl : s = openV Γ.keys q ct := e ok hp q hq
    exact hy
theorem sure_invite (ok : Opens Γ.keys Γ.coins) (v new) : Sure Γ (invite Γ.P st p v new) fun r => Fine Γ r.2.2.place := by
  refine .bind (mid := fun _ => p < F.n) (.bind (.guard _) fun _ g => (calm_need _).mono fun _ _ => g.1) fun ⟨K, j⟩ hp =>
    .bind (sure_nonce ..) fun nc hn => .seq (calm_guard _) fun _ => ?_
  subst hn
  dsimp only
  split; swap; refine .seq (calm_need _) fun _ => ?_; split
  all_goals
    refine .seq (by first | exact calm_pure _ | exact calm_map (calm_need _)) fun _ => .bind (sure_leaves ok hp ..) fun leaves good =>
      .seq (calm_mapM _ fun y => .seq (sure_sentLeaf ..).calm fun _ => .seq (calm_sign_of fun _ _ _ => nofun) fun _ => calm_pure _) fun _ =>
      .pure (Fine.run (h.same (by rfl)) (by rfl) good)
theorem sure_hear (ev list leaf) : Sure Γ (hear Γ.P st ev p n list leaf) fun r => Fine Γ r.2.2.place := by
  refine .bind (sure_run h 0) fun r good => .seq (calm_nonce ..) fun _ => .bind (.guard _) fun _ g => .seq (calm_all _ fun _ => calm_signed ..) fun _ =>
    .bind (.mapM (R := fun y z => z.1 = y ∧ (z.2.2 = false → ∀ hp : p < F.n,
      let k := halvesV Γ.G (openV Γ.keys ⟨p, hp⟩ (leaf y.1).ct) r.invite y.2 (leaf y.1).src (leaf y.1).dst (leaf y.1).ct
      sentV Γ.G r.invite y.2 { leaf y.1 with half := k.1, tagKey := k.2 } ≠ leaf y.1)) fun y hy =>
      .bind (sure_decaps ..) fun s hs => .bind (sure_halves ..) fun k hk => .bind (sure_sentLeaf ..) fun b hb => .pure ⟨rfl, fun e hp => ?_⟩)
    fun tried all => .seq (Sure.mapM fun y hy => calm_sign_of ?_).calm fun _ => .pure (h.run rfl good)
  · rw [hs hp] at hk
    obtain ⟨a, c, -⟩ := g.2.2.2 y hy
    have := hk.trans (congrArg₂ (halvesV Γ.G _ _ _ · · _) a c).symm
    subst this hb
    simpa using e
  · rintro _ _ _ ⟨⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    obtain ⟨_, -, rfl, a⟩ := forall₂_right all (List.mem_filter.1 hz).1
    exact a (by simpa using (List.mem_filter.1 hz).2)
theorem sure_openCoins (no : ¬ Clash Γ.G) (ev l) : Sure Γ (openCoins Γ.P st ev p n l) fun r => Fine Γ r.2.2.place := by
  refine .seq (calm_seat ..) fun ⟨own, _⟩ => .bind (.orElse (sure_run h 0) (sure_run h 1)) fun r good => .bind (.need _) fun a out =>
    .bind (sure_nonce ..) fun nc hn => .bind (sure_sentLeaf ..) fun x hx => .bind (sure_signed ..) fun b hb => .bind (.guard _) fun _ g =>
    .seq ?_ fun _ => .pure (Fine.run (h.same (by rfl)) (by rfl) (by exact good))
  unfold coins; split <;> rename_i e
  · obtain ⟨q, hq⟩ : ∃ q, owner Γ.P F (r.invite.side l.new) l.index = some q := by
      unfold slot at e; split at e
      exacts [let ⟨q, hq, _⟩ := Option.map_eq_some_iff.1 e; ⟨q, hq⟩, nomatch e]
    obtain ⟨d, e₁, w, e₂, fair⟩ := hb g q hq
    obtain ⟨v, a₁, rfl⟩ := Option.map_eq_some_iff.1 e₁
    obtain ⟨v', a₂, a₃⟩ := Option.map_eq_some_iff.1 e₂
    refine (fair r.invite nc x (by_contra fun ne => no ⟨.inr (.inl (.hash w)), .inr (.inl (.hash (.dispute r.invite nc x))), v', v,
      fun e => ne (by injections), a₂, a₁, congrArg Sum.inl a₃⟩) q.2 ?_).elim
    subst hn hx
    exact (congrArg (fun k : Key (On T) × Key (On T) => sentV Γ.G _ _ { a with half := k.1, tagKey := k.2 }) (good l a out q hq)).symm
  · exact calm_map (Sure.ask (c := .coins ..) trivial).calm
end

end KeyMoves.Bytes
