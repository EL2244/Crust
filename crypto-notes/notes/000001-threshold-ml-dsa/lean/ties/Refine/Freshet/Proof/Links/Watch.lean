import Refine.Freshet.Proof.Links.Draws
/-! # A break of the vault, by its place -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Common Rust Spec Prepare Classical Function
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono leaves_serve_inv)
open scoped ENNReal
variable [Lock] {Y : Setting} {Q σ α : Type} {R : Q → Type} (E : Env Q R) (B : User Y Q R Unit)

structure Seen (Y : Setting) where (fore : Prop) (pks : ℕ → Option Bytes) (sealed : ℕ → Prop) (fake fail wrapped : At Y → Prop)
def Seen.start : Seen Y := ⟨False, fun _ => none, fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
def Refused (v : Vault Y) (κ : Fin Y.U) (l : Party Y) : Prop := l ∈ Y.C ∨ v.seeds κ l = none ∨ (v.sent κ l).isSome
def Seen.next (G : Seen Y) : (x : Call Y) → Drawing Y → x.Reply × Drawing Y → Seen Y
  | .life _, u, r => { G with pks := update G.pks u.2.length r.1 }
  | .sealed k m σ, u, _ => { G with sealed := fun h => G.sealed h ∨ G.pks h = some k ∧ Y.O.verify 87 k m σ = true ∧ (k, m) ∉ u.1.sealed }
  | .send κ l sid aim, u, r => if Refused u.1 κ l then G else { G with
      fore := G.fore ∨ ∃ m ∈ Y.C, ∃ y ∈ r.2.1.sent κ l, ∃ z ∈ y.2 m, pair sid (l + 1) (m + 1) ++ z ∈ u.1.tried
      wrapped := fun e => G.wrapped e ∨ (e.1, e.2.1) = (κ, l) ∧ (aim e.2.2).isSome ∧ (u.1.seeds κ e.2.2).isSome
      fail := fun e => G.fail e ∨ (e.1, e.2.1) = (κ, l) ∧ (aim e.2.2).isSome ∧ ∃ s ∈ u.1.seeds κ e.2.2, ∃ c ∈ r.1 e.2.2, ∃ y ∈ r.2.1.sent κ l, ∃ z ∈ y.2 e.2.2,
        Y.O.decaps (s l) c.1 ≠ z }
  | .test e b d _, u, r => { G with fake := fun e' => G.fake e' ∨ e' = e ∧ r.1 ∧ (e, b, d) ∉ u.1.tagged }
  | _, _, _ => G
abbrev Watched (Y : Setting) := Drawing Y × Seen Y
def watch (get : ℕ → Bytes → Prog Q R (Val Y)) (x : Call Y) (w : Watched Y) : Prog Q R (x.Reply × Watched Y) :=
  (fun r => (r.1, r.2, w.2.next x w.1 r)) <$> drawn get x w.1
def Hit (v : Vault Y) (e : At Y) : Prop := ∃ y ∈ v.sent e.1 e.2.1, ∃ z ∈ y.2 e.2.2, ∃ x ∈ v.tried, x ∈ hidden Y.O y.1 (e.2.1 + 1) (e.2.2 + 1) z
def Lost (w : Watched Y) (e : At Y) : Prop := e.2.2 ∉ Y.C ∧ (w.2.fake e ∨ w.2.fail e ∨ Hit w.1.1 e)
def Linked' (b : Bool) (j : ℕ) (i : Party Y) (w : Watched Y) : Prop := ∃ e ∈ spot b j i w.1.2, (w.2.wrapped e ↔ b) ∧ Lost w e
structure Sees (w : Watched Y) : Prop where
  (pks : ∀ e ∈ w.1.1.onces, ∃ h < w.1.2.length, w.2.pks h = some e.1) (forged : w.1.1.forged → ∃ h < w.1.2.length, w.2.sealed h)
  (lost : w.1.1.failed ∨ w.1.1.named ∨ w.1.1.faked → w.2.fore ∨ ∃ e, Lost w e)
  (placed : ∀ κ l, (w.1.1.seeds κ l).isSome ↔ ∃ j : ℕ, w.1.2[j]? = some (.inr (κ, l))) (sent : ∀ κ l, (w.1.1.sent κ l).isSome → (w.1.1.seeds κ l).isSome)
  (marks : ∀ e, (w.2.fake e ∨ w.2.wrapped e → (w.1.1.sent e.1 e.2.1).isSome) ∧ (w.2.wrapped e → (w.1.1.seeds e.1 e.2.2).isSome) ∧ (w.2.fail e → w.2.wrapped e))
variable {get : ℕ → Bytes → Prog Q R (Val Y)}
omit [Lock] in
theorem snoc_get {β : Type} {L : List β} {a b : β} : (∃ j : ℕ, (L ++ [a])[j]? = some b) ↔ (∃ j : ℕ, L[j]? = some b) ∨ a = b := by
  rw [← List.mem_iff_getElem?, ← List.mem_iff_getElem?, List.mem_append, List.mem_singleton, eq_comm]
theorem made_away {v : Vault Y} {κ l s κ' j} (d : (κ', j) ≠ (κ, l)) : (v.made κ l s).seeds κ' j = v.seeds κ' j := Frame.update_away _ _ d
theorem sends_away {v : Vault Y} {κ l sid aim y κ' j} (d : (κ', j) ≠ (κ, l)) : (v.sends κ l sid aim y).sent κ' j = v.sent κ' j := Frame.update_away _ _ d
theorem sees_step (x : Q ⊕ Call Y) (w : Watched Y) (h : Sees w) : Leaves (Sees ·.2) (onto (watch get) x w) := by
  obtain ⟨⟨v, L⟩, G⟩ := w
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rcases x with z | x
  · exact leaves_map _ fun _ => ⟨h1, h2, h3, h4, h5, h6⟩
  cases x <;> simp only [onto, watch, drawn, vault, Functor.map_map]
  · refine leaves_map _ fun y => ⟨fun e he => ?_, fun c => (h2 c).imp fun _ c => ⟨by simp at c ⊢; omega, c.2⟩, h3, fun κ l => by
      simp only [snoc_get, reduceCtorEq, or_false]; exact h4 κ l, h5, h6⟩
    rcases List.mem_append.1 he with c | c
    · obtain ⟨h, lt, c⟩ := h1 e c
      exact ⟨h, by simp at lt ⊢; omega, (update_of_ne lt.ne ..).trans c⟩
    · exact ⟨L.length, by simp, (update_self ..).trans (by rw [Option.mem_toList.1 c]; rfl)⟩
  · exact leaves_map _ fun _ => ⟨h1, h2, h3, h4, h5, h6⟩
  · refine ⟨h1, fun c => c.elim (fun c => (h2 c).imp fun _ c => ⟨c.1, .inl c.2⟩) fun ⟨a, b⟩ => ?_, h3, h4, h5, h6⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 a
    exact (h1 e he).imp fun _ c => ⟨c.1, .inr ⟨c.2, b⟩⟩
  · rename_i κ l _
    split
    · exact ⟨h1, h2, h3, h4, h5, h6⟩
    have up (s κ' j) (c : (v.seeds κ' j).isSome) : ((v.made κ l s).seeds κ' j).isSome := by
      by_cases d : (κ', j) = (κ, l)
      · cases d; simp [Vault.made]
      · rwa [made_away d]
    rw [Functor.map_map]
    refine leaves_map _ fun y => ⟨fun e he => (h1 e he).imp fun _ c => ⟨by simp at c ⊢; omega, c.2⟩, fun c => (h2 c).imp fun _ c => ⟨by simp at c ⊢; omega, c.2⟩, h3,
      fun κ' j => ?_, fun κ' j c => up _ _ _ (h5 κ' j c), fun e => ⟨(h6 e).1, fun c => up _ _ _ ((h6 e).2.1 c), (h6 e).2.2⟩⟩
    rw [snoc_get, ← h4]
    by_cases d : (κ', j) = (κ, l)
    · cases d; simp [Vault.made]
    · simp only [Vault.made, Frame.update_away _ _ d, Sum.inr.injEq, Ne.symm d, or_false]
  · rename_i κ l sid aim
    split
    · simp only [Seen.next, map_pure]; rw [if_pos (by assumption)]; exact ⟨h1, h2, h3, h4, h5, h6⟩
    rename_i go
    simp only [Functor.map_map, Seen.next, if_neg (show ¬ Refused v κ l from go)]
    have un : v.sent κ l = none := Option.not_isSome_iff_eq_none.1 fun c => go (.inr (.inr c))
    refine leaves_map _ fun c => ?_
    generalize v.wraps κ l aim c = y
    have own : (v.sends κ l sid aim y).sent κ l = some (sid, fun m => (y m).map (·.2)) := Frame.update_at ..
    have up (κ' j u) (c : u ∈ v.sent κ' j) : u ∈ (v.sends κ l sid aim y).sent κ' j := by
      rwa [sends_away fun d => by cases d; cases un.symm.trans c]
    have old (e) (c : Lost ((v, L), G) e) := And.intro c.1 (c.2.imp_right (Or.imp_right fun ⟨u, a, b⟩ => (⟨u, up _ _ u a, b⟩ : Hit (v.sends κ l sid aim y) e)))
    have some' (κ' j) (c : (v.sent κ' j).isSome ∨ (κ', j) = (κ, l)) : ((v.sends κ l sid aim y).sent κ' j).isSome :=
      c.elim (fun c => let ⟨u, c⟩ := Option.isSome_iff_exists.1 c; Option.isSome_of_mem (up _ _ u c)) fun c => by cases c; rw [own]; rfl
    refine ⟨h1, h2, fun c => ?_, h4, fun κ' j c => ?_, fun e => ⟨fun c => some' _ _ ?_, fun c => c.elim (h6 e).2.1 fun c => by cases c.1; exact c.2.2,
      fun c => c.imp (h6 e).2.2 fun ⟨a, b, _, c, _⟩ => ⟨a, b, Option.isSome_of_mem c⟩⟩⟩
    · have was (c : v.failed ∨ v.named ∨ v.faked) := (h3 c).imp (Or.inl (b := ∃ m ∈ Y.C, ∃ u ∈ (v.sends κ l sid aim y).sent κ l, ∃ z ∈ u.2 m,
        pair sid (l + 1) (m + 1) ++ z ∈ v.tried)) (Exists.imp old)
      rcases c with (c | ⟨m, hm, a, s, hs, z, hz, b⟩) | (c | ⟨m, z, hz, x, hx, b⟩) | c
      · exact (was (.inl c)).imp_right (Exists.imp fun e c => ⟨c.1, c.2.imp_right (Or.imp_left .inl)⟩)
      · exact .inr ⟨(κ, l, m), hm, .inr (.inl (.inr ⟨rfl, a, s, hs, (z.1, if m ∈ Y.C then z.2 else []), by rw [Option.mem_def.1 hz]; rfl, _, own, z.2, by simp only [Option.mem_def.1 hz]; rfl, b⟩))⟩
      · exact (was (.inr (.inl c))).imp_right (Exists.imp fun e c => ⟨c.1, c.2.imp_right (Or.imp_left .inl)⟩)
      · by_cases hm : m ∈ Y.C
        · rw [if_pos hm] at b
          exact .inl (.inr ⟨m, hm, _, own, z.2, by simp only [Option.mem_def.1 hz]; rfl, List.mem_singleton.1 b ▸ hx⟩)
        · rw [if_neg hm] at b
          exact .inr ⟨(κ, l, m), hm, .inr (.inr ⟨_, own, z.2, by simp only [Option.mem_def.1 hz]; rfl, x, hx, b⟩)⟩
      · exact (was (.inr (.inr c))).imp_right (Exists.imp fun e c => ⟨c.1, c.2.imp_right (Or.imp_left .inl)⟩)
    · by_cases d : (κ', j) = (κ, l)
      · cases d; exact Option.isSome_iff_ne_none.2 fun c => go (.inr (.inl c))
      · exact h5 κ' j ((congrArg Option.isSome (sends_away d)).symm.trans c)
    · rcases c with c | c | c
      exacts [.inl ((h6 e).1 (.inl c)), .inl ((h6 e).1 (.inr c)), .inr c.1]
  · rename_i e _ _
    cases v.key e <;> exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rename_i e b d x
    have key (c : ∃ k ∈ v.key e, x = tagOf Y.O b k d) : e.2.2 ∉ Y.C ∧ (v.sent e.1 e.2.1).isSome := by
      obtain ⟨k, c, -⟩ := c
      unfold Vault.key at c
      split at c
      · cases c
      · exact ⟨‹_›, by cases h : v.sent e.1 e.2.1 <;> simp_all⟩
    refine ⟨h1, h2, fun c => ?_, h4, h5, fun e' => ⟨fun c => ?_, (h6 e').2⟩⟩
    · have was (c : v.failed ∨ v.named ∨ v.faked) := (h3 c).imp_right (Exists.imp fun e' c => And.intro c.1 (c.2.imp_left
        (Or.inl (b := e' = e ∧ (∃ k ∈ v.key e, x = tagOf Y.O b k d) ∧ (e, b, d) ∉ v.tagged))))
      rcases c with c | c | c | c
      exacts [was (.inl c), was (.inr (.inl c)), was (.inr (.inr c)), .inr ⟨e, (key c.1).1, .inl (.inr ⟨rfl, c⟩)⟩]
    · rcases c with (c | ⟨rfl, c, -⟩) | c
      exacts [(h6 e').1 (.inl c), (key c).2, (h6 e').1 (.inr c)]
  · rename_i x
    refine ⟨h1, h2, fun c => ?_, h4, h5, h6⟩
    have was (c : v.failed ∨ v.named ∨ v.faked) := (h3 c).imp_right (Exists.imp fun e' c => And.intro c.1 (c.2.imp_right (Or.imp_right
      fun ⟨y, a, z, b, u, c, d⟩ => (⟨y, a, z, b, u, List.mem_cons_of_mem x c, d⟩ : Hit { v with tried := x :: v.tried } e'))))
    rcases c with c | (c | ⟨κ, l, y, a, m, hm, z, b, c⟩) | c
    exacts [was (.inl c), was (.inr (.inl c)), .inr ⟨(κ, l, m), hm, .inr (.inr ⟨y, a, z, b, x, List.mem_cons_self, c⟩)⟩, was (.inr (.inr c))]
theorem sees_start : Sees (((.start, []), .start) : Watched Y) :=
  ⟨nofun, False.elim, by simp [Vault.start], by simp [Vault.start], nofun, by simp [Seen.start]⟩
theorem placed {w : Watched Y} (h : Sees w) (b : w.1.1.Broken) {D} (len : w.1.2.length ≤ D) :
    (∃ j ∈ Finset.range D, w.2.sealed j ∨ ∃ i ∈ Finset.univ, Linked' true j i w ∨ Linked' false j i w) ∨ w.1.1.twin ∨ w.2.fore := by
  rcases b with b | b | b
  · exact .inr (.inl b)
  · obtain ⟨j, lt, c⟩ := h.forged b
    exact .inl ⟨j, Finset.mem_range.2 (lt.trans_le len), .inl c⟩
  refine (h.lost b).elim (fun c => .inr (.inr c)) fun ⟨⟨κ, l, m⟩, c⟩ => .inl ?_
  by_cases d : w.2.wrapped (κ, l, m)
  · obtain ⟨j, e⟩ := (h.placed κ m).1 ((h.marks _).2.1 d)
    exact ⟨j, Finset.mem_range.2 ((List.getElem?_eq_some_iff.1 e).1.trans_le len), .inr ⟨l, Finset.mem_univ _, .inl ⟨_, by rw [spot, e]; rfl, iff_of_true d rfl, c⟩⟩⟩
  · obtain ⟨j, e⟩ := (h.placed κ l).1 (h.sent κ l (c.2.elim (fun c => (h.marks _).1 (.inl c)) fun c => c.elim (fun c => (d ((h.marks _).2.2 c)).elim)
      fun ⟨_, a, _⟩ => Option.isSome_of_mem a))
    exact ⟨j, Finset.mem_range.2 ((List.getElem?_eq_some_iff.1 e).1.trans_le len), .inr ⟨m, Finset.mem_univ _, .inr ⟨_, by rw [spot, e]; rfl, iff_of_false d nofun, c⟩⟩⟩
omit [Lock] in
theorem Sim.self {β : Type} {P : β → Prop} {p : Prog Q R β} (h : Leaves P p) : Sim (fun a b => a = b ∧ P a) p p := fun _ g e =>
  (Top.coupled_self _).mono (fun r _ ⟨c, hr⟩ => c ▸ ⟨⟨rfl, mem_leaves h g e r hr⟩, rfl⟩) le_rfl le_rfl
/-- The chance that the watched run ends in A. -/
def seen (get : ℕ → Bytes → Prog Q R (Val Y)) (A : Watched Y → Prop) : ℝ≥0∞ := mean E.start fun e => ends E.answer B (onto (watch get)) ((.start, []), .start) e A
theorem onto_watch (x : Q ⊕ Call Y) (w : Watched Y) : (fun r => (r.1, r.2.1)) <$> onto (watch get) x w = onto (drawn get) x w.1 := by
  rcases x with z | x <;> simp only [onto, watch, Functor.map_map]
  exact id_map _
theorem union {D : ℕ} (h : B.Calls Call.draws D) : under' E B ideal ≤ ∑ j ∈ Finset.range D, (seen E B ideal (·.2.sealed j) +
    ∑ i, (seen E B ideal (Linked' true j i) + seen E B ideal (Linked' false j i))) + (seen E B ideal (·.1.1.twin) + seen E B ideal (·.2.fore)) := by
  simp only [under', seen, ends, ← mean_add, ← mean_sum]
  refine mean_mono _ fun e _ => ?_
  rw [← serve_abs Prod.fst onto_watch B ((.start, []), .start), mean_lawWith_map]
  refine mean_mono _ fun r hr => (ind_mono fun b => placed (mem_leaves (leaves_serve_inv sees_step B sees_start) _ _ r hr) b (mem_leaves (budget (D := D)
    (h := onto (watch ideal)) (len := fun w : Watched Y => w.1.2.length) (fun _ _ _ => rfl) (fun x w => ?_) B h (by simp)).2 _ _ r hr)).trans ?_
  · rcases x with z | x; exacts [leaves_map _ fun _ => le_rfl, lf (leaves_mono (drawn_len (.inr x) w.1) fun _ c => c.2)]
  · refine (ind_or_le ..).trans (add_le_add ((ind_exists_mem_le ..).trans (Finset.sum_le_sum fun j _ => (ind_or_le ..).trans (add_le_add le_rfl
      ((ind_exists_mem_le ..).trans (Finset.sum_le_sum fun i _ => ind_or_le ..))))) (ind_or_le ..))

/-! ## Equal digests, and secrets named ahead -/
omit [Lock] in
theorem list_le {β γ : Type} (p : PMF β) (L : List γ) (P : γ → β → Prop) {δ : ℝ≥0∞} (h : ∀ x, mean p (fun a => ind (P x a)) ≤ δ) :
    mean p (fun a => ind (∃ x ∈ L, P x a)) ≤ L.length * δ := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.exists_mem_cons_iff, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (mean_ind_or_le ..).trans ((add_le_add (h x) ih).trans_eq (add_comm ..))
omit [Lock] in
theorem closed_le {β : Type} {l : PMF β} {P : β → Prop} {γ : ℝ} (h : Env.closed.Pr (P <$> sample l) ≤ γ) : mean l (fun a => ind (P a)) ≤ .ofReal γ := by
  have := ENNReal.ofReal_le_ofReal h
  rwa [Env.ofReal_pr, Env.law_map, Env.law_sample, ← mean_ind_true, mean_map] at this
theorem seen_le {A : Watched Y → Prop} {o c : Q ⊕ Call Y → Bool} {len : Watched Y → ℕ} {m n : ℕ} {δ : ℝ≥0∞} (ho : B.Calls o m) (hc : B.Calls c n)
    (start : ¬ A ((.start, []), .start) ∧ len ((.start, []), .start) = 0) (up : ∀ x w, Leaves (fun r => len r.2 ≤ len w + (c x).toNat) (onto (watch (R := R) ideal) x w))
    (step : ∀ x w (e : E.σ), len w ≤ n → mean (lawWith E.answer (onto (watch ideal) x w) e) (fun r => ind (A r.1.2)) ≤ ind (A w) + (o x).toNat * δ) :
    seen E B ideal A ≤ m * δ := by
  refine mean_le _ fun e _ => ?_
  rw [ends, mean_lawWith_serve]
  refine (mean_lawWith_le_calls (Ψ := fun u : Watched Y × E.σ => ind (A u.1)) (Inv := fun k u => len u.1 + k ≤ n) (fun x u k a b r hr => ?_)
    (fun x u k a b => ?_) ho.law hc.law (by simp [start.2])).trans_eq (by rw [ind_neg start.1, zero_add])
  · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have := mem_leaves (up x u.1) _ _ r' hr'
    dsimp only at this ⊢; omega
  · rw [Common.under, mean_map]; exact step x u.1 u.2 (by omega)
theorem still (A : Watched Y → Prop) {x w} (h : Leaves (fun r => A r.2 → A w) (onto (watch (R := R) ideal) x w)) (e : E.σ) (δ) :
    mean (lawWith E.answer (onto (watch ideal) x w) e) (fun r => ind (A r.1.2)) ≤ ind (A w) + δ :=
  (mean_le _ fun r hr => ind_mono (mem_leaves h _ _ r hr)).trans le_self_add
theorem vault_frame (x : Call Y) (v : Vault Y) (h : x.Rests) : Leaves (fun r => r.2.onces = v.onces ∧ r.2.twin = v.twin ∧ r.2.seeds = v.seeds ∧
    r.2.tried.length ≤ v.tried.length + (Call.guesses (Q := Q) (.inr x)).toNat) (vault (R := R) x v) := by
  cases x <;> simp only [vault] <;> first | exact h.elim | exact ⟨rfl, rfl, rfl, le_rfl⟩ | exact leaves_map _ fun _ => ⟨rfl, rfl, rfl, le_rfl⟩ | skip
  · split; exacts [⟨rfl, rfl, rfl, le_rfl⟩, leaves_map _ fun _ => ⟨rfl, rfl, rfl, le_rfl⟩]
  · cases v.key _ <;> exact ⟨rfl, rfl, rfl, le_rfl⟩
theorem twin_le {D : ℕ} {γ : ℝ} (h : B.Calls Call.draws D) (hγ : Spread Y.O γ) : seen E B ideal (·.1.1.twin) ≤ D * (D * .ofReal γ) := by
  refine seen_le E B (len := fun w => w.1.1.onces.length) h h ⟨id, rfl⟩ ?_ ?_
  · rintro (z | x) ⟨⟨v, L⟩, G⟩
    · exact leaves_map _ fun _ => le_rfl
    rcases x.kinds with o | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp only [onto, watch]
    · rw [drawn_plain o, Functor.map_map]; exact lf (leaves_mono (vault_frame x v o) fun r c => by simp [c.1])
    · rw [drawn, Functor.map_map]; exact leaves_map _ fun y => by cases e : Y.O.keygen 87 y.1 <;> simp [Vault.born, e, Call.draws]
    · rw [drawn]; split; exacts [Nat.le_add_right .., lf (leaves_map _ fun _ => Nat.le_add_right ..)]
  · rintro (z | x) ⟨⟨v, L⟩, G⟩ e len
    · exact still E (·.1.1.twin) (leaves_map _ fun _ => id) ..
    rcases x.kinds with o | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
    · refine still E (·.1.1.twin) ?_ ..
      simp only [onto, watch, drawn_plain o, Functor.map_map]; exact lf (leaves_mono (vault_frame x v o) fun r c => c.2.1 ▸ id)
    · simp only [onto, watch, drawn, ideal, mean_lawWith_map, mean_lawWith_sample, Call.draws, Bool.toNat_true, Nat.cast_one, one_mul, Vault.born]
      refine (mean_ind_or_le ..).trans (add_le_add (mean_const ..).le ((list_le _ _ _ fun x => ?_).trans (mul_le_mul_left (Nat.cast_le.2 len) _)))
      rw [mean_unif_prod]
      simpa only [mean_const, eq_comm] using closed_le (hγ.1 (keyDig Y.O x.1))
    · refine still E (·.1.1.twin) ?_ ..
      simp only [onto, watch, drawn]; split; exacts [id, lf (leaves_map _ fun _ => id)]
theorem fore_le {S u : ℕ} {γ : ℝ} (hS : B.Calls Call.sends S) (hu : B.Calls Call.guesses u) (hγ : Spread Y.O γ) :
    seen E B ideal (·.2.fore) ≤ S * (Y.s.n * (u * (.ofReal γ + 1 / 2 ^ 256))) := by
  refine seen_le E B (len := fun w => w.1.1.tried.length) hS hu ⟨id, rfl⟩ ?_ ?_
  · rintro (z | x) ⟨⟨v, L⟩, G⟩
    · exact leaves_map _ fun _ => le_rfl
    rcases x.kinds with o | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp only [onto, watch]
    · rw [drawn_plain o, Functor.map_map]; exact lf (leaves_mono (vault_frame x v o) fun r c => c.2.2.2)
    · rw [drawn, Functor.map_map]; exact leaves_map _ fun y => le_rfl
    · rw [drawn]; split; exacts [le_rfl, lf (leaves_map _ fun _ => le_rfl)]
  · rintro (z | x) ⟨⟨v, L⟩, G⟩ e len
    · exact still E (·.2.fore) (leaves_map _ fun _ => id) ..
    cases x <;> try exact still E (·.2.fore) (leaves_map _ fun _ => id) ..
    rename_i κ l sid aim
    by_cases go : Refused v κ l
    · exact still E (·.2.fore) (leaves_map _ fun _ => by simp only [Seen.next, if_pos go]; exact id) ..
    simp only [onto, watch, drawn, vault, if_neg (show ¬ (_ ∨ _ ∨ _) from go), mean_lawWith_map, mean_lawWith_sample, Seen.next, if_neg go, Call.sends, Bool.toNat_true,
      Nat.cast_one, one_mul, Vault.sends, Frame.update_at, Option.mem_def, Option.some.injEq, exists_eq_left']
    refine (mean_ind_or_le ..).trans (add_le_add (mean_const ..).le ((mean_ind_mono _ (E' := fun c => ∃ m ∈ List.finRange Y.s.n, ∃ x ∈ v.tried,
      ∃ z ∈ v.wraps κ l aim c m, z.2 = x.drop (pair sid (l + 1) (m + 1)).length) fun c _ ⟨m, _, z, a, b⟩ => ?_).trans
        ((list_le _ _ _ fun m => (list_le _ _ _ fun x => ?_).trans (mul_le_mul_left (Nat.cast_le.2 len) _)).trans_eq (by rw [List.length_finRange]))))
    swap
    · obtain ⟨z', a', rfl⟩ := Option.map_eq_some_iff.1 a
      exact ⟨m, List.mem_finRange m, _, b, z', a', by simp⟩
    · unfold Vault.wraps
      generalize ((aim m).bind _) = key
      cases key with
      | none =>
        simp only [Option.elim_none, Option.mem_def, Option.some.injEq, exists_eq_left']
        rw [Hid.mean_at m fun k : Key => ind (List.ofFn k = x.drop (pair sid (l + 1) (m + 1)).length)]
        simp only [eq_comm (a := List.ofFn _)]
        exact (Hid.bytes_mass (n := 32) _ []).trans le_add_self
      | some ek =>
        simp only [Option.elim_some]
        rw [Hid.mean_at m fun k : Key => ind (∃ z ∈ Y.O.encaps ek (.ofFn k), z.2 = x.drop (pair sid (l + 1) (m + 1)).length)]
        exact (closed_le (hγ.2 ..)).trans le_self_add

end Refine.Freshet.Whole.Links
