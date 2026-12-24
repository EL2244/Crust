import MoulinCores.Proof.Wire.Built.Fetch
import MoulinCores.Proof.Wire.Built.Requests
import MoulinCores.Proof.Wire.Built.Made

/-! # Built messages: the relation, and all moves but calls of the game -/
noncomputable section
namespace MoulinCores.Wire.First.Built
open Common Common.KeyOnly Finset Function Classical Mid.Lift Ends
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α β : Type} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts) (key : Key)
attribute [-instance] instDecidableEqSum

abbrev Left (R : Rings p) := State R × (Name → Vec 6 Fq)
def other (W : Desk R) (g : Set (p.Party × Lot)) : Desk R := { W with deposited := g }
/-- The state of the built game. -/
def lft (s : State R) (M : Memo R) : State R := { s with desk := other s.desk M.given }
def left (s : State R) (M : Memo R) : Left R := (lft s M, M.terms)
/-- The pads of an Open: not drawn, or shifted toward the signer `k` that sent first. -/
def Opens (W : Desk R) (seen : Set (Name × View)) (U T : Tb R) : Prop := ∀ a v,
  ((a, v) ∉ seen → U (.inr (.pads (.open a v))) = none ∧ T (.inr (.pads (.open a v))) = none) ∧
  ((a, v) ∈ seen → ∃ c k, ∃ (π π' : Sym2 p.Party → Twin R) (o : PoolPads R) (t : KitPads R), W.program v.kit.1 = some (.kits, c) ∧
    T (.inr (.pads (.open a v))) = some π ∧ U (.inr (.pads (.open a v))) = some π' ∧ T (.inr (.hands (.pool v.kit.1))) = some o ∧
    T (.inr (.hands (.kit v.kit))) = some t ∧ W.book.releases a k = some v ∧
    ∀ l ∈ (p.signers c \ C).erase k, padSum C c π' l = padSum C c π l + (0, theta R v * toward panel C c o t l))
def Rel (l : Left R × Tb R) (r : (Memo R × State R) × Tb R) : Prop :=
  l.1 = left r.1.2 r.1.1 ∧ Tabs l.2 r.2 ∧ Good panel C C' N key r.1.2 r.1.1 r.2 ∧ Opens panel C r.1.2.desk r.1.1.seen l.2 r.2
abbrev Step (r : (α × Left R) × Tb R) (r' : (α × Memo R × State R) × Tb R) : Prop :=
  r.1.1 = r'.1.1 ∧ Rel panel C C' N key (r.1.2, r.2) (r'.1.2, r'.2)
def hostL : (x : Bytes ⊕ Move R) → Left R → Code R (Two (fun _ => Out) Move.Reply x × Left R)
  | .inl z, s => (·, s) <$> hashWith z
  | .inr x, s => move panel C C' N key x s
def relayHost : (x : Bytes ⊕ Move R) → Memo R → Player R (Two (fun _ => Out) Move.Reply x × Memo R)
  | .inl z, M => (·, M) <$> pass (.inl z)
  | .inr x, M => relay x M
/-- Code of the translator, served by the model. -/
def served (q : Player R (α × Memo R)) (s : State R) : Code R (α × Memo R × State R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> q.serve (gameHost panel C C' N key) s
def touch : (x : Bytes ⊕ Move R) → Book p → Code R Unit
  | .inr (.deposit _ (.pool n) _), _ => do let _ ← look (.hands (.pool n)); let _ ← hidden (n, 0); pure ()
  | .inr (.deposit _ (.kit κ) _), _ => do
    let _ ← look (.hands (.pool κ.1)); let _ ← look (.hands (.kit κ)); let _ ← hidden κ; let _ ← hidden (κ.1, 0); pure ()
  | .inr (.call (.act n (.release i j)) ..), B => (B.phase j (n, i)).elim (pure ()) fun x => do let _ ← hidden (x.2.kit.1, 0); pure ()
  | _, _ => pure ()

variable {panel C C' N key} {s s' : State R} {M M' : Memo R} {U T U' T' : Tb R} {j : p.Party} {y : Lot}
theorem Opens.next {W W' : Desk R} {seen} (h : Opens panel C W seen U T) (k : Keep U T U' T') (a : ∀ n x, W.program n = some x → W'.program n = some x)
    (b : ∀ a j v, W.book.releases a j = some v → W'.book.releases a j = some v) : Opens panel C W' seen U' T' := fun x v => by
  rw [(k.opens x v).1, (k.opens x v).2]
  refine ⟨(h x v).1, fun e => ?_⟩
  obtain ⟨c, i, π, π', o, t, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := (h x v).2 e
  exact ⟨c, i, π, π', o, t, a _ _ h₁, h₂, h₃, k.grows _ _ h₄, k.grows _ _ h₅, b _ _ _ h₆, h₇⟩
theorem stays_refl (W : Desk R) (V : Vault p) (u) : Stays W V u W V u :=
  ⟨⟨fun _ _ e => e, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, .refl⟩
theorem Good.grow (G : Good panel C C' N key s M T) (g : Grows T T') : Good panel C C' N key s M T' :=
  { G with cached := fun j y d hy e => (G.cached j y d hy e).next hy G.held (stays_refl ..) g }
theorem Rel.keep (h : Rel panel C C' N key (left s M, U) ((M, s), T)) (k : Keep U T U' T') : Rel panel C C' N key (left s M, U') ((M, s), T') :=
  ⟨rfl, k.tabs, h.2.2.1.grow k.grows, h.2.2.2.next k (fun _ _ e => e) fun _ _ _ e => e⟩
theorem law_map (f : α → β) (q : Code R α) (T : Tb R) : law (f <$> q) T = (law q T).map fun r => (f r.1, r.2) := lawWith_map ..
theorem law_seq (q : Code R α) (f : α → Code R β) (T : Tb R) : law (q >>= f) T = (law q T).bind fun r => law (f r.1) r.2 := lawWith_seq ..
theorem served_seq (q : Player R β) (f : β → Player R (α × Memo R)) (s : State R) :
    served panel C C' N key (q >>= f) s = q.serve (gameHost panel C C' N key) s >>= fun r => served panel C C' N key (f r.1) r.2 := by
  simp only [served, serve_seq, _root_.map_bind]
theorem served_pure (a : α) (M : Memo R) (s : State R) : served panel C C' N key (pure (a, M)) s = pure (a, M, s) := rfl

theorem pure_step (h : Rel panel C C' N key (left s M, U) ((M, s), T)) (a : α) :
    Coupled (Step panel C C' N key) 1 0 (PMF.pure ((a, left s M), U)) (PMF.pure ((a, M, s), T)) := Coupled.pure ⟨rfl, h⟩
theorem lft_book : (lft s M).desk.book = s.desk.book := rfl
theorem lft_send (r l) : (lft s M).send panel C C' key r j l = s.send panel C C' key r j l := rfl
theorem step_answer (h : Rel panel C C' N key (left s M, U) ((M, s), T)) (a j e) :
    Coupled (Step panel C C' N key) 1 0 (law (move panel C C' N key (.answer a j e) (left s M)) U)
      (law (served panel C C' N key (relay (.answer a j e) M) s) T) := by
  rw [show left s M = (lft s M, M.terms) from rfl]
  simp only [move, served, relay, pass, serve_map, serve_call, gameHost, First.move, Functor.map_map, lft_book, lft_send]
  rcases s.desk.book.releases a j with _ | v
  · exact pure_step h none
  rcases s.desk.book.requests[a.1]? with _ | r
  · exact pure_step h none
  dsimp only
  by_cases c : (a, j) ∈ s.desk.answered
  · rw [if_pos c, if_pos (show (a, j) ∈ (lft s M).desk.answered from c)]; exact pure_step h none
  rw [if_neg c, if_neg (show (a, j) ∉ (lft s M).desk.answered from c)]
  simp only [bind_pure_comp, via_map, Functor.map_map, law_map, State.send]
  refine Coupled.map ((send_other panel C C' (U := U) (T := T) h.2.1 _ _ _ _ _ j (l := .answer a v e) nofun).mono ?_ le_rfl le_rfl)
  rintro ⟨m, U₁⟩ ⟨_, T₁⟩ ⟨rfl, k⟩
  have G := h.2.2.1.grow k.grows
  exact ⟨rfl, rfl, k.tabs, ⟨G.held.answered a j, G.fitted, G.born, G.requests, G.got, G.given, G.nonce, G.cached⟩,
    h.2.2.2.next k (fun _ _ e => e) fun _ _ _ e => e⟩

theorem step_nonce (h : Rel panel C C' N key (left s M, U) ((M, s), T)) (j ν named) :
    Coupled (Step panel C C' N key) 1 0 (law (move panel C C' N key (.deposit j (.nonce ν) named) (left s M)) U)
      (law (served panel C C' N key (relay (.deposit j (.nonce ν) named) M) s) T) := by
  have G : Good panel C C' N key s M T := h.2.2.1
  rw [show left s M = (lft s M, M.terms) from rfl]
  simp only [move, relay, First.move]
  by_cases g : (j, Lot.nonce ν) ∈ M.given
  · rw [if_pos g, dif_neg fun ⟨_, d⟩ => d.2.1 g]; exact pure_step h none
  have hg : M.got j (.nonce ν) = none := not_not.1 fun x => g (G.nonce j ν x)
  have nd : (j, Lot.nonce ν) ∉ s.desk.deposited := fun x => (G.got _ _).1 x hg
  rw [if_neg g, served_seq, fetch, if_pos hg]
  simp only [pass, serve_map, serve_call, gameHost, First.move, bind_map_left]
  by_cases d : ∃ c, s.desk.Deposits panel C j (.nonce ν) c
  swap
  · rw [dif_neg d, dif_neg fun ⟨c, x⟩ => d ⟨c, x.1, nd, x.2.2⟩]
    have same : update M.got j (update (M.got j) (.nonce ν) none) = M.got := by rw [← hg, update_eq_self, update_eq_self]
    simp only [pure_bind, same, hg]
    exact pure_step h none
  have d' : ∃ c, (lft s M).desk.Deposits panel C j (.nonce ν) c := let ⟨c, x⟩ := d; ⟨c, x.1, g, x.2.2⟩
  have e : d'.choose = d.choose := (Prod.mk.inj (Option.some.inj (d'.choose_spec.2.2.2.1.symm.trans d.choose_spec.2.2.2.1))).2
  have calm (c m o κ) : Calm (give (R := R) panel C C' c m o κ j (.nonce ν)) := ⟨trivial, fun _ => (calm_hidden _).bind fun _ => trivial⟩
  rw [dif_pos d, dif_pos d', e]
  simp only [via_map, (calm _ _ _ _).via, bind_map_left, update_self, pure_bind, served_pure]
  simp only [bind_pure_comp, Functor.map_map, law_map]
  refine Coupled.map (((calm d.choose ((gave s.desk j (.nonce ν) fun i => fit (named i)).points 0 ν (s.desk.pool ν.1, 0))
    (values key { s with desk := gave s.desk j (.nonce ν) fun i => fit (named i) } 0 ν (s.desk.pool ν.1, 0)) (s.desk.pool ν.1, 0)).run (U := U) (T := T) h.2.1).mono ?_ le_rfl le_rfl)
  rintro ⟨x, U₁⟩ ⟨_, T₁⟩ ⟨rfl, k⟩
  obtain ⟨k', st⟩ := gave_stays G.held j (.nonce ν) fun i => fit (named i)
  have ne {j' y'} (z : (j', y') ≠ (j, Lot.nonce ν)) : update M.got j (update (M.got j) (.nonce ν) (some x)) j' y' = M.got j' y' := by
    by_cases a : j' = j
    · subst a; rw [update_self, update_of_ne fun b => z (by rw [b])]
    · rw [update_of_ne a]
  refine ⟨rfl, rfl, k.tabs, ⟨k', (G.fitted.name none named).name _ named, G.born, G.requests, fun j' y' => ?_, fun j' y' z => ?_, fun j' ν' z => ?_,
    fun j' y' d hy z => ?_⟩, h.2.2.2.next k (fun _ _ e => e) fun _ _ _ e => e⟩ <;> dsimp only at *
  · show (j', y') ∈ insert _ s.desk.deposited ↔ _
    by_cases z : (j', y') = (j, Lot.nonce ν)
    · cases z; simp
    · rw [Set.mem_insert_iff, G.got, or_iff_right z, ne z]
  · by_cases w : (j', y') = (j, Lot.nonce ν)
    · cases w; simp
    · rw [ne w]; exact G.given _ _ (z.resolve_left w)
  · by_cases w : (j', Lot.nonce ν') = (j, Lot.nonce ν)
    · exact .inl w
    · exact .inr (G.nonce _ _ (ne w ▸ z))
  · rw [ne (by rintro ⟨⟩; exact hy)] at z
    exact (G.cached _ _ _ hy z).next hy G.held (s' := { s with desk := gave s.desk j (.nonce ν) fun i => fit (named i) }) st k.grows

/-- A deposit for a pool or a kit, once all cells that it reads are drawn. -/
theorem step_lot (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) (h : Rel panel C C' N key (left s M, U) ((M, s), T)) (hy : Kits y) (named)
    {o : PoolPads R} (e₁ : T (.inr (.hands (.pool y.batch))) = some o) {h₁} (a₁ : Has T (y.batch, 0) h₁)
    {t : p.Party → p.Party → y.Msg R} (e₂ : T (.inr (.hands y)) = some t) {h₂} (a₂ : Has T (kitName y) h₂) :
    Coupled (Step panel C C' N key) 1 0 (law (move panel C C' N key (.deposit j y named) (left s M)) U)
      (law (served panel C C' N key (relay (.deposit j y named) M) s) T) := by
  have G : Good panel C C' N key s M T := h.2.2.1
  have tb : Tabs U T := h.2.1
  rw [show left s M = (lft s M, M.terms) from rfl]
  simp only [move, relay, First.move]
  by_cases g : (j, y) ∈ M.given
  · rw [if_pos g, dif_neg fun ⟨_, d⟩ => d.2.1 g]; exact pure_step h none
  obtain ⟨s₁, M₁, l₁, G₁, f₁⟩ := fetch_run (j := j) G hy (.inl ⟨named, rfl⟩) e₂ a₂
  rw [if_neg g, served_seq, law_seq, l₁, PMF.pure_bind]
  by_cases r : ∃ c, Ready panel C s.desk j y c
  swap
  · obtain ⟨rfl, rfl⟩ := f₁.no r
    rw [dif_neg fun ⟨c, x⟩ => r ⟨c, ((deposits_iff hy).1 x).1⟩]
    simp only [not_not.1 (mt f₁.ready.2 r)]
    exact pure_step h none
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (f₁.ready.1 r)
  obtain ⟨c, hid, t', r₁, n₁, n₀, has, e, rfl⟩ := G₁.cached j y d hy hd
  obtain rfl : t' = t := Option.some.inj (e.symm.trans e₂)
  have d' : ∃ c, (lft s M).desk.Deposits panel C j y c := let ⟨c, x⟩ := r; ⟨c, (deposits_iff hy).2 ⟨x, g⟩⟩
  have s₁e := f₁.yes r
  have ch : d'.choose = c := Ready.unique (W := s.desk) ((deposits_iff hy).1 d'.choose_spec).1 (by rw [s₁e] at r₁; exact r₁) rfl
  have fin {s₂ M₂} (G₂ : Good panel C C' N key s₂ M₂ T) (n : Near s₁ s₂) (m : M₂ = { M₁ with got := M₂.got }) (got : M₂.got j y ≠ none) :
      Rel panel C C' N key (({ (lft s M) with desk := { ((lft s M).desk.name none fun i => fit (named i)).name y.batch fun i => fit (named i) with
        deposited := insert (j, y) (lft s M).desk.deposited } }, M.terms), U) (({ M₂ with given := insert (j, y) M₂.given }, s₂), T) := by
    have m' : M₂.given = M.given ∧ M₂.terms = M.terms ∧ M₂.seen = M.seen := by rw [m, f₁.memo]; exact ⟨rfl, rfl, rfl⟩
    refine ⟨?_, h.2.1, ⟨G₂.held, G₂.fitted, G₂.born, G₂.requests, G₂.got, fun j' y' z => ?_, fun j' ν z => .inr (G₂.nonce _ _ z), G₂.cached⟩, ?_⟩
    · rw [n, s₁e]; simp only [left, lft, other, m'.1, m'.2.1]; rfl
    · rcases z with z | z
      · cases z; exact got
      · exact G₂.given _ _ z
    · rw [n, s₁e]; dsimp only; rw [m'.2.2]; exact h.2.2.2
  rw [dif_pos d', ch]
  simp only [hd]
  cases y with
  | nonce => exact hy.elim
  | pool n =>
    obtain rfl : o = t' := Option.some.inj (e₁.symm.trans e₂)
    have := give_read (panel := panel) (C := C) (C' := C') (c := c) (m := s₁.desk.points 0 0 (n, 0)) (o := values key s₁ 0 0 (n, 0)) (j := j)
      (y := .pool n) (read_pool (tb.pool' e₁)) (has.left tb)
    rw [s₁e] at this
    simp only [via_map, law_map, pure_bind, served_pure]
    erw [this]
    rw [PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ⟨congrArg some ?_, fin G₁ rfl rfl (by simp [hd])⟩
    rw [← shown_pool G₁.fitted n₀, s₁e]; rfl
  | kit κ =>
    obtain ⟨s₂, M₂, l₂, G₂, f₂⟩ := fetch_run (j := j) (y := .pool κ.1) (named := fun i => fit (named i)) G₁ trivial (.inl ⟨named, rfl⟩) e₁ a₁
    have := give_read (panel := panel) (C := C) (C' := C') (c := c) (m := s₁.desk.points 0 0 κ) (o := values key s₁ 0 0 κ) (j := j)
      (y := .kit κ) (read_kit (tb.pool' e₁) (tb.kit' e₂)) (has.left tb)
    have got : M₂.got j (.kit κ) ≠ none := by rw [f₂.old _ _ _ hd]; simp
    have n := f₂.near n₁ n₀
    have ex := excess_eq hs G₂ e₁ e₂ (n.ready.2 r₁).2.2.1 (f₂.ready.1 ⟨c, r₁.1, r₁.2.1, r₁.2.2.1, nofun⟩) got
    rw [s₁e] at this
    simp only [via_map, law_map, served_seq, law_seq, l₂, PMF.pure_bind, served_pure]
    erw [this]
    rw [PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ⟨congrArg some ?_, fin G₂ n f₂.memo got⟩
    have w : (products C' (panel c) (s₁.desk.points 0 0 κ) hid (values key s₁ 0 0 κ) j).part (.kit κ) = worth panel C' key s₁ c j (.kit κ) hid := rfl
    rw [← s₁e, w]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Memo.shown, Prod.fst_add, Prod.fst_sum, kitOf]
    · simp only [Memo.shown, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, kitOf, ex, sum_sub_distrib, add_sub_assoc]
      congr 2
      exact (map_sum (AddMonoidHom.single (fun _ : Fin 64 => R.Λ .pass) 0) _ _).symm
    · simp only [Memo.shown, Prod.snd_add, Prod.snd_sum, kitOf]

end MoulinCores.Wire.First.Built
