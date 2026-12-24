import ExactSeeds.SlotBatch.Proof.Joined.SignsPageEngine
/-! # Uniform openings decide which attempts give output, and the values are drawn afterwards -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
namespace Page
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call)
open Prep.Design (program)
open LowerBounds.Exact (law)
open scoped ENNReal

section Triples
variable {Q α β σ : Type} {R : Q → Type} {g : (c : Q) → σ → PMF (R c × σ)}
variable (g) in
/-- The mean of `B` after the program is at most `A` before it. -/
def Bounds (A : σ → ℝ≥0∞) (p : Prog Q R α) (B : α → σ → ℝ≥0∞) : Prop := ∀ s, mean (lawWith g p s) (fun r => B r.1 r.2) ≤ A s
variable {A : σ → ℝ≥0∞} {B : α → σ → ℝ≥0∞} {B' : β → σ → ℝ≥0∞}
theorem Bounds.pure {a : α} (h : ∀ s, B a s ≤ A s) : Bounds g A (pure a) B := fun s => (mean_lawWith_pure ..).le.trans (h s)
theorem Bounds.bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Bounds g A p B) (hf : ∀ a, Bounds g (B a) (f a) B') :
    Bounds g A (p >>= f) B' := fun s => (mean_lawWith_seq ..).le.trans ((mean_mono _ fun r _ => hf r.1 r.2).trans (hp s))
theorem Bounds.map {p : Prog Q R α} {f : α → β} (hp : Bounds g A p fun a => B' (f a)) : Bounds g A (f <$> p) B' :=
  hp.bind (f := fun a => Pure.pure (f a)) fun _ => .pure fun _ => le_rfl
end Triples

/-- The calls of the batch other than starts. -/
def Other {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} : J.Calls → Prop
  | .inl (.inl _) | .inr (.fix ..) | .inr (.approve ..) | .inr (.draw _) | .inr (.join ..) | .inr (.round ..)
  | .inr (.verdict ..) => True
  | _ => False

namespace Data
variable {D : Data}
theorem Θ_same (k : D.Keeper) {u u' : Under D.J D.h} (e : Same u.1.2 u'.1.2) : D.Θ k u' ≤ D.Θ k u := by
  unfold Θ Ψ
  split_ifs
  exacts [mean_mono _ fun o _ => calm (.of_eq rfl) (fun _ => rfl) (fun _ _ => id) e, le_rfl]
variable (D) in
/-- The worth, while the list of inputs is `l`. -/
def Θ' (l : List D.S.E.Name) (k : D.Keeper) (u : Under D.J D.h) : ℝ≥0∞ := if k.names = l then D.Θ k u else ⊤
variable {l : List D.S.E.Name} (k : D.Keeper)
theorem ask_bounds {x} (m : Soft x) : Bounds D.below (D.Θ' l k) (ask D.J D.h D.W x) fun _ => D.Θ' l k := fun u =>
  mean_le _ fun r hr => by
    unfold Θ'
    split_ifs
    exacts [Θ_same k (ask_same m u r hr), le_rfl]
theorem engine_bounds (c : D.S.E.Call) (ok : ∀ i x p, c ≠ .start i x p) :
    Bounds D.below (D.Θ' l k) (k.engine D.W c) fun r => D.Θ' l r.2 := fun u => by
  by_cases e : k.names = l
  swap
  · exact le_top.trans (if_neg e).ge
  refine le_trans (mean_mono _ fun r hr => ?_) ((engine_le k c (fun i x p e => absurd e (ok i x p)) u).trans (if_pos e).ge)
  obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr
  exact (if_pos e).le
theorem ends_bounds (i n B out) : Bounds D.below (D.Θ' l k) (k.ends D.W i n B out) fun r => D.Θ' l r.2 := by
  have fold (xs : List (Protocol.Ask D.Γ.N (rule D.J D.h))) (h : ∀ x ∈ xs, Mild x) (y) :
      Bounds D.below (D.Θ' l k) (xs.foldlM (fun _ x => ask D.J D.h D.W (.plain x)) y) fun _ => D.Θ' l k := by
    induction xs generalizing y with
    | nil => exact .pure fun _ => le_rfl
    | cons x xs ih =>
      rw [List.foldlM_cons]
      exact (ask_bounds k (x := .plain x) (h x List.mem_cons_self)).bind fun _ => ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) _
  refine (ask_bounds k (by exact trivial)).bind fun _ => (fold _ (fun x hx => ?_) _).bind fun _ => .pure fun _ => le_rfl
  cases out with
  | none => cases hx
  | some o =>
    simp only [Option.elim_some, unused, List.mem_append, List.mem_map] at hx
    rcases hx with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> trivial
theorem other_bounds {c : D.S.Calls} (ok : Other c) : Bounds D.below (D.Θ' l k) (clerk D.W c k) fun r => D.Θ' l r.2 := by
  have wait {t : Prop} [Decidable t] {y : Option D.S.Book} {f : D.S.Book → D.G.Caller (rule D.J D.h) D.W (D.S.Answer × D.Keeper)}
      (hf : ∀ B, Bounds D.below (D.Θ' l k) (f B) fun r => D.Θ' l r.2) :
      Bounds D.below (D.Θ' l k) (if t then y.elim (pure (.refused, k)) f else pure (.refused, k)) fun r => D.Θ' l r.2 := by
    split
    · cases y
      exacts [.pure fun _ => le_rfl, hf _]
    · exact .pure fun _ => le_rfl
  rcases c with (z | z) | c
  · exact engine_bounds k _ (by rintro _ _ _ ⟨⟩)
  · exact ok.elim
  cases c <;> simp only [Other] at ok <;> simp only [clerk]
  case fix =>
    split
    exacts [(ask_bounds k (by exact trivial)).bind fun _ => .map (engine_bounds k _ (by rintro _ _ _ ⟨⟩)), .pure fun _ => le_rfl]
  case approve => exact .map (ask_bounds k (by exact trivial))
  case draw => exact (engine_bounds k _ (by rintro _ _ _ ⟨⟩)).bind fun ⟨y, _⟩ => by cases y <;> exact .pure fun _ => le_rfl
  case verdict =>
    exact wait fun B => (engine_bounds k _ (by rintro _ _ _ ⟨⟩)).bind fun ⟨_, k⟩ =>
      (engine_bounds k _ (by rintro _ _ _ ⟨⟩)).bind fun ⟨_, k⟩ => ends_bounds k _ _ _ _
  all_goals
    refine wait fun B => (engine_bounds k _ (by rintro _ _ _ ⟨⟩)).bind fun ⟨y, k⟩ => ?_
    cases y
    exacts [ends_bounds k _ _ _ _, .pure fun _ => le_rfl, .pure fun _ => le_rfl]

variable (D) in
/-- The same data, with another claim on whether the ideal game has a batch. -/
@[reducible] def withBlank (b : Prop) : Data := { D with blank := b }
variable (D) in
/-- The worth of a state. The ideal game has no batch while the list of inputs is empty. -/
def top (v : Right D.J D.h D.a) : ℝ≥0∞ :=
  if v.1.names = [] ∨ ∃ p ∈ D.ν, p.1 ∈ v.1.names then (D.withBlank (v.1.names = [])).Θ v.1 v.2 else ⊤
abbrev host (D : Data) := right D.J D.h D.H D.E D.C D.cap D.a D.s D.hid
theorem other_le {c : D.S.Calls} (ok : Other c) (v : Right D.J D.h D.a) : mean (D.host c v) (fun r => D.top r.2) ≤ D.top v := by
  by_cases n : v.1.names = [] ∨ ∃ p ∈ D.ν, p.1 ∈ v.1.names
  swap
  · exact le_top.trans (if_neg n).ge
  rw [top, if_pos n]
  refine (mean_map ..).le.trans (le_trans (mean_mono _ fun r _ => ?_)
    ((other_bounds (D := D.withBlank (v.1.names = [])) (l := v.1.names) v.1 ok v.2).trans (if_pos rfl).le))
  by_cases e : r.1.2.names = v.1.names
  · refine le_trans ?_ (if_pos e).ge
    rw [top]; dsimp only; rw [e, if_pos n]
  · exact le_top.trans (if_neg e).ge
/-- The ideal game gets the request of the batch. -/
theorem Θ_name {b : Prop} (hb : b) {u u' : Under D.J D.h}
    (e : u'.1.2 = { u.1.2 with batches := u.1.2.batches ++ [⟨batchOf D.x, false, false, false⟩] }) :
    (D.withBlank False).Θ k u' ≤ (D.withBlank b).Θ k u := by
  unfold Θ Ψ
  by_cases p : D.Paged k.inner.pages
  swap
  · exact le_top.trans (if_neg p).ge
  refine (if_pos p).le.trans (le_trans (mean_mono _ fun o _ => ?_) (if_pos p).ge)
  by_cases c : (D.withBlank b).Kept o (k.inner.desk, u)
  swap
  · exact le_top.trans (if_neg c).ge
  have nil : u.1.2.batches = [] := c.fine.2.2 hb
  have n : ¬ Going u.1.2 := by simp [Going, nil]
  have n' : ¬ Going u'.1.2 := by simp [Going, e, nil]
  have c' : (D.withBlank False).Kept o (k.inner.desk, u') := ⟨c.table, c.records, c.held, ⟨⟨.inr ⟨false, false, false, by simp [e, nil]⟩,
    fun T hT go => (n' ⟨T, hT, go⟩).elim, by rw [e]; exact c.fine.1.rest⟩, fun _ => by rw [e]; exact c.fine.2.1 n, False.elim⟩, fun _ => n'⟩
  rw [Φ, Φ, if_pos c, if_pos c', value, value]
  simp only [n, n', and_false, if_false, le_refl]
theorem start_le {i x rid} (ν : D.ν = some (x, rid)) (v : Right D.J D.h D.a) :
    mean (D.host (.inr (.start i x)) v) (fun r => D.top r.2) ≤ D.top v := by
  obtain ⟨k, u⟩ := v
  by_cases n : k.names = [] ∨ ∃ p ∈ D.ν, p.1 ∈ k.names
  swap
  · exact le_top.trans (if_neg n).ge
  refine mean_le _ fun r hr => ?_
  obtain ⟨y, hy, rfl⟩ := mem_under hr
  clear hr
  simp only [clerk] at hy
  cases hq : D.S.request x (k.names.idxOf x) fun rid => k.number i <$> byName (k.books i) rid with
  | none => rw [hq] at hy; obtain rfl := mem_lawWith_pure.1 hy; exact le_rfl
  | some q =>
    rw [hq] at hy
    obtain ⟨⟨⟨a, k'⟩, u₁⟩, h₁, hy⟩ := mem_lawWith_seq.1 hy
    have both := engine_start (D := D.withBlank (k.names = [])) k (D.S.holder i) x () ⟨rid, ν⟩ u ((a, k'), u₁) h₁
    obtain ⟨le, e⟩ := both
    dsimp only at le e hy
    subst e
    clear h₁
    rcases a with _ | ⟨rid', macs⟩
    · obtain rfl := mem_lawWith_pure.1 hy; exact le_rfl
    have fin {l : List D.S.E.Name} (hl : x ∈ l) {u₂ : Under D.J D.h} (h₂ : ∀ k₀ : D.Keeper, (D.withBlank False).Θ k₀ u₂ ≤
        (D.withBlank (k.names = [])).Θ k₀ u₁) {k₀ : D.Keeper} {u₃ : Under D.J D.h} (s : Same u₂.1.2 u₃.1.2) (e : k₀.names = l)
        (i : k₀.inner = k'.inner ∨ k₀.inner = k.inner) : D.top (k₀, u₃) ≤ D.top (k, u₁) := by
      rw [top, top, if_pos n, if_pos (.inr ⟨_, ν, e ▸ hl⟩), show (k₀.names = []) = False from eq_false (e ▸ List.ne_nil_of_mem hl)]
      refine ((Θ_same (D := D.withBlank False) k₀ s).trans (h₂ k₀)).trans ?_
      rcases i with i | i
      · exact le_of_eq_of_le (by unfold Θ; rw [i]) le
      · exact le_of_eq (by unfold Θ; rw [i])
    dsimp only at hy
    split_ifs at hy with m
    · rw [pure_bind] at hy
      obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
      have h₂ (k₀ : D.Keeper) : (D.withBlank False).Θ k₀ u₁ ≤ (D.withBlank (k.names = [])).Θ k₀ u₁ := by
        rw [show (k.names = []) = False from eq_false (List.ne_nil_of_mem m)]
      have s := ask_same (by exact trivial) _ z hz
      split at hy <;> obtain rfl := mem_lawWith_pure.1 hy
      exacts [fin m h₂ s rfl (.inl rfl), fin m h₂ s rfl (.inr rfl)]
    · have nil : k.names = [] := n.resolve_right fun ⟨p, hp, c⟩ => m (by cases ν.symm.trans hp; exact c)
      obtain rfl : q = batchOf D.x := by
        rw [nil] at hq
        exact Option.some.inj (hq.symm.trans (D.asks _ ν _))
      obtain ⟨z₀, h₀, hy⟩ := mem_lawWith_seq.1 hy
      obtain ⟨z₁, h₁, rfl⟩ := mem_lawWith_map.1 h₀
      obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
      have h₂ (k₀ : D.Keeper) := Θ_name k₀ nil (ask_name _ _ z₁ h₁)
      have s := ask_same (by exact trivial) _ z hz
      split at hy <;> obtain rfl := mem_lawWith_pure.1 hy
      exacts [fin (by simp) h₂ s rfl (.inl rfl), fin (by simp) h₂ s rfl (.inr rfl)]

/-! ## The first and the last state -/

theorem worth_Φ (o) (v : Right D.J D.h D.a) : worth D.na D.V D.V₀ v ≤ D.Φ o (v.1.inner.desk, v.2) := by
  by_cases c : D.Kept o (v.1.inner.desk, v.2)
  swap
  · exact le_top.trans (if_neg c).ge
  refine iSup_le fun rid => iSup₂_le fun B hB => iSup₂_le fun y hy => iSup₂_le fun sp go => ?_
  obtain ⟨B', hB', e⟩ := c.held rid y hy
  cases hB'.symm.trans hB
  have n : ¬ ∀ r, v.1.inner.desk.state.2 r = none := fun n => by cases (n rid).symm.trans hy
  rw [e.resolve_left sp]
  exact ((if_pos c).trans ((if_neg n).trans (if_pos ⟨⟨rid, B, hB, sp⟩, go⟩))).ge
theorem worth_le (v : Right D.J D.h D.a) : worth D.na D.V D.V₀ v ≤ D.top v := by
  unfold top Θ Ψ
  split_ifs
  any_goals exact le_top
  exact (mean_const ..).ge.trans (mean_mono _ fun o _ => worth_Φ (D := D.withBlank (v.1.names = [])) o v)
theorem drawn_of {v : Right D.J D.h D.a} (h : D.top v ≠ ⊤) : Drawn D.J D.h D.H D.C D.cap D.s D.x v.2.1.2 := by
  unfold top Θ Ψ at h
  split_ifs at h
  any_goals exact (h rfl).elim
  exact let ⟨_, k⟩ := exists_kept h; k.fine.1
theorem top_start (ν : D.ν = none) : D.top (Right.start D.J D.h D.a) ≤
    mean (Batch.openings D.S.D.batch D.x.y.r) fun o => if ∀ i < D.na, D.gives o .low i then D.V₁ else D.V₀ := by
  rw [top, if_pos (.inl rfl), Θ, Ψ, if_pos (by exact fun _ _ => nofun), opened, show (D.withBlank _).ν = none from ν]
  refine mean_mono _ fun o _ => ?_
  rw [Φ, if_pos ⟨by simp [ν], fun _ _ => nofun, fun _ _ => nofun, ⟨⟨.inl rfl, fun _ => nofun, rfl, rfl, rfl, rfl⟩, fun _ => rfl,
    fun _ => rfl⟩, fun _ ⟨_, h, _⟩ => nomatch h⟩, value, if_pos (by exact fun _ => rfl)]
variable (D) in
/-- The data once the input and the name of the batch are known. -/
@[reducible] def named (salts : D.S.E.H → D.S.E.Dg) (rid : D.S.E.Dg) : Data :=
  { D with
    ν := some (D.x.name salts, rid)
    parse := fun p hp => by
      cases hp
      obtain ⟨z, e, -, g, -⟩ := D.fits.parse salts
      exact ⟨z, e, (D.S.π.ok _ _ g).2.symm⟩
    asks := fun p hp number => by
      cases hp
      obtain ⟨z, e, -, g, on'⟩ := D.fits.parse salts
      have keep : ∀ l : List ℕ, (l.map fun i => (((0, i), (0, i)) : Name × Name)).mapM (fun p => do
          pure (← (if p.1.1 = 0 then some (0, p.1.2) else (·, p.1.2) <$> number (D.x.y.source p.1.1) : Option Name),
            ← (if p.2.1 = 0 then some (0, p.2.2) else (·, p.2.2) <$> number (D.x.y.source p.2.1) : Option Name))) =
          some (l.map fun i => ((0, i), (0, i))) := fun l => by induction l <;> simp_all
      simp only [request, Setup.order, e, Option.bind_some, g, Option.bind_eq_bind, D.fits.attempts.1, batchOf, on'] at keep ⊢
      rw [keep]; rfl }
theorem top_named (ν : D.ν = none) (salts rid) (v : Right D.J D.h D.a)
    (t : v.1.inner.desk.table (.name (D.x.name salts)) = some rid) : (D.named salts rid).top v ≤ D.top v := by
  by_cases h : D.top v = ⊤
  · exact le_top.trans h.ge
  have no (r) : ¬ D.Is r := by simp [Is, ν]
  unfold top Θ Ψ at h ⊢
  split_ifs at h with n p
  any_goals exact (h rfl).elim
  have nil : v.1.names = [] := n.resolve_right (by simp [ν])
  have blank (r) : v.1.inner.pages r = none := Option.eq_none_iff_forall_ne_some.2 fun y e => no r (p r y e).1
  rw [if_pos (.inl nil), if_pos n, if_pos p, if_pos (by exact fun r y e => by cases (blank r).symm.trans e), opened, opened,
    show (D.withBlank _).ν = none from ν]
  simp only [Option.bind_some, blank]
  refine mean_mono _ fun o _ => ?_
  unfold Φ
  split_ifs with c c'
  · exact le_rfl
  · exact le_top
  · rename_i c'
    exact (c ⟨fun p hp => by cases hp; exact t, fun r B e => (no r (c'.records r B e).1).elim, c'.held, c'.fine, c'.idle⟩).elim
  · exact le_rfl

theorem prepare_le (ν : D.ν = none) {F : Right D.J D.h D.a → ℝ≥0∞} (hF : ∀ salts rid v, F v ≤ (D.named salts rid).top v) :
    mean (lawWith D.host D.x.prepare (Right.start D.J D.h D.a)) (fun r => F r.2) ≤ D.top (Right.start D.J D.h D.a) := by
  have other {D : Data} {α : Type} {p : D.S.Caller α} (hp : Only Other p) : Bounds D.host D.top p fun _ => D.top := fun v =>
    hp.potential (Inv := fun _ => True) (Ψ := D.top) (fun _ _ _ _ _ _ => trivial) (fun _ v ok _ => other_le ok v) trivial
  have key (salts) (f : (D.G.H → D.S.Answer) → D.G.H → D.S.E.Mac) : Bounds D.host D.top
      (call (R := D.S.Answers) (.inl (.inl (.name (D.x.name salts)))) >>= fun rid : D.S.E.Dg =>
        toAll (D.S.preparers D.x.y) (.start · (D.x.name salts)) >>= fun b =>
        toAll (D.S.preparers D.x.y) (fun v => .join v 0 (f b v)) >>= D.x.rounds (program D.x.y).last 0 rid) fun _ => F := ?_
  · exact Bounds.bind (B' := fun _ => F) (other (.call (by exact trivial))) (fun _ => (other (.toAll fun _ _ => by exact trivial)).bind
      fun _ => (other (.toAll fun _ _ => by exact trivial)).bind fun _ => key _ _) _
  refine Bounds.bind (B := fun rid => (D.named salts rid).top) (fun v => ?_) fun rid =>
    Bounds.bind (B := fun _ => (D.named salts rid).top) (fun v => ?_) fun _ =>
    (other (D := D.named salts rid) (.toAll fun _ _ => by exact trivial)).bind fun _ v => ?_
  · refine le_trans (mean_mono _ fun r hr => top_named ν _ _ _ ?_) (other (.call (by exact trivial)) v)
    rw [lawWith_call] at hr
    obtain ⟨y, hy, rfl⟩ := mem_under hr
    exact engine_hash (D := D) v.1 (.name (D.x.name salts)) v.2 y hy
  · exact Only.potential (ok := fun c => ∃ i, c = .inr (.start i (D.x.name salts))) (Inv := fun _ => True) (Ψ := (D.named salts rid).top)
      (.toAll fun j _ => ⟨j, rfl⟩) (fun _ _ _ _ _ _ => trivial)
      (fun _ v ⟨_, e⟩ _ => by subst e; exact start_le (D := D.named salts rid) rfl v) trivial
  · refine le_trans (mean_mono _ fun r _ => hF _ rid r.2) (other (D := D.named salts rid) ((only_rounds D.x ..).mono fun c l => ?_) v)
    rcases c with (_ | _) | c
    exacts [trivial, l, by cases c <;> first | exact l.elim | trivial]
end Data
end Page

open Page Page.Data Common in
theorem pageLaw : PageLaw := fun Γ G J h H E C cap a s hid k' set x k na fits => by
  replace fits : x.Lays ∅ k := { fits with honest := Finset.disjoint_empty_right _ }
  refine ⟨fun r hr => not_not.1 ?_, fun V V₀ V₁ go => ?_⟩
  · let D : Data := ⟨Γ, G, J, h, H, E, C, cap, a, s, hid, x, k, na, k', 0, 0, 0, none, True, set, fits,
      fun _ _ _ => (mean_const ..).le, nofun, nofun⟩
    refine (mean_ind_eq_zero _ fun r : _ × Right J h a => ¬ Drawn J h H C cap s x r.2.2.1.2).1 (le_antisymm ?_ zero_le) r hr
    refine (prepare_le (D := D) rfl (F := fun v => ind (¬ Drawn J h H C cap s x v.2.1.2)) fun salts rid v => ?_).trans
      ((top_start rfl).trans (mean_le _ fun _ _ => by split <;> rfl))
    by_cases c : (D.named salts rid).top v = ⊤
    · exact le_top.trans c.ge
    · exact (ind_neg (not_not.2 (drawn_of c))).le.trans zero_le
  · let D : Data := ⟨Γ, G, J, h, H, E, C, cap, a, s, hid, x, k, na, k', V, V₀, V₁, none, True, set, fits, go, nofun, nofun⟩
    exact (prepare_le (D := D) rfl fun salts rid v => worth_le (D := D.named salts rid) v).trans (top_start rfl)
end ExactSeeds.SlotBatch.Joined.Proof
