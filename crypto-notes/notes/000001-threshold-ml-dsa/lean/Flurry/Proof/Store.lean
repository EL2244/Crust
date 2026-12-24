import Flurry.Proof.StoreHooks
import Common.MLDSA
import Common.Oracle
import Common.Basic
import Common.Dist
import Common.Prog
/-! # The step Stores -/
noncomputable section
open Common
namespace Flurry.Store
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α : Type} (g : Oracle G) (A : Mat) {m m₂ : Mem G} {J : Mem G → Prop}
theorem still_of (I : m.Inv) (o : m₂.opened = m.opened) (r : m₂.revealed = m.revealed) (a : m₂.answered = m.answered)
    (tok : ∀ τ b ct, m₂.tokens τ = some b → b.bound = some ct → m.tokens τ = some b)
    (keys : ∀ κ k, m.keys κ = some k → ∀ k', m₂.keys κ = some k' → k.i = k'.i) : Still m m₂ :=
  ⟨o, r, a, fun τ b ct k h1 h2 h3 => have h := tok τ b ct h1 h2
    ⟨h, (I.tokens τ b h).2.imp fun k₀ h4 => ⟨h4.1, keys _ k₀ h4.1 k h3⟩⟩⟩
theorem same_keys (κ k) (h : m.keys κ = some k) (k') (h' : m.keys κ = some k') : k.i = k'.i := by cases h.symm.trans h'; rfl
theorem new_key {κ} {k₁ : Key G} (h₁ : ∀ k₀, m.keys κ = some k₀ → k₀.i = k₁.i) (κ' k) (h : m.keys κ' = some k) (k')
    (h' : update m.keys κ (some k₁) κ' = some k') : k.i = k'.i := by
  by_cases e : κ' = κ
  · subst e; rw [update_self] at h'; cases h'; exact h₁ k h
  · rw [update_of_ne e] at h'; exact same_keys _ k h k' h'
theorem Rel.still {s t} (h : Rel g A m s t) (st : Still m m₂) : Rel g A m₂ s t :=
  let ⟨W, Y, h⟩ := h; ⟨W, Y, h.same ▸ h.calm st (.refl s)⟩
/-- A part that both games run alike keeps the relation. -/
theorem tame_hook (I : m.Inv) {p p' : MidAct G α} (h : Tame g p p') {e : α → Mem G} (he : ∀ a, Still m (e a)) :
    Hook g g J (Rel g A) Bad (Rel g A m) p p' m e := by
  rintro s t ⟨W, Y, hm⟩ F F' - hF
  refine h.out s t s t ⟨.refl s, hm.same.symm⟩ F F' (fun _ _ h => h.elim) ?_
  rintro a s' _ ⟨hc, rfl⟩
  refine hF a _ _ ⟨W, Y, hm.calm ?_ hc⟩
  cases a; exacts [still_of I rfl rfl rfl (fun _ _ _ h _ => h) same_keys, he _]
abbrev SawH (x : GIn G) (v : x.Ans) (s : Mid G) : Prop :=
  v ∈ (Common.fixed g ((left A).g x s)).support ∧ ∀ d ∈ mark x v, (.inl x, d) ∈ s.log
abbrev SawF (y : Bytes) (o : Out) (s : Mid G) : Prop :=
  o ∈ (Common.fixed g ((left A).h y s)).support ∧ (.inr y, head o) ∈ s.log
theorem sees : Sees g (left A) (SawH g A) (SawF g A) :=
  sees_log (fun s : Mid G => s.log) (fun _ _ _ => rfl) (fun x _ _ _ => by cases x <;> rfl) fun _ _ _ _ => rfl
theorem read_pad {st sd d p} {s : Mid G} (h : (d, p) ∈ (Common.fixed g ((left A).g (.commit st sd) s)).support) :
    p = (s.cells (st, sd)).elim (gP g st d) (·.2) := by
  change (d, p) ∈ (Common.fixed g (readG (.commit st sd) s.toKept)).support at h
  rw [readG] at h
  cases e : s.cells (st, sd) with
  | some v => rw [e] at h; cases (PMF.mem_support_pure_iff _ _).1 h; rfl
  | none => rw [e] at h; cases (PMF.mem_support_pure_iff _ _).1 h; rfl
theorem hooks (few : #G.C < G.T ∧ G.T ≤ G.N ∧ G.N < q) (peak : 0 < G.P) (rho : Rho) (I : m.Inv) :
    Hooks g g (left A) (right A) rho A (SawH g A) (SawF g A) J (Rel g A) Bad m := by
  have plain {m₂ : Mem G} (o : m₂.opened = m.opened) (r : m₂.revealed = m.revealed) (a : m₂.answered = m.answered)
      (t : m₂.tokens = m.tokens) (k : m₂.keys = m.keys) : Still m m₂ :=
    still_of I o r a (fun _ _ _ h _ => t ▸ h) (k ▸ same_keys)
  have key {m₂ : Mem G} {κ k k₁} (hk : m.keys κ = some k) (o : m₂.opened = m.opened)
      (r : m₂.revealed = m.revealed) (a : m₂.answered = m.answered) (t : m₂.tokens = m.tokens)
      (ks : m₂.keys = update m.keys κ (some k₁)) (e : k.i = k₁.i) : Still m m₂ :=
    still_of I o r a (fun _ _ _ h _ => t ▸ h) (ks ▸ new_key fun k₀ h => (same_keys _ k₀ h k hk).trans e)
  have weak {β} {p p' : MidAct G β} {P : Mid G → Prop} {m0 e} (h : Hook g g J (Rel g A) Bad (Rel g A m) p p' m0 e) :
      Hook g g J (Rel g A) Bad (fun s t => Rel g A m s t ∧ P s) p p' m0 e := fun s t x => h s t x.1
  refine ⟨fun x s t ⟨_, _, h⟩ => by rw [← h.same, h_mix], fun _ _ _ _ => rfl, fun y d s t ⟨W, Y, h⟩ => ⟨W, Y, ?_⟩,
    fun _ _ _ _ h => h.still g A (plain rfl rfl rfl rfl rfl), fun _ _ _ _ _ _ _ _ _ h => h.still g A (plain rfl rfl rfl rfl rfl),
    fun τ _ _ _ _ _ _ _ _ h => h.still g A ?_,
    fun _ _ _ => tame_hook g A I (tame_offer g _ _ _) fun _ => plain rfl rfl rfl rfl rfl,
    fun o e a sum kid ha ok => weak (hook_open g A I ha (mem_sdiff.2 ⟨ok.2.1, (I.offers o a ha).2.1⟩)),
    fun _ _ _ _ _ => tame_hook g A I (.byPair _ _ _ _) fun _ => plain rfl rfl rfl rfl rfl,
    fun _ _ _ _ hk _ _ => tame_hook g A I (.each fun _ => .ite _ (tame_take g _ _ _ _ _) (.pure _)) fun _ => by
      split_ifs; exacts [key hk rfl rfl rfl rfl rfl rfl, plain rfl rfl rfl rfl rfl],
    fun _ _ _ _ _ _ hk _ => weak (tame_hook g A I (tame_keep g _ _ _ _ _ _) fun _ => key hk rfl rfl rfl rfl rfl rfl),
    fun _ _ _ => tame_hook g A I (tame_shut g) fun _ => ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ hk _ _ ok => weak (hook_reveal g A peak I hk rfl ok),
    fun τ sd a ct k pad w out o β ha hc hk => ?_,
    fun _ _ _ _ _ _ _ _ _ _ => weak (tame_hook g A I (tame_enter g _ _ _ _ _ _ _) fun _ => ?_),
    fun _ _ _ _ _ hk _ _ => tame_hook g A I (.byPair _ _ _ _) fun _ => key hk rfl rfl rfl rfl rfl rfl,
    fun _ _ _ _ _ _ hk _ => tame_hook g A I (.each fun _ => .ite _ (tame_take g _ _ _ _ _) (.pure _))
      fun _ => key hk rfl rfl rfl rfl rfl rfl⟩
  · have := h.calm (plain rfl rfl rfl rfl rfl) (calm_note s [(y, d)])
    rw [← h.same]; exact this
  · refine still_of I rfl rfl rfl (fun τ' _ _ h _ => ?_) same_keys
    by_cases e : τ' = τ
    · subst e; cases (update_self _ _ m.tokens).symm.trans h
    · exact (update_of_ne e _ _).symm.trans h
  · refine still_of I rfl rfl rfl (fun τ' _ _ h hb => ?_) same_keys
    by_cases e : τ' = m.next
    · subst e; cases (update_self _ _ m.tokens).symm.trans h; cases hb
    · exact (update_of_ne e _ _).symm.trans h
  · rintro r s t ⟨⟨W, Y, h⟩, pads, hw, h1, h2, -⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hw.1
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h1.1
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h2.1
    have read (j) (hj : j ∈ ct.S) : SawH g A (.commit (k.token j) (sd j)) (ct.L j, pad j) s := by
      have := pads j; rwa [if_pos hj] at this
    obtain ⟨-, k₀, h3, h4⟩ := I.tokens τ a ha
    cases hk.symm.trans h3
    exact hook_answer g A few I ha hc hk _ β _ _ s t ⟨W, Y, h, fun l hl => ⟨sd l, (read l hl).2 _ rfl⟩, fun good d =>
      pads_eq h good (h4 ct hc).1 ((h4 ct hc).1 ▸ has_key I hk) d fun j hj => ⟨(read j hj).2 _ rfl, read_pad g A (read j hj).1⟩⟩
  · exact still_of I rfl rfl rfl (fun _ _ _ h _ => h) (new_key fun k₀ h => absurd (I.keys _ k₀ h).1 (lt_irrefl _))
end Store
/-- The game with Gaussian draws is at most the game that finds the last answer ahead. -/
theorem stores (keeping : Keeping) : Stores := by
  intro G eS fit E 𝒜
  obtain ⟨I, hI⟩ := keeping G fit.few.1 fit.small.2
  refine game_le 𝒜 fun g A rho => worth_rel (I := I) (S := Store.Rel g A) (B := Store.Bad) (Store.sees g A)
    (fun m h => Store.hooks g A fit.few fit.small.2 rho (hI.inv m h)) (hI.keep g _ rho A) (fun x s b r hr => ?_)
    (fun _ y d s b h => b ((Store.grows_note s [(y, d)]).good h)) (fun _ _ _ _ _ b h => b h.1)
    (fun _ _ _ _ _ _ _ ⟨_, _, h⟩ w => ⟨h.same ▸ w.1, w.2⟩) _ _ _ ⟨rfl, hI.start, 0, 0, Store.match_start⟩
  rw [atFixed, step_run, fx_map, PMF.support_map] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  exact fun h => b ((((Store.mono_inner A rho s.1 x).out s.2).fixed g s.2 (.refl _) r' hr').good h)
end Flurry
