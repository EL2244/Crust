import Moulin.Proof.Engine.TossEarly
import MoulinUnaided.Proof.Shared.RunBase
import MoulinUnaided.Proof.Whole.Crs.ChainRuns
import MoulinUnaided.Proof.Whole.Crs.CoinBase
open Common Moulin.Base MoulinUnaided.Engine.Shared
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical Finset
open scoped ENNReal
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {ρ : Moulin.Engine.Rules G} {S : Moulin.Engine.Task G → Moulin.Engine.Crs G} {w w' : Moulin.Engine.World G} {H : Bytes → Out} {U : Moulin.Engine.Upper F}

def Quiet (x : Moulin.Engine.Move F) (w w₁ : Moulin.Engine.World G) : Prop := (∃ l, w₁.tags = l ++ w.tags ∧ ∀ τ ∈ l, ¬ (τ.Leads ∧ τ.echo.Tossed)) ∧
  ∀ c r held off, x = .reply c r held off → ∀ j d e, (seenOf w₁)[c]? = some (j, d, some e) → ¬ (e ≠ .four ∧ (Moulin.Engine.honest d.1.old).head? = some j)
def Toss (x : Moulin.Engine.Move F) (w : Moulin.Engine.World G) (W : Moulin.Engine.Coins G → Moulin.Engine.World G) : Prop := ∃ c r held off j d e s, x = .reply c r held off ∧
  (∀ v, (W v).tags = ⟨j, e, d, s, some v⟩ :: w.tags ∧ (seenOf (W v))[c]? = some (j, d, some e)) ∧ (Moulin.Engine.honest d.1.old).head? = some j ∧
  e.Tossed ∧ ∀ τ ∈ w.tags, τ.party = j → τ.echo = e → τ.dg.rid ≠ d.rid
variable (ρ S) in
structure Result (x : Moulin.Engine.Move F) (w : Moulin.Engine.World G) (W : Moulin.Engine.Coins G → Moulin.Engine.World G) : Prop where
  bare : ∀ v v', (W v).bare = (W v').bare
  move : ∀ v, Engine.Shared.Moves ρ S (real ρ) x w (W v)
  fours : ∀ v, (W v).fours = w.fours
  kind : (∀ v, Quiet x w (W v)) ∨ Toss x w W
theorem Result.level {x : Moulin.Engine.Move F} {W} (h : Result ρ S x w W) (hx : ∀ j t, x ≠ .start j t) (v) : Chain.Level w (W v) := by
  have m := (h.move v).base
  refine Chain.level_of_grows m.grows ?_
  generalize W v = z at m
  cases m with
  | stay => rfl
  | start => exact absurd rfl (hx _ _)
  | @reply _ c a e k r held off g v y' ha hw _ h4 =>
    obtain ⟨b, τ, e', -⟩ := Moulin.Engine.after_spec (real (F := F) ρ) v c (v.heard (real ρ) a e r off) ‹Moulin.Engine.Halt G _›
    rw [e', List.length_set, (Moulin.Engine.fourth_if h4).1]
  | refuse | audit => exact List.length_set
  | four _ _ _ h4 => rw [h4.frame.1]
  | pass => rfl
theorem seen_some {c : ℕ} {j d e} (h : (seenOf w)[c]? = some (j, d, e)) :
    ∃ a : Moulin.Engine.Run G, w.runs[c]? = some a ∧ a.party = j ∧ a.dg = d ∧ a.wait.bind (·.1) = e := by simpa [seenOf] using h
theorem seen_of {c : ℕ} {a : Moulin.Engine.Run G} (h : w.runs[c]? = some a) : (seenOf w)[c]? = some (a.party, a.dg, a.wait.bind (·.1)) := by
  rw [seenOf, List.getElem?_map, h]; rfl
theorem tidy_move {x : Moulin.Engine.Move F} (T : w.Tidy ρ) (h : Engine.Shared.Moves ρ S (real ρ) x w w') : w'.Tidy ρ := T.moves h.base
theorem lot_rid {e d d'} (h : Moulin.Engine.Digest.rid d = Moulin.Engine.Digest.rid (G := G) d') : Moulin.Engine.lot ρ e d = Moulin.Engine.lot ρ e d' := by
  obtain ⟨h1, h2⟩ := Moulin.Engine.Digest.rid_eq_iff.1 h
  simp only [Moulin.Engine.lot, Moulin.Engine.nonced, h1, h2]
theorem quiet_after {w₁ : Moulin.Engine.World G} {c a y old n left p} (ht : w₁.tags = w.tags) (hs : Moulin.Engine.Shaped old n left p) (hn : Moulin.Engine.Next p y)
    (hno : ∀ m k, y = .inr (m, k) → a.Leads → ∀ e ∈ m.echo, ¬ e.Tossed) :
    ∃ l, (w₁.after (real (F := F) ρ) c a y).2.tags = l ++ w.tags ∧ ∀ τ ∈ l, ¬ (τ.Leads ∧ τ.echo.Tossed) := by
  obtain ⟨l, hl, hτ⟩ := Moulin.Engine.Early.tags_after (w := w₁) (μ := real (F := F) ρ) (c := c) (a := a) (y := y)
  refine ⟨l, ht ▸ hl, fun τ h' => ?_⟩
  rcases hτ τ h' with ⟨h1, -⟩ | ⟨m, k, rfl, h1, h2, h3, -⟩
  · exact fun h' => by rw [h1] at h'; rcases h'.2 with h' | h' | h' <;> cases h'
  · exact fun h6 => hno m k rfl (by rw [Moulin.Engine.Run.Leads, ← h2, ← h3]; exact h6.1) _ h1 h6.2
theorem out_other {x : Moulin.Engine.Move F} (T : w.Tidy ρ) (hx : ∀ e d, x ≠ .coin e d)
    (hn : ¬ ∃ c r held off a e k, x = .reply c r held off ∧ w.runs[c]? = some a ∧ a.wait = some (e, k) ∧ w.Admits c a e r)
    (hm : Engine.Shared.Moves ρ S (real ρ) x w w') (hi : ∀ c r held off, x = .reply c r held off → w' = w → ∀ a ∈ w.runs[c]?, a.wait = none) :
    Result ρ S x w fun _ => w' := by
  have drop {c : ℕ} {a : Moulin.Engine.Run G} (ha : w.runs[c]? = some a) : (seenOf (w.drop c a))[c]? = some (a.party, a.dg, none) :=
    seen_of (w := w.drop c a) (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1)
  refine ⟨fun _ _ => rfl, fun _ => hm, fun _ => ?_, .inl fun _ => ?_⟩
  all_goals cases hm
  any_goals first | exact absurd ⟨_, _, _, _, _, _, _, rfl, ‹_›, ‹_›, ‹_›⟩ hn | exact absurd rfl (hx _ _) | rfl | exact Moulin.Engine.Early.fours_after
  · refine ⟨⟨[], rfl, nofun⟩, fun c r held off e j d e' hs => ?_⟩
    obtain ⟨a, ha, -, -, h⟩ := seen_some hs
    rw [hi c r held off e rfl a ha] at h; cases h
  · rename_i h1 _ h2
    refine ⟨quiet_after rfl (Moulin.Engine.shaped_steps (F := F) ρ (S _) _ _ (T.ok _ h1.1) (mem_sdiff.1 h1.2.1).1) h2 fun m k hy _ e he _ => ?_, nofun⟩
    subst hy
    obtain ⟨_, -, hW, -⟩ := (Moulin.Engine.shaped_steps (F := F) ρ (S _) _ _ (T.ok _ h1.1) (mem_sdiff.1 h1.2.1).1).next h2
    exact absurd ((hW.late e he).2 fun h' => absurd (hW.one.1 (h' ▸ he)) nofun) nofun
  · refine ⟨⟨[], rfl, nofun⟩, fun c r held off e j d e' hs => ?_⟩
    cases e
    rw [drop ‹_›] at hs; cases hs
  all_goals exact ⟨⟨[], rfl, nofun⟩, nofun⟩
theorem out_reply (T : w.Tidy ρ) {c a e k r held off g y} (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k)) (hr : w.Admits c a e r)
    (h4 : if e = some .four then w.Fourth a.dg g w else g = 0 ∧ w = w) (hn : Moulin.Engine.Next (k (w.got (real (F := F) ρ) a e r held off g)).run y) :
    Result ρ S (F := F) (.reply c r held off) w fun v => (w.after (real (F := F) ρ) c (w.heard (real (F := F) ρ) a e r off) (Moulin.Engine.recoin v y)).2 := by
  obtain ⟨left, -, hW, -⟩ := T.waits a (List.mem_of_getElem? ha) e k hw
  have hs := hW.steps (w.got (real (F := F) ρ) a e r held off g)
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨fun v v' => (Moulin.Engine.Early.bare_recoin v).trans (Moulin.Engine.Early.bare_recoin v').symm, fun v => .reply ha hw hr h4 (hs.1.next_recoin hn v),
    fun _ => Moulin.Engine.Early.fours_after, ?_⟩
  by_cases hy : ∃ m k', y = .inr (m, k') ∧ a.Leads ∧ ∃ e' ∈ m.echo, e'.Tossed
  · obtain ⟨m, k', rfl, hl, e', he, ht⟩ := hy
    have hk := T.lot_new ha hw hr hn hl he ht
    have ho : a.party ∈ a.dg.1.old := (mem_sdiff.1 (Moulin.Engine.mem_of_head_honest hl)).1
    obtain ⟨-, -, -, -, h5⟩ := hs.next hn
    obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.1 (h5.2 ⟨ho, e', he, ht⟩)
    have hse : a.party ∈ e'.senders a.dg.1 := by
      rcases ht with rfl | rfl | rfl
      exacts [mem_union_left _ ho, ho, ho]
    have he : m.echo = some e' := he
    refine .inr ⟨c, r, held, off, a.party, (a.dg.1, r :: a.dg.2), e', m.dealing, rfl, fun v => ⟨?_, ?_⟩, hl, ht, fun τ hτ e1 e2 e3 => ?_⟩
    · simp only [Moulin.Engine.World.after, Moulin.Engine.recoin, Moulin.Engine.World.heard, he, hv₀, Option.filter_some, hse, decide_true, if_true,
        Option.toList_some, List.map_cons, List.map_nil, Option.map_some, List.singleton_append]
    · refine (seen_of (List.getElem?_set_self lt)).trans ?_
      simp only [Moulin.Engine.World.heard, he, Option.bind_some]
    · refine hk τ hτ ?_ (e2 ▸ ht) (e2 ▸ lot_rid e3)
      rw [Moulin.Engine.Tag.Leads, (Moulin.Engine.Digest.rid_eq_iff.1 e3).1, e1]; exact hl
  · refine .inl fun v => ⟨quiet_after rfl hs (hs.1.next_recoin hn v) fun m k' hm hl e' he ht => hy ?_, fun c' _ _ _ e0 j d e' h1 h2 => hy ?_⟩
    · rcases y with (_ | _) | ⟨m₀, k₀⟩ <;> cases hm
      exact ⟨m₀, _, rfl, hl, e', he, ht⟩
    cases e0
    rcases y with (_ | kept) | ⟨m₀, k₀⟩
    · rw [show (seenOf _)[c]? = _ from seen_of (List.getElem?_set_self lt)] at h1; cases h1
    · simp only [Moulin.Engine.recoin, Moulin.Engine.World.after] at h1
      split at h1 <;> rw [show (seenOf _)[c]? = _ from seen_of (List.getElem?_set_self lt)] at h1 <;> cases h1
    · rw [show (seenOf _)[c]? = _ from seen_of (List.getElem?_set_self lt)] at h1
      obtain ⟨rfl, rfl, h3⟩ : a.party = j ∧ (a.dg.1, r :: a.dg.2) = d ∧ m₀.echo = some e' := by simpa [Moulin.Engine.World.heard] using h1
      obtain ⟨_, -, hW', -⟩ := hs.next hn
      refine ⟨m₀, k₀, rfl, h2.2, e', h3, ?_⟩
      have := (hW'.late e' h3).1
      have := h2.1
      cases e' <;> simp_all [Moulin.Engine.Echo.Tossed]
theorem pair {x : Moulin.Engine.Move F} (T : w'.Tidy ρ) (hb : w.bare = w'.bare) (hx : ∀ e d, x ≠ .coin e d) (A : Moulin.Engine.Alike w w' x) (u : U.σ)
    {g g' : x.Reply → Moulin.Engine.World G → U.σ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ r (W : Moulin.Engine.Coins G → Moulin.Engine.World G) t w₁, Result ρ S x w' W → w₁.bare = (W (0, 0, 1)).bare →
      ((∀ c q held off, x ≠ .reply c q held off) → ∀ v, Chain.Did ρ x w' (r, W v)) →
      g r w₁ t ≤ mean (unif (Moulin.Engine.Coins G)) (fun v => g' r (W v) t) + c) :
    mean (Moulin.Engine.lawU H U (answer ρ S (real ρ) x w) u) (fun r => g r.1.1 r.1.2 r.2) ≤
      mean (Moulin.Engine.lawU H U (answer ρ S (real ρ) x w') u) (fun r => g' r.1.1 r.1.2 r.2) + c := by
  let top (r : x.Reply) (b : Moulin.Engine.World G) (t : U.σ) : ℝ≥0∞ := ⨆ w₁ : {w₁ : Moulin.Engine.World G // w₁.bare = b}, g r w₁ t
  have late (w : Moulin.Engine.World G) : answer ρ S (real ρ) x w = Moulin.Engine.answer ρ (strOf S x) (Moulin.Engine.real ρ (strOf S x)) x w :=
    answer_late ρ S _ fun p => let ⟨e, d, q, _⟩ := p.coin; hx e d q
  have cl (w : Moulin.Engine.World G) : mean (Moulin.Engine.lawU H U (answer ρ S (real ρ) x w) u) (fun r => top r.1.1 r.1.2.bare r.2) =
      mean (Moulin.Engine.lawU H U (Moulin.Engine.clean ρ (strOf S x) x w) u) fun r => top r.1.1 r.1.2 r.2 := by
    rw [late, Moulin.Engine.clean, Moulin.Engine.lawU_map, Moulin.Base.mean_map]
  refine (Moulin.Base.mean_mono _ fun r _ => le_iSup (fun w₁ : {w₁ : Moulin.Engine.World G // w₁.bare = r.1.2.bare} => g r.1.1 w₁ r.2) ⟨r.1.2, rfl⟩).trans ?_
  refine ((cl w).trans ((congrArg (fun p => mean (Moulin.Engine.lawU H U p u) _) (Moulin.Engine.clean_congr hb A)).trans (cl w').symm)).trans_le ?_
  clear cl
  have up {r} {W : Moulin.Engine.Coins G → Moulin.Engine.World G} {t} (o : Result ρ S x w' W)
      (d : (∀ c q held off, x ≠ .reply c q held off) → ∀ v, Chain.Did ρ x w' (r, W v)) : top r (W (0, 0, 1)).bare t ≤ mean (unif (Moulin.Engine.Coins G)) (fun v => g' r (W v) t) + c :=
    iSup_le fun w₁ => h r W t w₁ o w₁.2 d
  by_cases hn : ∃ c r held off a e k, x = .reply c r held off ∧ w'.runs[c]? = some a ∧ a.wait = some (e, k) ∧ w'.Admits c a e r
  · obtain ⟨n, r, held, off, a, e, k, rfl, ha, hw, hr⟩ := hn
    obtain ⟨g₀, h4, h5⟩ : ∃ g, (if e = some .four then w'.Fourth a.dg g w' else g = 0 ∧ w' = w') ∧
        w'.fourFor (real (F := F) ρ) e a.dg = pure (g, w') := by
      by_cases he : e = some .four
      · obtain ⟨g, -, hg⟩ := (A a (by rw [Moulin.Engine.World.runs_eq hb]; exact ha) e k hw ((Moulin.Engine.World.admits_congr hb).2 hr)).1 he
        exact ⟨g, by rw [if_pos he]; exact .inl ⟨hg, rfl⟩, by rw [Moulin.Engine.World.fourFor, if_pos he, Moulin.Engine.World.four, hg]⟩
      · exact ⟨0, by rw [if_neg he]; exact ⟨rfl, rfl⟩, by rw [Moulin.Engine.World.fourFor, if_neg he]⟩
    obtain ⟨left, -, hW, -⟩ := T.waits a (List.mem_of_getElem? ha) e k hw
    rw [answer_reply ρ S _ r held off ha hw, if_pos hr, h5, pure_bind, Moulin.Engine.settle_eq, Moulin.Engine.lawU_map, Moulin.Base.mean_map, Moulin.Base.mean_map,
      (hW.steps _).1.mean_recoin H U _ u fun y => g' _ _ y.2, ← Moulin.Base.mean_const (Moulin.Engine.lawU H U _ u) c, ← Moulin.Base.mean_add]
    refine Moulin.Base.mean_mono _ fun y hy => ?_
    have := up (r := (w'.after (real (F := F) ρ) n (w'.heard (real (F := F) ρ) a e r off) y.1).1) (t := y.2)
      (out_reply (S := S) T ha hw hr h4 (Moulin.Engine.next_of_leaf (Moulin.Engine.leaf_of_lawU H U hy))) fun q => absurd rfl (q _ _ _ _)
    simpa only [Moulin.Engine.Early.seen_recoin, Moulin.Engine.Early.bare_recoin] using this
  · rw [← Moulin.Base.mean_const (Moulin.Engine.lawU H U _ u) c, ← Moulin.Base.mean_add]
    refine Moulin.Base.mean_mono _ fun r hr => (up (out_other T hx hn (moves_of_law hr) fun n q held off e e' a ha => ?_)
      fun _ _ => ⟨S, H, U, u, r.2, hr⟩).trans_eq (by rw [Moulin.Base.mean_const])
    subst e
    by_contra hw
    obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
    rw [answer_reply ρ S _ q held off ha hw, if_neg fun z => hn ⟨_, _, _, _, _, _, _, rfl, ha, hw, z⟩, Moulin.Engine.lawU_pure,
      PMF.mem_support_pure_iff] at hr
    have := congrArg (fun w => w.runs[n]?) (e'.symm.trans (congrArg (·.1.2) hr))
    simp only [Moulin.Engine.World.drop, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, show w'.runs[n]? = some a from ha] at this
    rw [Option.some.inj this] at hw; cases hw
end MoulinUnaided.Whole.CrsLayer.Land
