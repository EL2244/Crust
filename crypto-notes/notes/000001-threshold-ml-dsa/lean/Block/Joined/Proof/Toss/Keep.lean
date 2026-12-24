import Block.Joined.Proof.Toss.Defs
/-! # The moves of the network game keep what the runs of blocks hold of toss 1 -/
open Common
noncomputable section
namespace MoulinBlock.Engine.Toss
open Classical Finset
variable {G : Setup} {F : Face G} {α β : Type} {φ : Signs → β} {ρ : Rules G} {s : Crs G} {μ : Mode F} {w w' : World G}
  {L L' : List (ℕ × β)} {c : ℕ} {a b : Run G}

theorem ends_mono {P P' : α → Prop} (h : ∀ x, P x → P' x) {p : PartyProg G (Option α)} (hp : Hiding.Ends P p) :
    Hiding.Ends P' p := by
  induction p with
  | ret o => exact fun x hx => h x (hp x hx)
  | coin n k ih => exact fun i => ih i (hp i)
  | ask x k ih => exact fun r => ih r (hp r)
theorem ends_next {P : α → Prop} {p : PartyProg G (Option α)} {y} (hn : Next p y) (hp : Hiding.Ends P p) :
    (∀ x, y = .inl (some x) → P x) ∧ ∀ m k, y = .inr (m, k) → ∀ got, Hiding.Ends P (k got) := by
  induction hn with
  | ret o => exact ⟨fun x e => hp x (Sum.inl.inj e), fun _ _ e => nomatch e⟩
  | coin i _ ih => exact ih (hp i)
  | draw z _ ih => exact ih (hp z)
  | fly m k => exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact hp⟩
theorem First.next {p : PartyProg G (Option (Kept G))} {y} (hp : First p) (hn : Next p y) :
    y = .inl none ∨ ∃ m k, y = .inr (m, k) ∧ m.echo = none ∧ ∀ got, Second (k got) := by
  induction hp with
  | stop => cases hn; exact .inl rfl
  | coin _ ih => cases hn with | coin i hn => exact ih i hn
  | draw _ ih => cases hn with | draw z hn => exact ih z hn
  | send hm hk => cases hn; exact .inr ⟨_, _, rfl, hm, hk⟩
theorem after_run (μ : Mode F) (w : World G) (c : ℕ) (a : Run G) (y) : ∃ (b : Run G) (τ : List (Tag G)),
    (w.after μ c a y).2 = { w with runs := w.runs.set c b, tags := τ ++ w.tags } ∧ b.party = a.party ∧ b.dg = a.dg ∧
    (∀ t ∈ τ, t.party = b.party ∧ t.dg = b.dg) ∧ (∀ κ ∈ b.kept, κ ∈ a.kept ∨ y = .inl (some κ)) ∧
    ∀ e k, b.wait = some (e, k) → ∃ m, y = .inr (m, k) ∧ e = m.echo := by
  obtain (_ | kept) | ⟨m, k⟩ := y
  · exact ⟨_, [], rfl, rfl, rfl, by simp, fun _ h => .inl h, fun _ _ h => nomatch h⟩
  · by_cases h : μ.stops a kept
    · exact ⟨{ a with wait := none }, [], by simp only [World.after, if_pos h], rfl, rfl, by simp, fun _ h => .inl h,
        fun _ _ h => nomatch h⟩
    · exact ⟨{ a with wait := none, kept := kept }, [⟨a.party, .final, a.dg, 0, none⟩], by simp only [World.after, if_neg h],
        rfl, rfl, by simp, fun _ h => .inr (by cases h; rfl), fun _ _ h => nomatch h⟩
  · refine ⟨_, _, rfl, rfl, rfl, fun t ht => ?_, fun _ h => .inl h, fun _ _ h => by cases h; exact ⟨m, rfl, rfl⟩⟩
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ht; exact ⟨rfl, rfl⟩
theorem Block.old (h : Block a) : a.party ∈ a.dg.1.old := (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? h.2))).1
theorem Block.coin (h : Block a) (w : World G) : w.coin .one a.dg =
    ((w.tags.find? fun τ => τ.party = a.party ∧ τ.echo = .one ∧ τ.dg = a.dg).bind (·.coin)).getD (0, 0, 1, 0) := by
  rw [World.coin, h.2, Option.bind_some, World.tag_old h.old]
theorem Block.congr (h : Block b) (hp : b.party = a.party) (ht : b.dg.1 = a.dg.1) : Block a := by
  unfold Block Run.Leads at *; rwa [← hp, ← ht]

theorem Inv.empty : Inv φ ρ (.empty : World G) [] :=
  ⟨sane_empty, fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ h => nomatch h⟩
theorem Inv.fresh (h : Inv φ ρ w L) (ha : w.runs[c]? = some a) (h0 : a.dg.2 = []) : L.lookup c = none := by
  refine List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2 fun e => ?_
  obtain ⟨b, hb, hn⟩ := h.keys p hp
  rw [← e, ha] at hb
  exact hn (Option.some.inj hb ▸ h0)
theorem Inv.frame (h : Inv φ ρ w L) (hs : w'.Sane ρ) (hr : w'.runs = w.runs) (ht : w'.tags = w.tags) : Inv φ ρ w' L := by
  refine ⟨hs, hr ▸ h.keys, hr ▸ h.zero, fun c a ha hb hn => ?_⟩
  rw [hb.coin, ht, ← hb.coin]; exact h.late c a (hr ▸ ha) hb hn
theorem Inv.set {τ : List (Tag G)} (h : Inv φ ρ w L) (ha : w.runs[c]? = some a)
    (hs : World.Sane ρ { w with runs := w.runs.set c b, tags := τ ++ w.tags }) (hd : a.dg.2 ≠ [] → b.dg.2 ≠ [])
    (hτ : ∀ t ∈ τ, t.party = b.party ∧ t.dg = b.dg) (hL : ∀ i v, L.lookup i = some v → L'.lookup i = some v)
    (hK : ∀ p ∈ L', p ∈ L ∨ p.1 = c ∧ b.dg.2 ≠ [])
    (h0 : Block b → b.dg.2 = [] → b.kept = none ∧ ∀ e k, b.wait = some (e, k) → e = none ∧ ∀ got, Second (k got).run)
    (h1 : Block b → b.dg.2 ≠ [] → (∀ κ ∈ b.kept, L'.lookup c = some (φ κ.signs)) ∧ ∀ e k, b.wait = some (e, k) →
      (∀ got, Hiding.Ends (fun κ => L'.lookup c = some (φ κ.signs)) (k got).run) ∨ e = some .one ∧ ∀ got : Got G,
        got.coin = World.coin { w with runs := w.runs.set c b, tags := τ ++ w.tags } .one b.dg →
          Hiding.Ends (fun κ => L'.lookup c = some (φ κ.signs)) (k got).run) :
    Inv φ ρ { w with runs := w.runs.set c b, tags := τ ++ w.tags } L' := by
  have hb : (w.runs.set c b)[c]? = some b := List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨hs, fun p hp => ?_, fun i d hi => ?_, fun i d hi hB hn => ?_⟩
  · obtain hp | ⟨e, hn⟩ := hK p hp
    · obtain ⟨d, hi, hn⟩ := h.keys p hp
      by_cases e : c = p.1
      · rw [← e, ha] at hi
        exact ⟨b, e ▸ hb, hd (Option.some.inj hi ▸ hn)⟩
      · exact ⟨d, (List.getElem?_set_ne e).trans hi, hn⟩
    · exact ⟨b, e ▸ hb, hn⟩
  · by_cases e : c = i
    · subst e; obtain rfl := Option.some.inj (hb.symm.trans hi); exact h0
    · exact h.zero i d ((List.getElem?_set_ne e).symm.trans hi)
  · by_cases e : c = i
    · subst e; obtain rfl := Option.some.inj (hb.symm.trans hi); exact h1 hB hn
    obtain ⟨hk, hw⟩ := h.late i d ((List.getElem?_set_ne e).symm.trans hi) hB hn
    refine ⟨fun κ hκ => hL _ _ (hk κ hκ), fun e' k he => (hw e' k he).imp (fun h got => ends_mono (fun _ => hL _ _) (h got))
      fun h => ⟨h.1, fun got hg => ends_mono (fun _ => hL _ _) (h.2 got (hg.trans ?_))⟩⟩
    have none : τ.find? (fun t => t.party = d.party ∧ t.echo = .one ∧ t.dg = d.dg) = none :=
      List.find?_eq_none.2 fun t ht h => by
        obtain ⟨h2, -, h3⟩ := of_decide_eq_true h
        have r := List.getLast?_eq_some_getLast hn
        exact e (hs.unique hb hi ((hτ t ht).1.symm.trans h2) (by rw [← (hτ t ht).2, h3]; exact r) r)
    rw [hB.coin, hB.coin, List.find?_append, none, Option.none_or]
theorem Inv.drop (h : Inv φ ρ w L) (ha : w.runs[c]? = some a) : Inv φ ρ (w.drop c a) L :=
  h.set (τ := []) (b := { a with wait := none }) ha (h.sane.drop ha) id (fun _ h => nomatch h) (fun _ _ => id) (fun _ => .inl)
    (fun hB h0 => ⟨(h.zero c a ha hB h0).1, fun _ _ h => nomatch h⟩)
    fun hB hn => ⟨(h.late c a ha hB hn).1, fun _ _ h => nomatch h⟩
theorem Inv.dropped (h : Inv φ ρ w L) (ha : w.runs[c]? = some a) (_ : Block a) (_ : a.dg.2 = []) :
    Inv φ ρ (w.drop c a) L := h.drop ha
theorem Inv.push {j t} (h : Inv φ ρ w L) (hs : w.Starts ρ j t) (x) : Inv φ ρ (w.push (.fresh j t x)) L := by
  have old {i : ℕ} {d : Run G} (hi : (w.runs ++ [Run.fresh j t x])[i]? = some d) : w.runs[i]? = some d ∨ d = .fresh j t x := by
    by_cases e : i < w.runs.length
    · exact .inl ((List.getElem?_append_left e).symm.trans hi)
    · exact .inr (List.mem_singleton.1 (List.mem_of_getElem? ((List.getElem?_append_right (not_lt.1 e)).symm.trans hi)))
  refine ⟨h.sane.push hs x, fun p hp => ?_, fun i d hi hB h0 => ?_, fun i d hi hB hn => ?_⟩
  · obtain ⟨d, hi, hn⟩ := h.keys p hp
    exact ⟨d, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1).trans hi, hn⟩
  · obtain hi | rfl := old hi
    exacts [h.zero i d hi hB h0, ⟨rfl, fun _ _ h => nomatch h⟩]
  · obtain hi | rfl := old hi
    exacts [h.late i d hi hB hn, absurd rfl hn]

theorem Inv.moves (hp : ∀ (D : Scene G) j x, First (D.party j x).run) (hμ : ∀ c, μ.code c = fun D => D.party) {x : Move F}
    (h : Inv φ ρ w L) (hm : Moves ρ s μ x w w')
    (hx : ∀ c r held off a, x = .reply c r held off → w.runs[c]? = some a → Block a → a.dg.2 ≠ []) : Inv φ ρ w' L := by
  have hS := h.sane.moves hm
  cases hm with
  | stay => exact h
  | @start _ j t x y hs _ hn =>
    obtain ⟨b, τ, e, h1, h2, h3, h4, h5⟩ := after_run μ (w.push (.fresh j t x)) w.runs.length (.fresh j t x) y
    rw [e] at hS ⊢
    refine (h.push hs x).set (a := .fresh j t x) (by simp [World.push]) hS (fun h => absurd rfl h) h3 (fun _ _ => id)
      (fun _ => .inl) (fun hB _ => ?_) fun _ hn => absurd (by rw [h2]; rfl) hn
    have hl : (honest t.old).head? = some j := (hB.congr h1 (by rw [h2])).2
    rw [Mode.steps, if_pos hl, hμ] at hn
    obtain rfl | ⟨m, k, rfl, hm, hk⟩ := (hp _ j x).next hn
    · refine ⟨Option.eq_none_iff_forall_ne_some.2 fun κ hκ => ?_, fun e k he => ?_⟩
      · obtain h | h := h4 κ hκ <;> cases h
      · obtain ⟨_, h, -⟩ := h5 e k he; cases h
    · refine ⟨Option.eq_none_iff_forall_ne_some.2 fun κ hκ => ?_, fun e k' he => ?_⟩
      · obtain h | h := h4 κ hκ <;> cases h
      · obtain ⟨_, h, rfl⟩ := h5 e k' he; cases h; exact ⟨hm, hk⟩
  | @reply _ c a e k r held off g v y ha hw hA h4 hn =>
    obtain ⟨e1, e2, -⟩ := fourth_if h4
    have hv : Inv φ ρ v L := h.frame (by
      split_ifs at h4
      exacts [h.sane.fourth h4, h4.2 ▸ h.sane]) e1 e2
    rw [← e1] at ha
    obtain ⟨b, τ, e', h1, h2, h3, h4, h5⟩ := after_run μ v c (v.heard μ a e r off) y
    have hne : b.dg.2 ≠ [] := by rw [h2]; exact List.cons_ne_nil _ _
    rw [e'] at hS ⊢
    refine hv.set ha hS (fun _ => hne) h3 (fun _ _ => id) (fun _ => .inl) (fun _ h => absurd h hne) fun hB _ => ?_
    have hB' : Block a := hB.congr h1 (by rw [h2]; rfl)
    obtain ⟨hk, hw'⟩ := hv.late c a ha hB' (hx c r held off a rfl (e1 ▸ ha) hB')
    have hE := ends_next hn ((hw' e k hw).elim (fun h => h _) fun h => h.2 _ (by rw [h.1]; rfl))
    refine ⟨fun κ hκ => (h4 κ hκ).elim (hk κ) (hE.1 κ), fun e' k' he => ?_⟩
    obtain ⟨m, hy, -⟩ := h5 e' k' he
    exact .inl (hE.2 m k' hy)
  | refuse ha | audit ha => exact h.drop ha
  | four _ _ _ h4 => exact h.frame hS h4.frame.1 h4.frame.2.1
  | pass => exact h.frame hS rfl rfl
section
variable {k : Got G → Steps G (Kept G)} {r : Common G} {off : Dealt} (h : Inv φ ρ w L) (ha : w.runs[c]? = some a) (hB : Block a)
  (h0 : a.dg.2 = []) (hw : a.wait = some (none, k)) (hA : w.Admits c a none r)
include h ha hB h0 hw hA
theorem Inv.stopped : Inv φ ρ (w.after μ c (w.heard μ a none r off) (.inl none)).2 L :=
  h.set (τ := []) (b := { w.heard μ a none r off with wait := none }) ha (h.sane.replied ha hw hA.1 off (.inl none))
    (fun _ => List.cons_ne_nil _ _) (fun _ h => nomatch h) (fun _ _ => id) (fun _ => .inl)
    (fun _ h => absurd h (List.cons_ne_nil _ _))
    fun _ _ => ⟨fun κ hκ => (nomatch (h.zero c a ha hB h0).1.symm.trans hκ), fun _ _ h => nomatch h⟩
theorem Inv.opened {m : Sent G} {k' : Got G → PartyProg G (Option (Kept G))} {v : Coins G} (hm : m.echo = some .one)
    (hk : ∀ got, Hiding.Ends (fun κ => κ.signs = got.coin.1.2) (k' got)) :
    Inv φ ρ (w.after μ c (w.heard μ a none r off) (.inr ({ m with coin := some v }, k'))).2 (L ++ [(c, φ v.1.2)]) := by
  have hS := h.sane.replied (μ := μ) ha hw hA.1 off (.inr ({ m with coin := some v }, k'))
  have look : (L ++ [(c, φ v.1.2)]).lookup c = some (φ v.1.2) := by
    rw [List.lookup_append, h.fresh ha h0, Option.none_or]; simp
  let d := w.heard μ a none r off
  have e : (w.after μ c d (.inr ({ m with coin := some v }, k'))).2 = { w with
      runs := w.runs.set c { d with wait := some (m.echo, k'), first := if d.dg.2 = [] then m.body.ring else d.first }
      tags := [⟨d.party, .one, d.dg, m.dealing, some v⟩] ++ w.tags } := by
    have : d.party ∈ Echo.senders d.dg.1 .one := mem_union_left _ hB.old
    simp only [World.after, hm, Option.filter_some, this, decide_true, if_true, Option.toList_some, List.map_cons, List.map_nil]
  rw [e] at hS ⊢
  refine h.set ha hS (fun _ => List.cons_ne_nil _ _) (fun t ht => by rw [List.mem_singleton.1 ht]; exact ⟨rfl, rfl⟩)
    (fun i x hi => by rw [List.lookup_append, hi, Option.some_or]) (fun p hp => (List.mem_append.1 hp).imp_right fun hp => by
      rw [List.mem_singleton.1 hp]; exact ⟨rfl, List.cons_ne_nil _ _⟩) (fun _ h => absurd h (List.cons_ne_nil _ _))
    fun hb _ => ⟨fun κ hκ => (nomatch (h.zero c a ha hB h0).1.symm.trans hκ), fun e' k'' he => .inr ?_⟩
  cases he
  refine ⟨hm, fun got hg => ends_mono (fun κ hκ => ?_) (hk got)⟩
  rw [hb.coin, List.singleton_append, List.find?_cons_of_pos (by simp)] at hg
  rw [look, hκ, hg]; rfl
end

theorem after_tasks {c₀ : ℕ} {a₀ a' : Run G} {y} (ha : w.runs[c₀]? = some a₀) (hb : b.dg.1 = a₀.dg.1)
    (h : (w.after μ c₀ b y).2.runs[c]? = some a') : ∃ a, w.runs[c]? = some a ∧ a'.dg.1 = a.dg.1 := by
  obtain ⟨d, τ, e, -, h2, -⟩ := after_run μ w c₀ b y
  rw [e] at h
  by_cases e : c₀ = c
  · subst e
    obtain rfl := Option.some.inj ((List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1).symm.trans h)
    exact ⟨a₀, ha, by rw [h2, hb]⟩
  · exact ⟨a', (List.getElem?_set_ne e).symm.trans h, rfl⟩
theorem _root_.MoulinBlock.Engine.Moves.tasks {x : Move F} {a' : Run G} (hm : Moves ρ s μ x w w') (h : w'.runs[c]? = some a') :
    (∃ a, w.runs[c]? = some a ∧ a'.dg.1 = a.dg.1) ∨ ∃ j, x = .start j a'.dg.1 ∧ c = w.runs.length := by
  by_cases hc : c < w.runs.length
  · obtain ⟨d, hd, hl⟩ := hm.grows.runs c _ (List.getElem?_eq_getElem hc)
    obtain rfl := Option.some.inj (hd.symm.trans h)
    exact .inl ⟨_, List.getElem?_eq_getElem hc, hl.task⟩
  · obtain ⟨h1, h2, -⟩ := hm.new (not_lt.1 hc) h
    exact .inr ⟨_, h2, h1⟩
end MoulinBlock.Engine.Toss
