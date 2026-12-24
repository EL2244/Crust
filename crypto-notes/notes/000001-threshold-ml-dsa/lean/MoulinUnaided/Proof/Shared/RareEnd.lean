import MoulinUnaided.Proof.Shared.RareEndOpen
open Common Shared.Gauss MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.CrsLayer.Fourth MoulinUnaided.Whole.CrsLayer.Fourth.Close
noncomputable section
namespace Shared.Circuit
namespace Stock
namespace Moulin
namespace Four
namespace On
namespace Strung
namespace Fourth
namespace Close
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Common.Hop (avg_le_avg)
open Shared.Gauss.Tool.Hyb (avg_const avg_add avg_mono avg_map avg_bind' val_ret val_pure val_draw val_bind val_bind' val_map val_sample val_le_one)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Reply piece)
open Moulin.Engine.Maj.Com (val_call)
open MoulinUnaided.Whole.SeedLayer (place Taking)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.KeyStore.Chain (look_cons)
open MoulinUnaided.Whole.CrsLayer.Chain (seenOf seen_some head_seen)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β : Type} {D : Finset (Fin 256)} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {K : Taking F α} {ρ : Moulin.Engine.Rules G}
  {k : Supply D G} {π : Moulin.Engine.Trapdoor (naming D G).N} {x : Fin 256} {bad : ℕ → Moulin.Engine.Points G → Set Moulin.Engine.Coin} {δ : ℝ} {u : Book G (Slot G)} {z : St K}

theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.grown_of_step {sets y r} (l : Live F name ρ k π x bad u z.1.1.1 z.2.1.1 z.2.1.2 sets) (hc : ∀ d, y ≠ .coin .four d)
    (h : r ∈ (step K ρ k π y z.1.1).support) (hf : ∀ c q held off j d, y = .reply c q held off →
      (seenOf z.1.1.1)[c]? = some (j, d, some .four) →
      Full u.notes.opened d.near ∧ ∀ s ∈ sets, s.1 = d.near → z.1.1.2.1.2.getD 0 = s.2.2.2) {u'} (e1 : u'.notes.sent = u.notes.sent)
    (ring : Ringed k u' r.2.1) : Live F name ρ k π x bad u' r.2.1 z.2.1.1 z.2.1.2 sets := by
  refine l.grown (step_goes h) (fun d g q => ?_) e1 ring
  rcases step_fours hc h with e | ⟨c, q', held, off, j, d', e, hs, -, e'⟩
  · exact .inl (e ▸ q)
  rw [e', look_cons] at q
  split_ifs at q with a
  · cases q; subst a; exact .inr (hf _ _ _ _ _ _ e hs)
  · exact .inl q
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.move_live {sets y r} (sp : Spared z.1.2.2) (l : Live F name ρ k π x bad u z.1.1.1 z.2.1.1 z.2.1.2 sets)
    (hr : r ∈ (anew name K ρ k π x (.inl (.move y)) z).support) (hy : ∀ j t, y ≠ .start j t) (hc : ∀ d, y ≠ .coin .four d)
    (hf : ∀ c q held off j d, y = .reply c q held off → (seenOf z.1.1.1)[c]? = some (j, d, some .four) →
      Full u.notes.opened d.near ∧ ∀ s ∈ sets, s.1 = d.near → z.1.1.2.1.2.getD 0 = s.2.2.2) :
    Well name K ρ k π x bad u r.2 ∧ r.2.2 = z.2 := by
  obtain ⟨m, e1, e2⟩ := host_move hr
  refine ⟨⟨e1 ▸ sp, sets, ?_⟩, e2⟩
  rw [e2]
  exact grown_of_step l hc m hf rfl (l.rings.level (step_level hy l.reach.tame m).2)
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.asked {p r} (hr : r ∈ (anew name K ρ k π x (.inl (.ask p)) z).support) :
    r.2.1 = z.1 ∧ r.2.2.1 = z.2.1 ∧ (z.1.2.2 p = none → ∀ v, z.2.1.2 p = some v → r.1 = v) := by
  simp only [anew, host, boxer] at hr
  cases e : z.1.2.2 p with
  | some v => rw [e] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨rfl, rfl, nofun⟩
  | none =>
    rw [e] at hr
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    cases e' : z.2.1.2 p with
    | some g => rw [e'] at hb; cases (PMF.mem_support_pure_iff _ _).1 hb; exact ⟨rfl, rfl, fun _ _ h => Option.some.inj h⟩
    | none => rw [e'] at hb; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb; exact ⟨rfl, rfl, fun _ => nofun⟩
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.half_at (t : Moulin.Engine.Task G) (n) : half (t.at n) = half t := by obtain ⟨_ | _ | _⟩ := t <;> rfl
attribute [local irreducible] worth left
variable (hG : G.Ok) (hk : Keys k x) (hb : ∀ r y, (unif Moulin.Engine.Coin).toOuterMeasure (bad r y) ≤ .ofReal δ) {gate : ℕ → ℕ} {μ : Drawing}
include hG hk hb
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.step_le (h : Well name K ρ k π x bad u z) (y : Moulin.Engine.Act (upper F)) :
    val (anew name K ρ k π x) (fun r => worth name K ρ k π x bad δ r.2) (Fourth.layer D name gate ρ.nb μ y u) z ≤ left G δ z.2.1.1 := by
  have stay := worth_le (δ := δ) h
  obtain ⟨sp, sets, l⟩ := h
  have pass {γ : Type} (y : Moulin.Engine.Move (Fourth.Named F D)) (hy : ∀ j t, y ≠ .start j t) (hc : ∀ d, y ≠ .coin .four d)
      (hf : ∀ c q held off, y ≠ .reply c q held off) (φ : y.Reply → γ) :
      val (anew name K ρ k π x) (fun r => worth name K ρ k π x bad δ r.2) ((fun b => (φ b, u)) <$> Fourth.tell (.move y)) z ≤ left G δ z.2.1.1 :=
    (val_map ..).trans_le (ask_le fun r hr =>
      let ⟨a, b⟩ := move_live sp l hr hy hc fun _ _ _ _ _ _ e => absurd e (hf _ _ _ _); b ▸ worth_le a)
  rcases y with ((y | s) | ⟨j, t⟩ | c | ⟨e, d⟩ | ⟨c, v⟩ | ⟨c, r, held, off⟩ | _) | p
  · exact pass (.base (y, none)) nofun nofun nofun _
  · refine (val_map ..).trans_le (ask_le (y := .inl (.block s)) fun r hr => ?_)
    obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact worth_le (z := ((z.1.1, b.2, z.1.2.2), z.2)) ⟨sp, sets, l⟩
  · simp only [Fourth.layer]
    split
    · exact (val_pure ..).trans_le stay
    split
    swap; · exact (val_pure ..).trans_le stay
    rename_i src hsrc
    rw [val_bind, val_seen, val_bind]
    refine ask_le (y := .inl (.start j _ src)) fun a ha => ?_
    obtain ⟨m, e1, e2⟩ := host_start ha
    obtain e' | ⟨hy, -, b⟩ := step_start l.reach.tame m
    · rw [show a.1 = none from e'.1]
      refine (val_pure ..).trans_le (e2 ▸ worth_le ⟨e1 ▸ sp, sets, ?_⟩)
      rw [e2, show a.2.1.1.1 = _ from e'.2]; exact l
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hy
    rw [show a.1 = some y from hy]
    simp only [val_bind, val_sample, val_pure]
    refine ask_le (y := .inl (.ring src)) fun a₂ h2 => ask_le (y := .inl (.ring (.fixed _))) fun a₃ h3 => ?_
    cases (PMF.mem_support_pure_iff _ _).1 h2
    cases (PMF.mem_support_pure_iff _ _).1 h3
    refine (avg_mono _ fun o => ?_).trans_eq (avg_const ..)
    refine le_of_le_of_eq (worth_le ⟨e1 ▸ sp, sets, ?_⟩) (by rw [e2])
    rw [e2]
    refine grown_of_step (y := .start j _) l nofun m nofun rfl
      (l.rings.began b (by rw [show (seenOf z.1.1.1).length = _ from List.length_map _])
      (by rw [show (seenOf z.1.1.1).length = _ from List.length_map _]) (by rw [half_at]; rfl) fun r hr => ?_)
    rw [half_at]
    rw [Chain.at_to] at hr
    obtain ⟨_ | _ | _⟩ := t <;> cases hr <;> simp only [Book.source] at hsrc <;> split_ifs at hsrc <;> assumption
  · exact pass (.audit c) nofun nofun nofun _
  · exact (val_pure ..).trans_le stay
  · rw [Fourth.layer, val_bind, val_seen]
    split
    swap; · exact (val_pure ..).trans_le stay
    split
    swap; · exact (val_pure ..).trans_le stay
    refine (val_bind ..).trans_le (ask_le (y := .inl (.move (.pass ..))) fun a ha => (val_pure ..).trans_le ?_)
    obtain ⟨⟨sp', s, l'⟩, e⟩ := move_live sp l ha nofun nofun nofun
    refine e ▸ worth_le ⟨sp', s, ?_⟩
    dsimp only
    split
    exacts [l'.book rfl rfl rfl, l']
  · have go {u : Book G (Slot G)} {z : St K} (sp : Spared z.1.2.2) (l : Live F name ρ k π x bad u z.1.1.1 z.2.1.1 z.2.1.2 sets)
        (hf : ∀ j d, (seenOf z.1.1.1)[c]? = some (j, d, some .four) →
          Full u.notes.opened d.near ∧ ∀ s ∈ sets, s.1 = d.near → z.1.1.2.1.2.getD 0 = s.2.2.2) :
        val (anew name K ρ k π x) (fun r => worth name K ρ k π x bad δ r.2) (Fourth.tell (.move (.reply c r held off)) >>= fun y : Moulin.Engine.Seen G =>
          (fun z => ((y, z.1), z.2)) <$> Fourth.opens c u) z ≤ left G δ z.2.1.1 := by
      refine (val_bind ..).trans_le (ask_le (y := .inl (.move (.reply c r held off))) fun a ha => ?_)
      obtain ⟨w, e⟩ := move_live sp l ha nofun nofun fun _ _ _ _ j d q => by cases q; exact hf j d
      rw [← e]
      exact opens_le hG hb w c (a.1, ·)
    have drop := pass (.audit c) nofun nofun nofun fun _ => ((none, []) : Moulin.Engine.Seen G × List ℕ)
    rw [Fourth.layer, val_bind, val_seen]
    split
    swap
    · rename_i hs
      exact go sp l fun j d q => (hs j d _ q).elim
    rename_i j d e hs
    have calm {P : Moulin.Engine.Digest G → Prop} (he : e ≠ some .four) (j' d') (q : (seenOf z.1.1.1)[c]? = some (j', d', some .four)) :
        P d' := by cases hs.symm.trans q; exact absurd rfl he
    split
    · exact drop
    split
    swap
    · rename_i he
      exact go sp l (calm fun q => he _ q)
    rename_i e
    split
    swap; · exact drop
    rename_i ring hring
    by_cases hp : u.notes.Passes (if e = .four then ring.four else ring.two) j e d r
    swap
    · rw [if_neg hp]; exact drop
    rw [if_pos hp]
    split
    swap
    · rename_i h4
      exact go sp l (calm fun q => h4 (.inl (Option.some.inj q)))
    refine (val_bind ..).trans_le (ask_le (y := .inl (.ask _)) fun a ha => ?_)
    obtain ⟨a1, a2, a3⟩ := asked ha
    obtain ⟨v, b, t⟩ := a
    dsimp only at a1 a2 a3
    subst a1
    refine (val_bind ..).trans_le ((val_call (anew name K ρ k π x) (.inl (.fix e d v)) _ _).trans_le ((avg_pure ..).trans_le ?_))
    rw [← a2] at l ⊢
    by_cases h4 : e = .four
    swap
    · simp only [if_neg h4]
      refine go (z := (z.1, t)) sp ?_ (calm fun q => h4 (Option.some.inj q))
      split
      exacts [l.book rfl rfl rfl, l]
    subst h4
    simp only [if_true, reduceCtorEq, if_false] at hp ⊢
    refine go (z := (((z.1.1.1, (z.1.1.2.1.1, some v.2), z.1.1.2.2), z.1.2), t)) sp l fun j' d' q => ?_
    cases hs.symm.trans q
    exact l.fix hG hk hs hring hp fun v' q => a3 (sp _ rfl) v' (a2 ▸ q)
  · exact (val_map ..).trans_le ((val_seen _).trans_le stay)
  · refine (val_map ..).trans_le (ask_le (y := .inl (.ask p)) fun r hr => ?_)
    obtain ⟨a1, a2, -⟩ := asked hr
    refine le_of_le_of_eq (worth_le ⟨a1 ▸ sp, sets, ?_⟩) (by rw [a2])
    rw [a1, a2]; exact l
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.run_le (A : Prog (Moulin.Engine.Act (upper F)) MoulinUnaided.Whole.LatticeCommit.Reply α) (u : Book G (Slot G)) (z : St K) :
    val (anew name K ρ k π x) (fun r z => if HitAt ρ bad x r.2 (strs k) z.1.1.1 then 1 else 0) (A.serve (Fourth.layer D name gate ρ.nb μ) u) z ≤
      worth name K ρ k π x bad δ u z := by
  induction A generalizing u z with
  | ret a =>
    refine (val_ret ..).trans_le ?_
    split_ifs with h
    · rw [worth, if_neg fun ⟨_, _, l⟩ => l.miss h]
    · exact zero_le
  | draw q f ih => exact (val_draw ..).trans_le ((avg_mono _ fun b => ih b u z).trans_eq (avg_const ..))
  | ask y f ih =>
    refine (val_bind' _ _ (Fourth.layer D name gate ρ.nb μ y u) _ z).trans_le (le_trans (avg_mono _ fun r => ih r.1.1 r.1.2 r.2) ?_)
    change val (anew name K ρ k π x) (fun r => worth name K ρ k π x bad δ r.2) (Fourth.layer D name gate ρ.nb μ y u) z ≤ _
    have one := val_le_one (anew name K ρ k π x) (fun r => worth name K ρ k π x bad δ r.2) (fun _ _ => worth_one)
      (Fourth.layer D name gate ρ.nb μ y u) z
    rw [worth]
    split_ifs with w
    exacts [le_min one (step_le hG hk hb w y), one]
omit hG hk hb in
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.keys_lifted {y} (h : y ∈ (deals (lifted (G := G) D x)).support) : Keys y.1 x := by
  obtain ⟨s, hs, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨a, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rw [lifted, Moulin.Engine.lawM_bind, PMF.mem_support_bind_iff] at hs
  obtain ⟨c, -, hs⟩ := hs
  rw [swapped, Moulin.Engine.lawM_map, PMF.mem_support_map_iff] at hs
  obtain ⟨s, hs, rfl⟩ := hs
  intro b i hi ne v e l o
  have := MoulinUnaided.Whole.KeyStore.fixed_bound hs b i hi v e l
  simp only [keysOf, Store.ring, Function.update_of_ne ne] at this o ⊢
  exact this o
end Close
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.ends : Ends := fun G F α D name gate K ρ A bad δ x hG hρ _ hb y hy => by
  refine (Tool.Hyb.avg_mono _ fun a => (Close.run_le hG (Close.keys_lifted hy) hb _ _ _).trans
    (Close.worth_le ⟨fun _ _ => rfl, _, Close.live_empty hρ⟩)).trans_eq ((Tool.Hyb.avg_const _ (Close.left G δ 0)).trans ?_)
  rw [Close.left, Nat.sub_zero, mul_add, sq, mul_div_assoc]
end Fourth
end Strung
end On
end Four
end Moulin
end Stock
end Shared.Circuit
