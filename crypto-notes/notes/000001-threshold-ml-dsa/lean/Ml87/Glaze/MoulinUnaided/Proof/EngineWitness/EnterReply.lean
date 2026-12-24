import Ml87.Glaze.Moulin.Proof.Engine.InnerTag
import Ml87.Glaze.Moulin.Proof.Engine.RunLaw
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.EnterMove
-- A copy of `MoulinUnaided.Proof.EngineWitness.EnterReply`, cut to what is used here, with no constant changed.
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter
open Classical Finset
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G} {z : U.σ}
  {w : World G} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ} {l : Tossed G}

theorem exists_hops {q : PartyProg G α} (hq : Quiet q) : ∃ x, Hops q (.inl x) := by
  obtain ⟨r, hr⟩ := (lawD false (upTo (q >>= pure))).support_nonempty
  obtain ⟨x, hx, -⟩ := (hops_of_mem hr).quiet_bind hq
  exact ⟨x, hx⟩
def crew (D : Scene G) (j : Party G) : PartyProg G (Option (Kept G)) :=
  (if j ∈ D.t.old then (do D.party j (← drawn j) : Steps G _) else newcomer j (D.t.to.getD 0)).run
theorem play_start {t : Moulin.Engine.Task G} {j r} (ht : t.Ok) (hj : j ∈ (t.old ∪ t.new) \ G.C) (hc : w.runs.length < ρ.nb)
    (hR : (honest t.old).head? = some j → j ∈ t.old ∧ (t.to.isSome → w.runs = [] ∧ 0 < G.R))
    (h : Hops (crew (scene ρ s t) j) r) (hr : r ≠ .inl none) : ∃ y x, let a : Run G := ⟨j, (t, []), x, 0, none, 0, none, none⟩
    (y : Seen G).elim {} (·.1) = (sentOf r).body ∧
    Can H U base coins ρ s (Coin.call (Move.start j t)) (w, l) y
      ({ w with runs := w.runs ++ [landed a r], tags := tagged a r ++ w.tags }, l) := by
  obtain ⟨x, hx, hp⟩ : ∃ x, Hops (drawn j) (.inl x) ∧ Hops (if (honest t.old).head? = some j then (scene ρ s t).party j x
      else if j ∈ t.old then (scene ρ s t).party j x else newcomer j (t.to.getD 0)).run r := by
    by_cases ho : j ∈ t.old
    · rw [crew, if_pos (show j ∈ (scene ρ s t).t.old from ho), liftM_eq, run_lift_bind] at h
      obtain ⟨x, hx, h⟩ := h.quiet_bind (Quiet.drawn j)
      exact ⟨x, hx, by rwa [if_pos ho, ite_self]⟩
    · obtain ⟨x, hx⟩ := exists_hops (Quiet.drawn j)
      rw [crew, if_neg (show j ∉ (scene ρ s t).t.old from ho)] at h
      exact ⟨x, hx, by rwa [if_neg ho, if_neg fun h => ho (hR h).1]⟩
  obtain ⟨y, hy, hm⟩ := mid_settle (H := H) (U := U) (ρ := ρ) (s := s) (c := w.runs.length)
    (w := { w with runs := w.runs ++ [⟨j, (t, []), x, 0, none, 0, none, none⟩] }) (a := ⟨j, (t, []), x, 0, none, 0, none, none⟩) hp hr
  refine ⟨y, x, hy, can_call fun z _ => ?_⟩
  rw [answer, if_pos ⟨ht, hj, hc, fun h => by simp [((hR h.1).2 h.2).1, ((hR h.1).2 h.2).2]⟩]
  refine mid_bind (b := .inl x) ?_ (by simpa [real] using hm (coins z (l ++ base z)))
  rw [show (real (F := F) ρ s).exact w.runs.length = false from rfl, Bool.and_false]
  exact hx.advance

variable {c : ℕ} {a : Run G} {e : Option Echo} {k : Got G → Steps G (Kept G)} {b : Common G}
  {held : Fin 192 → Cell → Moulin.Engine.Fq} {r : Stop G (Option (Kept G))}
def replied (a : Run G) (b : Common G) (giv : Dealt) : Run G :=
  { a with dg := (a.dg.1, b :: a.dg.2), rest := none, given := giv }
variable {takes} (hU : IdealRules H U base coins takes ρ.lay)
include hU in
theorem mid_four {d : Digest G} {g} (h4 : w.fours = [] ∧ l = [] ∨ w.fours.lookup d.near = some g) :
    ∃ f l', f.lookup d.near = some g ∧ ∀ z₀, (base z₀).length < G.R →
      ((g, { w with fours := f }), coins z₀ (l' ++ base z₀)) ∈ (mid H U (w.four (real ρ s) d) (coins z₀ (l ++ base z₀))).support := by
  rcases h4 with ⟨h1, rfl⟩ | h
  · refine ⟨(d.near, g) :: w.fours, [(d.1.to.getD 0, 0, g)], by simp, fun z₀ hR => ?_⟩
    rw [World.four, show w.fours.lookup d.near = none by rw [h1]; rfl]
    refine mid_map (b := some g) _ ?_
    show _ ∈ (lawU H U _ _).support
    rw [lawU_inTop, hU.toss, (hU.set z₀ _).1, if_pos (by exact hR)]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨g, Moulin.Base.mem_support_flat g, congrArg _ ((hU.set z₀ _).2.1 _)⟩
  · exact ⟨w.fours, l, h, fun _ _ => by rw [World.four, h]; exact mid_pure _⟩
include hU in
theorem play_reply (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k)) (hr : a.rest = none)
    (hn : a.dg.2 = [] → b.nonces a.party = .inl c ∧ ∀ j i, b.nonces j = .inl i → i < w.runs.length)
    (hT : ∀ n ∈ e, ∀ j ∈ n.senders a.dg.1 \ G.C, (sealsAt w n a.dg j).isSome) {g}
    (h4 : e = some .four → w.fours = [] ∧ l = [] ∨ w.fours.lookup a.dg.near = some g) {giv}
    (hg : giv = if e = some .one then ∑ i ∈ a.dg.1.old \ G.C, (sealsAt w .one a.dg i).elim 0 (·.1 a.party) else a.given)
    (hk : Hops (k ⟨b.body, held, giv, w.coin (e.getD .final) a.dg, if e = some .four then g else 0, none⟩).run r)
    (hne : r ≠ .inl none) : ∃ (y : Seen G) (f l' : _), y.elim {} (·.1) = (sentOf r).body ∧
      (if e = some .four then f.lookup a.dg.near = some g else f = w.fours ∧ l' = l) ∧
      Can H U base coins ρ s (Coin.call (Move.reply c b held 0)) (w, l) y ({ w with
        runs := w.runs.set c (landed (replied a b giv) r), tags := tagged (replied a b giv) r ++ w.tags, fours := f }, l') := by
  have e1 : (if e = some Echo.one then (0 : Dealt) + ∑ i ∈ a.dg.1.old \ G.C,
      (w.nearTag .one a.dg i).elim 0 (·.dealing a.party) else a.given) = giv := by
    rw [hg, zero_add]
    refine ite_congr rfl (fun he => sum_congr rfl fun i hi => ?_) fun _ => rfl
    rw [← sealsAt_near (hT .one he i (sdiff_subset_sdiff subset_union_left subset_rfl hi))]
    cases w.nearTag .one a.dg i <;> rfl
  have e2 : (if a.dg.2 = [] then (real (F := F) ρ s).read w a b else a.rest) = none := by
    rw [hr]; exact ite_self _
  have pass : (a.dg.2 = [] → b.nonces a.party = .inl c ∧ ∀ j i, b.nonces j = .inl i → i < w.runs.length) ∧
      ∀ n ∈ e, w.Tests a.party n a.dg := ⟨hn, fun n he => World.Tagged.tests (fun j hj => sealsAt_tag (hT n he j hj)) _⟩
  by_cases h : e = some .four
  · obtain ⟨f, l', hf, p⟩ := mid_four (s := s) hU (h4 h)
    obtain ⟨y, hy, hm⟩ := mid_settle (H := H) (U := U) (ρ := ρ) (s := s) (c := c) (w := { w with fours := f })
      (a := replied a b giv) hk hne
    refine ⟨y, f, l', hy, by rwa [if_pos h], can_call fun z₀ hz => ?_⟩
    replace hm := hm (coins z₀ (l' ++ base z₀))
    simp only [answer, ha, hw]
    rw [if_pos pass, if_pos h]
    refine mid_bind (p z₀ hz) ?_
    rw [if_pos h] at hm
    subst h
    simp only [reduceCtorEq, Option.some.injEq, if_false] at e1 ⊢
    have e3 : (if a.dg.2 = [] then (real (F := F) ρ s).read { w with fours := f } a b else a.rest) = none := e2
    rw [e3, e1]
    exact hw ▸ hm
  · obtain ⟨y, hy, hm⟩ := mid_settle (H := H) (U := U) (ρ := ρ) (s := s) (c := c) (w := w) (a := replied a b giv) hk hne
    refine ⟨y, w.fours, l, hy, by rw [if_neg h]; exact ⟨rfl, rfl⟩, can_call fun z₀ _ => ?_⟩
    replace hm := hm (coins z₀ (l ++ base z₀))
    simp only [answer, ha, hw]
    rw [if_pos pass, if_neg h]
    rw [if_neg h] at hm
    simp only [pure_bind, e1, e2]
    exact hw ▸ hm
theorem old_senders {t : Moulin.Engine.Task G} {e : Echo} (h : e ≠ .four) : t.old ⊆ e.senders t := by
  cases e <;> simp [Echo.senders] at h ⊢
theorem play_gate (ha : w.runs[c]? = some a) (hl : a.Leads) (hk : a.kept.isSome) (hp : w.passed = [])
    (hT : w.Tagged .final a.dg) {e v y z'} (he : w.entry ρ s a = some e) (hz : (y, z') ∈ (distM H (U.enter v e z)).support) :
    ∃ w', ((y, w'), z') ∈ (mid H U ((Coin.call (Move.pass c v) : Relay F _).serve (answer ρ s (real ρ s)) w) z).support := by
  refine ⟨if y.isSome then { w with passed := c :: w.passed } else w, mid_bind (b := (y, _)) ?_ (mid_pure _)⟩
  simp only [answer, ha]
  rw [if_pos ⟨hl, hk, by simp [hp], hT⟩]
  refine mid_map (b := y) _ ?_
  show _ ∈ (mid H U ((w.entry ρ s a).elim (pure none) fun e => Coin.call (Top.enter v e)) z).support
  rw [he]
  exact (congrArg (fun p => _ ∈ (distM H p).support) (bind_pure _)).mpr hz
end MoulinUnaided.Engine.Witness.Enter
