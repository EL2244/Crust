import Gyre.Band.Engine.Strong.Main
import Gyre.Band.Engine.Witness.Armed
/-! # In an honest run the opened signature counts as given -/
noncomputable section
namespace Gyre.Engine.BandStrong.Witness
open Common Gyre Gyre.Engine Gyre.Engine.Witness Classical Finset Polynomial Gyre.Band.Engine Gyre.Band.Engine.Witness
open Gyre.Circuit (Circ)
open Gyre.Engine.Strong (fed pieces isAsk fed_run fed_take range_getD)
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat)

/-- The lengths of the openings of a run. -/
def lens {β : Type} (c : Circ Fq β) : List ℕ := c.run.1.map List.length
theorem lens_step {β : Type} {n : ℕ} {v : ℕ → Fq} {f : (ℕ → Fq) → Circ Fq β} {S : Set (List ℕ)}
    (h : ∀ x, lens (f x) ∈ {l | n :: l ∈ S}) : lens (Gyre.Circuit.opens 0 0 n v >>= f) ∈ S := by
  have := h fun i => ((List.range n).map v).getD i 0
  simpa [lens, Gyre.Circuit.opens, bind, Circ.bind, Circ.run, Gyre.Circuit.Round.value] using this
theorem lens_pure {β : Type} {a : β} {S : Set (List ℕ)} (h : [] ∈ S) : lens (pure a : Circ Fq β) ∈ S := h
theorem lens_ite {β : Type} {c : Prop} [Decidable c] {a b : Circ Fq β} {S : Set (List ℕ)} (h : lens a ∈ S) (h' : lens b ∈ S) :
    lens (if c then a else b) ∈ S := by split_ifs <;> assumption
theorem finish_lens (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Band.Circuit.Ready Fq) (mu : Bytes) :
    lens (Band.Circuit.finish H A t s1 r mu) ∈ {l | l = [308, 2816] ∨ ∃ n, l = [308, 2816, n] ∨ l = [308, 2816, n, 1280]} := by
  unfold Band.Circuit.finish
  refine lens_step fun _ => lens_step fun _ => lens_ite (lens_step fun _ => lens_ite (lens_step fun _ => lens_pure ?_)
    (lens_pure ?_)) (lens_pure ?_)
  · exact .inr ⟨_, .inr rfl⟩
  · exact .inr ⟨_, .inl rfl⟩
  · exact .inl rfl
attribute [local irreducible] Band.Circuit.finish Circ.run atLeast in
theorem pp_eq (name : Name p) (s1 : Vec 5 Fq) (xi mm m' x ee) (l : List Fq) (m : Bytes) :
    publicPart H E name (l, m) = (band.finish H (E name.rho) name.t s1
      (⟨xi, mm, m', x, ee, fun k => l.getD k 0⟩ : Band.Circuit.Ready Fq) (muOf H (.of (name.rho, E name.rho) name.t) m)).image (fun _ => ⟨⟩) id := by
  have := good.finish_map Fq PUnit 0 rfl H (E name.rho) name.t s1
    (⟨xi, mm, m', x, ee, fun k => l.getD k 0⟩ : Band.Circuit.Ready Fq) (muOf H (.of (name.rho, E name.rho) name.t) m)
  unfold publicPart
  exact this
attribute [local irreducible] Band.Circuit.prepare Band.Circuit.finish in
/-- In a set of one accepted attempt the rules find it, and complete its signature. -/
theorem one_set (name : Name p) (s1 : Vec 5 Fq) (r : Band.Circuit.Ready Fq) (m : Bytes) {o₁ o₂ o₃ o₄ σ}
    (op : (band.finish H (E name.rho) name.t s1 r (muOf H (.of (name.rho, E name.rho) name.t) m)).run = ([o₁, o₂, o₃, o₄], some σ)) :
    o₄.length = 1280 ∧ accepted H E name [(List.ofFn r.d, m)] o₁ o₂ o₃ = some 0 ∧
      fed (publicPart H E name (List.ofFn r.d, m)) (parts H E name [(List.ofFn r.d, m)] o₁ o₂ o₃ 0 ++ [o₄]) = .ret (some σ) := by
  generalize hmu : muOf H (.of (name.rho, E name.rho) name.t) m = mu at op
  -- lengths
  have raw : (Band.Circuit.finish H (E name.rho) name.t s1 r mu).run.1 = [o₁, o₂, o₃, o₄] := by
    have := congrArg Prod.fst op
    change (atLeast 3 _).run.1 = _ at this
    rw [atLeast_run] at this
    have hl := congrArg List.length this
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hl
    rw [show 3 - (Band.Circuit.finish H (E name.rho) name.t s1 r mu).run.1.length = 0 by omega] at this
    simpa using this
  have nn := finish_lens H (E name.rho) name.t s1 r mu
  unfold lens at nn
  rw [raw] at nn
  obtain ⟨n1, n2, n4⟩ : o₁.length = 308 ∧ o₂.length = 2816 ∧ o₄.length = 1280 := by
    rcases nn with nn | ⟨n, nn | nn⟩
    · exact absurd (congrArg List.length nn) (by simp)
    · exact absurd (congrArg List.length nn) (by simp)
    · simp only [List.map_cons, List.map_nil, List.cons.injEq] at nn
      exact ⟨nn.1, nn.2.1, nn.2.2.2.1⟩
  -- the public part
  have pp : publicPart H E name (List.ofFn r.d, m) = (band.finish H (E name.rho) name.t s1 r mu).image (fun _ => ⟨⟩) id := by
    have e : (fun k : Fin (6 * 256) => (List.ofFn r.d).getD k 0) = r.d := by
      funext k; rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact k.2), List.getElem_ofFn]
    rw [pp_eq H E name s1 r.xi r.m r.m' r.x r.e, e, hmu]
  generalize band.finish H (E name.rho) name.t s1 r mu = c at op pp
  have r1 : c.run.1 = [o₁, o₂, o₃, o₄] := congrArg Prod.fst op
  have r2 : c.run.2 = some σ := congrArg Prod.snd op
  have pc : pieces o₁ o₂ 0 = [o₁, o₂] := by simp [pieces, List.take_of_length_le n1.le, List.take_of_length_le n2.le]
  have w3 := fed_width (fun _ => ⟨⟩) c 2
  rw [r1] at w3
  have pa : parts H E name [(List.ofFn r.d, m)] o₁ o₂ o₃ 0 = [o₁, o₂, o₃] := by
    unfold parts
    simp only [List.getD_cons_zero, pp, pc, Finset.range_zero, Finset.sum_empty, List.drop_zero]
    simp only [List.take_succ_cons, List.take_zero, List.getD_cons_succ, List.getD_cons_zero] at w3
    rw [w3]; simp
  have ac : accepted H E name [(List.ofFn r.d, m)] o₁ o₂ o₃ = some 0 := by
    have := fed_take (fun _ => ⟨⟩) c 3
    rw [r1] at this
    rw [accepted_eq]
    simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.nil_append, List.find?_cons,
      List.getD_cons_zero, pp, pa]
    simp only [List.take_succ_cons, List.take_zero] at this
    rw [this]; simp
  refine ⟨n4, ac, ?_⟩
  rw [pa, pp, ← r2, ← fed_run (fun _ => ⟨⟩) c, r1]; rfl
attribute [local irreducible] Band.Circuit.prepare Band.Circuit.finish in
/-- Under each key, the honest parties alone can reach a state in which the signature that they opened counts as given. -/
theorem honest_given (hp : RoomyB p) (κ : Gyre.Circuit.KeyDraw) (m : Bytes) : ∃ (ω : Coins p) (s : State p) (name : Name p) (σ : Sig),
    Reached band H E ω s ∧ name.rho = κ.2.2 ∧ name.t = image (E κ.2.2) κ.key ∧ Valid H (name.rho, E name.rho) name.t m σ ∧ (∃ i, (s.stored i name).isSome) ∧
    Given H E ω s name m σ := by
  obtain ⟨ω, h⟩ := armedAt H E hp κ ∅ m
  obtain ⟨s, name, U, r, s1, os, σ, l, A, e₁, e₂, -⟩ := h _ (fun _ _ x => x) (.inl (listing_le hp.room _))
  obtain ⟨o₁, o₂, o₃, o₄, rfl⟩ : ∃ a b c d, os = [a, b, c, d] := by
    match os, A.four with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  obtain ⟨P₀, -, -, -, s', l', m', -, at', fin⟩ := A.full hp
  set b := Witness.whole ω (.sign name 0 1) (listing #(honest p) ∅) with hb
  have hq := hp.room.ok.2.1.trans hp.room.quorum
  obtain ⟨j₀, hj₀⟩ : (honest p).Nonempty := card_pos.1 (by omega)
  have K := A.keyed.mono m'
  obtain ⟨n4, ac, fin'⟩ := one_set H E name s1 r m A.opens
  -- the start of the set
  have h0 : (sharing band H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0) = _ := A.node
  obtain ⟨t1, -⟩ := set_true (p := p) good H (.of (name.rho, E name.rho) name.t) name.t s1 0 0 m (rs := [r]) (by simp)
  have f0 := (t1 0 (by decide)).2
  have g : ((spend band H (.of (name.rho, E name.rho) name.t) name.t s1 0 2 none [r]).run ([.message m, .echoed] : View p)).1 =
      spend band H (.of (name.rho, E name.rho) name.t) name.t s1 0 (0 + 1) (some m) [r] := by
    have g : ((Plan.ask fun m => Plan.echo (spend band H (.of (name.rho, E name.rho) name.t) name.t s1 0 1 (some m) [r])).after
        (.message m : Event p)).1.after (.echoed : Event p) =
        (spend band H (.of (name.rho, E name.rho) name.t) name.t s1 0 (0 + 1) (some m) [r], false) := spend_settle ..
    rw [spend_none _ _ _ _ _ _ 1 (by simp)]
    simp only [Plan.run_cons, Plan.run_nil, g]
  obtain ⟨h1, -⟩ := clear_append' (H := H) (E := E) (ω := ω) b U [.message m, .echoed]
  rw [h0, g] at h1
  have nd := congrArg (fun x => x.1.front) (node_at b good K hj₀ (U ++ [.message m, .echoed])).1
  have fr := congrArg Plan.front h1
  simp only [joined, List.range_zero, List.map_nil, Plan.run_nil] at f0
  rw [f0, Plan.front_map] at fr
  simp only [Plan.front_map] at nd
  rw [(Prod.mk.inj fr).1, (Prod.mk.inj (Prod.mk.inj fr).2).2] at nd
  -- the last opening
  obtain ⟨-, y, f⟩ := set_path3 (p := p) H good rfl (.of (name.rho, E name.rho) name.t) name.t s1 m r (b.task = .keygen)
    (sharing band H E ω b.sid (.dealt b.D b.h :: U)).2 (congrArg Prod.fst A.opens)
  rw [← h0] at f
  obtain ⟨h3, -⟩ := clear_append' (H := H) (E := E) (ω := ω) b U [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃]
  replace h3 := h3.trans f
  have na := fun a ha => node_at b good K (j := a) ha (U ++ [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃])
  generalize hd : sharing band H E ω b.sid (.dealt b.D b.h :: (U ++ [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃])) = d
    at h3 na
  obtain ⟨d, lk⟩ := d
  obtain ⟨P, d, rfl⟩ : ∃ v d', d = .tell v d' := by cases d <;> first | exact ⟨_, _, rfl⟩ | cases h3
  have hP0 : P.map (eval 0) = o₄ := (Plan.tell.inj h3).1
  have low : ∀ x ∈ P, x.natDegree ≤ p.f := (na j₀ hj₀).2.1
  have val : value H E ω s' b.sid (.dealt b.D b.h :: (U ++ [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃])) = o₄ := by
    unfold value
    dsimp only
    have hG : ({a | a ∉ p.C ∧ ∃ n ∈ b.sid.2 a, ∃ y ∈ s'.procs[n]?, y.members = some b.sid.2 ∧ y.view.head? =
        (Event.dealt b.D b.h :: (U ++ [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃])).head?} : Finset (Party p)) = honest p := by
      ext a
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun h => mem_compl.2 h.1, fun ha => ?_⟩
      obtain ⟨n, e1, e2, -⟩ := at' a ha
      exact ⟨mem_compl.1 ha, n, e1, _, e2, rfl, rfl⟩
    rw [hG, ← range_getD o₄ 1280 n4]
    refine List.map_congr_left fun i _ => ?_
    rw [sum_congr rfl fun a ha => by rw [show sharesAt band H E ω s' b.sid _ a = P.map (eval (point a)) by
      unfold sharesAt; rw [(na a ha).1]; rfl]]
    rw [← hP0]
    by_cases hi : i < P.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      exact sum_weight_eval hp.room.ok.1 _ ((low _ (List.getElem_mem hi)).trans_lt (by omega))
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi)]
  have sto : (s'.stored j₀ name).isSome := by rw [(K _ _ _ rfl).2 j₀ hj₀]; rfl
  refine ⟨ω, s', name, σ, l.trans l', e₁, e₂, A.valid, ⟨j₀, sto⟩, ?_⟩
  cases hc : (node band H E ω s' b.sid j₀ (.dealt b.D b.h :: (U ++ [.message m, .echoed]))).1 <;> rw [hc] at nd <;>
    try (simp [Plan.front] at nd; done)
  rename_i v note k
  have hn : note = [(List.ofFn r.d, m)] := by
    have x : note = _ := (Prod.mk.inj (Prod.mk.inj nd).2).2
    have y : band.pub r = List.ofFn r.d := by unfold band; dsimp only
    rw [x, ← y, if_pos trivial]
    exact (fun (f : band.Ready Fq → List Fq) (r : band.Ready Fq) =>
      (rfl : List.map (fun r => (f r, m)) (List.take (0 + 1) [r]) = [(f r, m)])) band.pub r
  subst hn
  have eV : (Event.dealt b.D b.h :: (U ++ [.message m, .echoed])) ++ [.shown o₁, .shown o₂, .shown o₃] =
      Event.dealt b.D b.h :: (U ++ [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃]) := by simp
  refine ⟨0, 1, b.M, j₀, _, v, _, k, o₁, o₂, o₃, 0, hc, ac, ?_, rfl, ?_⟩
  · rw [eV]; exact (fin j₀ hj₀).2
  · rw [eV]
    change fed (publicPart H E name (List.ofFn r.d, m)) (_ ++ [value H E ω s' b.sid _]) = _
    rw [val]; exact fin'
end Gyre.Engine.BandStrong.Witness
