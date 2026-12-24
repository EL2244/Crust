import MoulinUnaided.Proof.EngineWitness.TextAll
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredGate
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredNet
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredPath
import MoulinUnaided.Proof.Whole.Committees.PlayLowRound
open MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Whole.BaseLayer MoulinUnaided.Whole.BaseView MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit.Few
section
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.DigestLayer (Hold Started)
def GateOpens : Prop := ∀ (G : MoulinUnaided.Box.Setup) (k : Kit G) ρ₀ K dr sl OK s (a : MoulinUnaided.Box.Party G → Engine.Kept (E G)) out,
  let D := scene (ρ k) s (task ρ₀)
  G.Ok → (task (G := G) ρ₀).Ok → 0 < G.coins → Good k ρ₀ dr sl →
  (fun j => if j ∈ D.t.old ∪ D.t.new then some (a j) else none) ∈ (honestRun D 0 fun j => do D.party j (← drawn j)).support →
  (∀ j ∈ D.t.old, (a j).out = some out) → ∃ (vals : Echo → Val (E G)) (e : _), MoulinUnaided.Engine.Witness.Holds D a out e ∧
    ∀ OG, (∀ x n, OG (x, n, 0) = vals n) → ∀ f z, Walk OK ((W G).K.enter (ridAt k ρ₀) e (zero K)) (some f, z) → ∃ X cs π, Beyond k ρ₀ dr sl cs [] X ∧
      Steps (top OK OG k) (pack K dr s (zero K) (empty k)) (pack K dr s ((side k.pk).refinal D.t.old π z).2 X)
def NetPasses : Prop := ∀ (G : MoulinUnaided.Box.Setup) (k : Kit G) ρ₀ K dr sl OK OG s cs L X j x z l z',
  Good k ρ₀ dr sl → Beyond k ρ₀ dr sl cs (x :: L) X → j ∈ (task (G := G) ρ₀).old → request x = none →
  ((inside z).place 0 j).seen = L → ((inside z').place 0 j).seen = x :: L → Nets OK j x z l z' →
  (∀ e ∈ MoulinUnaided.Whole.DigestLayer.later (task (G := G) ρ₀) j L.length, ∀ i ∈ (task (G := G) ρ₀).old.erase j,
    ⟨i, .inr e, after k ρ₀ cs L, MoulinUnaided.Whole.BaseLayer.listed x i⟩ ∈ X.b.sent) →
  ∃ X', Step (top OK OG k) (pack K dr s z X) (pack K dr s z' X') ∧ Beyond k ρ₀ dr sl cs (x :: L) X' ∧
    X.b.sent ⊆ X'.b.sent ∧ X.b.names ⊆ X'.b.names ∧
    (∀ e ∈ MoulinUnaided.Whole.DigestLayer.later (task (G := G) ρ₀) j (L.length + 1), ⟨j, .inr e, after k ρ₀ cs (x :: L), l⟩ ∈ X'.b.sent) ∧
    (L.length = 6 → (j, (stack k idle).made [task ρ₀] 0 (x :: L), after k ρ₀ cs (x :: L)) ∈ X'.b.names)
end
section
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew Ahead echoAt Deaf Keeps together_round)
open MoulinUnaided.Whole.DigestLayer (Book)
open MoulinUnaided.Whole.Pairwise.Path (high walk_keyed walk_inside)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {K : ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N}
  {OK : (z : (W G).K.Z) → (W G).K.V z} {OG : Point (E G) → Val (E G)} {s : Crs (E G)} {X : Board k} {z : (W G).K.σ}
  {j h : MoulinUnaided.Box.Party G} {cs : List (Common (E G))} {r : MoulinUnaided.Box.Party G → Halt G} {y : MoulinUnaided.Box.Party G → Said k}

attribute [local irreducible] crs comKeys in
theorem gateOpens : GateOpens := fun G k ρ₀ K dr sl OK s a out hG ht hc g mem hout => by
  have e := (serves G).2.2.2 hG
  have two : 1 < #(task (G := G) ρ₀).old := (Sum.card_old (D := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, task ρ₀, (ρ k).lay (task ρ₀), 0, 0, 0, 0⟩) e ht).1
  obtain ⟨h, hh⟩ : ∃ h, ((task (G := G) ρ₀).old.sort (· ≤ ·)).head? = some h :=
    let ⟨j, hj⟩ := card_pos.1 (lt_trans one_pos two)
    Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort _).2 hj)))
  have ho : h ∈ (task (G := G) ρ₀).old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have h0 : (seatsOf ρ₀)[0]? = some h := by rw [← List.head?_eq_getElem?, seatsOf, MoulinUnaided.Whole.DigestLayer.parties, List.head?_append, hh]; rfl
  obtain ⟨hP, -⟩ := Wit.programs (eng G) (placing (kindOf (task ρ₀))) (task ρ₀) (G.cls (homeOf (task (G := G) ρ₀))).row ht
    (Wit.placed _ ht)
  have hF : ((ρ k).lay (task ρ₀)).Fits (task ρ₀) := (Wit.witnesses.2.1 G Unit Unit (fun _ _ => pure false) k.nb (fun _ _ => True) hG).2.1 _ ht
  have hs' : ∀ j ∈ (task (G := G) ρ₀).old ∪ (task ρ₀).new,
      (if j ∈ (task (G := G) ρ₀).old ∪ (task ρ₀).new then some (a j) else none).isSome := fun j hj => by rw [if_pos hj]; rfl
  obtain ⟨r, h1, h2⟩ := together_round (p := crew (scene (ρ k) s (task ρ₀))) ⟨h, mem_all.2 ho⟩ mem hs'
  have h3 (j) (hj : j ∈ (task (G := G) ρ₀).old) : (r j).Obeys True ((List.range' 0 21).map (echoAt (task ρ₀) 14 j)) Enter.Keeps :=
    eq_true hj ▸ (Enter.obeys_crew (D := scene (ρ k) s (task ρ₀)) hF hP (mem_all.2 hj)).hops (h1 j (mem_all.2 hj))
  obtain ⟨vals, past, σ, kq, hv⟩ := play_loop' (K := K) (OK := OK) (s := s) (z := zero K) g hh rfl hs' (List.range 21) 0 r (fun _ => []) 0 rfl h2
    (fun j hj => ⟨rfl, h3 j hj⟩) fun _ j hj m k' e => blind hj (e ▸ h1 j (mem_all.2 hj))
  refine ⟨fun n => vals (place n), entered (scene (ρ k) s (task ρ₀)) a out σ,
    ⟨rfl, rfl, fun j hj => ⟨congrArg (fun x => out.held.map (Scene.share _ j x)) (if_pos hj), if_pos hj⟩, fun j hj => if_pos hj⟩,
    fun OG hO f z en => ?_⟩
  obtain ⟨y, X, p1, B, ns⟩ := play_starts (K := K) (OK := OK) (OG := OG) (s := s) (z := zero K) g ht hc fun j hj =>
    ⟨h1 j (mem_all.2 hj), Enter.Ahead.ne h2 hs' (mem_all.2 hj), by
      have := h3 j hj
      rcases e : r j with _ | ⟨m, k'⟩
      · rfl
      · rw [e] at this
        obtain ⟨_, e', -⟩ := this
        exact (List.cons.inj e').1.symm.trans (by simp [echoAt])⟩
  obtain ⟨y', X', cs, r', p2, B', len, q, one⟩ := hv OG (fun i _ e he x => (hO x e).trans (congrArg vals (index ho he).symm)) [] y X rfl B nofun
  have hr (j) (hj : j ∈ (task (G := G) ρ₀).old) : r' j = .inl (some (a j)) := (q j hj).trans (congrArg _ (if_pos (mem_all.2 hj)))
  obtain ⟨_, π, v, p3, -, q2, q3⟩ := play_gate' (OG := OG) g hh B' len hr
    (B'.entry hr (fun j hj => kq j hj _ (if_pos (mem_all.2 hj))) one h0 (hout h ho)) en
  exact ⟨_, cs, π, B'.beyond len (List.getElem?_eq_some_iff.1 h0).1 (fun j hj => by rw [hr j hj]; rfl) q2 q3,
    (steps_of p1).trans ((steps_of p2).trans (steps_of p3))⟩
end
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.DigestLayer (Hold Book)
open MoulinUnaided.Whole.Pairwise.Path (walk_keyed)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N}
  {cs : List (Common (E G))} {L : List (Item G)} {X : Board k} {c : ℕ} {j : MoulinUnaided.Box.Party G}

theorem netPasses : NetPasses := fun G k ρ₀ K dr sl OK OG s cs L X j x z l z' g h hj hw hz hz' ⟨r, sh, hr, hs, hl⟩ hsent => by
  obtain ⟨c, hc⟩ := Enter.place_of (mem_all.2 hj)
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  let v := sees (W G) view (st s K X.c X.w z)
  let v' := sees (W G) view (st s K X.c X.w z')
  have th : X.b.through v 0 j = _ := h.through hc rfl
  have hold' (M) : X.b.holds (c, began k ρ₀ j, (task ρ₀, cs), hold k ρ₀ cs) M = after k ρ₀ cs M := if_pos hj
  have iv : v.items 0 j = L := hz
  have iv' : v'.items 0 j = x :: L := hz'
  obtain ⟨st₁, ha, hst⟩ : ∃ st₁, X.b.aim k.A (stack k idle) v (.net 0 j x) = some ⟨c, j, task ρ₀, st₁⟩ ∧ (st₁ = .other ∨
      ∃ e ∈ MoulinUnaided.Whole.DigestLayer.later (task (G := G) ρ₀) j L.length, st₁ = .test (.inr e) ((after k ρ₀ cs L).chain k.A (stack k idle)) (MoulinUnaided.Whole.BaseLayer.listed x)) := by
    refine ⟨_, by simp only [Book.aim, th, Option.map_some, iv, hold']; rfl, ?_⟩
    rcases e : Option.filter _ _ with _ | e'
    exacts [.inl rfl, .inr ⟨e', (Option.filter_eq_some_iff.1 e).1, rfl⟩]
  obtain ⟨done, b', hn, q⟩ : ∃ done b', X.b.note k.A (stack k idle) v v' (some (.inr (.inr sh))) 0 (.net 0 j x) = (done, b') ∧
      ((MoulinUnaided.Whole.DigestLayer.later (task (G := G) ρ₀) j (L.length + 1) = none ∧ done = .nothing ∧ b' = X.b) ∨
        ∃ e ∈ MoulinUnaided.Whole.DigestLayer.later (task (G := G) ρ₀) j (L.length + 1), (done, b') =
          X.b.echo k.A (stack k idle) j (.inr e) (after k ρ₀ cs (x :: L)) l 0 (x :: L)) := by
    refine ⟨_, _, rfl, ?_⟩
    have w : ((stack k idle).wave x).isSome = false := congrArg Option.isSome hw
    simp only [Book.note, th, Option.bind_some, iv', hold', w, Bool.false_eq_true, if_false, List.length_cons]
    rcases e : MoulinUnaided.Whole.DigestLayer.later (task (G := G) ρ₀) j (L.length + 1) with _ | e'
    · exact .inl ⟨rfl, by erw [e]; rfl, by erw [e]; rfl⟩
    · exact .inr ⟨e', rfl, by erw [e]; exact hl ▸ rfl⟩
  have act := does_later (W := W G) (ρ := ρ k) (OG := OG) (s := s) (K := K) (u := X.c) (w := X.w) (S := side k.pk) (y := .net 0 j x) ⟨_, rfl⟩ hr
  rw [show (side k.pk).shown (.net 0 j x) r = some sh from hs] at act
  have D := below_at (A := k.A) (nb := k.nb) (ρ := ρ k) (OK := OK) (OG := OG) (y := .net 0 j x) views 0 ha
    (by simp only [Book.deed]; erw [th]; rfl) act hn
  let n : Title := .inr ((MoulinUnaided.Whole.DigestLayer.later (task (G := G) ρ₀) j L.length).getD .stored)
  obtain ⟨y, v₁, p, q1, q2, -⟩ := Path.passes (S := MoulinUnaided.Whole.DigestLayer.sight k.A (stack k idle)) (K := k.K) (f := k.A.through k.f) (k := dr)
    (e := ⟨fun _ => [], fun _ => [], 0, fun i => k.A.through k.f (key k ρ₀ dr sl i j)
      (.echo ⟨n, i, j, (after k ρ₀ cs L).chain k.A (stack k idle), MoulinUnaided.Whole.BaseLayer.listed x i⟩), 0⟩) (u := X.u) (v := X.v) D (g.lt hc)
    (by simp [h.out.1]) g.honest ((h.rids c).2.trans (if_pos lt)) g.sym (fun a ha => h.keys a (mem_all.1 ha)) (mem_all.2 hj)
    (hst.imp_right fun ⟨e, he, e'⟩ => ⟨_, _, _, e', fun i hi => ⟨by rw [← show n = .inr e from congrArg (fun o => Sum.inr (Option.getD o _)) he],
      _, hsent e he i (by cases e <;> exact hi), rfl, rfl, rfl, rfl⟩, nofun⟩)
    (q.imp (·.2.1) fun ⟨_, _, e⟩ => ⟨_, _, _, congrArg Prod.fst e⟩)
  have keys (i) (hi : i ∈ (task (G := G) ρ₀).old) : MoulinUnaided.Whole.Pairwise.Holds X.u v₁ (rid k ρ₀) i (· ∈ Others ρ₀ i) (key k ρ₀ dr sl i) :=
    fun a ha => ⟨q1 ▸ (h.keys i hi a ha).1, by rw [Vault.key, q1]; exact (h.keys i hi a ha).2⟩
  refine ⟨⟨X.u, b', X.c, X.w, v₁⟩, ⟨_, _, walk_keyed p⟩, ?_⟩
  rcases q with ⟨e, -, rfl⟩ | ⟨e, he, q⟩
  · refine ⟨{ h with out := ⟨h.out.1, q2.trans h.out.2⟩, keys := keys }, fun _ => id, fun _ => id, by simp [e], fun n => ?_⟩
    unfold MoulinUnaided.Whole.DigestLayer.later at e
    rw [n, if_neg (not_not.2 hj)] at e
    cases e
  obtain rfl : b' = _ := congrArg Prod.snd q
  have st' := later_stored hj he
  have made : (stack k idle).made ((X.b.gates.take (0 + 1)).map (·.d.1)) 0 (x :: L) = (stack k idle).made [task ρ₀] 0 (x :: L) := by
    rw [h.gates.1]; rfl
  refine ⟨{ h with
      out := ⟨h.out.1, q2.trans h.out.2⟩, keys := keys
      held := fun a ha => (List.mem_cons.1 ha).elim (fun e => .inr ⟨_, List.suffix_rfl, e⟩) (h.held a)
      sent := fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ rfl) (h.sent y)
      names := fun y hy => ?_ }, fun _ => List.mem_cons_of_mem _, fun y hy => ?_, fun e' he' => ?_, fun n => ?_⟩
  · simp only [Book.echo] at hy
    split_ifs at hy with c
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [⟨_, List.suffix_rfl, st'.1 (Sum.inr.inj c), congrArg (·, _) made⟩, h.names y hy]
    · exact h.names y hy
  · simp only [Book.echo]
    split_ifs
    exacts [List.mem_cons_of_mem _ hy, hy]
  · cases Option.some.inj (he.symm.trans he')
    exact List.mem_cons_self ..
  · simp only [Book.echo, if_pos (congrArg Sum.inr (st'.2 (by omega)))]
    exact List.mem_cons.2 (.inl (congrArg (fun a => (j, a, after k ρ₀ cs (x :: L))) made.symm))
end Moulin.Proof.Late.Wit.Few
