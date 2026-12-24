import HelpedWhiteout.Proof.StoreTie
import Common.Tools.Encoding
/-! # The relation at bindings, at Answers and at the end -/
noncomputable section
namespace HelpedWhiteout.Sessions.Store
open Common Common.Hop Classical Finset Function
variable {G : Setting} {g : (z : Pt G) → Pt.Ans z} {A : Mat} {s : Pair}
  {L : Log G} {K : Mid G} {K' : Kept G} {Y : Place → Pair} {β : Shape G} {rq : Request G} {i : Party G} {k : ℕ}

/-! ## Binding -/
theorem highAt_update {pad : Label G → Pad G.b} {x : Label G} (n : (rq.rid, rq.k) ≠ (x.1, x.2.1)) (p) :
    highAt g A (update pad x p) β rq = highAt g A pad β rq := by
  unfold highAt
  congr 1; funext j
  rw [update_of_ne fun z => n (by rw [← z])]
theorem Tie.bind (h : L.Inv) (T : Tie g A s L K K' Y) {t} (e : L.token (rq.rid, rq.k, i) = some t)
    (c : L.Fits β ∧ β.rid = rq.rid ∧ t.bound = none ∧ t.sent.1 = rq.L i ∧ ∀ j ∈ (β.M \ β.S) \ G.C, (rq.rid, rq.k, j) ∈ L.lent)
    (y : Pair) (sd : Seed) (p : Pad G.b) (ea st hn Y')
    (d : ((∀ j ∈ (β.S \ G.C).erase i, (j, β, rq) ∈ L.bound) ∧
        (∃ out, st = update K'.set (rq.rest.1 ++ w1Encode (highAt g A (update K'.pad (rq.rid, rq.k, i) p) β rq)) (some out)) ∧
        hn = update K'.hint rq (some (hintAt g s (ctAt g A (update K'.pad (rq.rid, rq.k, i) p) β rq) (y + Y (rq.rid, rq.k)))) ∧
        Y' = update Y (rq.rid, rq.k) 0) ∨
      (¬ ∀ j ∈ (β.S \ G.C).erase i, (j, β, rq) ∈ L.bound) ∧ st = K'.set ∧ hn = K'.hint ∧ Y' = update Y (rq.rid, rq.k) (Y (rq.rid, rq.k) + y)) :
    Tie g A s { L.put (rq.rid, rq.k, i) { t with bound := rq } with bound := (i, β, rq) :: L.bound }
      { K with
        shut := update K.shut (rq.rid, rq.k, i) none, known := update K.known (rq.rid, rq.k, i) (some (t.sent.1, p))
        cells := update K.cells ((rq.rid, rq.k, i), sd) (some (t.sent.1, p)), y := update K.y (rq.rid, rq.k, i) y
        sum := update K.sum (rq.rid, rq.k) (K.sum (rq.rid, rq.k) + y) }
      { K' with
        cells := update K'.cells ((rq.rid, rq.k, i), sd) (some (t.sent.1, p)), pad := update K'.pad (rq.rid, rq.k, i) p
        set := st, hint := hn, early := ea } Y' := by
  set L' : Log G := { L.put (rq.rid, rq.k, i) { t with bound := rq } with bound := (i, β, rq) :: L.bound } with hL
  have hi := (signs h c.1 (c.2.1.symm ▸ e)).2.1
  have l : Later L L' := later_put (fun u z sp => by
    obtain ⟨_, -, -, -, w, -⟩ := h.token _ u z
    rw [e] at z; cases z; exact w sp c.2.2.1) rfl fun _ => id
  have old {b rq'} (f : Full L b rq') : (rq'.rid, rq'.k) ≠ (rq.rid, rq.k) := fun z => by
    obtain ⟨z1, z2⟩ := Prod.mk.inj z
    obtain rfl := f.eq h c.1 (c.2.1.trans z1.symm)
    obtain ⟨u, a1, a2, -⟩ := f.token h hi
    rw [z1, z2, e] at a1; cases a1; rw [c.2.2.1] at a2; cases a2
  have more {b rq'} (f : Full L b rq') : Full L' b rq' := ⟨f.1, fun j m => List.mem_cons_of_mem _ (f.2 j m)⟩
  have new {b rq'} (f : Full L' b rq') : Full L b rq' ∨ b = β ∧ rq' = rq ∧ ∀ j ∈ (β.S \ G.C).erase i, (j, β, rq) ∈ L.bound := by
    by_cases z : b = β ∧ rq' = rq
    · obtain ⟨rfl, rfl⟩ := z
      exact .inr ⟨rfl, rfl, fun j m => (List.mem_cons.1 (f.2 j (mem_erase.1 m).2)).resolve_left fun w => (mem_erase.1 m).1 (congrArg (·.1) w)⟩
    · exact .inl ⟨f.1, fun j m => (List.mem_cons.1 (f.2 j m)).resolve_left fun w => z (Prod.mk.inj (Prod.mk.inj w).2)⟩
  have now (a : ∀ j ∈ (β.S \ G.C).erase i, (j, β, rq) ∈ L.bound) : Full L' β rq := ⟨⟨i, hi⟩, fun j m => by
    by_cases z : j = i
    · exact z ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (a j (mem_erase.2 ⟨z, m⟩))⟩
  have ct {b rq'} (f : Full L b rq') : ctAt g A (update K'.pad (rq.rid, rq.k, i) p) b rq' = ctAt g A K'.pad b rq' := by
    rw [ctAt, highAt_update (old f), ctAt]
  have pass {rq' u} (a : Passed g A L K.seen K'.pad rq' u) : Passed g A L' K.seen (update K'.pad (rq.rid, rq.k, i) p) rq' u := by
    refine ⟨a.1, fun b f => ?_⟩
    rcases new f with f | ⟨rfl, rfl, -⟩
    · rw [ct f]; exact a.2 b f
    · obtain ⟨b', a1, a2, a3⟩ := a.1
      obtain rfl := c.1.2.2.2 b' a1 (a2.trans c.2.1.symm)
      exact ((T.shut _ t e c.2.2.1).2 (c.2.2.2.1 ▸ a3 i hi)).elim
  have same : Y (rq.rid, rq.k) = K.sum (rq.rid, rq.k) := (T.sum _).resolve_right fun ⟨_, _, f, z⟩ => old f z
  refine { T with
    cells := by simp only [T.cells], clean := fun x o m => ?_, shut := fun x u z b => ?_, known := fun x u z b => ?_, sum := fun π => ?_
    shown := fun π => (T.shown π).imp_left (·.later l), said := fun π j rq' u m => ⟨(T.said π j rq' u m).1.later l, pass (T.said π j rq' u m).2⟩
    charged := fun x m => (T.charged x m).imp fun u a => ⟨pass a.1, a.2⟩
    hinted := fun rq' z => ?_, hint := fun b rq' f => ?_, set := fun x z => ?_ }
  · refine (update_of_ne (fun z => ?_) ..).trans (T.clean x o m)
    rw [(Prod.mk.inj z).1] at m; exact (mem_sdiff.1 hi).2 m
  · by_cases w : x = (rq.rid, rq.k, i)
    · subst w
      simp only [hL, Log.put, update_self, Option.some.injEq] at z; subst z
      cases b
    · simp only [hL, Log.put, update_of_ne w] at z ⊢; exact T.shut x u z b
  · by_cases w : x = (rq.rid, rq.k, i)
    · subst w
      simp only [hL, Log.put, update_self, Option.some.injEq] at z ⊢; subst z
      rfl
    · simp only [hL, Log.put, update_of_ne w] at z ⊢; exact T.known x u z b
  · by_cases w : π = (rq.rid, rq.k)
    · subst w
      rcases d with d | ⟨-, -, -, rfl⟩
      · exact .inr ⟨β, rq, now d.1, rfl⟩
      · exact .inl (by simp only [update_self, same])
    · refine (T.sum π).imp (fun z => ?_) fun ⟨b, rq', f, z⟩ => ⟨b, rq', more f, z⟩
      rcases d with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp only [update_of_ne w, z]
  · rcases d with ⟨a, -, rfl, -⟩ | ⟨-, -, rfl, -⟩
    · by_cases w : rq' = rq
      · exact ⟨β, w ▸ now a⟩
      · exact (T.hinted rq' (by simpa only [update_of_ne w] using z)).imp fun _ => more
    · exact (T.hinted rq' z).imp fun _ => more
  · rcases new f with f | ⟨rfl, rfl, a⟩
    · have w : rq' ≠ rq := fun w => old f (w ▸ rfl)
      rcases d with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> simp only [update_of_ne w, update_of_ne (old f), ct f, T.hint b rq' f]
    · rcases d with ⟨-, -, rfl, -⟩ | ⟨n, -⟩
      · simp only [update_self, same, add_comm y]
      · exact (n a).elim
  · have back (z : K'.set x ≠ none) : ∃ b rq', Full L' b rq' ∧
        x = rq'.rest.1 ++ w1Encode (highAt g A (update K'.pad (rq.rid, rq.k, i) p) b rq') := by
      obtain ⟨b, rq', f, w⟩ := T.set x z
      exact ⟨b, rq', more f, by rw [highAt_update (old f), w]⟩
    rcases d with ⟨a, ⟨out, rfl⟩, -⟩ | ⟨-, rfl, -⟩
    · by_cases w : x = rq.rest.1 ++ w1Encode (highAt g A (update K'.pad (rq.rid, rq.k, i) p) β rq)
      · exact ⟨β, rq, now a, w⟩
      · exact back (by simpa only [update_of_ne w] using z)
    · exact back z

/-! ## Answers -/
section Answer
variable {t : Token G} (e : L.token (β.rid, k, i) = some t) (n : ¬ t.spent) (ch : List (Request G × Challenge))
include e n
theorem later_spend : Later L { L.put (β.rid, k, i) { t with spent := true } with charged := ch ++ L.charged } :=
  later_put (fun u z => by rw [e] at z; cases z; exact n) rfl fun _ => id
theorem Tie.spend (T : Tie g A s L K K' Y) (b : t.bound ≠ none)
    (c : ∀ x ∈ ch, ∃ ct, Passed g A L K.seen K'.pad x.1 ct ∧ x.2 = sampleInBall (hAt g ct)) :
    Tie g A s { L.put (β.rid, k, i) { t with spent := true } with charged := ch ++ L.charged } K K' Y := by
  have l := later_spend e n ch
  refine { T with
    shut := fun x u z w => ?_, known := fun x u z w => ?_, shown := fun π => (T.shown π).imp_left (·.later l)
    said := fun π j rq' u m => ⟨(T.said π j rq' u m).1.later l, (T.said π j rq' u m).2⟩
    charged := fun x m => (List.mem_append.1 m).elim (c x) (T.charged x) }
  · by_cases a : x = (β.rid, k, i)
    · subst a
      simp only [Log.put, update_self, Option.some.injEq] at z; subst z
      exact (b w).elim
    · simp only [Log.put, update_of_ne a] at z; exact T.shut x u z w
  · by_cases a : x = (β.rid, k, i)
    · subst a
      simp only [Log.put, update_self, Option.some.injEq] at z; subst z
      exact T.known _ t e b
    · simp only [Log.put, update_of_ne a] at z; exact T.known x u z w
theorem not_closed (h : L.Inv) (c : L.Fits β) : ¬ Closed L (β.rid, k) := fun ⟨b, a1, a2, a3⟩ => by
  obtain rfl := c.2.2.2 b a1 a2
  obtain ⟨u, z, w⟩ := a3 i (signs h c e).2.1
  rw [e] at z; cases z; exact n w
omit n in
theorem full_of_done (h : L.Inv) (c : L.Fits β) (b : t.bound = some rq) (a : ∀ j ∈ (β.S \ G.C).erase i, Done L j rq) : Full L β rq := by
  obtain ⟨-, a2, a3⟩ := signs h c e
  refine ⟨⟨i, a2⟩, fun j m => ?_⟩
  by_cases z : j = i
  · exact z ▸ (a3 rq b).2
  · obtain ⟨u, x1, x2, -⟩ := a j (mem_erase.2 ⟨z, m⟩)
    rw [(Prod.mk.inj (a3 rq b).1).1] at x1
    exact ((signs h c x1).2.2 rq x2).2
/-- The two tests for the last response agree. -/
theorem Tie.tests (h : L.Inv) (T : Tie g A s L K K' Y) (c : L.Fits β) (b : t.bound = some rq) {ct}
    (p : Passed g A L K.seen K'.pad rq ct) :
    (∀ j ∈ (β.S \ G.C).erase i, ((rq.rid, rq.k), j, rq, ct) ∈ K.said) ↔ ∀ j ∈ (β.S \ G.C).erase i, (j, rq) ∈ K'.said := by
  refine ⟨fun a j m => ((T.shown _).resolve_left ?_).2 j rq ct (a j m), fun a j m => ?_⟩
  · rw [((signs h c e).2.2 rq b).1]; exact not_closed e n h c
  · have f := full_of_done e h c b fun j m => (T.back j rq (a j m)).elim fun u z => (T.said _ _ _ u z).1
    obtain ⟨u, z⟩ := T.back j rq (a j m)
    rwa [p.2 β f, ← (T.said _ _ _ u z).2.2 β f]
theorem closed_last (h : L.Inv) (c : L.Fits β) (b : t.bound = some rq) (a : ∀ j ∈ (β.S \ G.C).erase i, Done L j rq) :
    Closed { L.put (β.rid, k, i) { t with spent := true } with charged := ch ++ L.charged } (rq.rid, rq.k) := by
  obtain ⟨a1, -, a3⟩ := signs h c e
  refine ⟨β, a1, (Prod.mk.inj (a3 rq b).1).1.symm, fun j m => ?_⟩
  by_cases z : j = i
  · obtain ⟨z1, z2⟩ := Prod.mk.inj (a3 rq b).1
    exact ⟨_, by simp only [z, z1, z2, Log.put, update_self]; rfl, rfl⟩
  · exact ((a j (mem_erase.2 ⟨z, m⟩)).later (later_spend e n ch)).imp fun u w => ⟨w.1, w.2.2⟩
omit n in
theorem done_spend (h : L.Inv) (c : L.Fits β) (b : t.bound = some rq) :
    Done { L.put (β.rid, k, i) { t with spent := true } with charged := ch ++ L.charged } i rq := by
  obtain ⟨z1, z2⟩ := Prod.mk.inj ((signs h c e).2.2 rq b).1
  exact ⟨{ t with spent := true }, by simp only [z1, z2, Log.put, update_self], b, rfl⟩
end Answer
theorem Tie.say (T : Tie g A s L K K' Y) (d : Done L i rq) {ct} (p : Passed g A L K.seen K'.pad rq ct) (z : Share G) (ow) :
    Tie g A s L { K with
      said := ((rq.rid, rq.k), i, rq, ct) :: K.said, owed := ow, shown := update K.shown (rq.rid, rq.k) (K.shown (rq.rid, rq.k) + z) }
      { K' with shown := update K'.shown (rq.rid, rq.k) (K'.shown (rq.rid, rq.k) + z), said := (i, rq) :: K'.said } Y := by
  refine { T with shown := fun π => (T.shown π).imp_right fun a => ⟨?_, fun j r u m => ?_⟩, back := fun j r m => ?_, said := fun π j r u m => ?_ }
  · by_cases w : π = (rq.rid, rq.k)
    · subst w; simp only [update_self, a.1]
    · simp only [update_of_ne w, a.1]
  · rcases List.mem_cons.1 m with m | m
    · cases m; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (a.2 j r u m)
  · rcases List.mem_cons.1 m with m | m
    · cases m; exact ⟨ct, List.mem_cons_self⟩
    · exact (T.back j r m).imp fun _ => List.mem_cons_of_mem _
  · rcases List.mem_cons.1 m with m | m
    · cases m; exact ⟨d, p⟩
    · exact T.said π j r u m
theorem Tie.close (T : Tie g A s L K K' Y) (d : Done L i rq) {ct} (p : Passed g A L K.seen K'.pad rq ct) (c : Closed L (rq.rid, rq.k))
    (z : Share G) (ow) : Tie g A s L { K with
      said := ((rq.rid, rq.k), i, rq, ct) :: K.said, owed := ow, shown := update K.shown (rq.rid, rq.k) z } K' Y := by
  refine { T with shown := fun π => ?_, back := fun j r m => (T.back j r m).imp fun _ => List.mem_cons_of_mem _, said := fun π j r u m => ?_ }
  · by_cases w : π = (rq.rid, rq.k)
    · exact .inl (w ▸ c)
    · refine (T.shown π).imp_right fun a => ⟨by simp only [update_of_ne w, a.1], fun j r u m => a.2 j r u ?_⟩
      exact (List.mem_cons.1 m).resolve_left fun m => w (congrArg (·.1) m)
  · rcases List.mem_cons.1 m with m | m
    · cases m; exact ⟨d, p⟩
    · exact T.said π j r u m

/-! ## The end -/
theorem Tie.unset (h : L.Inv) (T : Tie g A s L K K' Y) {w} {f : Output w} {ok x} (W : Wins f ok x L) (i₀ L') :
    unset f ok x i₀ L' (K', Y) := by
  obtain ⟨ok, inj, few, within⟩ := W
  refine ⟨ok, ?_, fun j F => ?_⟩
  · by_contra n
    choose b r full pt using fun i => T.set _ (not_exists.1 n i)
    have both (i) : (x i).1 = (r i).rest.1 ∧ (x i).2.1 = highAt g A K'.pad (b i) (r i) :=
      (List.append_inj' (pt i) (by rw [length_w1Encode, length_w1Encode])).imp_right fun z => w1Encode_injective z
    have one : Injective r := fun i i' z => inj <| by
      have : b i = b i' := (full i).eq h (h.shapes _ ((full i').shape h).1) (z ▸ ((full i').shape h).2.1)
      simp only [(both _).2, this, z]
    refine few.not_ge (le_trans ?_ (Set.encard_le_encard (s := Set.range r) ?_))
    · rw [← Set.image_univ, one.injOn.encard_image, Set.encard_univ]; simp
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨b i, full i⟩, i, (both i).1.symm⟩
  · let c (rq : Request G) : ℕ := (K'.hint rq).elim 0 fun h => if h.1 = 0 then 0 else ShortLived.charge h.1 j
    have load (rq) : c rq = 0 ∨ ∃ β, Full L β rq ∧ c rq ≤ G.load (sampleInBall (hAt g (ctAt g A K'.pad β rq))) j := by
      by_cases z : K'.hint rq = none
      · exact .inl (by simp only [c, z, Option.elim])
      · obtain ⟨β, f⟩ := T.hinted rq z
        refine .inr ⟨β, f, ?_⟩
        simp only [c, T.hint β rq f, Option.elim, hintAt, clip, Setting.load]
        split_ifs <;> simp_all
    refine le_trans (sum_filter_ne_zero (f := c) F).ge (within j _ c (fun rq m => ?_) (fun rq => ?_) fun e m => ?_)
    · exact ((load rq).resolve_left (mem_filter.1 m).2).imp fun _ a => a.1
    · rcases load rq with z | ⟨β, -, z⟩
      · exact z.le.trans (Nat.zero_le _)
      · refine z.trans ?_
        unfold Setting.load
        split_ifs with p
        exacts [p j, Nat.zero_le _]
    · rcases load e.1 with z | ⟨β, f, z⟩
      · exact z.le.trans (Nat.zero_le _)
      · obtain ⟨u, p, w⟩ := T.charged e m
        rwa [w, p.2 β f]
end HelpedWhiteout.Sessions.Store
