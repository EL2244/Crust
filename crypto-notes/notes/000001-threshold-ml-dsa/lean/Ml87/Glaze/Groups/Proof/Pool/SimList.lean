import Ml87.Glaze.Groups.Proof.Pool.SimListRel
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimList` for keys on small groups.
/-! # The last hop at Toss -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ ν} {t : Right Γ ν} {i : Party Γ.ρ} {id : Sid} {p : Seat Γ}
  {c : Late Γ} {L : Party Γ.ρ → Listed} {x : B32}

/-- Once all honest members have tossed, all their secrets are shown. -/
theorem seen_all {u : Up Γ} {z : SecSt Γ} {S : Finset (Party Γ.ρ)} (seen : ∀ l y, z.seen ((id, l), y) ≠ z.table ((id, l), y) → l ∉ C ∧ ∃ p ∈ u.seats l id, p.step = 1)
    (all : ∀ l ∈ S \ C, ∃ p' ∈ u.seats l id, 2 ≤ p'.step ∧ onSet S p'.lines = onSet S L) {l} (hl : l ∈ S) (y) : z.seen ((id, l), y) = z.table ((id, l), y) :=
  by_contra fun e => by
    obtain ⟨a, p', hp', b⟩ := seen l y e
    obtain ⟨p'', a', b', -⟩ := all l (mem_sdiff.2 ⟨hl, a⟩)
    rw [Option.mem_unique a' hp'] at b'; omega
theorem Seats.shown (S : Seats C s) (l y) (e : s.sec.seen ((id, l), y) ≠ s.sec.table ((id, l), y)) : l ∉ C ∧ ∃ p ∈ s.up.seats l id, p.step = 1 :=
  let ⟨_, p, hp, b⟩ := S.secrets.seen _ e; ⟨(S.sat _ _ _ hp).honest.1, p, hp, b⟩
theorem Rel.held_iff (R : Rel C k s t) {S : Finset (Party Γ.ρ)} : (∀ l ∈ S \ C, ∃ p' ∈ (t.st l).2 id, 2 ≤ p'.step ∧ onSet S p'.lines = onSet S L) ↔
    ∀ l ∈ S \ C, ∃ p' ∈ s.up.seats l id, 2 ≤ p'.step ∧ onSet S p'.lines = onSet S L := forall₂_congr fun l m => by
  rw [R.parties.stand l (mem_sdiff.1 m).2]
  dsimp only
  cases s.up.seats l id <;> simp [roundOf]
/-- A refused Toss completes no list. -/
theorem Rel.idle (Qa Qs : ℕ) (R : Rel C k s t) (hp : s.up.seats i id = some p) (tr) :
    lawWith (lowL C) (completing C tr id p s.up) s.2.2.2 = .pure (s.up, s.2.2.2) ∧
    lawWith (checkHost Qa Qs) (complete C k t.st id (roundOf C s i id p) t.stand) t.2 = .pure (t.stand, t.2) := by
  have S := R.seats
  rw [completing_eq C _ _ _ _ _ S.no_tag, complete, dif_neg, dif_neg]
  · exact ⟨rfl, rfl⟩
  · rintro ⟨nl, all, sd, h⟩
    obtain ⟨l, hl, no⟩ := S.secrets.stuck i id p hp (R.tables.lists ▸ nl) (R.held_iff.1 all)
    exact no _ ((congrFun R.tables.pool _).symm.trans (h l hl))
  · rintro ⟨nl, all, sd, h⟩
    obtain ⟨l, hl, no⟩ := S.secrets.stuck i id p hp nl all
    exact no _ ((seen_all S.shown all hl _).symm.trans (h l hl))
/-- After Toss both sides test one condition on the list, and set one toss. -/
theorem Rel.completes (Qa Qs : ℕ) (R : Rel C k s t) (hp : s.up.seats i id = some p) (hc : s.coin.coins id = some c)
    (ok : p.step = 1 ∧ L i = p.own ∧ ∀ l ∈ p.set, (L l).nodes.length = p.order.blocks) (hx : s.sec.names (id, i) = some x) {o}
    (ho : s.hash k.pk.encode = some o) (htr : s.up.tr = some (take 64 o)) :
    let st := t.second i id (roundOf C s i id p) L
    Coupled (fun r r' => Left.Bad ((s.1, s.hash, r.1, r.2) : Left Γ ν) ∨ Rel C k (s.1, s.hash, r.1, r.2) ((t.log, st, r'.1), r'.2)) 1 0
      (lawWith (lowL C) (completing C (take 64 o) id { p with step := 2, lines := L } (s.up.listed i id p L)) (s.second i id p L c x s.up.lists s.toss).2.2.2)
      (lawWith (checkHost Qa Qs) (complete C k st id { roundOf C s i id p with step := 2, lines := L } { t.stand with
        ideal := (update t.stand.ideal.1 id (some (sealedBy c i (onSet p.set L))), accepting t.stand.ideal.2 id p.set L) }) t.2) := by
  intro st
  have S := R.seats
  have seats : (∀ l ∈ p.set \ C, ∃ p' ∈ (st l).2 id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set L) ↔
      ∀ l ∈ p.set \ C, ∃ p' ∈ (s.up.listed i id p L).seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set L := forall₂_congr fun l m => by
    by_cases e : l = i
    · subst e; simp [st, Up.listed, Up.sit]
    · rw [show st l = t.st l from update_of_ne e .., R.parties.stand l (mem_sdiff.1 m).2, show (s.up.listed i id p L).seats l id = _ from sit_party _ _ _ _ e]
      dsimp only
      cases s.up.seats l id <;> simp [roundOf]
  have same (all : ∀ l ∈ p.set \ C, ∃ p' ∈ (s.up.listed i id p L).seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set L) :
      (fun sd : Party Γ.ρ → B32 => ∀ l ∈ p.set, t.stand.table (.tossCommit id l (sd l)) = some (L l).commit) =
      fun sd => ∀ l ∈ p.set, (s.second i id p L c x s.up.lists s.toss).sec.seen ((id, l), sd l) = some (L l).commit := by
    refine funext fun sd => propext (forall₂_congr fun l m => ?_)
    rw [R.tables.pool, seen_all (fun l y e => ?_) all m]
    · rfl
    by_cases a : l = i
    · subst a; cases ((S.second_here hp hc ok hx _ _).seen y e).2
    · obtain ⟨b, p', hp', one⟩ := S.shown l y fun b => e ((update_of_ne (by simp [a]) ..).trans b)
      exact ⟨b, p', (sit_party _ _ _ _ a).trans hp', one⟩
  have nl : s.up.lists id = none := S.no_list hc ((S.set_eq hp hc) ▸ (S.sat i id p hp).honest.2.1) (S.sat i id p hp).honest.1 fun a ha => by
    rw [Option.mem_unique ha hp]; omega
  rw [completing_eq C _ _ _ _ _ (by exact S.no_tag)]
  split
  next h =>
    have h' : t.stand.lists id = none ∧ _ ∧ ∃ sd : Party Γ.ρ → B32, ∀ l ∈ p.set,
      t.stand.table (.tossCommit id l (sd l)) = some (L l).commit := ⟨R.tables.lists ▸ h.1, seats.2 h.2.1, same h.2.1 ▸ h.2.2⟩
    obtain ⟨q, hq, P⟩ := R.pooled hp hc
    rw [complete_eq C Qa Qs k (p := { roundOf C s i id p with step := 2, lines := L }) (by exact h') (fun l b => (R.logs.corrupt l).1.2 b) hq
      (P.set.trans (S.set_eq hp hc)) (by simpa [S.no_tag nl] using P.tossed.1) (fun l b => (P.cheaters l b).1.2 (.inr nl)) (fun l m => by
        obtain ⟨p', a, b, -⟩ := h.2.1 l m
        obtain ⟨rfl, -, -⟩ | ⟨-, e⟩ := sit_cases a
        · simp [P.honest l (mem_sdiff.1 m).2, hp, ok.1]
        · simp [P.honest l (mem_sdiff.1 m).2, e, show 1 ≤ p'.step by omega]) ((R.tables.hash _).trans ho)]
    have pick : h'.2.2.choose = h.2.2.choose := by congr 1; exact same h.2.1
    refine coupled_maps _ fun y _ => or_iff_not_imp_left.2 fun good => ?_
    have := R.completed hp hc ok hx h.2.1 (sd := h'.2.2.choose) (fun l hl => (congrFun R.tables.pool _).symm.trans (h'.2.2.choose_spec l hl)) htr hq y
    rw [← pick] at good ⊢
    exact this good
  next h =>
    rw [complete, dif_neg]
    · refine Coupled.pure (.inr (R.second hp hc ok hx fun all => ?_))
      by_contra! e
      choose! sd hsd using e
      exact h ⟨nl, all, same all ▸ ⟨sd, fun l hl => (congrFun R.tables.pool _).trans (hsd l hl)⟩⟩
    · exact fun h' => h ⟨nl, seats.1 h'.2.1, same (seats.1 h'.2.1) ▸ h'.2.2⟩
theorem onToss : OnToss := by
  rintro Γ ν C Qa Qs k x - - hx s t R
  split at hx
  swap; · cases hx
  rename_i i run id L
  by_cases g : Runs C Qa Qs s.log i run (.inr (.toss id L))
  swap
  · rw [left_refused C Qa Qs k g, right_refused C Qa Qs k (R.log ▸ g)]
    exact Coupled.pure (.inr ⟨rfl, R⟩)
  have st := R.parties.stand i g.1
  rcases hp : s.up.seats i id with _ | p
  · rw [left_list_none C Qa Qs k s g hp, right_list_none C Qa Qs k t (R.log ▸ g) (by simp [st, hp])]
    exact Coupled.pure (.inr ⟨rfl, R.logged ..⟩)
  obtain ⟨c, hc, -, -, taken, -⟩ := (R.seats.sat i id p hp).coins
  rw [left_list C Qa Qs k s g hp R.tables.tr, right_list C Qa Qs k t (R.log ▸ g) (p := roundOf C s i id p) (by simp [st, hp])
    (by rw [R.tables.ideal]; exact hc) taken, ro_eq, ro_eq, show (t.st i).1.1 = k by rw [st], R.tables.hash, PMF.bind_map, PMF.bind_map]
  refine Coupled.bind' (coupled_support (Coupled.refl _) fun a ha b e => (⟨e, ha⟩ : a = b ∧ a ∈ _)) fun o _ e => ?_
  obtain ⟨rfl, ho⟩ := e
  have R₁ (y) := ((R.logged i run (.toss id L) y).hash (peek_eq ho)).keyHash (update_self ..)
  simp only [Function.comp_apply]
  by_cases h : p.step = 1 ∧ L i = p.own ∧ ∀ l ∈ p.set, (L l).nodes.length = p.order.blocks
  · have H := (R.seats.here hp).names
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (H.1.2 h.1.ge)
    obtain rfl : x = (roundOf C s i id p).secret := by simp [roundOf, hx]
    rw [pooling_list C _ _ h hc taken hx (H.2 h.1.ge).1, PMF.map_comp, if_pos (c := (roundOf C s i id p).step = 1 ∧ _) (by exact h)]
    have c := (R₁ (.secret (roundOf C s i id p).secret)).completes Qa Qs (i := i) (id := id) (p := p) (L := L) hp hc h hx (o := o) (update_self ..) rfl
    exact Coupled.map (coupled_mono c fun r r' e => e.imp_right fun e => ⟨rfl, e⟩)
  · have c := (R₁ (.inner .refused)).idle Qa Qs (i := i) (id := id) (p := p) hp (take 64 o)
    rw [pooling_list_not C _ _ h, PMF.map_comp, if_neg (c := (roundOf C s i id p).step = 1 ∧ _) (by exact h)]
    erw [c.1, c.2, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure (.inr ⟨rfl, R₁ _⟩)

end Glaze.Game.Joined.Hybrid
