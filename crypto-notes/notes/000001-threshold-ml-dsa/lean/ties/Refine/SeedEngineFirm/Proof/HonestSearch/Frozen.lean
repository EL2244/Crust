import Refine.SeedEngineFirm.Proof.HonestSearch.Settled
/-! # What a message has read stays -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
variable {P : Plan} {x y : Member} {aes : Cipher} {k : keys.Keys}
variable {m m' m'' : Mem} {s d p : ℕ} {A : ℕ → Prop}

/-- Each shown wire has one place and one mask. -/
def Once (P : Plan) : Prop := ∀ p < P.steps.val.length, ∀ q < P.steps.val.length, ∀ a ∈ moves (step P p), ∀ b ∈ moves (step P q),
  a.2.val = b.2.val → a.1.val = b.1.val
theorem once_of (h : FirmOk P) (o : Dispute.OwnWires P) : Once P := fun p hp q hq a ha b hb e => by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (has_public h hp)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (has_public h hq)
  exact congrArg (·.1) (List.inj_on_of_nodup_map o (mem_given.2 ⟨p, hp, a, ha, u, hu, rfl⟩) (mem_given.2 ⟨q, hq, b, hb, v, hv, rfl⟩) e)
/-- m' after d replies keeps what message s has read in m, and a moved mask lies in its wire. -/
structure Frozen (P : Plan) (s d : ℕ) (m m' : Mem) : Prop where
  points : ∀ w, SeedEngineFirm.Proof.Safe.Free P w → (node P w).ready.val < s → (Late P w → ∀ l ∈ P.link, l.after.val + 4 < s) → m'.points w = m.points w
  publics : ∀ p < P.steps.val.length, (step P p).round.val < s → ∀ u ∈ (step P p).public, m'.publics u.val = m.publics u.val
  blinds : rounds P ≤ s + 1 → ∀ w, DrawnFrom P w .Blind → m'.points w = m.points w
  masks : ∀ p < P.steps.val.length, (step P p).round.val = s → ∀ a ∈ moves (step P p), ∀ u ∈ (step P p).public,
    if s ≤ d then m'.points a.2.val = (m.points a.1.val).add (m'.publics u.val) else m'.points a.1.val = m.points a.1.val
theorem Frozen.refl (h : d < s) : Frozen P s d m m := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => by rw [if_neg h.not_ge]⟩
theorem free_blind (b : P.run = false) {w} (f : SeedEngineFirm.Proof.Safe.Free P w) (k : DrawnFrom P w .Blind) : False := by
  have t := f.2.2 (drawn_of k)
  unfold SeedEngineFirm.Proof.Safe.Early at t
  rw [if_neg (by simp [b])] at t
  obtain ⟨G, i, e, u⟩ := k
  rcases t with ⟨G', i', e', u'⟩ | ⟨G', i', e', u'⟩ <;> rcases e with e | e <;> rcases e' with e' | e' <;> rw [e] at e' <;> cases e' <;>
    rw [u] at u' <;> cases u'
/-- The wires that a step after message s may write. -/
def Later (P : Plan) (s w : ℕ) : Prop := (Local (node P w).op ∨ (node P w).op = .Given) ∧ (s ≤ (node P w).ready.val ∨
  Late P w ∧ ∃ l ∈ P.link, s ≤ l.after.val + 4) ∨ DrawnFrom P w .Blind ∧ s + 1 < rounds P
theorem Frozen.later (h : FirmOk P) (b : P.run = false) (f : Frozen P s d m m') (sd : s ≤ d) (w : ∀ w, ¬ Later P s w → m''.points w = m'.points w)
    (u : ∀ p < P.steps.val.length, ∀ u ∈ (step P p).public, m''.publics u.val = m'.publics u.val) : Frozen P s d m m'' := by
  refine ⟨fun a fa r l => (w a ?_).trans (f.points a fa r l), fun p hp r a ha => (u p hp a ha).trans (f.publics p hp r a ha),
    fun r a k => (w a ?_).trans (f.blinds r a k), fun p hp r a ha v hv => ?_⟩
  · rintro (⟨-, t | ⟨t, c, hc, le⟩⟩ | t)
    exacts [by omega, by have := l t c hc; omega, free_blind b fa t.1]
  · obtain ⟨G, i, e, -⟩ := id k
    rintro (⟨t | t, -⟩ | t)
    exacts [by rcases e with e | e <;> simp [e, Local] at t, by rcases e with e | e <;> simp [e] at t, by omega]
  · have := f.masks p hp r a ha v hv
    have sh := ((flows h).wires p hp a ha).2.2.1
    rw [if_pos sd] at this ⊢
    rw [w _ ?_, u p hp v hv, this]
    rintro (⟨t | t, -⟩ | ⟨⟨G, i, e | e, -⟩, -⟩) <;> simp_all [Local]
theorem fresh_later {y : Party} (h : FirmOk y.plan) (q : Queued y.plan y.waiting) (sd : s ≤ y.done) {w} (t : Fresh y w) : Later y.plan s w := by
  rcases t with t | ⟨t, l⟩
  · obtain ⟨e, l⟩ := q _ _ t; exact .inl ⟨.inl l, .inl (e ▸ sd)⟩
  · obtain ⟨c, hc, e⟩ := id t
    exact .inl ⟨.inr (late_given h t l), .inr ⟨l, c, hc, by omega⟩⟩

/-! ## Replies -/
theorem shows_same (e : Vec) (m : Mem) {w} (n : ∀ a ∈ moves (step P p), w ≠ a.1.val ∧ w ≠ a.2.val) : (shows P p e m).points w = m.points w := by
  simp only [shows]
  change (List.foldl _ m (moves (step P p))).points w = _
  refine List.foldlRecOn (motive := fun a : Mem => a.points w = m.points w) _ _ rfl fun c hc a ha => ?_
  dsimp only
  rw [update_of_ne (n a ha).2, ← hc]
  split; rfl
  exact update_of_ne (n a ha).1 ..
theorem shows_publics (e : Vec) (m : Mem) : (shows P p e m).publics = put (step P p).public e m.publics := by
  simp only [shows]
  congr 1
  exact List.foldlRecOn (motive := fun a : Mem => a.publics = m.publics) _ _ rfl fun c hc a ha => hc
theorem shows_out (F : Flows P) (O : Once P) (hp : p < P.steps.val.length) (e : Vec) (m : Mem) {a} (ha : a ∈ moves (step P p)) :
    (shows P p e m).points a.2.val = (m.points a.1.val).add e := by
  have ne : ∀ b ∈ moves (step P p), ∀ c ∈ moves (step P p), b.2.val ≠ c.1.val := fun b hb c hc t =>
    (F.mask_op hp hc).1 (t ▸ (F.wires p hp b hb).2.2.1)
  have one := O p hp p hp
  have nd := F.nodup p hp
  simp only [shows]
  change (List.foldl _ m (moves (step P p))).points _ = _
  generalize moves (step P p) = l at ha ne one nd
  induction l generalizing m with
  | nil => cases ha
  | cons b l ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    rcases List.mem_cons.1 ha with rfl | ha'
    · rw [List.foldl_cons]
      refine List.foldlRecOn (motive := fun c : Mem => c.points a.2.val = (m.points a.1.val).add e) _ _ (update_self ..) fun c hc u hu => ?_
      have t : a.2.val ≠ u.2.val := fun t => n1 (List.mem_map.2 ⟨u, hu, UScalar.eq_of_val_eq (one a ha u (.tail _ hu) t).symm⟩)
      dsimp only
      rw [update_of_ne t, ← hc]
      split; rfl
      exact update_of_ne (ne a ha u (.tail _ hu)) ..
    · rw [List.foldl_cons, ih _ ha' (fun u hu v hv => ne u (.tail _ hu) v (.tail _ hv)) (fun u hu v hv => one u (.tail _ hu) v (.tail _ hv)) n2]
      have t : a.1.val ≠ b.1.val := fun t => n1 (List.mem_map.2 ⟨a, ha', UScalar.eq_of_val_eq t⟩)
      dsimp only
      rw [update_of_ne (ne b (.head _) a ha).symm]
      split; rfl
      rw [update_of_ne t]
theorem put_ne {o : Option Public} {e f u} (h : ∀ a ∈ o, a.val ≠ u) : put o e f u = f u := by
  cases o; rfl
  exact update_of_ne (h _ rfl).symm ..
/-- The replies of a list of places, each once. -/
theorem shows_all (h : FirmOk P) (O : Once P) (l : List (ℕ × Vec)) (hl : ∀ q ∈ l, q.1 < P.steps.val.length) (nd : (l.map (·.1)).Nodup) (m : Mem) :
    let z := l.foldl (fun m q => shows P q.1 q.2 m) m
    (∀ u, (∀ q ∈ l, ∀ a ∈ (step P q.1).public, a.val ≠ u) → z.publics u = m.publics u) ∧
    (∀ w, (∀ q ∈ l, ∀ a ∈ moves (step P q.1), w ≠ a.1.val ∧ w ≠ a.2.val) → z.points w = m.points w) ∧
    ∀ q ∈ l, ∀ u ∈ (step P q.1).public, z.publics u.val = q.2 ∧ ∀ a ∈ moves (step P q.1), z.points a.2.val = (m.points a.1.val).add q.2 := by
  have F := flows h
  induction l generalizing m with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, nofun⟩
  | cons b l ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    obtain ⟨i1, i2, i3⟩ := ih (fun q hq => hl q (.tail _ hq)) n2 (shows P b.1 b.2 m)
    have hb := hl b (.head _)
    have apart : ∀ q ∈ l, q.1 ≠ b.1 := fun q hq t => n1 (List.mem_map.2 ⟨q, hq, t⟩)
    refine ⟨fun u n => (i1 u fun q hq => n q (.tail _ hq)).trans (by rw [shows_publics, put_ne (n b (.head _))]),
      fun w n => (i2 w fun q hq => n q (.tail _ hq)).trans (shows_same _ _ (n b (.head _))), fun q hq u hu => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · refine ⟨(i1 _ fun c hc a ha t => apart c hc ((h.fresh _ hb u hu).2 _ (hl c (.tail _ hc)) (by rw [← UScalar.eq_of_val_eq t]; exact ha))).trans
        (by rw [shows_publics, Option.mem_def.1 hu]; simp [put]), fun a ha => (i2 _ fun c hc v hv => ⟨fun t => ?_, fun t => ?_⟩).trans
          (shows_out F O hb _ _ ha)⟩
      · exact (F.mask_op (hl c (.tail _ hc)) hv).1 (t ▸ (F.wires _ hb a ha).2.2.1)
      · exact apart c hc (F.once _ (hl c (.tail _ hc)) _ hb v hv a ha (O _ hb _ (hl c (.tail _ hc)) a ha v hv t).symm)
    · refine ⟨(i3 q hq u hu).1, fun a ha => ((i3 q hq u hu).2 a ha).trans ?_⟩
      rw [shows_same _ _ fun v hv => ⟨fun t => apart q hq (F.once _ (hl q (.tail _ hq)) _ hb a ha v hv t),
        fun t => (F.mask_op (hl q (.tail _ hq)) ha).1 (t ▸ (F.wires _ hb v hv).2.2.1)⟩]
theorem after_all (h : FirmOk x.plan) (O : Once x.plan) (hd : x.done < rounds x.plan) {reply}
    (ok : ¬ ∃ i < (places x.plan (x.done + 1)).length, x.openedAt reply i = none) : ∃ l : List (ℕ × Vec), let z := x.afterPlaces reply
    l.map (·.1) = places x.plan (x.done + 1) ∧ (∀ q ∈ l, q.1 < x.plan.steps.val.length ∧ (step x.plan q.1).round.val = x.done + 1) ∧
    (∀ u, (∀ q ∈ l, ∀ a ∈ (step x.plan q.1).public, a.val ≠ u) → z.publics u = x.mem.publics u) ∧
    (∀ w, (∀ q ∈ l, ∀ a ∈ moves (step x.plan q.1), w ≠ a.1.val ∧ w ≠ a.2.val) → z.points w = x.mem.points w) ∧
    ∀ q ∈ l, ∀ u ∈ (step x.plan q.1).public, z.publics u.val = q.2 ∧ ∀ a ∈ moves (step x.plan q.1), z.points a.2.val = (x.mem.points a.1.val).add q.2 := by
  have mem {p : ℕ} := h.mem_places (r := x.done + 1) (by omega) hd (p := p)
  let l := (List.range (places x.plan (x.done + 1)).length).map fun i => ((places x.plan (x.done + 1))[i]!, ((x.openedAt reply i).getD default).1)
  have e1 : l.map (·.1) = places x.plan (x.done + 1) := List.ext_getElem (by simp [l]) fun i a c => by simp [l, List.getElem?_eq_getElem c]
  have inl : ∀ q ∈ l, q.1 < x.plan.steps.val.length ∧ (step x.plan q.1).round.val = x.done + 1 := fun q hq => mem.1 (e1 ▸ List.mem_map_of_mem hq)
  have := shows_all h O l (fun q hq => (inl q hq).1) (e1 ▸ (h.places_sorted (by omega) hd).imp Nat.ne_of_lt) x.mem
  rw [show List.foldl _ x.mem l = x.afterPlaces reply by
    rw [Member.afterPlaces, List.takeWhile_eq_self_iff.2 fun i hi => Option.isSome_iff_ne_none.2 fun c => ok ⟨i, List.mem_range.1 hi, c⟩,
      List.foldl_map]] at this
  exact ⟨l, e1, inl, this⟩
theorem Frozen.taken (h : FirmOk x.plan) (b : x.plan.run = false) (O : Once x.plan) (hd : x.done < rounds x.plan) {reply}
    (ok : ¬ ∃ i < (places x.plan (x.done + 1)).length, x.openedAt reply i = none) (f : Frozen x.plan s x.done m x.mem) (sd : s ≤ x.done + 1) :
    Frozen x.plan s (x.done + 1) m (x.afterPlaces reply) := by
  have F := flows h
  have mem {p : ℕ} := h.mem_places (r := x.done + 1) (by omega) hd (p := p)
  obtain ⟨l, e1, inl, i1, i2, i3⟩ := after_all h O hd ok
  have pub : ∀ p < x.plan.steps.val.length, (step x.plan p).round.val ≤ x.done → ∀ u ∈ (step x.plan p).public, _ := fun p hp r u hu =>
    i1 u.val fun q hq a ha t => by
      have e := (h.fresh p hp u hu).2 _ (inl q hq).1 (by rw [← UScalar.eq_of_val_eq t]; exact ha)
      have := (inl q hq).2
      rw [e] at this; omega
  refine ⟨fun w fw r lt => (i2 w fun q hq a ha => ⟨fun t => ?_, fun t => ?_⟩).trans (f.points w fw r lt),
    fun p hp r u hu => (pub p hp (by omega) u hu).trans (f.publics p hp r u hu),
    fun r w k => (i2 w fun q hq a ha => ⟨fun t => ?_, fun t => ?_⟩).trans (f.blinds r w k), fun p hp r a ha u hu => ?_⟩
  · exact absurd (fw.2.1 _ _ (inl q hq).1 a ha t.symm) (lt_irrefl _)
  · have e := (F.wires _ (inl q hq).1 a ha).2.2.2.1
    have := (inl q hq).2
    rw [t, e] at r; omega
  · exact absurd (blind_left h b k _ _ (inl q hq).1 a ha t.symm) (lt_irrefl _)
  · obtain ⟨G, i, e, -⟩ := k
    have := (F.wires _ (inl q hq).1 a ha).2.2.1
    rw [← t] at this
    rcases e with e | e <;> rw [e] at this <;> cases this
  have k := f.masks p hp r a ha u hu
  rw [if_pos sd]
  split at k
  · rw [pub p hp (by omega) u hu, ← k]
    refine i2 _ fun q hq c hc => ⟨fun t => (F.mask_op (inl q hq).1 hc).1 (t ▸ (F.wires p hp a ha).2.2.1), fun t => ?_⟩
    have e1 := (F.wires p hp a ha).2.2.2.1
    have e2 := (F.wires _ (inl q hq).1 c hc).2.2.2.1
    have := (inl q hq).2
    rw [t, e2] at e1
    rw [e1] at this; omega
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (e1 ▸ mem.2 ⟨hp, by omega⟩ : p ∈ l.map (·.1))
    rw [(i3 q hq u hu).2 a ha, (i3 q hq u hu).1, k]

/-! ## One step -/
/-- A step after c tests and d replies keeps what the claims in work read. -/
def Still (P : Plan) (c d : ℕ) (m m' : Mem) : Prop := (∀ w, SeedEngineFirm.Proof.Safe.Free P w → ((node P w).ready.val < c ∧
    (Late P w → ∀ l ∈ P.link, l.after.val + 4 < c) ∨ Batch.Proof.Safe.IsDrawn P w ∨ (node P w).op = .Shown ∧ (node P w).ready.val ≤ d) → m'.points w = m.points w) ∧
  ∀ p < P.steps.val.length, (step P p).round.val ≤ d → ∀ u ∈ (step P p).public, m'.publics u.val = m.publics u.val
theorem still_later (b : P.run = false) (w : ∀ w, ¬ Later P d w → m'.points w = m.points w)
    (u : ∀ p < P.steps.val.length, ∀ u ∈ (step P p).public, m'.publics u.val = m.publics u.val) : Still P d d m m' := by
  refine ⟨fun a fa r => w a ?_, fun p hp _ => u p hp⟩
  rintro (⟨o, t⟩ | t)
  · rcases r with ⟨r, l⟩ | ⟨G, i, e | e⟩ | ⟨e, -⟩
    · rcases t with t | ⟨t, c, hc, le⟩
      exacts [by omega, by have := l t c hc; omega]
    all_goals rcases o with o | o <;> simp [e, Local] at o
  · exact free_blind b fa t.1
theorem still_taken (h : FirmOk x.plan) (O : Once x.plan) (hd : x.done < rounds x.plan) {reply}
    (ok : ¬ ∃ i < (places x.plan (x.done + 1)).length, x.openedAt reply i = none) : Still x.plan (x.done + 1) x.done x.mem (x.afterPlaces reply) := by
  have F := flows h
  obtain ⟨l, -, inl, i1, i2, -⟩ := after_all h O hd ok
  refine ⟨fun w fw r => i2 w fun q hq a ha => ⟨fun t => absurd (fw.2.1 _ _ (inl q hq).1 a ha t.symm) (lt_irrefl _), fun t => ?_⟩,
    fun p hp r u hu => i1 u.val fun q hq a ha t => ?_⟩
  · obtain ⟨-, -, sh, e, -⟩ := F.wires _ (inl q hq).1 a ha
    have := (inl q hq).2
    rw [t, e] at r
    rcases r with r | ⟨G, i, c | c⟩ | r
    exacts [by omega, (nomatch sh.symm.trans c), (nomatch sh.symm.trans c), by omega]
  · have e := (h.fresh p hp u hu).2 _ (inl q hq).1 (by rw [← UScalar.eq_of_val_eq t]; exact ha)
    have := (inl q hq).2
    rw [e] at this; omega

end Refine.SeedEngineFirm.Proof.Bridge
