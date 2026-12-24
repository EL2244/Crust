import Graupel.Moves.Proof.SoundSwap
/-! # Capsules and the pair keys of a run -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

/-- A machine that keeps a share reads its own place and the places of members. -/
theorem Keeps.near (b : Base C w) {o} (h : Keeps w.v s o) {j : Party} (a : j = s.2 ∨ j.val < L.n s.1) : ¬ w.v.Stray s j := by
  unfold Vault.Stray
  cases e : w.v.origin s with
  | none => simpa using h.2 e
  | some x =>
    obtain ⟨u, v, -⟩ := origin_size b e
    simp only [Option.elim, u, not_le]
    exact a.elim (· ▸ v) id
/-- A capsule that was opened was made before, if it was made for an honest machine. -/
theorem made_before {l t : List (Mark L kem.CT)} (n : ¬ Ever l Steady.Rare) {c k a d} (o : .opened d c :: t <:+ l)
    (m : .event (.wrapped c k a d true) ∈ l) : .event (.wrapped c k a d true) ∈ t := by
  obtain ⟨u, rfl⟩ := o
  rcases List.mem_append.1 m with m | m
  · obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem m
    exact absurd ⟨_, u₂ ++ .opened d c :: t, ⟨u₁, by simp⟩, .inr (.inl ⟨c, k, a, d, k, a, d, rfl, .inr (by simp)⟩)⟩ n
  · simpa using m
/-- The state with the warning on an odd call. -/
theorem Quiet.warn (w : World E L kem) (t : List (Mark L kem.CT)) : Quiet w { w with l := t ++ w.l } :=
  ⟨⟨⟨List.suffix_append .., List.Subset.refl _, List.suffix_refl _, List.Subset.refl _, subset_rfl, fun _ => rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
theorem read_uses {ek u k} {x : PrfIn kem.CT} {y h} (R : needs C s ek (.prf u k x) w y w') (l : w.v.label s u = some h)
    (n : ∀ c d, x ≠ .coinKey c d) : ∃ b, .used h k x b ∈ w'.v.log := by
  by_cases a : w.v.Hidden h
  · exact ⟨true, (read_adds R).2.2.2.2 h l a n⟩
  · simp only [needs, l, if_neg a] at R
    exact ⟨false, by rw [R.1]; simp [World.note, Vault.note]⟩
theorem Linked.spell {k me : Number} {y : Entry L kem.CT} {z got tid d low high} (e₁ : y.o.me = me) (e₂ : y.tid = tid)
    (e₃ : y.o.q.seat k = d) (lo : (if me < k then z.1 else got) = low) (hi : (if me < k then got else z.1) = high) :
    Linked C w s r k y z got ↔ (∃ κ, .wrapped got κ d s true ∈ w.v.log ∧ .used (.capsule z.1 s d) z.2 (.pair me k tid low high) true ∈ w.v.log ∧
      .used (.capsule got d s) κ (.pair k me tid low high) true ∈ w.v.log ∧ (w.v.ring s).made r k =
        xor (value C (.capsule z.1 s d) (.pair me k tid low high)) (value C (.capsule got d s) (.pair k me tid low high))) ∨
      d ∈ w.v.fallen ∨ ∃ l, .opened s got :: l <:+ w.l ∧ ∀ κ, .event (.wrapped got κ d s true) ∉ l := by
  subst e₁ e₂ e₃ lo hi; rfl
/-- A call that is not delivered. -/
theorem Inv.halted (i : Inv C w) (a : ¬ w.tr.Alive C.F C.handle) (tr : w'.tr = w.tr) (v : w'.v = w.v) (l : w'.l = w.l) : Inv C w' :=
  ⟨by rw [v, l]; exact i.log, l ▸ i.clean, fun f => absurd (tr ▸ f.1) a⟩
variable {q : Request L} {ek : Seat L → kem.EK} {b : Bool} (i : Inv C w) (hs : s ∉ w.v.fallen)
include i hs
theorem call_send {o : Role L} {tid k y} (h : serves C s r q ek b (.key (.send r o.me o.fresh k tid (o.q.seat k))) w y w')
    (p : o.q.Keyed o.me k) (pre : Fine C w → (∃ z ∈ w.g s r, z.o = o ∧ z.tid = tid) ∧ Unsent w s r o.fresh k ∧ w.v.link s r k = none) :
    Inv C w' ∧ Even C s r w w' ∧ Only s r k w w' ∧ w'.v.link = w.v.link ∧ (∃ f : Entry L kem.CT → Number → Option (kem.CT × Key), w'.g s r = (w.g s r).map fun z => { z with cap := f z }) ∧
      (∀ k' ≠ k, Unsent w s r o.fresh k' → Unsent w' s r o.fresh k') ∧
      (Fine C w' → ((w'.v.ring s).sent r k).isSome ∧ (o.q.seat k ∉ w'.v.fallen → (w'.v.dest s r k).isSome)) := by
  obtain ⟨tr, g, h⟩ := h
  let d := o.q.seat k; have hd : d = o.q.seat k := rfl
  let c : Entry L kem.CT → Option (kem.CT × Key) := fun y => (y.cap k).or (if d ∈ w.v.fallen then none else (w'.v.ring s).sent r k)
  have hc y : c y = (y.cap k).or (if d ∈ w.v.fallen then none else (w'.v.ring s).sent r k) := rfl
  have le : ∀ y : Entry L kem.CT, ∀ z ∈ y.cap k, c y = some z := fun y z a => by simp [hc, Option.mem_def.1 a]
  change w'.tr = w.tr at tr
  change w'.g = w.edit s r (Option.map fun y => { y with cap := update y.cap k (c y) }) at g
  have caps (k') (n : k' ≠ k) (a : ∀ y ∈ w.g s r, y.cap k' = none) : ∀ y ∈ w'.g s r, y.cap k' = none := by
    intro y hy; rw [g, edit_same] at hy
    obtain ⟨y₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 hy
    simpa [update_of_ne n] using a y₀ h₀
  have shape : ∃ f : Entry L kem.CT → Number → Option (kem.CT × Key), w'.g s r = (w.g s r).map fun z => { z with cap := f z } :=
    ⟨fun y => update y.cap k (c y), by rw [g, edit_same]⟩
  change (if w.tr.Alive C.F C.handle then Does C (.key s ek (.send r o.me o.fresh k tid d)) (w.v, w.l) y (w'.v, w'.l) else _) at h
  split at h
  swap
  · rename_i a
    have sw : Swap s r k c w w' := ⟨tr, by rw [h.2], by rw [h.1], by rw [h.1], by rw [h.1], by rw [h.1], by simp [h.1], by simp [h.1],
      by simp [h.1], g, le⟩
    exact ⟨i.halted a tr h.1 h.2, sw.even fun f => absurd f.1 a, sw.only, by rw [h.1], shape,
      fun k' n u => ⟨h.2 ▸ u.1, h.1 ▸ u.2.1, caps k' n u.2.2⟩, fun f => absurd (tr ▸ f.1) a⟩
  rename_i a
  let x : KeyCall L kem.CT := .send r o.me o.fresh k tid d
  let w₀ : World E L kem := { w with l := warned w.l w.v (.key s ek x) ++ w.l }
  have q₀ : Quiet w w₀ := Quiet.warn w _
  have i₀ : Inv C w₀ := by
    have i₁ := i.odd a (p := Odd w.l w.v s x) fun f odd => by
      obtain ⟨⟨z, hz, rfl, rfl⟩, un, -⟩ := pre f
      have B := i.base f; have u := B.runs s r z hz
      rcases odd with ⟨me, st⟩ | e | e | ⟨s', r', me', k', tid', d', m, e | ⟨e, a', ha, b', hb, e₁, e₂⟩⟩
      · obtain ⟨_, ke, -⟩ := u.keeps me; exact ke.near B (.inl rfl) st
      · exact p.1 e.symm
      · exact p.1 (seat_inj u.admits (e.trans u.seat))
      · cases e; exact un.1 _ _ _ m
      · obtain ⟨y', hy', rfl, rfl, rfl⟩ := B.marks _ m
        have u' := B.runs _ _ y' hy'
        have e' := u'.names.unique f.1 (e ▸ u.names)
        have h₁ : a'.2 = z.o.q.seat a'.1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl; exacts [u.seat, rfl]
        have h₂ : b'.2 = z.o.q.seat b'.1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl; exacts [e' ▸ u'.seat, e' ▸ rfl]
        exact e₂ (by rw [h₁, h₂, e₁])
    refine i₁.mark (e := .aimed s r o.me k tid d) (by simp) fun f => ?_
    obtain ⟨⟨z, hz, rfl, rfl⟩, -⟩ := pre (f.anti q₀.toGrows)
    exact ⟨z, hz, rfl, rfl, rfl⟩
  have read {un κ κ' w₁} (hu : un = coinOf s o.me) (hκ : κ = if o.me.val < 128 then (w.v.ring s).held s.2 else (w.v.ring s).hk)
      (R : needs C s ek (.prf un κ (.capsule o.me o.fresh k tid)) w₀ κ' w₁) : Inv C w₁ := by
    subst hu
    refine i₀.read a R (by simp) fun h' b' l _ f _ => ?_
    obtain ⟨⟨z, hz, rfl, rfl⟩, un, -⟩ := pre (f.anti q₀.toGrows)
    have B := i₀.base f; have u := B.runs s r z hz
    obtain ⟨h₁, k₁, l₁, m₁⟩ := u.own
    obtain rfl : h₁ = h' := Option.some.inj (l₁.symm.trans l)
    refine ⟨?_, (B.marks _ ((i₀.log _).1 m₁)).2, ⟨fun _ => .inl ⟨k₁, .draw z.o.me z.o.fresh .nonce z.tid, true, rfl, m₁⟩, fun _ _ _ => un.2.1 _ _ _ _ _⟩, trivial⟩
    unfold coinOf at l
    split at l <;> rename_i me
    · obtain ⟨_, ke, -⟩ := u.keeps me
      simp only [Vault.label, if_true, Option.some.injEq] at l
      subst l; exact ⟨⟨rfl, ke.2⟩, by rw [hκ, if_pos me]⟩
    · cases l; exact hκ.trans (if_neg me)
  obtain ⟨g', u, ⟨un, κ, κ', w₁, z, R, i₁, hg, rfl⟩, hv, hl₀⟩ := key_spec h (P := fun a u => ∃ un κ κ' w₁ z,
      needs C s ek (.prf un κ (.capsule o.me o.fresh k tid)) w₀ κ' w₁ ∧ Inv C w₁ ∧
      a.2 = { w.v.ring s with sent := put (w.v.ring s).sent r k (some z) } ∧ u = w₁.note (.wrapped z.1 z.2 s d (d ∉ w₁.v.fallen))) (by
    by_cases me : o.me.val < 128 <;>
    · simp only [store, me, if_true, if_false, Must.bind_iff, Must.call_iff, Must.pure_iff]
      intro κ' w₁ R z u W
      exact ⟨_, _, κ', w₁, z, R, read (by simp [coinOf, me]) (by simp [me]) R, rfl, W.2⟩)
  obtain ⟨q', t₁, new, newl, -⟩ := read_adds R
  have q₁ := q₀.trans q'
  let u := w₁.note (.wrapped z.1 z.2 s d (d ∉ w₁.v.fallen))
  have qu : Quiet w u := q₁.trans (Quiet.note ..)
  have iu : Inv C u := i₁.note (by simp)
  change g' = _ at hg
  have hl : w'.l = u.l := hl₀
  have ring : w'.v.ring = update w.v.ring s { w.v.ring s with sent := put (w.v.ring s).sent r k (some z) } := by
    rw [hv, ← hg, ← qu.ring]; rfl
  have dest : w'.v.dest = update w.v.dest s (put (w.v.dest s) r k (if d ∈ w.v.fallen then none else some d)) := by rw [hv]; rfl
  have sent : (w'.v.ring s).sent r k = some z := by rw [ring, update_self]; exact put_self ..
  have sw : Swap s r k c u w' := by
    refine ⟨tr.trans t₁.symm, by rw [hl], by rw [hv]; rfl, by rw [hv]; rfl, by rw [hv]; rfl, by rw [hv]; rfl, fun s' => ?_, fun s' => ?_,
      fun s' r' k' n => ⟨?_, ?_, by rw [dest, put_at _ _ n, qu.dest], by rw [hv]; rfl⟩, by rw [g, World.edit, World.edit, qu.g], le⟩ <;>
      rw [ring, qu.ring] <;> by_cases e : s' = s <;> try rw [update_of_ne e]
    all_goals subst e; rw [update_self]
    exact put_ne _ _ fun e => n (by rw [e])
  have link : w'.v.link = w.v.link := by rw [hv]; exact qu.link
  refine ⟨⟨by rw [sw.log, hl]; exact iu.log, hl ▸ iu.clean, fun f => ?_⟩,
    (qu.even s r).trans (sw.even fun f => qu.link ▸ (pre (f.anti qu.toGrows)).2.2), fun k' n => ?_, link, shape,
    fun k' n un => ⟨fun me t d' m => ?_, fun h' κ₀ me t b' m => ?_, caps k' n un.2.2⟩, fun _ => ⟨by simp [sent], fun n => ?_⟩⟩
  · have fu := f.anti sw.grows
    have fw := fu.anti qu.toGrows
    obtain ⟨⟨y₀, hy, rfl, rfl⟩, un, nl⟩ := pre fw
    have cy : c y₀ = if d ∈ w.v.fallen then none else some z := by simp [hc, un.2.2 y₀ hy, sent]
    refine sw.base (iu.base fu) (qu.link ▸ nl) (qu.g ▸ hy) (fun e m => .inl (hl ▸ m)) (fun z' hz => .inr ?_) (fun z' hz => ⟨?_, fun e => ?_⟩)
      (fun d' e => ?_) fun x' e => by simp [link, nl] at e
    · rw [cy] at hz
      split at hz <;> [simp at hz; cases hz]
      rename_i n
      have n' : decide (d ∉ w₁.v.fallen) = true := by simpa [q₁.still] using n
      refine ⟨p, List.mem_cons.2 (.inl (by rw [n'])), fun s' r' k' y' hy' z' hz' e => fu.2.1 ⟨_, w₁.l, List.suffix_refl _,
        .inr (.inl ⟨z.1, z.2, s, d, z'.2, s', y'.o.q.seat k', by rw [n'], .inl ?_⟩)⟩⟩
      exact q₁.l.subset ((i.log _).1 (e ▸ (((i.base fw).runs s' r' y' (qu.g ▸ hy')).cap k' z' hz').2))
    · rw [hl]; exact (q'.trans (Quiet.note ..)).l.subset (by simp [w₀, warned, x, hd])
    · rw [dest, update_self, put_self] at e
      rw [sent] at hz; cases hz
      rw [cy]; split at e <;> simp_all
    · rw [dest, update_self, put_self] at e
      split at e <;> simp_all
  · have := sw.only k' n
    exact ⟨qu.ring ▸ this.1, qu.dest ▸ this.2.1, qu.link ▸ this.2.2⟩
  · rw [hl] at m
    rcases List.mem_cons.1 m with e | m
    · cases e
    rcases new _ m with m | e | ⟨_, _, _, e⟩
    · simp only [w₀, warned, x, List.mem_append, List.mem_singleton] at m
      rcases m with (e | m) | m
      · cases e; exact n rfl
      · split at m <;> simp at m
      · exact un.1 _ _ _ m
    all_goals cases e
  · rw [sw.log] at m
    rcases List.mem_cons.1 m with e | m
    · cases e
    rcases newl _ m with m | e | ⟨_, _, _, e⟩
    · exact un.2.1 _ _ _ _ _ m
    · cases e
    · cases e; exact n rfl
  · rw [sw.fallen, qu.still] at n
    rw [dest, update_self, put_self, if_neg n]; rfl
theorem call_link {o : Role L} {tid k got y} (h : serves C s r q ek b (.key (.link r o.me k tid got)) w y w') (p : o.q.Keyed o.me k)
    (pre : Fine C w → (∃ z ∈ w.g s r, z.o = o ∧ z.tid = tid) ∧ w.v.link s r k = none ∧ ((w.v.ring s).sent r k).isSome ∧
      (o.q.seat k ∉ w.v.fallen → (w.v.dest s r k).isSome)) :
    Inv C w' ∧ Even C s r w w' ∧ Only s r k w w' ∧ w'.g = w.g ∧ (Fine C w' → o.q.seat k ∉ w'.v.fallen → (w'.v.link s r k).isSome) := by
  obtain ⟨tr, g, h⟩ := h
  change w'.tr = w.tr at tr
  change w'.g = w.g at g
  have same {u : World E L kem} (e : u.g = w.g) :
      w'.g = u.edit s r (Option.map fun y => { y with cap := update y.cap k (y.cap k) }) := by simp [World.edit, g, e]
  change (if w.tr.Alive C.F C.handle then Does C (.key s ek (.link r o.me k tid got)) (w.v, w.l) y (w'.v, w'.l) else _) at h
  split at h
  swap
  · rename_i a
    have sw : Swap s r k (·.cap k) w w' := ⟨tr, by rw [h.2], by rw [h.1], by rw [h.1], by rw [h.1], by rw [h.1], by simp [h.1],
      by simp [h.1], by simp [h.1], same rfl, fun _ _ => id⟩
    exact ⟨i.halted a tr h.1 h.2, sw.even fun f => absurd f.1 a, sw.only, g, fun f => absurd (tr ▸ f.1) a⟩
  rename_i a
  let x : KeyCall L kem.CT := .link r o.me k tid got
  let w₀ : World E L kem := { w with l := warned w.l w.v (.key s ek x) ++ w.l }
  have q₀ : Quiet w w₀ := Quiet.warn w _
  have i₀ : Inv C w₀ := i.odd a (p := Odd w.l w.v s x) fun f odd => by
    obtain ⟨⟨z, hz, rfl, rfl⟩, -⟩ := pre f
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 odd.1
    obtain ⟨z', hz', m, -⟩ := (i.base f).sent s r k c hc
    obtain rfl : z = z' := Option.some.inj (hz.symm.trans hz')
    exact odd.2 _ m
  cases hz : (w.v.ring s).sent r k with
  | none =>
    obtain ⟨g', u, ⟨hg, rfl⟩, hv, hl⟩ := key_spec h (P := fun a u => a.2 = w.v.ring s ∧ u = w₀) (by simp only [store, hz]; exact ⟨rfl, rfl⟩)
    change g' = _ at hg
    have hv : w'.v = w.v := by rw [hv, hg]; simp [Vault.after, hz, w₀]
    have hl : w'.l = w₀.l := by rw [hl]; simp [noted, closing, hz]
    have e : w' = w₀ := by cases w'; simp_all [w₀]
    subst e
    exact ⟨i₀, q₀.even s r, fun _ _ => ⟨rfl, rfl, rfl⟩, g, fun f => by simpa [hz] using (pre (f.anti q₀.toGrows)).2.2.1⟩
  | some z =>
  obtain ⟨c, κ⟩ := z
  let d := o.q.seat k
  let m := half tid o.me k c got
  have ne : k ≠ o.me := p.1
  obtain ⟨g', u, ⟨v₁, w₁, κ', v₂, R₁, R₂, hg⟩, hv, hl₀⟩ := key_spec h (P := fun a u => ∃ v₁ w₁ κ' v₂,
      needs C s ek (.prf (.sent r k c) κ (m o.me k)) w₀ v₁ w₁ ∧ needs C s ek (.prf (.got got) κ' (m k o.me)) w₁ v₂ u ∧
      a.2 = { w.v.ring s with sent := put (w.v.ring s).sent r k none, made := put (w.v.ring s).made r k (xor v₁ v₂) }) (by
    simp only [store, hz, Option.elim, Must.bind_iff, Must.call_iff, Must.pure_iff]
    intro v₁ w₁ R₁ κ' _ ⟨_, e⟩ v₂ u R₂
    exact ⟨v₁, w₁, κ', v₂, R₁, e ▸ R₂, rfl⟩)
  change g' = _ at hg
  obtain ⟨q', t₁, -⟩ := read_adds R₁
  obtain ⟨q'', t₂, -⟩ := read_adds R₂
  have q₁ := q₀.trans q'
  have qu := q₁.trans q''
  have mine (f : Fine C w) {d'} (e : w.v.dest s r k = some d') : d' = d ∧ ∃ y ∈ w.g s r, y.o = o ∧ y.tid = tid ∧ y.cap k = some (c, κ) ∧
      .wrapped c κ s d true ∈ w.v.log := by
    obtain ⟨⟨y₀, hy, ho, ht⟩, -⟩ := pre f
    have B := i.base f
    obtain ⟨y₁, h₁, e₁⟩ := B.dest s r k d' e
    obtain ⟨y₂, h₂, -, e₂⟩ := B.sent s r k _ hz
    obtain rfl : y₀ = y₁ := Option.some.inj (hy.symm.trans h₁)
    obtain rfl : y₀ = y₂ := Option.some.inj (hy.symm.trans h₂)
    have e₂ := e₂ (by simp [e])
    exact ⟨e₁.trans (by rw [ho]), y₀, hy, ho, ht, e₂, by simpa only [ho] using ((B.runs s r y₀ hy).cap k _ e₂).2⟩
  have i₁ : Inv C w₁ := i₀.read a R₁ (by simp [m, half]) fun h' _ l _ f _ => by
    obtain ⟨d', e, rfl⟩ := Option.map_eq_some_iff.1 l
    obtain ⟨rfl, -, -, -, -, -, wr⟩ := mine (f.anti q₀.toGrows) e
    exact ⟨wr, ⟨_, _, _, rfl, by simp only [sentIn]; split <;> simp [*]⟩, ⟨False.elim, False.elim⟩, trivial⟩
  have theirs {h'} (l : w₁.v.label s (.got got) = some h') : ∃ κ₀ e, h' = .capsule got e s ∧ .wrapped got κ₀ e s true ∈ w₁.v.log := by
    obtain ⟨e, mem, l⟩ := List.exists_of_findSome?_eq_some l
    split at l
    · split at l
      · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases l; exact ⟨_, _, rfl, mem⟩
      · cases l
    · cases l
  have iu : Inv C u := i₁.read (t₁ ▸ a) R₂ (by simp [m, half]) fun h' _ l _ _ n => by
    obtain ⟨κ₀, e, rfl, wr⟩ := theirs l
    have : κ₀ = κ' := by_contra fun x => n (.inl ⟨got, e, s, κ', κ₀, m k o.me, by cases ‹Bool› <;> simp [Mark.Uses, Mark.Claims], (i₁.log _).1 wr, x⟩)
    refine ⟨this ▸ wr, ⟨_, _, _, rfl, ?_⟩, ⟨False.elim, False.elim⟩, trivial⟩
    simp only [sentIn]; rcases lt_or_gt_of_ne ne with x | x <;> simp [x, not_lt.2 x.le]
  have hl : w'.l = .opened s got :: u.l := by rw [hl₀]; simp [noted, closing, hz]
  have ring : w'.v.ring = update w.v.ring s
      { w.v.ring s with sent := put (w.v.ring s).sent r k none, made := put (w.v.ring s).made r k (xor v₁ v₂) } := by
    rw [hv, ← hg, ← qu.ring]; simp only [Vault.after]; split <;> rfl
  have link : w'.v.link = (w.v.dest s r k).elim w.v.link fun d' => update w.v.link s (put (w.v.link s) r k (some (named tid o.me k c got s d'))) := by
    rw [hv]; simp only [Vault.after, hz]; cases w.v.dest s r k <;> [exact qu.link; rfl]
  have made : (w'.v.ring s).made r k = xor v₁ v₂ := by rw [ring, update_self]; exact put_self ..
  have sw : Swap s r k (·.cap k) u w' := by
    refine ⟨tr.trans (t₂.trans t₁).symm, by rw [hl]; exact List.suffix_cons .., ?_, ?_, ?_, ?_, fun s' => ?_, fun s' => ?_,
      fun s' r' k' n => ⟨?_, ?_, ?_, ?_⟩, same qu.g, fun _ _ => id⟩
    iterate 4 rw [hv]; simp only [Vault.after]; split <;> rfl
    iterate 4
      rw [ring, qu.ring]; by_cases e : s' = s
      · subst e; rw [update_self]; try exact put_ne _ _ fun e => n (by rw [e])
      · rw [update_of_ne e]
    · rw [hv]; simp only [Vault.after]; split <;> rfl
    · rw [link, qu.link]; cases w.v.dest s r k <;> [rfl; exact put_at _ _ n]
  have im : Inv C (u.mark (.opened s got)) := iu.mark (by simp) fun _ => trivial
  refine ⟨⟨by rw [sw.log, hl]; exact im.log, hl ▸ im.clean, fun f => ?_⟩,
    (qu.even s r).trans (sw.even fun f => qu.link ▸ (pre (f.anti qu.toGrows)).2.1), fun k' n => ?_, g, fun f n => ?_⟩
  · have fu := f.anti sw.grows
    have fw := fu.anti qu.toGrows
    have B := i.base fw
    obtain ⟨⟨y₀, hy, ho, ht⟩, nl, -⟩ := pre fw
    refine sw.base (iu.base fu) (qu.link ▸ nl) (qu.g ▸ hy) (fun e a => ?_) (fun _ => .inl) (fun z a => ?_) (fun d' e => ?_) fun x' e => ?_
    · rw [hl] at a; rcases List.mem_cons.1 a with rfl | a; exacts [.inr trivial, .inl a]
    · rw [ring, update_self] at a; simp [put_self] at a
    · have : w'.v.dest = w.v.dest := by rw [hv, ← qu.dest]; simp only [Vault.after]; split <;> rfl
      exact ho ▸ (mine fw (this ▸ e)).1
    rw [link] at e
    cases hd : w.v.dest s r k with
    | none => simp [hd, nl] at e
    | some d' =>
    obtain ⟨rfl, y₁, h₁, -, -, cap, wr⟩ := mine fw hd
    obtain rfl : y₀ = y₁ := Option.some.inj (hy.symm.trans h₁)
    simp only [hd, Option.elim, update_self, put_self, Option.mem_def, Option.some.injEq] at e
    subst e
    have both {κ₀} (peer : .wrapped got κ₀ d s true ∈ u.v.log) (seen : d ∉ w.v.fallen ∨ .used (.capsule c s d) κ (m o.me k) true ∈ w.v.log ∧
        .used (.capsule got d s) κ₀ (m k o.me) true ∈ w.v.log) : .used (.capsule c s d) κ (m o.me k) true ∈ u.v.log ∧
        .used (.capsule got d s) κ₀ (m k o.me) true ∈ u.v.log ∧
        xor v₁ v₂ = xor (value C (.capsule c s d) (m o.me k)) (value C (.capsule got d s) (m k o.me)) := by
      have l₁ : w₀.v.label s (.sent r k c) = some (.capsule c s d) := congrArg (Option.map _) hd
      obtain ⟨e₁, c₁⟩ := read_value i₀ R₁ (fu.anti q''.toGrows) l₁ trivial (seen.imp (fun n => ⟨hs, n⟩) (·.1))
      have peer₁ : .wrapped got κ₀ d s true ∈ w₁.v.log := by
        rcases (read_adds R₂).2.2.2.1 _ peer with x | x | ⟨_, _, _, x⟩; exact x; all_goals cases x
      have l₂ : w₁.v.label s (.got got) = some (.capsule got d s) := by
        cases l : w₁.v.label s (.got got) with
        | none => simpa using List.findSome?_eq_none_iff.1 l _ peer₁
        | some h' =>
          obtain ⟨κ₁, e, rfl, x⟩ := theirs l
          rw [(wrap_unique (fu.anti q''.toGrows).2.1 ((i₁.log _).1 x) ((i₁.log _).1 peer₁)).2.1]
      obtain ⟨_, us⟩ := read_uses R₂ l₂ (by simp [m, half])
      obtain rfl : κ' = κ₀ := (wrap_unique fu.2.1 ((iu.log _).1 ((iu.base fu).marks _ ((iu.log _).1 us)).1) ((iu.log _).1 peer)).1
      obtain ⟨e₂, c₂⟩ := read_value i₁ R₂ fu l₂ trivial (seen.imp (fun n => ⟨q₁.still ▸ n, q₁.still ▸ hs⟩) fun x => q₁.log x.2)
      exact ⟨q''.log c₁, c₂, by rw [e₁, e₂]⟩
    refine ⟨⟨_, cap, got, by rw [ho, ht], ?_⟩, fun s' r' k' e => ?_⟩
    · rw [Linked.spell (me := o.me) (d := d) (by rw [ho]) ht (by rw [ho]) rfl rfl, sw.log, sw.fallen, qu.still, made]
      by_cases n : d ∈ w.v.fallen
      · exact .inr (.inl n)
      by_cases peer : ∃ κ₀, .wrapped got κ₀ d s true ∈ u.v.log
      · obtain ⟨κ₀, peer⟩ := peer; exact .inl ⟨κ₀, peer, both peer (.inl n)⟩
      · exact .inr (.inr ⟨u.l, by rw [hl], fun κ₀ x => peer ⟨κ₀, (iu.log _).2 x⟩⟩)
    rw [qu.link] at e; rw [qu.ring, made]
    obtain ⟨y', hy', z', cap', got', e', lk⟩ := B.link s' r' k' _ e
    have u₀ := B.runs s r y₀ hy; have u' := B.runs s' r' y' hy'
    have apart : c ≠ z'.1 := fun x => by
      obtain ⟨rfl, rfl, rfl⟩ := B.caps _ _ _ _ _ _ _ hy _ hy' _ cap _ cap' x
      simp [nl] at e
    have cross : tid = y'.tid ∧ c = got' ∧ got = z'.1 ∧ s = y'.o.q.seat k' ∧ d = s' := by
      unfold named at e'; split at e' <;> split at e' <;> simp_all
    obtain ⟨e₁, rfl, rfl, e₂, e₃⟩ := cross
    have eq : y'.o.q = o.q := ho ▸ u'.names.unique fw.1 (e₁ ▸ ht ▸ u₀.names)
    have ad : o.q.Admits := ho ▸ u₀.admits
    obtain rfl : o.me = k' := seat_inj ad (by rw [← eq, ← e₂, eq, ← ho]; exact u₀.seat.symm)
    have e₄ : y'.o.me = k := seat_inj ad (by rw [← eq, ← u'.seat, ← e₃, eq])
    have wr' := (u'.cap _ z' cap').2
    rw [← e₂] at wr'
    rw [Linked.spell (low := if o.me < k then c else z'.1) (high := if o.me < k then z'.1 else c) e₄ e₁.symm e₂.symm
      (by rcases lt_or_gt_of_ne ne with x | x <;> simp [x, not_lt.2 x.le])
      (by rcases lt_or_gt_of_ne ne with x | x <;> simp [x, not_lt.2 x.le])] at lk
    subst e₃
    rcases lk with ⟨κ₀, x₀, x₁, x₂, x₃⟩ | lk | ⟨t, lk, x⟩
    · obtain rfl : κ₀ = κ := (wrap_unique fw.2.1 ((i.log _).1 x₀) ((i.log _).1 wr)).1
      exact (both (qu.log wr') (.inr ⟨x₂, x₁⟩)).2.2.trans ((xor_comm ..).trans x₃.symm)
    · exact absurd lk hs
    · exact absurd (made_before fw.2.1 lk ((i.log _).1 wr)) (x κ)
  · have := sw.only k' n
    exact ⟨qu.ring ▸ this.1, qu.dest ▸ this.2.1, qu.link ▸ this.2.2⟩
  · rw [sw.fallen, qu.still] at n
    obtain ⟨d', e⟩ := Option.isSome_iff_exists.1 ((pre ((f.anti sw.grows).anti qu.toGrows)).2.2.2 n)
    simp [link, e, put_self]
end Graupel.Reshare.Moves.Sound
