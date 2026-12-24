import Graupel.Moves.Proof.SoundLink
/-! # A new share is kept, a machine is corrupted, and the PRF is called from outside -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

theorem uses_kept {k a c h k'} {x : PrfIn kem.CT} (u : (Mark.kept s k a c).Uses h k' x) : h = .hk s ∧ k' = k ∧ x = .coinKey a c :=
  u.elim (fun x => ⟨x.1, x.2.1.symm, x.2.2⟩) fun e => by cases e
theorem slot_new (r : ℕ) (j : Party) (k : Number) : slot (CT := CT) r (newNo j) k = .made r k := if_neg fun h => absurd h.1 (not_lt.2 (le_new j))
/-- The new party s of a run is a member of the new committee, and its key toward another member has the two as its ends. -/
theorem At.member (b : Base C w) {rid y} (a : At w rid (newNo s.2) s r y) : y.o.q.new = s.1 ∧ s.2.val < L.n s.1 := by
  have u := b.runs s r y a.1
  have e : y.o.q.new = s.1 := by
    have := congrArg Prod.fst u.seat
    rw [a.2.2, Request.seat, if_neg (not_lt.2 (le_new _))] at this
    exact this.symm
  rcases u.part with p | p <;> rw [a.2.2] at p
  · exact absurd p.1 (not_lt.2 (le_new _))
  · exact ⟨e, by simpa only [party_new, e] using p.2⟩
theorem At.ends (b : Base C w) {rid y h} {j : Party} (a : At w rid (newNo s.2) s r y) (m : j.val < L.n s.1) (n : j ≠ s.2)
    (l : w.v.link s r (newNo j) = some h) : h.ends = (s, s.1, j) ∨ h.ends = ((s.1, j), s) := by
  have e := (a.member b).1
  have := ends_slot b a.1 (k := newNo j) (.inr ⟨le_new j, by rwa [party_new, e]⟩)
    (by rw [a.2.2]; exact fun x => n (by simpa only [party_new] using congrArg Number.party x)) (by rw [a.2.2, slot_new]; exact l)
  rwa [Request.seat, if_neg (not_lt.2 (le_new _)), e, party_new] at this
variable {q : Request L} {ek : Seat L → kem.EK} {b : Bool} (i : Inv C w) (hs : s ∉ w.v.fallen)
include i hs
theorem call_keep {rid handle share N y} (h : serves C s r q ek b (.key (.keep r rid handle share N)) w y w') (bare : w.v.origin s = none)
    (pre : Fine C w → s.1 ≠ 0 ∧ N = L.n s.1 ∧ .joined rid ∈ w.l ∧ Hands C w.tr.hashed handle rid ∧ (∃ z, At w rid (newNo s.2) s r z) ∧
      ∀ j : Party, j.val < N → j ≠ s.2 → (s.1, j) ∉ w.v.fallen → ∃ h, w.v.link s r (newNo j) = some h ∧ Toward w h rid (newNo j) (newNo s.2)) :
    Inv C w' ∧ Step C s r w w' ∧ w'.g = w.g ∧ w'.v.link = w.v.link ∧ w'.v.inner = w.v.inner ∧
      (∀ o ∈ w'.v.origin s, .kept s (w'.v.ring s).hk o.2.1 (record C.F s.2 share o.2.2 (w'.v.ring s).held) ∈ w'.l) ∧
      (Fine C w' → w'.v.origin s = some (rid, handle, N)) := by
  obtain ⟨tr, g, h⟩ := h
  change w'.tr = w.tr at tr
  change w'.g = w.g at g
  change (if w.tr.Alive C.F C.handle then Does C (.key s ek (.keep r rid handle share N)) (w.v, w.l) y (w'.v, w'.l) else _) at h
  split at h
  swap
  · rename_i a
    have e : w' = w := by cases w'; simp_all
    subst e
    exact ⟨i, .refl _, rfl, rfl, rfl, by simp [bare], fun f => absurd f.1 a⟩
  rename_i a
  let kc : KeyCall L kem.CT := .keep r rid handle share N
  let w₀ : World E L kem := { w with l := warned w.l w.v (.key s ek kc) ++ w.l }
  have q₀ : Quiet w w₀ := Quiet.warn w _
  have i₀ : Inv C w₀ := i.odd a (p := Odd w.l w.v s kc) fun f ⟨j, m, n, honest, odd⟩ => by
    obtain ⟨-, rfl, -, -, ⟨z, hz⟩, all⟩ := pre f
    obtain ⟨h', l, -⟩ := all j m n honest
    exact (hz.ends (i.base f) m n l).elim (odd h' l).1 (odd h' l).2
  let m (j : Party) : PrfIn kem.CT := .stored rid (min s.2 j) (max s.2 j)
  let made (j : Party) := (w.v.ring s).made r (newNo j)
  let G (j : Party) (v : Key) (u : World E L kem) : Prop := j ≠ s.2 → Fine C u → ∀ h, w.v.link s r (newNo j) = some h →
    (w.v.Hidden h ∨ .used h (made j) (m j) true ∈ w.v.log) → v = value C h (m j) ∧ .used h (made j) (m j) true ∈ u.v.log
  obtain ⟨g', u, ⟨pair, κ, hg, iu, qu, tu, all⟩, hv, hl₀⟩ := key_spec h (P := fun a u => ∃ pair κ,
      a.2 = { w.v.ring s with held := update pair s.2 κ } ∧ Inv C u ∧ Quiet w u ∧ u.tr = w.tr ∧ ∀ j, G j (pair j) u) (by
    simp only [store]
    refine (Must.each (fun _ u => Inv C u ∧ Quiet w u ∧ u.tr = w.tr) G ⟨i₀, q₀, rfl⟩ fun j u ⟨iu, qu, tu⟩ => ?_).bind
      fun pair u ⟨⟨iu, qu, tu⟩, all⟩ => (Must.map_iff ..).2 fun κ u' R => ?_
    · refine Must.ite (fun e => ⟨⟨iu, qu, tu⟩, fun n => absurd e n, fun _ _ _ => id⟩) fun n v u' R => ?_
      obtain ⟨q', t', -⟩ := read_adds R
      refine ⟨⟨iu.read (tu ▸ a) R (by simp) fun h' _ l _ f _ => ?_, qu.trans q', t'.trans tu⟩, fun _ f h' l c => ?_,
        fun j' v' _ old n' f h' l c => (old n' (f.anti q'.toGrows) h' l c).imp id fun y => q'.log y⟩
      · obtain ⟨-, -, -, -, ⟨z, hz⟩, -⟩ := pre (f.anti qu.toGrows)
        have tw : Toward u h' rid (newNo s.2) (newNo j) :=
          ⟨s, r, z, ⟨qu.g ▸ hz.1, hz.2⟩, by rw [slot_new]; exact l, fun x => absurd x (not_lt.2 (le_new _))⟩
        obtain ⟨y', -, z', -, got, e, -⟩ := (iu.base f).link s r _ h' l
        refine ⟨?_, ?_, ⟨False.elim, False.elim⟩, trivial⟩
        · unfold named at e; split at e <;> subst e <;> exact ⟨s, r, _, l, by rw [qu.ring]⟩
        · rcases le_total s.2 j with x | x
          · exact .inl (by rwa [min_eq_left x, max_eq_right x])
          · exact .inr (by rwa [min_eq_right x, max_eq_left x])
      · exact read_value iu R f (show u.v.link s r _ = _ by rw [qu.link]; exact l) trivial
          (c.imp (fun x => ⟨qu.still ▸ x.1, qu.still ▸ x.2⟩) fun x => qu.log x)
    · have hid : u.v.Hidden (.hk s) := ⟨qu.still ▸ hs, qu.still ▸ hs⟩
      simp only [needs, Vault.label, if_pos hid] at R
      obtain rfl : u' = u := R.1
      exact ⟨pair, κ, rfl, iu, qu, tu, all⟩)
  change g' = _ at hg
  have ring : w'.v.ring = update w.v.ring s { w.v.ring s with held := update pair s.2 κ } := by rw [hv, ← hg, ← qu.ring]; rfl
  have origin : w'.v.origin = update w.v.origin s (some (rid, handle, N)) := by rw [hv]; rfl
  have held {j} (n : j ≠ s.2) : (w'.v.ring s).held j = pair j := by rw [ring, update_self]; exact update_of_ne n ..
  have rest (s') : (w'.v.ring s').hk = (w.v.ring s').hk ∧ (w'.v.ring s').sent = (w.v.ring s').sent ∧
      (w'.v.ring s').made = (w.v.ring s').made ∧ (s' ≠ s → (w'.v.ring s').held = (w.v.ring s').held) := by
    rw [ring]; by_cases e : s' = s
    · subst e; rw [update_self]; exact ⟨rfl, rfl, rfl, fun n => absurd rfl n⟩
    · rw [update_of_ne e]; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  let zero : Prop := ∃ j ≠ s.2, (w.v.shut s (.made r (newNo j))).isSome ∧ (w'.v.ring s).held j = 0
  let u₁ := u.note (.recorded (card w' s share N))
  let e : Mark L kem.CT := .kept s (w.v.ring s).hk handle (C.F.hash (.inr (card w' s share N)))
  obtain ⟨t, ht, tz⟩ : ∃ t, noted C.F w.v w'.v (.key s ek kc) y = e :: t ∧ (t = [.zero] ∨ t = [] ∧ ¬ zero) :=
    ⟨_, rfl, by split; exacts [.inl rfl, .inr ⟨rfl, ‹_›⟩]⟩
  let u₂ : World E L kem := { u₁ with l := t ++ u₁.l }
  have gr : g' = w'.v.ring s := by rw [ring, update_self, hg]
  have hl : w'.l = e :: u₂.l := by rw [hl₀, ht, gr, List.append_assoc]; rfl
  have log : w'.v.log = u₂.v.log := (congrArg (·.log) hv).trans (by rw [gr]; rfl)
  have q₂ : Quiet w u₂ := qu.trans ((Quiet.note ..).trans (Quiet.warn ..))
  have i₂ : Inv C u₂ := by
    have i₁ : Inv C u₁ := iu.note (by simp)
    rcases tz with rfl | ⟨rfl, -⟩
    exacts [i₁.mark (e := .zero) (by simp) fun _ => trivial, i₁]
  have link : w'.v.link = w.v.link := by rw [hv]; exact qu.link
  have dest : w'.v.dest = w.v.dest := by rw [hv]; exact qu.dest
  have fallen : w'.v.fallen = w.v.fallen := by rw [hv]; exact qu.still
  have grows : Grows u₂ w' := ⟨by rw [hl]; exact List.suffix_cons .., by rewrite [tr, ← tu]; exact List.Subset.refl _, by rw [tr, ← tu]; exact List.suffix_refl _,
    log ▸ List.Subset.refl _, by rw [fallen, q₂.still], fun s' => by rw [(rest s').1, q₂.ring]⟩
  have le (f : Fine C w') : Le u₂ w' := by
    refine ⟨grows, fun s' o k => ?_, fun s' r' k' h' l => ⟨by rw [link, ← q₂.link]; exact l, by rw [(rest s').2.2.1, q₂.ring]⟩,
      fun s' r' y' hy => ⟨y', by rw [g, ← q₂.g]; exact hy, .refl _⟩⟩
    have n : s' ≠ s := by
      rintro rfl
      exact (pre ((f.anti grows).anti q₂.toGrows)).1 (k.2 (by rw [q₂.origin, bare]))
    exact ⟨by rw [origin, update_of_ne n, q₂.origin], by rw [(rest s').2.2.2 n, q₂.ring]⟩
  refine ⟨⟨fun y => by rw [log, hl, i₂.log]; simp [e], hl ▸ i₂.clean.cons fun calm clash => ?_, fun f => ?_⟩,
    ⟨q₂.toGrows.trans grows, fallen, fun s' r' _ => ⟨by rw [g], by rw [(rest s').2.1], by rw [dest], by rw [link]⟩,
      fun s' n => ⟨by rw [origin, update_of_ne n], (rest s').2.2.2 n⟩, fun f => q₂.le.trans (le f)⟩, g, link, by rw [hv]; exact qu.inner,
    fun o ho => ?_, fun _ => by rw [origin, update_self]⟩
  · have calm₂ := calm.mono (List.suffix_cons ..)
    have f : Fine C u₂ := ⟨tu ▸ a, calm₂.1, i₂.clean.clash calm₂⟩
    have B := i₂.base f
    obtain ⟨-, rfl, -, hands, ⟨z, hz⟩, -⟩ := pre (f.anti q₂.toGrows)
    have hz : At u₂ rid (newNo s.2) s r z := ⟨q₂.g ▸ hz.1, hz.2⟩
    change Clash u₂.l (.kept ..) at clash
    rcases clash with x | ⟨h', k, x, us, clash⟩
    · cases x
    obtain ⟨rfl, rfl, rfl⟩ := uses_kept us
    rcases clash with ⟨-, h', n, k', x', tag, e', m', us'⟩ | ⟨no, -⟩ | ⟨k', n, x', e', m', us'⟩ | ⟨_, _, _, _, no, -⟩ | ⟨no, -⟩ |
      ⟨_, _, _, _, _, _, no, m'⟩ | ⟨_, _, _, no, -⟩ | ⟨_, ⟨_, no⟩ | ⟨_, _, _, no⟩ | ⟨_, _, _, no⟩, -⟩
    any_goals cases no
    · obtain rfl := tagOf_eq (.inr (.inl ⟨_, _, rfl⟩)) tag
      obtain ⟨s', k'', rfl, m''⟩ : ∃ s' k, h' = .hk s' ∧ .kept s' k handle (C.F.hash (.inr (card w' s share (L.n s.1)))) ∈ u₂.l := by
        rcases uses_cases us' with ⟨_, rfl⟩ | ⟨s', _, _, rfl, rfl, x⟩
        · exact (B.marks _ m').2
        · cases x; exact ⟨s', _, rfl, m'⟩
      obtain ⟨-, rid', N', share', o', rec, eq⟩ := B.marks _ m''
      obtain ⟨r', z', hz', rfl, -, hands', all'⟩ := B.origin s' _ o'
      obtain rfl : rid' = rid := hands'.unique f.1 (tu ▸ hands)
      have c : s'.1 = s.1 := by rw [← (hz'.member B).1, ← (hz.member B).1, (hz'.request B f hz).1]
      have ne : s.2 ≠ s'.2 := fun x => n (by rw [Prod.ext c x.symm])
      have mem := (hz.member B).2
      obtain ⟨-, -, -, -, -, nz⟩ := all' s.2 (c ▸ mem) ne (by rw [c, q₂.still]; exact hs)
      have := calm₂.record ((i₂.log _).1 rec) ((i₂.log _).1 (List.mem_cons_self ..)) eq.symm
      have := congrFun (RunInput.record.inj this).2 s.2
      simp [c, mem, ne] at this
      exact nz this
    · rcases uses_cases us' with ⟨_, rfl⟩ | ⟨s', _, _, rfl, x, -⟩
      · exact n ((B.marks _ m').1.trans (by rw [q₂.ring]))
      · cases x; exact n ((B.marks _ m').1.trans (by rw [q₂.ring]))
    · obtain ⟨-, _, _, _, o', -⟩ := B.marks _ m'
      rw [q₂.origin, bare] at o'; cases o'
  · have f₂ := f.anti grows
    have fw := f₂.anti q₂.toGrows
    have fu : Fine C u := f₂.anti ((Quiet.note ..).trans (Quiet.warn ..)).toGrows
    have B := i₂.base f₂; have B₀ := i.base fw; have le := le f; have le₀ := q₂.le.trans le
    obtain ⟨later, rfl, joined, hands, ⟨z, hz⟩, toward⟩ := pre fw
    have agree {s' o} (n : s' ≠ s) (c : s'.1 = s.1) (k : Keeps w'.v s o) (k' : Keeps w'.v s' o) :
        (w'.v.ring s).held s'.2 = (w'.v.ring s').held s.2 := by
      have ne : s'.2 ≠ s.2 := fun x => n (Prod.ext c x)
      have k₁ := k.1.symm.trans k'.1
      rw [origin, update_self, update_of_ne n] at k₁
      obtain ⟨o', ho, rfl⟩ := Option.map_eq_some_iff.1 k₁.symm
      obtain ⟨r', z', hz', size, -, -, all'⟩ := B₀.origin s' o' ho
      obtain ⟨h', l', ⟨s₁, r₁, z₁, a₁, l₁, -⟩, us, val, -⟩ := all' s.2 (by rw [size, c]; exact (hz.member B₀).2) ne.symm (by rw [c]; exact hs)
      obtain ⟨e₁, e₂, -⟩ := a₁.unique B₀ fw hz
      rw [slot_new, e₁, e₂] at l₁
      rw [min_comm, max_comm] at us val
      rw [held ne, (rest s').2.2.2 n, val]
      exact (all _ ne fu h' l₁ (.inr (by rw [B₀.links _ _ _ _ _ _ h' l' l₁] at us; exact us))).1
    refine ⟨le.hashed B.top, fun y m => ?_, fun s' r' y hy => (B₀.runs s' r' y (g ▸ hy)).mono le₀, g ▸ B₀.nonces, g ▸ B₀.caps,
      fun s' r' k y hy => ?_, by rw [dest, g]; exact B₀.dest, fun s' r' k h' l => ?_, fun s₁ r₁ k₁ s₂ r₂ k₂ => ?_, fun s' o ho => ?_,
      fun c j j' o n k k' => ?_⟩
    · rw [hl] at m
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨(rest s).1.symm, rid, _, share, by rw [origin, update_self], log ▸ List.mem_cons_self .., rfl⟩
      · exact (B.marks y m).mono le
    · obtain ⟨y', hy', m', c⟩ := B₀.sent s' r' k y ((rest s').2.1 ▸ hy)
      exact ⟨y', g ▸ hy', le₀.l.subset m', dest ▸ c⟩
    · rw [link] at l
      obtain ⟨y', hy', z', hz', got, e', c⟩ := B₀.link s' r' k h' l
      exact ⟨y', g ▸ hy', z', hz', got, e', c.mono le₀ (Option.isSome_of_mem l) (.refl _)⟩
    · rw [link, (rest s₁).2.2.1, (rest s₂).2.2.1]; exact B₀.links _ _ _ _ _ _
    · by_cases n : s' = s
      · subst n
        rw [origin, update_self] at ho; cases ho
        refine ⟨r, z, ⟨g ▸ hz.1, hz.2⟩, rfl, le₀.l.subset joined, tr ▸ hands, fun j m' n honest => ?_⟩
        rw [fallen] at honest
        obtain ⟨h', l, tw⟩ := toward j m' n honest
        have hid : w.v.Hidden h' := by
          rcases hz.ends B₀ m' n l with x | x <;> unfold Vault.Hidden <;> rw [x] <;> [exact ⟨hs, honest⟩; exact ⟨honest, hs⟩]
        obtain ⟨val, us⟩ := all j n fu h' l (.inl hid)
        refine ⟨h', link ▸ l, tw.mono le₀, by rw [(rest _).2.2.1, log]; exact List.mem_cons_of_mem _ us, (held n).trans val, fun x => ?_⟩
        obtain rfl := tz.resolve_right fun z => z.2 ⟨j, n, by simp [Vault.shut, Vault.label, l, hid], x⟩
        exact f₂.2.1 ⟨.zero, u₁.l, List.suffix_refl _, by simp [Steady.Rare]⟩
      · rw [origin, update_of_ne n] at ho
        exact (B₀.origin s' o ho).mono le₀ ⟨_, rfl, fun x => by simp [x] at ho⟩
    · by_cases n₁ : (c, j) = s
      · subst n₁; exact agree (s' := (c, j')) (by simpa using n.symm) rfl k k'
      by_cases n₂ : (c, j') = s
      · subst n₂; exact (agree (s' := (c, j)) n₁ rfl k' k).symm
      simp only [Keeps, origin, update_of_ne n₁, update_of_ne n₂] at k k'
      rw [(rest _).2.2.2 n₁, (rest _).2.2.2 n₂]; exact B₀.pairs c j j' o n k k'
  · rw [origin, update_self] at ho; cases ho
    rw [hl, (rest s).1]; exact List.mem_cons_self ..
omit hs in
/-- A corruption. -/
theorem call_fall {share y v' l'} (h : Does C (.fall s share) (w.v, w.l) y (v', l'))
    (kept : ∀ o ∈ w.v.origin s, .kept s (w.v.ring s).hk o.2.1 (record C.F s.2 share o.2.2 (w.v.ring s).held) ∈ w.l) :
    let w' : World E L kem := { w with v := v', l := l' }
    Inv C w' ∧ Le w w' ∧ v'.fallen = insert s w.v.fallen ∧ v'.ring = w.v.ring ∧ v'.dest = w.v.dest ∧ v'.link = w.v.link ∧
      v'.origin = w.v.origin ∧ v'.inner = w.v.inner := by
  have := fall_spec h
  obtain ⟨u, iu, qu, tu, hv, hl⟩ : ∃ u, Inv C u ∧ Quiet w u ∧ u.tr = w.tr ∧ v' = { u.v with fallen := insert s w.v.fallen } ∧
      l' = .fell s :: u.l := by
    cases e : w.v.origin s with
    | none => rw [e] at this; exact ⟨w, i, .refl _, rfl, this⟩
    | some o =>
      rw [e] at this
      have m := kept o e
      refine ⟨_, ?_, Quiet.note .., rfl, this⟩
      refine ⟨fun y => by simp [World.note, Vault.note, i.log], i.clean.cons fun calm clash => ?_, fun f => ?_⟩
      · have n := i.clean.clash (calm.mono (List.suffix_cons ..))
        have us : (Mark.kept s (w.v.ring s).hk o.2.1 (record C.F s.2 share o.2.2 (w.v.ring s).held)).Uses (CT := kem.CT) (.hk s) _ _ :=
          .inl ⟨rfl, rfl, rfl⟩
        rcases clash with x | ⟨h', k, x, ⟨rfl, rfl, rfl⟩ | x', clash⟩
        · cases x
        swap; cases x'
        rcases clash with ⟨t, h', ne, k', x', tag, e', m', us'⟩ | ⟨no, -⟩ | ⟨k', ne, x', e', m', us'⟩ | ⟨_, _, _, _, no, -⟩ | ⟨no, -⟩ |
          ⟨_, _, _, _, _, _, no, -⟩ | ⟨_, _, _, no, m'⟩ | ⟨_, ⟨_, no⟩ | ⟨_, _, _, no⟩ | ⟨_, _, _, no⟩, -⟩
        any_goals cases no
        exacts [ne (name_unique n m m' us us' t tag).symm, ne (key_unique n m' m us' us), m' m]
      · refine (i.base (f.anti (Quiet.note ..).toGrows)).quiet (Quiet.note ..) fun y hy => ?_
        rcases List.mem_cons.1 hy with rfl | hy
        exacts [.inr ⟨rfl, s, _, rfl, List.mem_cons_of_mem _ m⟩, .inl hy]
  subst hv hl
  intro w'
  have im : Inv C (u.mark (.fell s)) := iu.mark (by simp) fun _ => trivial
  have le : Le u w' := ⟨⟨List.suffix_cons .., tu ▸ List.Subset.refl _, by rw [tu], List.Subset.refl _, qu.still ▸ subset_insert .., fun _ => rfl⟩,
    fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ a => ⟨a, rfl⟩, fun _ _ y a => ⟨y, qu.g ▸ a, .refl y⟩⟩
  refine ⟨⟨im.log, im.clean, fun f => have B := iu.base (f.anti le.toGrows); B.same le rfl rfl rfl rfl
    (fun s r y a => ⟨(B.runs s r y (qu.g ▸ a)).mono le, y, qu.g ▸ a, rfl, rfl⟩) fun y hy => ?_⟩, qu.le.trans le, rfl,
    qu.ring, qu.dest, qu.link, qu.origin, qu.inner⟩
  rcases List.mem_cons.1 hy with rfl | hy
  exacts [.inr trivial, .inl hy]
omit hs in
/-- A call of the PRF from outside. -/
theorem call_ask {k x y v' l'} (h : Does C (.ask k x) (w.v, w.l) y (v', l')) :
    let w' : World E L kem := { w with v := v', l := l' }; Inv C w' ∧ Quiet w w' := by
  obtain ⟨rfl, rfl⟩ := ask_spec h
  exact ⟨i.note (y := .asked k x) (by simp), Quiet.note w (.asked k x)⟩
end Graupel.Reshare.Moves.Sound
