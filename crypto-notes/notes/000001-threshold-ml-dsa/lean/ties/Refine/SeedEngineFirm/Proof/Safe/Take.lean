import Refine.SeedEngineFirm.Proof.Safe.Needs
/-! # Firm parties: take and finish find what they read, and keep the invariant -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {x : Member} {aes : Cipher} {k : keys.Keys}

/-! ## Join -/
theorem takeRoot_keeps (x : Member) (b : Bytes) : ∃ t, (x.takeRoot b).2 = { x with tally := t } := by
  unfold Member.takeRoot
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
theorem drawn_mems {P : Plan} {m : Mem} (h : FirmOk P) (b : P.run = false) (hj : k.me.val < P.terms.n.val) (s : Shaped P m)
    (hs : m.stars = []) (rid) : Mems P k.me.val (Batch.drawn aes P k .Mask rid (Batch.drawn aes P k .Source rid m)) 0 0 0 := by
  have g := grows_drawn (σ := 0) (P := P) (m := Batch.drawn aes P k .Source rid m) aes k rid fun r => (region P r).stream = .Mask
  have due {w} (hw : w < P.nodes.val.length) (d : Due P 0 0 w) : DrawnFrom P w .Source ∨ DrawnFrom P w .Mask := by
    rcases d with d | d | d
    · exact absurd d.2 (Nat.not_lt_zero _)
    · obtain ⟨p, hp, a, ha, rfl, -⟩ := (flows h).shown w hw d.1
      have := (round_in (h.steps p hp)).1
      have := ((flows h).wires p hp a ha).2.2.2.1 ▸ d.2
      omega
    · simpa [Early, b] using d
  refine ⟨fun w hw _ d => (due hw d).elim (fun u => g.points w (drawn_from aes k rid u)) (drawn_from aes k rid),
    fun _ w hw l d kn => (due hw d).elim (fun u => g.values w (drawn_known h (batch_of h b).flow aes rid u hw hj kn))
      fun u => drawn_known h (batch_of h b).flow aes rid u hw hj kn, fun p hp t => ?_, g.shaped ((grows_drawn (σ := 0) ..).shaped s),
    fun a (ha : a ∈ m.stars) => by simp [hs] at ha, show m.stars.length ≤ _ by simp [hs]⟩
  have := (round_in (h.steps p hp)).1; omega
theorem first_waits {P : Plan} {me : ℕ} {m : Mem} (B : BatchOk P) : Waits P me m ((List.range (rounds P + 1)).map (waitsAt P)) 0 0 := by
  refine ⟨fun l hl w hw => ?_, fun w hw lo _ => .inr ⟨Nat.zero_le _, ?_⟩⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hl
    simp only [waitsAt, List.mem_filter, List.mem_range, decide_eq_true_eq] at hw
    exact ⟨hw.1, hw.2.2⟩
  · have := B.ready.1 _ (node_eq hw ▸ List.getElem_mem hw)
    rw [Nat.max_zero, bang (by simp; omega)]
    simp [waitsAt, hw, lo]
/-- After an inner step of take, send or finish. -/
def Took {α : Type} (x : Member) (a : Member.Move α) : Prop := Core a.2.toParty ∧ ((∃ u, a.1 = .ok u) ∨ a.2.phase ≠ x.phase → Good a.2)
theorem took_no {α : Type} {y : Member} (C : Core y.toParty) (e : y.phase = x.phase) (n : Abort) : Took (α := α) x (.error n, y) :=
  ⟨C, fun t => (t.elim nofun fun t => t e).elim⟩
theorem joining_fine (G : Good x) (n : x.now = .Joining) (hk : x.On k) (reply : Bytes) : Fine (x.joining aes k reply) (Took x) := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  obtain ⟨C, G⟩ := G
  obtain ⟨s, J⟩ := (G ns).1 ph
  unfold Member.joining
  split
  · obtain ⟨t, e⟩ := takeRoot_keeps x reply
    refine .pure ⟨e ▸ C, fun _ => ?_⟩
    rw [e]
    exact ⟨C, fun _ => ⟨fun _ => ⟨s, J⟩, by simp [ph], by simp [ph]⟩⟩
  split
  swap
  · exact .pure ⟨C, fun _ => good_idle C nofun nofun nofun⟩
  obtain ⟨b, d, wa, li, wo, sh, st⟩ := J
  have h := C.1
  have M := drawn_mems (aes := aes) h b (hk.1 ▸ C.me_lt) sh st x.rid
  rw [hk.1] at M
  dsimp only
  generalize Batch.drawn aes x.plan k .Mask _ _ = m at M ⊢
  refine .need (fun t D hD e w hw => let ⟨_, hl⟩ := Option.isSome_iff_exists.1 t; M.nu h hl hD e hw) (.pure ⟨C, fun _ => ?_⟩)
  have g : Grows x.plan 0 m (if x.plan.link.isSome then linkStart x.plan x.me m else m) := by
    split
    exacts [grows_linkStart, .refl ..]
  refine good_ready C rfl rfl ?_
  refine ⟨?_, ?_, ?_, ⟨by simp [wo], by simp [wo, Open, d], by simp [wo]⟩, by simp [b], fun _ _ => by simp [bitsOf, Vec.There]⟩ <;> dsimp only
  · rw [d]; exact M.grows (g.trans (grows_handed (k_there _)))
  · rw [d, wa]; exact first_waits (batch_of h b)
  rw [d, li]
  split
  swap
  · exact links_none ..
  refine ⟨fun _ => ‹_›, ?_, fun _ _ _ _ t => by omega, ?_, fun _ _ _ _ t => by omega⟩
  all_goals rintro _ ⟨⟩ _ _ _; rfl

/-! ## The reply to a round -/
theorem weigh_link {y : Party} {d : ℕ} (h : FirmOk y.plan) (e : y.done = d + 1) {c s} (M : Mems y.plan y.me y.mem (d + 1) c s)
    (L : Links y.plan y.link d (d + 1)) : Fine y.weigh fun o => Links y.plan o (d + 1) (d + 1) := by
  have one {l l' : Link} (a : l ∈ y.plan.link) (b : l' ∈ y.plan.link) : l' = l := Option.mem_unique b a
  unfold Party.weigh
  split
  swap
  · exact .pure (links_none ..)
  rename_i z hz
  split
  · rename_i t
    obtain ⟨l, hl, t⟩ := t
    have c0 := L.before z hz l hl (by omega)
    refine .need ⟨L.early z hz l hl (by omega), c0, M.coin h hl 0 (by omega) (by omega)⟩ (.map (.draws fun y' q => ?_))
    obtain ⟨a, -, q⟩ := Option.bind_eq_some_iff.1 q
    obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 q
    refine ⟨fun _ => by simp [show y.plan.link = some l from hl], ?_, ?_, ?_, ?_⟩
    · intro _ _ l' h t; obtain rfl := one hl h; omega
    · rintro _ ⟨⟩ _ _ _; simp [weightsIn]
    · rintro _ ⟨⟩ _ _ _; exact c0
    · intro _ _ l' h t; obtain rfl := one hl h; omega
  · rename_i t
    have ne (l) (hl : l ∈ y.plan.link) : d ≠ l.after.val := fun c => t ⟨l, hl, by omega⟩
    exact .pure ⟨L.there, fun y h l hl t => L.early y h l hl (by omega), fun y h l hl t => L.weights y h l hl (by have := ne l hl; omega),
      L.before, L.coin⟩
theorem takeTail_keeps (x : Member) (r : ℕ) (b : Bytes) : ∃ t p ph, (x.takeTail r b).2 = { x with tally := t, passed := p, phase := ph } ∧
    (ph = x.phase ∨ ph = .Closed ∧ (x.takeTail r b).1 ≠ .ok () ∨
      ph = .Locked ∧ x.plan.run = false ∧ ∃ c, revealIn x.plan r = some c ∧ p[c]? = some true) := by
  obtain ⟨a, ea, t, e⟩ : ∃ a : Member.Move Unit, (if (commitIn x.plan r).isSome then x.takeRoot b else (.ok (), x)) = a ∧
      ∃ t, a.2 = { x with tally := t } := by
    refine ⟨_, rfl, ?_⟩
    split
    exacts [takeRoot_keeps x b, ⟨_, rfl⟩]
  unfold Member.takeTail
  dsimp only
  rw [ea]
  split
  · exact ⟨t, _, _, e, .inl rfl⟩
  cases q : revealIn x.plan r with
  | none => exact ⟨t, _, _, e, .inl rfl⟩
  | some c =>
    rw [e]
    refine ⟨_, _, _, rfl, ?_⟩
    dsimp only [Option.elim, Member.tallied]
    split
    · exact .inr (.inl ⟨rfl, nofun⟩)
    rename_i g
    split
    · exact .inl rfl
    · refine .inr (.inr ⟨rfl, by simpa using ‹¬ x.plan.run = true›, c, rfl, ?_⟩)
      rw [List.getElem?_set_self (by simp; omega), decide_eq_true (not_not.1 g)]
theorem fold_fine {d s : ℕ} (h : FirmOk x.plan) (D : Works x.plan x.works d (Open x.plan (d + 1) s))
    (G : ∀ z, IsRing x.plan z → (testAt x.plan z.1 z.2).weighed.val ≤ d → ∀ l, Slots.GroupsThere x.plan (testAt x.plan z.1 z.2) x.mem l)
    {c s'} (M : Mems x.plan x.me x.mem (d + 1) c s') :
    Fine (x.fold (d + 1)) fun b => b.1 → Works x.plan b.2 (d + 1) (Open x.plan (d + 1) s) := by
  unfold Member.fold
  refine (fine_loop _ _ (fun u (b : Bool × List Work) => b.1 → b.2.map key = u.map key ∧ ∀ a ∈ b.2, a.level = levelAt x.plan (d + 1) (key a))
    _ (by simp) ?_).mono fun b h g => ⟨(h g).1 ▸ D.nodup, (h g).1 ▸ D.keys, (h g).2⟩
  intro u c v e a I
  have mem : c ∈ x.works := by simp [e]
  obtain ⟨z, w, -⟩ := D.has mem
  have lv := D.level c mem
  have T := z.test h
  have cnt := (test_facts T).2.1
  have snoc {c' : Work} (g : a.1) (e : key c' = key c) (l : c'.level = levelAt x.plan (d + 1) (key c)) :
      (a.2 ++ [c']).map key = (u ++ [c]).map key ∧ ∀ b ∈ a.2 ++ [c'], b.level = levelAt x.plan (d + 1) (key b) :=
    ⟨by simp [(I g).1, e], fun b hb => (List.mem_append.1 hb).elim ((I g).2 b) fun hb => by rw [List.mem_singleton.1 hb, l, e]⟩
  simp only [key, levelAt] at w lv T cnt snoc
  dsimp only
  split
  swap
  · exact .pure nofun
  rename_i g
  refine .need w ?_
  split
  swap
  · exact .pure fun _ => snoc g rfl (by omega)
  rename_i le
  refine .need ⟨by omega, G _ z (Nat.le_of_lt_succ w) _, ?_⟩ ((fine_any _).bind fun b _ => .pure fun sm => ?_)
  · obtain ⟨⟨i, -⟩, ro⟩ := T.levels c.level (by omega)
    obtain ⟨_, o, -, eo⟩ := masked_of (h.steps _ i.1) (.inl i.2.1)
    rw [Slots.KeptThere, Check.keptAt, eo]
    exact M.out h i.1 (by omega) eo
  · obtain ⟨σ, eσ⟩ := Option.isSome_iff_exists.1 sm
    rw [eσ]
    exact snoc g rfl (by dsimp only [Option.elim]; omega)
theorem lock_place (h : FirmOk x.plan) (b : x.plan.run = false) {j} (hj : j ∈ listed (preparers x.plan)) :
    let p := (locks x.plan)[(listed (preparers x.plan)).idxOf j]!; p < x.plan.steps.val.length ∧ (step x.plan p).round.val = 1 := by
  obtain ⟨n, all⟩ := List.forall₂_iff_get.1 (batch_of h b).locks.1
  have lt := List.idxOf_lt_length_of_mem hj
  have := all _ (n ▸ lt) lt
  rw [bang (n ▸ lt)]
  exact ⟨this.1.1, this.2⟩
theorem taken_fine (G : Good x) (n : x.now = .Working) (reply : Bytes) : Fine (x.taken reply) (Took x) := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  obtain ⟨C, G⟩ := G
  have h := C.1
  unfold Member.taken
  dsimp only
  split
  · exact .pure (took_no C rfl _)
  rename_i s
  obtain ⟨d, M, wa, L, D, na, -⟩ := ((G ns).2.2 ph).2.2 (not_not.1 s)
  split
  · exact .pure (took_no C rfl _)
  split
  · exact .pure (took_no (by exact C) (by rfl) _)
  rename_i ok
  have r := after_read h d ok M.shaped fun w => masks_there M wa h
  have M' := M.read h r
  generalize x.afterPlaces reply = m at *
  generalize digest _ _ = g
  generalize (if 0 < appended _ _ then _ else _ : Bytes) = more
  refine (weigh_link (y := { x.toParty with mem := m, g, done := x.done + 1, stage := .Ready }) h rfl M' L).bind fun o L' => ?_
  generalize hy : Member.takeTail _ _ _ = a
  obtain ⟨t, p, f, e, q⟩ := hy ▸ takeTail_keeps _ (x.done + 1) _
  obtain ⟨res, y⟩ := a
  dsimp only at e q ⊢
  subst e
  have C' : Core { x.toParty with mem := m, g, done := x.done + 1, stage := .Ready, link := o } := ⟨h, C.2.1, d, C.2.2.2⟩
  have lk (l : List Work) (b : x.plan.run = false) : Good { x with
      mem := m, g, done := x.done + 1, stage := .Ready, link := o, views := x.views ++ [g], more, tally := t, passed := p, phase := .Locked, works := l } :=
    ⟨C', fun _ => ⟨nofun, fun _ => ⟨b, fun j hj => M'.reply h (lock_place h b hj).1 (by rw [(lock_place h b hj).2]; omega)⟩, nofun⟩⟩
  split
  · rename_i c
    refine .pure ⟨C', fun u => ?_⟩
    rcases q with rfl | ⟨rfl, -⟩ | ⟨rfl, b, -⟩
    exacts [(u.elim (fun ⟨_, u⟩ => c u) fun u => u rfl).elim, good_idle C' nofun nofun nofun, lk _ b]
  rename_i c
  refine (fold_fine (x := { x with mem := m, link := o, g, done := x.done + 1, stage := .Ready, views := x.views ++ [g], more, tally := t, passed := p, phase := f })
    h D (fun z hz w l _ a ha => ?_) M').bind fun b hb => .pure ⟨C', fun u => ?_⟩
  · obtain ⟨i, hi, hw⟩ := factor_row ha
    refine r.points a (fun ⟨p, hp, e, u, hu, q⟩ => ?_) (row_there M wa h hz w hi hw)
    have := (free_line h (line_mem ((test_facts (hz.test h)).1 i hi)) hw).2.1 (x.done + 1) p hp u hu q
    omega
  · rcases q with rfl | ⟨-, n⟩ | ⟨rfl, b, -⟩
    · refine good_ready C' ph rfl ⟨M', wa.read r, L', hb ?_, na, nofun⟩
      by_contra n
      simp [n] at u
    · exact absurd n c
    · exact lk _ b

theorem take_fine (G : Good x) (reply : Bytes) : Fine (x.take aes k reply) fun a => Good a.2 := by
  unfold Member.take
  split
  swap
  · exact .pure G
  rename_i c
  refine .map (Fine.mono (Q := Took x) ?_ fun a t => ?_)
  · split
    exacts [joining_fine G ‹_› c.1 reply, taken_fine G (c.2.resolve_left ‹_›) reply]
  · split
    exacts [good_ends t.1 fun u e => t.2 (.inl ⟨u, e⟩), t.2 (.inr ‹_›)]

theorem finish_fine (G : Good x) (reply : Bytes) : ∃ a, x.finish reply = .ok a ∧ Good a.2 := by
  unfold Member.finish
  dsimp only
  split
  · exact ⟨_, rfl, G⟩
  rename_i c
  split
  · exact ⟨_, rfl, G⟩
  obtain ⟨ns, ph⟩ := now_eq (not_not.1 fun t => c (.inl t)) nofun
  have L := (G.2 ns).2.1 ph
  rw [need, if_pos ⟨L.1, fun j hj => L.2 j (List.mem_of_mem_erase hj)⟩]
  split
  · exact ⟨_, rfl, good_idle G.1 nofun nofun nofun⟩
  · exact ⟨_, rfl, G⟩

end Refine.SeedEngineFirm.Proof.Safe
