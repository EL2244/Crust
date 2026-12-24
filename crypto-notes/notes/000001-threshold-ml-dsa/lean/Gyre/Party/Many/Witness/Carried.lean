import Gyre.Party.Many.Witness.Play
import Gyre.Party.Many.Proof.Gifted
/-! # In a good world a key is made, moves to a second record, and can be forged under its new name by one who holds a signature -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Polynomial
variable (w : Cast) (wide : Bool) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)

/-- After the moves `l`, the disks hold shares of the key `k` in the first record under the name of `old`, and in the second record under
the name of `new`. The moves hold the parcels of an honest coordinator, whose members are the holders' processes. No clause says that a key generation made
the first shares, or that the newcomers' shares came from these parcels. -/
structure Carried (l : List (Move w.p)) (s : w.St) (k : Circuit.KeyDraw) (old new : Sharing) (P Q : Fin 1280 → Fq[X]) : Prop where
  key : old.rho = k.2.2 ∧ old.t = image (E k.2.2) k.key ∧ new.rho = old.rho ∧ new.t = old.t ∧ new.name ≠ old.name
  secret : ∀ t, (P t).natDegree ≤ w.c₁.f ∧ (P t).eval 0 = modq k.key.1 t ∧ (Q t).natDegree ≤ (w.c₂ old).f ∧ (Q t).eval 0 = modq k.key.1 t
  first : w.Seated w.c₁ w.here₁ w.a₁
  second : w.Seated (w.c₂ old) w.here₂ w.a₂
  outside : ∃ j ∈ w.here₂, (identity w.κ w.ids (w.a₂ j) []).vk ∉ w.c₁.keys
  holders : ∀ i ∈ w.here₁, entry w i (w.share wide old P i) ∈ s.disk
  newcomers : ∀ j ∈ w.here₂, ∃ e ∈ s.disk, New w old new Q j e
  only : ∀ e ∈ s.disk, (∃ i ∈ w.here₁, e = entry w i (w.share wide old P i)) ∨ ∃ j ∈ w.here₂, New w old new Q j e
  handed : ∃ c xs, start w.O (w.x₂ wide old) w.me (fun i => w.link (w.slot₁ i)) Cast.fresh (fun i => some (w.share wide old P i)) w.here₁ = some (c, xs) ∧
    (w.run H E Ends 4 c xs).1 = .gifts ∧ (∀ i ∈ w.here₁, proc w (.reshare old.name (w.c₂ old) 0) (w.run H E Ends 4 c xs).2.2 i ∈ s.procs) ∧
    ∀ j ∈ w.here₂, ∃ b, (j, b) ∈ (w.run H E Ends 4 c xs).2.1.parcels ∧ .receive (w.a₂ j) w.c₁ old (w.c₂ old) b 0 ∈ l
  clean : s.gone = [] ∧ s.approved = [] ∧ s.leaving = []
  born : (s.born (machine w.O H E Ends w.dec).log).length ≤ 1
  tried : ((s.opened (machine w.O H E Ends w.dec).log).map (·.2.2.2)).sum = 0
/-- All clauses of a win hold, for the share `h` that the game finds under the name. -/
def Won (NG N : ℕ) (y : Bytes × Bytes × Sig) (s : w.St) (h : Entry w.p Share) : Prop :=
  s.disk.find? (·.held.sharing.name = y.1) = some h ∧ Env.closed.law (accepts (fun x => pure (H x)) 55
    (.of (h.held.sharing.rho, E h.held.sharing.rho) h.held.sharing.t) y.2.1 y.2.2) = .pure True ∧
  s.Open w.κ w.ids w.O (·.sharing) (machine w.O H E Ends w.dec).log NG N h y.2.1
variable {w wide H E Ends}
theorem find_unique {β : Type} {l : List β} {P : β → Bool} {a} (ha : a ∈ l) (h : P a) (u : ∀ x ∈ l, P x → x = a) : l.find? P = some a := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨a, ha, h⟩)
  rw [hx, u x (List.mem_of_find?_eq_some hx) (List.find?_some hx)]
theorem Cast.Good.carried (h : w.Good wide H E Ends) : ∃ l s k old new P Q, l.length ≤ 34 * w.here₁.length + 2 * w.here₂.length ∧
    Reach w wide H E Ends l s ∧ Carried w wide H E Ends l s k old new P Q := by
  obtain ⟨c, xs, n, hn, old, P, st, ⟨k, k₁, k₂, k₃⟩, ends, deg, stored⟩ := h.key
  have := h.slots; have := h.procs
  have p₁ := play_links (wide := wide) (H := H) (E := E) (Ends := Ends) h.first (old := none) h.parent₁ nofun (seeds := []) nofun w.here₁ h.first.nodup
    (fun _ => id) (by simp; omega) ⟨[], le_rfl, .start⟩
  have slot (post) (i) (hi : i ∈ w.here₁) := (slot_eq h.first (seeds := []) (u := w.c₁.purpose w.O) nofun post hi).trans (congrArg some (zero_add _))
  have p₂ := play_joins h.first (job := .keygen 0) st (fun i hi => List.append_nil (_ ++ _) ▸ slot [] i hi) (fun _ _ => ⟨rfl, rfl, rfl⟩)
    nofun w.here₁ (fun _ => id) (by simp; omega) p₁
  obtain ⟨_, p₃, ys, got, disk, rfl, hd, all⟩ := (Mid.start (st := True) st).drive h.first (fun _ _ τ => tame_keygen E τ) (fun _ => rfl)
    (dec := w.dec) (assemble := fun _ _ _ _ => none) n p₂ c
  have held (i) (hi : i ∈ w.here₁) : got i = some (w.share wide old P i) ∧ old.name.length = 64 := by
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 (stored i hi)
    obtain ⟨-, px, own⟩ := all i hi
    refine ⟨?_, px.elim (fun z => by rw [z.2.2.2] at hy; cases hy) fun z => by have := (z.stored y hy).2; rwa [e] at this⟩
    cases g : got i <;> rw [g] at own
    · rw [own.2] at hy; cases hy
    · rw [← own.2.2 y hy, e]
  replace hd (e) : e ∈ disk ↔ ∃ i ∈ w.here₁, e = entry w i (w.share wide old P i) := by
    rw [hd, or_iff_right List.not_mem_nil]
    exact exists_congr fun i => and_congr_right fun hi => by simp [(held i hi).1]
  obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil _ h.first.some
  obtain ⟨second, par, apart⟩ := h.second old (held i₀ hi₀).2
  have fresh : ∀ x ∈ [] ++ w.here₁.map (w.a₁ ·, w.c₁.purpose w.O), x.2 ≠ (w.c₂ old).purpose w.O := fun x hx => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact apart
  have p₄ := play_links second (old := some w.c₁) par (by rintro _ ⟨⟩; exact ⟨h.first.formed, h.first.valid⟩) fresh w.here₂ second.nodup
    (fun _ => id) (by simpa using h.slots) p₃
  obtain ⟨c', xs', st', gifts, new, Q, ne, hQ, each⟩ := h.move old P (held i₀ hi₀).2 deg
  have p₅ := play_joins h.first (job := .reshare old.name (w.c₂ old) 0) st' (slot _) (fun i hi => ⟨find_unique ((hd _).2 ⟨i, hi, rfl⟩)
      (by simp [entry]) fun e he x => by
        obtain ⟨j, hj, rfl⟩ := (hd e).1 he
        rw [(List.idxOf_inj hj).1 (of_decide_eq_true x)], rfl, rfl⟩)
    (by rintro _ ⟨⟩; exact ⟨second.formed, second.fit⟩) w.here₁ (fun _ => id) (by simp; omega) p₄
  obtain ⟨_, ⟨l, len, p₆⟩, ys', got', disk', rfl, hd', all'⟩ := Mid.drive (H := H) (E := E) (x := w.x₂ wide old) (st := False) h.first (fun _ _ _ => trivial) False.elim
    (dec := w.dec) (assemble := fun _ _ _ _ => none) 4 (Mid.start st') p₅ c'
  have dry (i) (hi : i ∈ w.here₁) : got' i = none ∧ ys' i = (w.run H E Ends 4 c' xs').2.2 i := by
    obtain ⟨-, -, own⟩ := all' i hi
    cases g : got' i <;> rw [g] at own
    exacts [⟨rfl, own.1⟩, own.1.elim]
  replace hd' (e) : e ∈ disk' ↔ ∃ i ∈ w.here₁, e = entry w i (w.share wide old P i) := by
    rw [hd', hd, or_iff_left fun ⟨i, hi, _, x, _⟩ => by rw [(dry i hi).1] at x; cases x]
  choose! b sent hb using each
  obtain ⟨more, p₇, news⟩ := play_receives h.first second ends ne (fun j hj => by simpa [Cast.slot₂] using slot_eq second fresh [] hj) (fun e he => by
    obtain ⟨i, hi, rfl⟩ := (hd' e).1 he
    exact ⟨List.idxOf_lt_length_of_mem hi, rfl, rfl, h.first.fit⟩) hb p₆ w.here₂ second.nodup fun _ => id
  obtain ⟨j₀, hj₀⟩ := List.exists_mem_of_ne_nil _ second.some
  have logs {y : Job × Bytes × Bytes × ℕ} (hy : y ∈ (([] ++ w.here₁.map (proc w (.keygen 0) ys) ++ w.here₁.map (proc w (.reshare old.name (w.c₂ old) 0) ys')).flatMap
      fun x : Proc w.p Member => (logOf x.member).map (x.job, ·))) : y.2.2.2 = 0 ∧ (∀ n, y.1 = .keygen n → y.2.1 = w.sid) := by
    obtain ⟨x, hx, h₁⟩ := List.mem_flatMap.1 hy
    obtain ⟨_, h₂, rfl⟩ := List.mem_map.1 h₁
    obtain ⟨v, hv, rfl⟩ := mem_logOf.1 h₂
    have key {st x₀} (z : Plain st w.O x₀ x.member) : v.2 = 0 ∧ Listed st w.O x₀ x.member := by
      rcases hv with hv | hv
      · obtain ⟨r, ph, -, rfl⟩ := mem_gifted.1 hv
        exact ⟨rfl, z.resolve_left fun ⟨_, ⟨_, c⟩, _⟩ => by cases ph.symm.trans c⟩
      · exact z.elim (fun z => absurd (z.2.2.1 ▸ hv : v ∈ []) List.not_mem_nil) fun z => ⟨z.zero v hv, z⟩
    rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    · refine ⟨(key (all i hi).1).1, fun _ _ => ?_⟩
      obtain ⟨m, short, e⟩ := (key (all i hi).1).2.batch; exact h.one m _ short e
    · exact ⟨(key (all' i hi).1).1, nofun⟩
  refine ⟨_, _, k, old, new, P, Q, ?_, p₇, ⟨k₁, k₂, (hb j₀ hj₀).2.2.1 ▸ rfl, (hb j₀ hj₀).2.2.1 ▸ rfl, ne⟩,
    fun t => ⟨deg t, k₃ t, (hQ t).1, (hQ t).2.trans (k₃ t)⟩, h.first, second, h.outside, fun i hi => List.mem_append_left _ ((hd' _).2 ⟨i, hi, rfl⟩),
    fun j hj => ?_, fun e he => (List.mem_append.1 he).imp (hd' e).1 fun he => ?_, ⟨c', xs', st', gifts, fun i hi => List.mem_append_right _
      (List.mem_map.2 ⟨i, hi, by rw [proc, proc, (dry i hi).2]⟩), fun j hj => ⟨_, sent j hj, List.mem_append_right _ (List.mem_map_of_mem hj)⟩⟩,
    ⟨rfl, rfl, rfl⟩, (List.nodup_dedup _).length_le_of_subset (l₂ := [w.sid]) fun y hy => ?_, List.sum_eq_zero fun y hy => ?_⟩
  · have := Nat.mul_le_mul_right w.here₁.length hn
    rw [List.length_append, List.length_map]; rw [List.length_nil] at len; omega
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hj
    exact ⟨_, List.mem_append_right _ (List.getElem_mem _), List.Forall₂.get news hm (news.length_eq ▸ hm)⟩
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem he
    exact ⟨_, List.getElem_mem _, List.Forall₂.get news (news.length_eq ▸ hm) hm⟩
  · obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 (List.mem_dedup.1 hy)
    split at e <;> cases e
    exact List.mem_singleton.2 ((logs (List.mem_dedup.1 hx)).2 _ ‹_›)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (logs (List.mem_dedup.1 hx)).1
variable {l : List (Move w.p)} {s : w.St} {k old new P Q}
/-- With a signature under the key, all clauses of a win hold under the new name, for one key generation and no attempt to sign. -/
theorem Carried.won (h : Carried w wide H E Ends l s k old new P Q) (m : Bytes) : ∃ σ e, Won w H E Ends 1 0 (new.name, m, σ) s e ∧
    e.record = w.c₂ old ∧ e.root = old.name := by
  have sh : Online.Short k.key := Circuit.size_key k
  obtain ⟨x, σ, z⟩ := Online.zero_accepted H (E k.2.2) sh 0 (Online.muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) m)
  have acc := Online.passOut_valid (a := (k.2.2, E k.2.2)) sh (Online.forward sh Online.inRange_zero z).1
  obtain ⟨j₀, hj₀⟩ := List.exists_mem_of_ne_nil _ h.second.some
  obtain ⟨e₀, m₀, n₀⟩ := h.newcomers j₀ hj₀
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := s.disk) (p := fun x => decide (x.held.sharing.name = new.name))).2
    ⟨e₀, m₀, by simp [n₀.2.2.1]⟩)
  obtain ⟨j, -, nw⟩ := (h.only e (List.mem_of_find?_eq_some he)).resolve_left fun ⟨i, _, x⟩ => by
    have := List.find?_some he
    rw [x] at this
    exact h.key.2.2.2.2 (of_decide_eq_true this).symm
  obtain ⟨-, c₂, c₃⟩ := h.clean
  refine ⟨σ, e, ⟨he, ?_, nw.2.2.2.2.2.2.2.2, by simp [State.Broken, c₃], ?_, h.born, h.tried.le⟩, nw.2.2.2.2.2.2.1, nw.2.2.2.2.2.2.2.1⟩
  · rw [nw.2.2.1, h.key.2.2.1, h.key.2.2.2.1, h.key.1, h.key.2.1]; erw [acc]; exact Env.law_pure _ _
  · rintro ⟨y, hy, -, -, many⟩
    simp only [c₂, List.not_mem_nil, and_false, Finset.filter_false, Finset.card_empty, add_zero] at many
    rcases h.only y hy with ⟨i, -, rfl⟩ | ⟨i, -, x⟩
    · exact h.first.many.not_ge many
    · rw [x.2.2.2.2.2.2.1] at many; exact h.second.many.not_ge many
theorem Reach.game_pos (h : Reach w wide H E Ends l s) {NG N out e} (won : Won w H E Ends NG N out s e) :
    0 < game w.p w.κ w.K (fun g => machine (oracles w.κ g) H E Ends w.dec) wide H E NG N (script l out) := by
  obtain ⟨name, m, σ⟩ := out
  obtain ⟨V, acc⟩ := Seeds.accepts_pure H (.of (e.held.sharing.rho, E e.held.sharing.rho) e.held.sharing.t) m σ
  unfold game
  refine h.pos _ (P := V ∧ s.Open w.κ w.ids w.O (·.sharing) (machine w.O H E Ends w.dec).log NG N e m) ?_
    ⟨Seeds.pure_true.1 (acc ▸ won.2.1), won.2.2⟩
  dsimp only
  erw [won.1]
  dsimp only
  erw [acc]
  exact Party.Witness.mem_pure _
/-- A script that meets the premises leads to such a state with a positive chance. -/
theorem Cast.Good.moves (h : w.Good wide H E Ends) (out) : ∃ l enc₀, l.length ≤ 34 * w.here₁.length + 2 * w.here₂.length ∧
    Premises wide w.p w.κ w.K w.dec enc₀ (script l out) (2 ^ 128) (2 ^ 40) (2 ^ 100) (2 ^ 100) 6 ∧
    0 < odds w wide H E Ends (script l out) fun _ s => ∃ k old new P Q, Carried w wide H E Ends l s k old new P Q := by
  obtain ⟨l, s, k, old, new, P, Q, len, r, car⟩ := h.carried
  obtain ⟨e, he⟩ := h.premises _ (script_bounded r.short (by have := h.few; omega) out)
  exact ⟨l, e, len, he, r.odds_pos ⟨_, _, _, _, _, car⟩⟩
/-- On each message, such a script with a signature wins under the new name with a positive chance. -/
theorem Cast.Good.wins (h : w.Good wide H E Ends) (m : Bytes) : ∃ l name σ enc₀, l.length ≤ 34 * w.here₁.length + 2 * w.here₂.length ∧
    Premises wide w.p w.κ w.K w.dec enc₀ (script l (name, m, σ)) (2 ^ 128) (2 ^ 40) (2 ^ 100) (2 ^ 100) 6 ∧
    0 < odds w wide H E Ends (script l (name, m, σ)) (fun y s => ∃ k old new P Q e, Carried w wide H E Ends l s k old new P Q ∧
      y.1 = new.name ∧ Won w H E Ends 1 0 y s e ∧ e.record = w.c₂ old ∧ e.root = old.name) ∧
    0 < game w.p w.κ w.K (fun g => machine (oracles w.κ g) H E Ends w.dec) wide H E 1 0 (script l (name, m, σ)) := by
  obtain ⟨l, s, k, old, new, P, Q, len, r, car⟩ := h.carried
  obtain ⟨σ, e, won, z⟩ := car.won m
  obtain ⟨enc₀, he⟩ := h.premises _ (script_bounded r.short (by have := h.few; omega) (new.name, m, σ))
  exact ⟨l, _, σ, enc₀, len, he, r.odds_pos ⟨_, _, _, _, _, e, car, rfl, won, z⟩, r.game_pos won⟩
end Gyre.Party.Many.Witness
