import MoulinCores.Proof.Wire.Frame

/-! # Each admitted call keeps the facts on the desk -/
noncomputable section
namespace MoulinCores.Wire.Outer
open Common Common.KeyOnly Finset Function Classical Reader
variable {p : Profile} {R : Rings p} {C : Finset p.Party} {N : Counts} {key : Key} {W : Desk R} {V V' : Vault p}
  {y : Name → p.Party → Vec 5 Fq} {B : Book p}

theorem Kept.sending (k : Kept C N W V y) (i : ∃ s, Inv C B s) {j l} {mk : Name → View → Option R.Marks} {ts : Finset Name}
    (sent : ∀ j' l', Sent B j' l' ↔ Sent W.book j' l' ∨ some (j, l) = some (j', l')) (once : ¬ Sent W.book j l)
    (hm : ∀ a v, W.marks a v ≠ none → mk a v = W.marks a v) (marks : ∀ a j v, B.releases a j = some v → mk a v ≠ none)
    (kits : ∀ a j v, B.opens a p.last j = some v → .kit v.kit ∈ W.book.made) (topped : ∀ a j, B.tops a j ≠ none → ∃ r, W.book.Tries a r)
    (tested : (∀ a, a ∈ ts ↔ ∃ j, B.releases a j ≠ none) ∧ #ts ≤ N.tests)
    (e₁ : B.key = W.book.key := by rfl) (e₂ : B.keyed = W.book.keyed := by rfl) (e₃ : B.requests = W.book.requests := by rfl)
    (e₄ : B.status = W.book.status := by rfl) (e₅ : B.made = W.book.made := by rfl) (e₆ : B.started = W.book.started := by rfl)
    (e₇ : B.entered = W.book.entered := by rfl) (e₈ : B.rounded = W.book.rounded := by rfl) (e₉ : B.agreed = W.book.agreed := by rfl)
    (f₁ : B.asked = W.book.asked := by rfl) (f₂ : B.tests = W.book.tests := by rfl) :
    Moves C N W V y { W with book := B, marks := mk, tested := ts } V y none (some (j, l)) := by
  have at' (n r) : B.At n r ↔ W.book.At n r := by unfold Book.At; rw [e₃]
  have tr (a r) : B.Tries a r ↔ W.book.Tries a r := by unfold Book.Tries; rw [at']
  refine ⟨⟨i, by rw [e₁, e₂]; exact k.keyed, by rw [e₁, e₄]; exact k.active, by rw [e₄]; exact k.named, marks, by rw [e₅]; exact kits,
    by simp only [tr]; exact topped, by rw [e₆, e₇]; exact k.fresh, by simp only [tr, e₆, e₇]; exact k.plans, by rw [e₇]; exact k.unused,
    by simp only [at', e₇, e₈]; exact k.full, tested, by rw [e₉, f₁, f₂]; exact k.idle⟩,
    ⟨fun n r => (at' n r).2, fun _ _ => rfl, hm, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨fun a => by simp [e₈], nofun, sent, fun j' l' e => by cases e; exact once⟩⟩

theorem Kept.top (k : Kept C N W V y) {j a msg G} (hp : (W.book.phase j a).map (·.1) = some .ready)
    (i : ∃ s, Inv C { W.book.setPhase j a (some (.topped, { msg })) with
      tops := update W.book.tops a (update (W.book.tops a) j (some msg)), signed := G } s) :
    Moves C N W V y { W with book := { W.book.setPhase j a (some (.topped, { msg })) with
      tops := update W.book.tops a (update (W.book.tops a) j (some msg)), signed := G } } V y none (some (j, .top a msg)) := by
  obtain ⟨⟨_, v₀⟩, e₀, rfl : _ = Phase.ready⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨-, tr, -, nt, -⟩ := k.sound.phase j a _ _ e₀
  have tp (a' l) : update W.book.tops a (update (W.book.tops a) j (some msg)) a' l = if a' = a ∧ l = j then some msg else W.book.tops a' l := by
    by_cases x : a' = a <;> simp [x, update_apply]
  refine k.sending i (fun j' l' => ?_) (by simp [Sent, nt]) (fun _ _ _ => rfl) k.marks k.kits (fun a' l e => ?_) k.tested
  · cases l' with
    | top a' m => simp only [Sent, tp, Option.some.injEq, Prod.mk.injEq, Label.top.injEq]; grind
    | _ => simp [Sent, Book.setPhase]
  · by_cases x : a' = a
    · exact x ▸ tr
    · exact k.topped a' l (by simpa [tp, x] using e)

theorem Kept.opening (k : Kept C N W V y) {j a t v v' c κ} (Spent : Item p → Prop) (hp : W.book.phase j a = some (.before t, v))
    (hk : t = p.last → W.book.Free j c (.kit κ)) (hv : v' = if t = p.last then { v with kit := κ } else v)
    (i : ∃ s, Inv C ((W.book.mark j Spent .spent).opened j a t v') s) :
    Moves C N W V y { W with book := (W.book.mark j Spent .spent).opened j a t v' } V y none (some (j, .stage a t v')) := by
  obtain ⟨-, -, -, -, -, -, -, -, no⟩ := k.sound.phase j a _ _ hp
  have op := (W.book.mark j Spent .spent).opened_opens j a t v'
  refine k.sending i (fun j' l' => ?_) (by simp [Sent, no t le_rfl]) (fun _ _ _ => rfl) k.marks (fun a' l w e => ?_) k.topped k.tested
  · cases l' with
    | stage a' t' w =>
      have := no t le_rfl
      simp only [Sent, op, Option.some.injEq, Prod.mk.injEq, Label.stage.injEq, show (W.book.mark j Spent .spent).opens = W.book.opens from rfl]
      grind
    | _ => simp [Sent, Book.opened, Book.setPhase, Book.mark]
  · rw [op] at e
    split_ifs at e with x
    · obtain rfl := Option.some.inj e
      have h : t = p.last := by grind
      rw [hv, if_pos h]
      exact (k.sound.held j _ (by rw [(hk h).1]; simp)).2
    · exact k.kits a' l w e

theorem Kept.release (k : Kept C N W V y) {j a v} (P : Item p → Prop) (marks : R.Marks) (hp : W.book.phase j a = some (.releasing, v))
    (ad : a ∈ W.tested ∨ #W.tested < N.tests) (i : ∃ s, Inv C { (W.book.mark j P .spent).close j a with
      releases := update W.book.releases a (update (W.book.releases a) j (some v)) } s) :
    Moves C N W V y { W with
      book := { (W.book.mark j P .spent).close j a with releases := update W.book.releases a (update (W.book.releases a) j (some v)) }
      tested := insert a W.tested, marks := update W.marks a (update (W.marks a) v (some ((W.marks a v).getD marks))) }
      V y none (some (j, .release a v)) := by
  obtain ⟨-, -, re, -⟩ := k.sound.phase j a _ _ hp
  have rl (a' l) : update W.book.releases a (update (W.book.releases a) j (some v)) a' l =
      if a' = a ∧ l = j then some v else W.book.releases a' l := by
    by_cases x : a' = a <;> simp [x, update_apply]
  have mk (a' w) : update W.marks a (update (W.marks a) v (some ((W.marks a v).getD marks))) a' w =
      if a' = a ∧ w = v then some ((W.marks a v).getD marks) else W.marks a' w := by
    by_cases x : a' = a <;> simp [x, update_apply]
  refine k.sending i (fun j' l' => ?_) (by simp [Sent, re]) (fun a' w e => ?_) (fun a' l w e => ?_) k.kits k.topped ⟨fun a' => ?_, ?_⟩
  · cases l' with
    | release a' w => simp only [Sent, rl, Option.some.injEq, Prod.mk.injEq, Label.release.injEq]; grind
    | _ => simp [Sent, Book.close, Book.setPhase, Book.mark]
  · rw [mk]; split_ifs with x
    · obtain ⟨rfl, rfl⟩ := x
      obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 e
      simp [e]
    · rfl
  · have := k.marks a' l w
    simp only [rl, mk] at e ⊢
    grind
  · have := k.tested.1 a'
    simp only [mem_insert, rl]
    refine ⟨?_, fun ⟨l, e⟩ => by grind⟩
    rintro (rfl | e)
    · exact ⟨j, by simp⟩
    · obtain ⟨l, e⟩ := this.1 e; exact ⟨l, by grind⟩
  · rcases ad with e | e
    · rw [insert_eq_of_mem e]; exact k.tested.2
    · exact (card_insert_le _ _).trans e

theorem Kept.refused (k : Kept C N W V y) (n x named marks) : Stepped C N W V y (.act n x) named marks (none, W.book) V := by
  have e : noiseAfter V V y (.act n x) = y := by cases x <;> simp [noiseAfter, show modq (0 : Vec 5 ℤ) = 0 from funext fun _ => Int.cast_zero]
  unfold Stepped
  rw [e]
  cases x <;> exact ⟨rfl, k.same⟩

theorem Kept.closed (k : Kept C N W V y) {j a} (i : ∃ s, Inv C (W.book.close j a) s) :
    Moves C N W V y { W with book := W.book.close j a } V y none none := k.calm i (fun _ _ e => e) k.active
theorem Kept.phased (k : Kept C N W V y) {j a t} (i : ∃ s, Inv C (W.book.setPhase j a t) s) :
    Moves C N W V y { W with book := W.book.setPhase j a t } V y none none := k.calm i (fun _ _ e => e) k.active

theorem Kept.act (k : Kept C N W V y) (hk : W.book.key ≠ none) (pk : PK) {n r} (hr : W.book.At n r) (x : Act p) (hx : W.Admits N (.act n x))
    (named marks) : Goes key (fun o V' => (∃ s, Inv C o.2 s) → Stepped C N W V y (.act n x) named marks o V') (W.book.act C N pk n r x) V := by
  have no := fun _ : ∃ s, Inv C W.book s => k.refused n x named marks
  cases x with
  | join j =>
    simp only [Book.act, Goes.ite_iff, Goes.map_iff, Goes.pure_iff]
    refine ⟨fun _ i => ⟨rfl, k.calm i (fun l m e => ?_) fun _ _ _ => hk⟩, fun _ => no⟩
    rw [Book.setStatus_status] at e; split_ifs at e; exact e
  | fail j =>
    simp only [Book.act, Goes.ite_iff, Goes.map_iff, Goes.pure_iff]
    refine ⟨fun _ i => ⟨rfl, k.calm i (fun l m e => ?_) fun _ _ _ => hk⟩, fun _ => no⟩
    rw [Book.setStatus_status] at e; split_ifs at e; exact e
  | pass j points =>
    simp only [Book.act, Goes.ite_iff, Goes.map_iff, Goes.pure_iff]
    have hn (m) (e : W.named m ≠ none) : (if m = none ∨ m = some n then some ((W.named m).getD named) else W.named m) = W.named m := by
      obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 e
      simp [e]
    refine ⟨fun _ i => ⟨rfl, k.frame i hn k.keyed (fun _ _ _ => hk)
      (fun l m e => ?_) (fun _ _ e => e) subset_rfl (fun _ _ => rfl) fun _ _ => rfl⟩, fun _ => no⟩
    replace e : (W.book.pass n r j).status l m = .passed := e
    rw [Book.pass_status] at e
    split_ifs at e with x
    · rw [x.2]; simp
    · exact ⟨by rw [hn _ (k.named l m e).1]; exact (k.named l m e).1, by simp⟩
  | nonce i known =>
    simp only [Book.act, Goes.ite_iff, Goes.map_iff, Goes.pure_iff]
    refine ⟨fun c => Goes.ahead rfl fun o ho i => ?_, fun _ => no⟩
    obtain ⟨z, e⟩ := answer_nonce ho
    rw [e]
    exact ⟨rfl, k.calm i (fun _ _ e => e) k.active (Set.subset_insert ..) fun m e => update_of_ne (fun x => c.2.2 (by rw [← x]; exact e)) ..⟩
  | kit i known =>
    simp only [Book.act, Goes.ite_iff, Goes.map_iff, Goes.pure_iff]
    refine ⟨fun c => Goes.ahead rfl fun o ho i => ?_, fun _ => no⟩
    obtain ⟨z, e⟩ := answer_kit ho
    rw [e]
    exact ⟨rfl, k.calm i (fun _ _ e => e) k.active (Set.subset_insert ..) (fun _ _ => rfl)
      fun m e => update_of_ne (fun x => c.2.2 (by rw [← x]; exact e)) ..⟩
  | block i b v =>
    simp only [Book.act, Goes.ite_iff, Goes.map_iff, Goes.pure_iff]
    refine ⟨fun c => Goes.ahead rfl fun o ho i => ?_, fun _ => no⟩
    obtain ⟨z, e⟩ := answer_block ho
    rw [e]
    exact ⟨rfl, k.calm i (fun _ _ e => e) k.active (Set.subset_insert ..)⟩
  | start i =>
    simp only [Book.act, Goes.ite_iff, Goes.map_iff, Goes.pure_iff]
    refine ⟨fun c => Goes.ahead rfl fun o ho i' => ?_, fun _ => no⟩
    obtain ⟨z, e⟩ := answer_start ho
    rw [e]
    exact ⟨rfl, k.start (a := (n, i)) ⟨hr, c.2.1, c.2.2.1⟩ c.2.2.2.1 rfl rfl i'⟩
  | enter i j R u =>
    simp only [Book.act, Goes.ite_iff, Goes.map_iff, Goes.pure_iff]
    refine ⟨fun c => Goes.ahead rfl fun o ho i' => ?_, fun _ => no⟩
    obtain ⟨δ, d, e⟩ := answer_enter ho
    rw [e]
    have := k.enter (a := (n, i)) (δ := δ) (d := d) c.1 c.2.1 c.2.2 i'
    refine ⟨rfl, ?_⟩
    simp only [noiseAfter, update_self, Prod.fst_add, add_sub_cancel_left]
    exact this
  | round i J υ v =>
    simp only [Book.act, Goes.ite_iff, Goes.map_iff, Goes.pure_iff]
    refine ⟨fun c => Goes.ahead rfl fun o ho i' => ?_, fun _ => no⟩
    obtain ⟨x, w, e⟩ := answer_round ho
    rw [e]
    exact ⟨rfl, k.round (a := (n, i)) hr c.2.1 c.2.2.1 i'⟩
  | spoil =>
    simp only [Book.act, Goes.ite_iff, Goes.map_iff, Goes.pure_iff]
    exact ⟨fun _ i => ⟨rfl, k.calm i (fun _ _ e => e) k.active⟩, fun _ => no⟩
  | showBlock i b =>
    simp only [Book.act, Goes.ite_iff, Goes.map_iff, Goes.pure_iff]
    refine ⟨fun c => Goes.ahead rfl fun o ho i => ?_, fun _ => no⟩
    rw [answer_spoilBlock ho]
    exact ⟨rfl, k.calm i (fun _ _ e => e) k.active⟩
  | showDither i =>
    simp only [Book.act, Goes.ite_iff, Goes.map_iff, Goes.pure_iff]
    refine ⟨fun c => Goes.ahead rfl fun o ho i => ?_, fun _ => no⟩
    rw [answer_spoilDither ho]
    exact ⟨rfl, k.calm i (fun _ _ e => e) k.active⟩
  | top i j msg =>
    simp only [Book.act, Goes.ite_iff, Goes.map_iff, Goes.pure_iff]
    exact ⟨fun e => ⟨fun _ => Goes.late rfl fun i' => ⟨rfl, k.top e i'⟩, fun _ => Goes.late rfl fun i' => ⟨rfl, k.top e i'⟩⟩, fun _ => no⟩
  | hear i j w =>
    simp only [Book.act]
    split
    · simp only [challengeOf, digest, Goes.seq_iff, Goes.hash_iff, Goes.pure_iff]
      intro _ _ _ o
      split_ifs with a
      · exact fun i => ⟨rfl, k.phased i⟩
      · exact fun i => ⟨rfl, k.closed i⟩
    · exact no
  | «open» i j κ =>
    simp only [Book.act]
    split
    · next t v e =>
      simp only [Goes.ite_iff, Goes.map_iff, Goes.pure_iff, Goes.seq_iff]
      have done (Spent : Item p → Prop) (c : t = p.last → W.book.Free j r.crew (.kit κ)) (v') (hv : v' = if t = p.last then { v with kit := κ } else v)
          (z) (i' : ∃ s, Inv C ((W.book.mark j Spent .spent).opened j (n, i) t v') s) :
          Stepped C N W V y (.act n (.open i j κ)) named marks (some z, (W.book.mark j Spent .spent).opened j (n, i) t v') V := by
        have ph : ((W.book.mark j Spent .spent).opened j (n, i) t v').phase j (n, i) = some (.after t, v') := by
          simp [Book.opened, Book.setPhase]
        refine ⟨rfl, ?_⟩
        simp only [Desk.note, ph]
        exact k.opening Spent e c hv i'
      exact ⟨fun c => Goes.late rfl ⟨fun _ => Goes.late rfl (Goes.late rfl (done _ c.2 _ rfl _)), fun _ => done _ c.2 _ rfl _⟩, fun _ => no⟩
    · exact no
  | tell i j ψ D =>
    simp only [Book.act]
    split
    · simp only [Goes.pure_iff]
      split_ifs
      · exact fun i => ⟨rfl, k.phased i⟩
      · exact fun i => ⟨rfl, k.phased i⟩
      · exact fun i => ⟨rfl, k.closed i⟩
    · exact no
  | release i j =>
    simp only [Book.act]
    split
    · next v e =>
      simp only [Goes.ite_iff, Goes.map_iff, Goes.pure_iff, Goes.seq_iff]
      have done (P : Item p → Prop) (z) (i' : ∃ s, Inv C { (W.book.mark j P .spent).close j (n, i) with
          releases := update W.book.releases (n, i) (update (W.book.releases (n, i)) j (some v)) } s) :
          Stepped C N W V y (.act n (.release i j)) named marks (some z, { (W.book.mark j P .spent).close j (n, i) with
            releases := update W.book.releases (n, i) (update (W.book.releases (n, i)) j (some v)) }) V := by
        refine ⟨rfl, ?_⟩
        simp only [Desk.note, update_self, Option.getD_some]
        exact k.release P marks e hx i'
      refine ⟨fun c => ⟨fun _ => Goes.late rfl ?_, fun _ => done _ _⟩, fun _ => no⟩
      show _ → Stepped C N W V y _ named marks (_, _) V
      rw [if_neg (show ¬ (Ask.truth (p := p) (n, i) v).refuse from fun h => h)]
      exact done _ _
    · exact no
  | ask i => exact hx.elim
  | close i j => exact fun i => ⟨rfl, k.closed i⟩

/-- Each admitted call keeps the facts on the desk. -/
theorem Kept.step (ok : p.Ok) (hC : #C ≤ p.f) (k : Kept C N W V y) (x : Call p) (hx : W.Admits N x) (named : ℕ → R.Holds) (marks : R.Marks) :
    Goes key (Stepped C N W V y x named marks) (Book.step C N x W.book) V := by
  obtain ⟨s, i⟩ := k.inv
  refine Goes.mono (fun o V' h => h.2 h.1) ((Goes.of_keeps (i.step (N := N) ok hC x)).and (Φ' := fun o V' => (∃ s, Inv C o.2 s) →
    Stepped C N W V y x named marks o V') ?_)
  cases x with
  | key =>
    simp only [Book.step, Goes.ite_iff, Goes.map_iff, Goes.pure_iff]
    refine ⟨fun c i => ⟨rfl, k.frame i (fun _ _ => rfl) (fun _ => c) k.active k.named (fun _ _ e => e) subset_rfl (fun _ _ => rfl) fun _ _ => rfl⟩,
      fun c => Goes.ahead rfl fun o ho i => ?_⟩
    rw [answer_key ho]
    exact ⟨rfl, k.frame i (fun _ _ => rfl) (fun _ => trivial) (fun j n e => (c (k.keyed (k.active j n e))).elim) k.named (fun _ _ e => e) subset_rfl
      (fun _ _ => rfl) fun _ _ => rfl⟩
  | propose r =>
    refine fun i => ⟨rfl, k.frame i (fun _ _ => rfl) k.keyed k.active k.named (fun n r' e => ?_) subset_rfl (fun _ _ => rfl) fun _ _ => rfl⟩
    unfold Book.At at *
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
  | act n x =>
    simp only [Book.step]
    split
    · next pk r e e' => exact k.act (by simp [e]) _ e' x hx named marks
    · exact fun _ => k.refused n x named marks
  | drop j z =>
    simp only [Book.step, Goes.pure_iff]
    split <;> exact fun i => ⟨rfl, k.calm i (fun _ _ e => e) k.active⟩
  | restart j =>
    refine fun i => ⟨rfl, k.calm i (fun l m e => ?_) fun l m e => k.active l m fun x => e ?_⟩
    · by_cases x : l = j
      · subst x; simp only [update_self] at e; split_ifs at e; exact e
      · simpa only [update_of_ne x] using e
    · by_cases z : l = j
      · subst z; simp [x]
      · simp [z, x]

theorem Kept.first (ok : p.Ok) (hC : #C ≤ p.f) : Kept C N ({} : Desk R) {} 0 := by
  refine ⟨⟨_, Inv.first ok hC⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

end MoulinCores.Wire.Outer
