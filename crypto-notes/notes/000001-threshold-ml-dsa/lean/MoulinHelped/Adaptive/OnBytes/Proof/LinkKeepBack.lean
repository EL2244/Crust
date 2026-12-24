-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepBack`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepAfter
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G} {l l₀ : Link G} {r : Broadcast G} {p : Private G} {c : ℕ}
  {y : Response G} {D : Transcript G} {went : Prop}

theorem three_le (t : Task G) : 3 ≤ passAt t := by cases t <;> simp only [passAt] <;> first | omega | (split_ifs <;> omega)
theorem chain_start {t p nb rid y n tr st past} (c : Chain g s σ t p nb rid y n tr st past) (h : tr = 0) : st = 0 := by
  induction c with
  | view _ _ _ _ _ _ _ _ _ _ _ ih => exact ih h
  | wave _ _ _ _ _ c => exact absurd (List.length_eq_zero_iff.1 h) c
  | _ => rfl
theorem origins_set {L : Link G} {new} {a} (h : s.links[c]? = some a) (e : stat (back L) = stat (back a)) :
    origins { s with stored := new, links := s.links.set c L } = origins s := by
  simp only [origins, List.map_set, e]
  exact List.ext_getElem? fun n => by
    rw [List.getElem?_set]; split_ifs with u v
    · subst u; rw [List.getElem?_map, h]; rfl
    · subst u; simp at v; exact absurd (List.getElem?_eq_some_iff.1 h).1 (by omega)
    · rfl
theorem grows_set {L : Link G} {new} {a} (h : s.links[c]? = some a) (e : stat (back L) = stat (back a)) (n : L.n = 0 → L.isOpen = false) :
    Grows s σ { s with stored := new ++ s.stored, links := s.links.set c L } σ :=
  { Grows.refl s σ with
    recs := List.subset_append_right .., origins := by rw [origins_set h e]
    fresh := by rw [origins_set h e]; exact fun _ m => .inl m
    replied := fun _ _ u b m f => (List.mem_or_eq_of_mem_set m).elim (u b · f) fun v => v ▸ n }
theorem grows_rounds (ro : List (Link G)) : Grows s σ { s with rounds := ro } σ := { Grows.refl s σ with }
theorem inv_rounds (i : Inv k g s σ) (ro : List (Link G)) : Inv k g { s with rounds := ro } σ :=
  ⟨i.1.grow (grows_rounds ro) i.1.calm, fun l m => (i.2 l m).mono i.1 (grows_rounds ro) (fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ => rfl⟩
variable (P : Primed k g s (plus σ l r) c l₀ l r p) (A : Left k g s σ σ' l₀ l r y D went)
include P A
omit P in
theorem moved_right {e} (h : (moved l σ.1.1 σ'.1.1).runBelow = .inr e) : went ∧ passAt l.task ≤ l.n ∧ ¬ Leaver l.task l.party := by
  by_cases u : (moved l σ.1.1 σ'.1.1).runBelow = l.runBelow
  · have := A.late (by rw [← u, h]; rfl); exact ⟨this.1, this.2.1, fun v => v.packed this.2.2⟩
  · exact ⟨(A.did.pass u).1, (A.did.pass u).2.2.1.ge, (A.did.pass u).2.2.2⟩
omit P A in
theorem moved_left {e} (h : (moved l σ.1.1 σ'.1.1).runBelow = .inl e) : l.runBelow = .inl e ∧ (moved l σ.1.1 σ'.1.1).live = l.live ∧
    (moved l σ.1.1 σ'.1.1).task = l.task ∧ (moved l σ.1.1 σ'.1.1).n = l.n := by
  have : l.runBelow = .inl e ∧ ¬ σ.1.1.s.runs.length < σ'.1.1.s.runs.length := by
    simp only [moved] at h; split_ifs at h with c; exact ⟨h, c⟩
  refine ⟨this.1, ?_, moved_stay fun u => this.2 u.1⟩
  simp only [moved] at h ⊢; rw [h]; rfl
theorem turn_left (h : l.task.slots ≠ 0) : ∃ e, l.runBelow = .inl e ∧ l₀.runBelow = .inl e := by
  rcases u : l.runBelow with e | e
  exacts [⟨e, rfl, P.same.2.1 ▸ u⟩, absurd (A.late (by rw [u]; rfl)).2.2 h]
theorem back_moved {L : Link G} (e : stat L = stat (moved l σ.1.1 σ'.1.1)) : stat (back L) = stat (back l₀) := by
  rw [back_congr e, ← back_congr P.same.1]
  by_cases c : σ.1.1.s.runs.length < σ'.1.1.s.runs.length ∧ l.task.slots ≠ 0
  · obtain ⟨e, -, u⟩ := turn_left P A c.2
    have r : Reads s (plus σ l r) l.parts l.task := (P.same.1 ▸ P.made u : Made k s _ (stat l)).reads
    unfold back; rw [orig_after (L := moved l σ.1.1 σ'.1.1) r c.2 rfl (moved_turn c.1 c.2).1, orig_reads r]; rfl
  · exact back_congr (by unfold stat; rw [(moved_stay c).1]; rfl)
theorem moved_late (ok : k.Ok) {e} (h : (moved l σ.1.1 σ'.1.1).runBelow = .inr e) : let L := moved l σ.1.1 σ'.1.1
    Snap σ' L ∧ Digests g s σ' L D.afterCommit ∧ Agreed σ' L ∧ passAt L.task ≤ L.n ∧ L.task.slots = 0 := by
  intro L
  obtain ⟨w, ps, nh⟩ := moved_right A h
  have ag := A.agreed w ((three_le _).trans ps) nh
  obtain ⟨y, my, a1, a2, a3, a4, a5, a6, a7⟩ := A.snap
  obtain ⟨d1, d2, nb, ch⟩ := A.digest
  by_cases c : σ.1.1.s.runs.length < σ'.1.1.s.runs.length ∧ l.task.slots ≠ 0
  · obtain ⟨e', u, u₀⟩ := turn_left P A c.2
    obtain ⟨mt, mn⟩ : L.task = l.task.afterCommit ∧ L.n = 17 := moved_turn c.1 c.2
    have M : Made k s (plus σ l r) (stat l) := P.same.1 ▸ P.made u₀
    have ao := @Task.Ok.after (Bad.of (G := G) ∅) _ _ ok.1 M.ok
    have kp : l.party ∈ l.task.holders := by
      have : l.party ∈ l.task.parties ∪ l.task.receivers := M.seat
      simp only [Leaver, mem_sdiff, Task.new_packed c.2, union_empty] at nh this; tauto
    have tn : Turn l.task L := .inr ⟨c.2, mt, mt ▸ ao, kp, by rw [h]; rfl⟩
    have t0 := (A.own e' u).2.2.1
    have n18 : l.n = 18 := ((A.did.pass (by rw [h, u]; nofun)).2.2.1).trans (passAt_packed c.2)
    refine ⟨⟨y, my, a1, a2, a3, a4, a5, a6, a7.left u ▸ tn⟩, ⟨by rw [Transcript.after_t, d1, mt],
      ⟨by omega, by show l.fast = kindOf _ _ l.attempts _; rw [(A.own e' u).2.1.2, t0]; rfl⟩, nb, ?_⟩,
      fun j m => ag j (tn.others rfl m), ?_, by rw [mt]; exact l.task.after_k⟩
    · rw [chain_start ch t0, t0, n18] at ch
      show Chain g s σ' L.task l.parts nb l.sid l.digest L.n l.attempts l.start _
      rw [mt, mn, t0, show l.start = 0 from chain_start A.digest.2.2.choose_spec t0, show D = ⟨l.task, D.past⟩ by rw [← d1]]
      exact .pass ch c.2 ao
    · obtain ⟨S, key, K, k, w, T, e⟩ := Task.packed c.2
      rw [mt, mn, e]; exact le_rfl
  · obtain ⟨mt, mn⟩ : L.task = l.task ∧ L.n = l.n := moved_stay c
    have k0 : l.task.slots = 0 := not_not.1 fun v => by
      obtain ⟨e', u, -⟩ := turn_left P A v
      simp only [moved, if_neg fun x => c ⟨x, v⟩, u] at h; cases h
    rw [Transcript.after_plain (d1 ▸ k0)]
    refine ⟨⟨y, my, a1, a2, a3, a4, a5, a6, ?_⟩, ⟨mt ▸ d1, by rw [mn]; exact d2, nb, by rw [mt, mn]; exact ch⟩,
      fun j m => ag j (by unfold others Link.others at m ⊢; rwa [mt] at m), by rw [mt, mn]; exact ps, mt ▸ k0⟩
    exact a7.imp mt.trans fun v => ⟨v.1, mt ▸ v.2.1, mt ▸ v.2.2.1, v.2.2.2.1, by rw [h]; rfl⟩
omit P A in
theorem moved_early {e} (h : (moved l σ.1.1 σ'.1.1).runBelow = .inl e) : moved l σ.1.1 σ'.1.1 = l := by
  obtain ⟨a, b, c, d⟩ := moved_left h
  show ({ l with task := _, n := _, runBelow := _, live := _ } : Link G) = l
  congr 1
  exact h.trans a.symm
theorem early_run {e a} (h : l.runBelow = .inl e) (w : went) (m : σ'.1.1.w.runs[e]? = some a) : a.transcript = D := by
  obtain ⟨a₀, m₀, -⟩ := (P.made (P.same.2.1 ▸ h)).run
  obtain ⟨a', m', -, u⟩ := A.did.run e h a₀ (by rw [(A.own e h).1, P.first_eq]; exact m₀)
  cases m.symm.trans m'; rw [u, if_pos w]
omit P A in
theorem after_cons {t : Task G} {q : List (Broadcast G)} (h : t.slots ≠ 0 → 7 ≤ q.length) :
    (⟨t, r :: q⟩ : Transcript G).afterCommit = ⟨(⟨t, q⟩ : Transcript G).afterCommit.task, r :: (⟨t, q⟩ : Transcript G).afterCommit.past⟩ := by
  by_cases u : t.slots = 0
  · rw [Transcript.after_plain (d := ⟨t, r :: q⟩) u, Transcript.after_plain (d := ⟨t, q⟩) u]
  have n : 7 ≤ q.reverse.length := by rw [List.length_reverse]; exact h u
  simp only [Transcript.afterCommit, if_neg u, Transcript.reply, List.reverse_cons]
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega), List.getD_append _ _ _ _ (by omega)]
  simp
omit A in
theorem rid_left {e} (h : l.runBelow = .inl e) : ∃ I, l.rid = some I ∧ I.1 = l.task := by
  rw [P.rid, P.t_eq]; split_ifs with n
  · exact ⟨_, rfl, rfl⟩
  have R := P.old.1.2; rw [← P.same.2.1, h] at R
  obtain ⟨a, -, -, -, -, -, -, -, -, -, -, -, u⟩ := R.2.2 P.old.2
  exact u (by omega)
theorem left_past {e} (h : l.runBelow = .inl e) : (⟨l.task, l.past⟩ : Transcript G) = D := by
  obtain ⟨d1, q, d2, d3⟩ := A.dd
  rw [← P.same.2.1, h] at d3
  rw [P.past, P.t_eq, show l₀.past = q from d3, ← d2, ← d1]
theorem late_past : if l.attempts = 0 then ∃ I, l.rid = some I ∧ (⟨I.1, l.past⟩ : Transcript G).afterCommit = D.afterCommit
    else l.past = D.afterCommit.past := by
  rcases h : l.runBelow with e | e
  · obtain ⟨I, a1, a2⟩ := rid_left P h
    rw [if_pos (A.own e h).2.2.1]; exact ⟨I, a1, by rw [a2, left_past P A h]⟩
  obtain ⟨-, ps, k0⟩ := A.late (by rw [h]; rfl)
  obtain ⟨d1, q, d2, d3⟩ := A.dd
  have n := P.same.2.2.2.2.2; have th := three_le l.task
  rw [← P.same.2.1, h, Sum.elim_inr, ← P.same.2.2.1] at d3
  rw [Transcript.after_plain (d := D) (by rw [d1, ← P.t_eq]; exact k0), P.past]
  split_ifs at d3 ⊢ with t0
  swap; · rw [d3, d2]
  obtain ⟨I, a1, a2⟩ := d3
  refine ⟨I, by rw [P.rid, if_neg (by omega)]; exact a1, ?_⟩
  rw [after_cons fun v => ?_, a2, ← d2, ← d1]
  have len := (digest_len A.digest).1
  rw [if_pos t0, d2, List.length_cons] at len
  have e1 : l.task = I.1.afterCommit := by rw [P.t_eq]; exact (congrArg (·.task) a2).symm.trans (Transcript.after_t _)
  have e2 : passAt l.task = 17 := by obtain ⟨S, key, K, k, w, T, u⟩ := Task.packed v; rw [e1, u]; rfl
  have e3 := congrArg (·.past.length) a2
  simp only [Transcript.afterCommit, if_neg v, List.length_reverse, List.length_append, List.length_cons, List.length_take, List.length_drop] at e3
  omega
theorem rides_put (ok : k.Ok) {L : Link G} {taken b op picks}
    (e : L = { moved l σ.1.1 σ'.1.1 with taken := taken, last := b, isOpen := op, picks := picks })
    (o : op = true → y = .sent b ∧ Hears L ∧ ∀ by' f, Field.toCoordinator by' f ∈ L.fields → L.attempts = 0)
    (o' : (¬ ∃ b, y = .sent b) → op = false)
    (o₂ : L.attempts = 0 → L.fast = false → L.task.receivers = ∅ → L.task.slots = 0 → L.n = 19 → L.task.attempts ≠ 0 → op = false) : Rides g s σ' L := by
  refine ⟨fun u => ⟨(o (by subst e; exact u)).2.1, (o (by subst e; exact u)).2.2, by subst e; exact A.standing⟩, ?_⟩
  have n := P.same.2.2.2.2.2
  have hat : L.runBelow = (moved l σ.1.1 σ'.1.1).runBelow := by rw [e]
  rcases h : (moved l σ.1.1 σ'.1.1).runBelow with e' | e' <;> rw [hat, h] <;> subst e <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> rename' e' => e
  · obtain ⟨h1, -⟩ := moved_left h; obtain ⟨a1, a2, a3, a4, a5⟩ := A.own e h1
    have hd := h; rw [moved_early h]
    refine ⟨a1, ⟨a2, orig_reads (P.same.1 ▸ P.made (P.same.2.1 ▸ h1) : Made k s _ (stat l)).reads⟩, fun u => ?_⟩
    obtain ⟨w, lt', a, m, W⟩ := A.did.still b e (o u).1 hd
    exact ⟨a, m, W, lt', fun n0 => absurd n0 (show l.n ≠ 0 by omega), fun _ => ⟨A.snap, early_run P A h1 w m ▸ A.digest⟩, A.agreed w, a4, a5,
      (A.narrow e h1 lt').1, (A.narrow e h1 lt').2, early_run P A h1 w m ▸ congrArg (·.past) (left_past P A h1), fun _ => rid_left P h1⟩
  · obtain ⟨b1, b2, b3, b4⟩ := moved_late P A ok h
    obtain ⟨a, m, a1, a2, a3, a4, a5⟩ := A.did.later e h
    have shut (u : ∃ p, a.result = some (some p)) : op = false := by
      by_cases c : ∃ b, y = .sent b
      swap; · exact o' c
      obtain ⟨b', rfl⟩ := c
      obtain ⟨t0, nw, u⟩ := a4 u; obtain ⟨n19, tr, k0⟩ := u rfl
      obtain ⟨mt, mn⟩ := moved_plain (z := σ.1.1) (z' := σ'.1.1) k0
      exact o₂ t0 (show l.fast = false by have := A.digest.2.1.2; simpa [kindOf, t0] using this) (moved_new.trans nw) b4.2 (mn.trans n19) (mt ▸ tr)
    refine ⟨a, m, a1, b1, a2 ▸ b2, b3, b4, a3, fun u => ⟨(a4 u).1, moved_new.trans (a4 u).2.1, shut u, A.standing⟩, by have := late_past P A; rw [← a2] at this; exact this, fun u => ?_⟩
    have := a5 b (o u).1 fun v => by simp [shut v] at u
    show if l.fast then _ else _
    split_ifs at this ⊢ with sh
    · refine ⟨this, ?_⟩
      have k0 : l.task.slots = 0 := not_not.1 fun v => by obtain ⟨e', u, -⟩ := turn_left P A v; simp [(A.own e' u).2.1.2] at sh
      show l.party ∈ (moved l σ.1.1 σ'.1.1).task.signers
      rw [(moved_plain k0).1]; exact A.keeps sh
    · exact this
theorem inv_set (fa : Facts) (ok : k.Ok) (x : ¬ Excused σ') {L : Link G} {new} (e : stat (back L) = stat (back l₀)) (n : 1 ≤ L.n)
    (at' : L.runBelow = (moved l σ.1.1 σ'.1.1).runBelow) (R : Rides g s σ' L) (rec' : ∀ z ∈ new, RecOk g s σ' z ∧ ∀ z' ∈ new, z = z')
    (hp : Brief L) :
    Inv k g { s with stored := new ++ s.stored, links := s.links.set c L } σ' := by
  have h : Grows s σ' { s with stored := new ++ s.stored, links := s.links.set c L } σ' := grows_set P.slot e fun u => by omega
  have pl := P.inv.1.places
  have apart (c' : ℕ) (l' : Link G) (m : s.links[c']? = some l') (u : c ≠ c') : l'.runBelow ≠ l.runBelow ∧ ∀ e, l'.runBelow = .inr e → e < σ.1.1.s.runs.length :=
    ⟨fun v => u (pl c c' _ _ P.slot m (P.same.2.1.symm.trans v.symm)), fun e v => by
      have := (P.inv.2 l' (List.mem_of_getElem? m)).2; rw [v] at this
      obtain ⟨a, ma, -⟩ := this; exact (List.getElem?_eq_some_iff.1 ma).1⟩
  have other (c' : ℕ) (l' : Link G) (m : s.links[c']? = some l') (u : c ≠ c') : l'.runBelow ≠ L.runBelow := by
    rw [at']; simp only [moved]; split_ifs
    exacts [fun v => ((apart c' l' m u).2 _ v).ne rfl, (apart c' l' m u).1]
  have get {c' : ℕ} {l' : Link G} (m : (s.links.set c L)[c']? = some l') : c = c' ∧ l' = L ∨ c ≠ c' ∧ s.links[c']? = some l' := by
    rw [List.getElem?_set] at m; split_ifs at m with u
    exacts [.inl ⟨u, (Option.some.inj m).symm⟩, .inr ⟨u, m⟩]
  refine ⟨A.firm.grow h A.firm.calm (made := fun o m => .inl (origins_set P.slot e ▸ m)) (recs := fun z m => ?_)
    (places := .inr fun c₁ c₂ l₁ l₂ m₁ m₂ u => ?_) (brief := .inr (A.firm.brief_set hp))
    (fell := .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun o m => origins_set P.slot e ▸ m⟩), fun l' m => ?_⟩
  · refine (List.mem_append.1 m).symm.imp_right fun m => ⟨(rec' z m).1.mono A.firm h, fun z' m' u => ?_⟩
    rcases List.mem_append.1 m' with m' | m'
    · rw [(rec' z m).2 z' m']; exact ⟨rfl, rfl⟩
    · exact fa.named G k g s σ' ok A.firm x z (rec' z m).1 z' m' u
  · rcases get m₁ with ⟨rfl, rfl⟩ | ⟨a₁, b₁⟩ <;> rcases get m₂ with ⟨e₂, f₂⟩ | ⟨a₂, b₂⟩
    exacts [e₂, (other _ _ b₂ a₂ u.symm).elim, (other _ _ b₁ a₁ (f₂ ▸ u)).elim, pl _ _ _ _ b₁ b₂ u]
  · obtain ⟨c', m⟩ := List.mem_iff_getElem?.1 m
    rcases get m with ⟨-, rfl⟩ | ⟨u, m⟩
    · exact R.mono A.firm h (fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ => rfl
    · obtain ⟨a₁, a₂⟩ := apart c' l' m u
      exact (P.inv.2 l' (List.mem_of_getElem? m)).mono P.inv.1 (A.grows.trans h)
        (fun e v _ => ⟨A.did.early.2.2.2 e (v ▸ a₁.symm), A.other e (v ▸ a₁.symm)⟩) (fun e v => A.did.late.2.2 e (a₂ e v) (v ▸ a₁.symm))
        (fun e v => A.did.waits e (v ▸ a₁.symm)) (fun e v _ => A.wides e (v ▸ a₁.symm)) A.did.fl
theorem told (ok : k.Ok) {b taken picks} (e : y = .sent b) :
    Told g s σ' { moved l σ.1.1 σ'.1.1 with taken := taken, picks := picks } b := by
  have entry {O : Type} {tidy} {m : Outgoing G O} {o f} {L : Link G} (sp : Shaped L.task L.party tidy L.fields m) (t : tidy o) (eb : b = m.body o)
      (hf : L.fields.find? Field.Tags = some f) (u : L.party ∈ f.senders L.task) (j) :
      b.entry j = if f matches .batched .. then cut (Form.span (f.piece L.task).1) (b.entry j) else cut (Form.span (f.entry L.task L.party)) (b.entry L.party) := by
    rw [Shaped, hf] at sp; have := sp.2.2 o j t u; rw [sp.2.1, ← eb] at this
    cases f <;> exact this
  have tags := A.did.tags b e taken
  have len := (digest_len A.digest).1
  rcases h : (moved l σ.1.1 σ'.1.1).runBelow with e' | e'
  · obtain ⟨w, lt', a, ma, -, -, w3, w4, -, m', f', -, -, ⟨o, eb, od⟩, ⟨-, sp, -, au⟩, -⟩ := A.did.still b e' e h
    have w4 : l.attempts = 0 := w4; have w3 : a.transcript.past.length = l.n := w3
    obtain ⟨h1, -⟩ := moved_left h; obtain ⟨a1, -, -, a4, a5⟩ := A.own e' h1
    have M : Made k s (plus σ l r) (stat l) := P.same.1 ▸ P.made (P.same.2.1 ▸ h1)
    have c : D.past.length < passAt D.task := by rw [len, if_pos w4, A.digest.1]; exact lt'
    rw [moved_early h] at tags ⊢
    refine .inr ⟨A.snap, ⟨D, A.digest, fun f hf u => ⟨by rw [tagsAt, if_pos c]; exact (if_pos c).mp (tags f hf u), fun j => ?_⟩⟩, fun R m n u => ?_⟩
    · have := entry (L := { l with taken := taken }) (tidy := fun _ => True)
        (by rw [show ({ l with taken := taken } : Link G).fields = l.task.rounds.getD l.n [] from if_pos w4, ← w3]; exact sp) trivial eb hf u j
      cases f <;> exact this
    obtain ⟨t0, n3, ro, ps⟩ := octets_at m n u
    refine ⟨e', h1, knows A.snap a1 a4 h1, a5.2 n, fun c mc => ?_⟩
    have tr : l.task.attempts ≠ 0 := by
      have := M.ok; revert ps this; show passAt l.task = 17 ∨ passAt l.task = 18 → l.task.Ok → _
      cases l.task <;> simp [passAt, Task.attempts, Task.Ok]; omega
    obtain ⟨u1, u2⟩ := au (w3.trans n3) tr ro r (early_run P A h1 w ma ▸ A.head) c (P.nu.2.2 n3 ▸ mc)
    exact ⟨(M.seeds.2.2.trans (if_pos ro)).symm ▸ u1, a, ma, by rw [show b = m'.body o from eb, u2, od]⟩
  · obtain ⟨b1, b2, -, b4, b5⟩ := moved_late P A ok h
    obtain ⟨a, -, -, a2, a3, a4, a5⟩ := A.did.later e' h
    have W {f} (hf : ({ moved l σ.1.1 σ'.1.1 with taken := taken } : Link G).fields.find? Field.Tags = some f) :
        WaitsLate σ'.1.1.w { moved l σ.1.1 σ'.1.1 with last := b } a := by
      have tg := List.find?_some hf; have mf := List.mem_of_find?_eq_some hf
      have := a5 b e fun u => by
        obtain ⟨t0, -, u⟩ := a4 u; obtain ⟨n19, tr, k0⟩ := u (by subst e; rfl)
        obtain ⟨mt, mn⟩ := moved_plain (z := σ.1.1) (z' := σ'.1.1) k0
        obtain ⟨x, y, q⟩ := ready_fields (l := { moved l σ.1.1 σ'.1.1 with taken := taken }) t0 b5 (mn.trans n19) (mt ▸ tr)
        rw [q, List.mem_singleton] at mf; rw [mf] at tg; cases tg
      split_ifs at this with sh
      swap; · exact this
      obtain ⟨x, y, q⟩ := short_fields (l := { moved l σ.1.1 σ'.1.1 with taken := taken }) sh
        (fun u => by have := A.digest.2.1.2; simp [sh, kindOf, show l.attempts = 0 from u] at this) f mf
      rw [q] at tg; cases tg
    have len' := (digest_len b2).1
    have c : ¬ D.past.length < passAt D.task := by have := (moved_right A h).2.1; rw [len, A.digest.1]; split_ifs <;> omega
    have c' : ¬ D.afterCommit.past.length < passAt D.afterCommit.task := by rw [len', b2.1]; split_ifs <;> omega
    have hs : l.party = (moved l σ.1.1 σ'.1.1).party := rfl
    clear a4 a5
    generalize moved l σ.1.1 σ'.1.1 = L at *
    refine .inr ⟨b1, ⟨D.afterCommit, b2, fun f hf u => ⟨?_, fun j => ?_⟩⟩, fun R m n u => ?_⟩
    · rw [tagsAt, if_neg c']; exact hs ▸ (if_neg c).mp (tags f hf (hs ▸ u))
    · obtain ⟨m, f', live, -, -, eb, w4, w5, -⟩ := W hf
      have := w5 taken; rw [w4, a2] at this
      have e : (if L.attempts = 0 then D.afterCommit.past.length else D.afterCommit.past.length - 1) = L.n := by split_ifs at len' ⊢ <;> omega
      have := entry (L := { L with taken := taken }) (tidy := Tidy)
        ((congrArg (fun n => Shaped L.task L.party Tidy (fieldsAt L.task n L.attempts L.start L.live taken L.fast) m) e).mp this) a3 eb hf u j
      cases f <;> exact this
    · obtain ⟨-, n3, -, ps⟩ := octets_at m n u
      have n3 : L.n = 3 := n3; have ps : passAt L.task = 17 ∨ passAt L.task = 18 := ps; omega
theorem ok_finish (fa : Facts) (ok : k.Ok) {new ro taken} {picks : Bytes} (hp : picks.length ≤ 8192)
    (rec' : ∀ z ∈ new, RecOk g s σ' z ∧ ∀ z' ∈ new, z = z') :
    Ok k g (Link.put { moved l σ.1.1 σ'.1.1 with taken := taken, picks := picks } c y) { s with stored := new ++ s.stored, rounds := ro } σ' fun _ => Inv k g := by
  refine ok_assume fun x => ?_
  have n : 1 ≤ (moved l σ.1.1 σ'.1.1).n := by have := P.same.2.2.2.2.2; simp only [moved]; split_ifs <;> omega
  by_cases u : ∃ b, y = .sent b
  · obtain ⟨b, rfl⟩ := u
    have t := told (taken := taken) (picks := picks) P A ok rfl
    have h : Grows s σ' { s with stored := new ++ s.stored, links := s.links.set c (putLink { moved l σ.1.1 σ'.1.1 with taken := taken, picks := picks } b) } σ' :=
      grows_set P.slot (back_moved P A rfl) fun u => absurd u (show (moved l σ.1.1 σ'.1.1).n ≠ 0 by omega)
    exact ok_put_sent (inv_rounds (inv_set (L := putLink { moved l σ.1.1 σ'.1.1 with taken := taken, picks := picks } b) P A fa ok x (back_moved P A rfl) n rfl (rides_put P A ok rfl (fun o => ⟨rfl, putLink_hears o⟩) (by simp) (putLink_ready (b := b))) rec' hp) ro)
      (t.imp_right fun ⟨a, ⟨d, c, e⟩, f⟩ => ⟨a, ⟨d, c.mono (h.trans (grows_rounds ro)), e⟩, f⟩) hp
  · exact ok_put_end (by cases y <;> simp_all) (inv_rounds (inv_set (L := { moved l σ.1.1 σ'.1.1 with taken := taken, picks := picks, isOpen := false }) P A fa ok x (back_moved P A rfl) n rfl (rides_put P A ok rfl nofun (fun _ => rfl) fun _ _ _ _ _ _ => rfl) rec' hp) ro)
omit P A in
theorem chain_packed_le {t p nb rid y n tr st past} (c : Chain g s σ t p nb rid y n tr st past) (hk : t.slots ≠ 0) : n ≤ 18 := by
  cases c with
  | base => omega
  | view _ _ _ _ _ _ _ _ _ _ z => have := z hk; omega
  | wave _ _ _ _ _ _ _ _ z => exact absurd z hk
  | pass => omega
theorem ok_deposit (fa : Facts) (ok : k.Ok) {new ro taken} {picks : Bytes} (hp : picks.length ≤ 8192)
    (rec' : ∀ z ∈ new, RecOk g s σ' z ∧ ∀ z' ∈ new, z = z') :
    Ok k g (Link.put { moved l σ.1.1 σ'.1.1 with taken := taken, picks := picks } c (l.deposits y)) { s with stored := new ++ s.stored, rounds := ro } σ'
      fun _ => Inv k g := by
  by_cases u : (∃ b, y = .sent b) ∧ l.n = 19 ∧ l.attempts = 0 ∧ l.task.attempts ≠ 0
  swap
  · rw [show l.deposits y = y by
      cases y <;> try rfl
      exact congrArg _ (if_neg fun v => u ⟨⟨_, rfl⟩, v⟩)]
    exact ok_finish P A fa ok hp rec'
  obtain ⟨⟨b, rfl⟩, n19, t0, tr⟩ := u
  refine ok_assume fun x => ?_
  have k0 : l.task.slots = 0 := not_not.1 fun v => by have := chain_packed_le A.digest.2.2.choose_spec v; omega
  obtain ⟨mt, mn⟩ := moved_plain (z := σ.1.1) (z' := σ'.1.1) k0
  have n : 1 ≤ (moved l σ.1.1 σ'.1.1).n := by omega
  have sh : l.fast = false := by have := A.digest.2.1.2; simpa [kindOf, t0] using this
  have nw : l.task.receivers = ∅ := by revert tr; cases l.task <;> simp [Task.attempts, Task.receivers]
  generalize hb : ({ b with sum := b.sum + l.owed } : Message G) = b'
  rw [show l.deposits (.sent b) = .sent b' from congrArg _ ((if_pos ⟨n19, t0, tr⟩).trans hb)]
  let L : Link G := { moved l σ.1.1 σ'.1.1 with taken := taken, picks := picks }
  have shut : (putLink L b').isOpen = false := putLink_ready t0 sh (moved_new.trans nw) (mt ▸ k0) (mn.trans n19) (mt ▸ tr)
  obtain ⟨_, _, q⟩ := ready_fields (l := L) t0 (mt ▸ k0) (mn.trans n19) (mt ▸ tr)
  have t := told (taken := taken) (picks := picks) P A ok rfl
  have h : Grows s σ' { s with stored := new ++ s.stored, links := s.links.set c (putLink L b') } σ' :=
    grows_set P.slot (back_moved P A rfl) fun u => absurd u (show (moved l σ.1.1 σ'.1.1).n ≠ 0 by omega)
  exact ok_put_sent (inv_rounds (inv_set (L := putLink L b') P A fa ok x (back_moved P A rfl) n rfl
      (rides_put (b := b') P A ok rfl (fun o => absurd (shut.symm.trans o) nofun) (fun _ => shut) fun _ _ _ _ _ _ => shut) rec' hp) ro)
    (t.imp_right fun ⟨a, ⟨d, c, _⟩, _⟩ => ⟨a, ⟨d, c.mono (h.trans (grows_rounds ro)), fun f hf => by rw [q] at hf; cases hf⟩, fun R m => by rw [q] at m; simp at m⟩) hp
omit P A in
def pickBytes (x : Option Step) : Bytes := match x with
  | some (.testValue y) => (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat | _ => []
omit P A in
theorem pickBytes_le (x : Option Step) : (pickBytes x).length ≤ 8192 := by
  unfold pickBytes; split
  · rename_i y
    rw [List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 256 fun n m => ?_).trans (by rw [List.length_map, List.length_range]; decide)
    obtain ⟨τ, -, rfl⟩ := List.mem_map.1 m
    cases y τ
    · exact Nat.zero_le _
    · simp only [Option.elim, List.length_ofFn, le_refl]
  · exact Nat.zero_le _
omit A in
theorem ok_tail (fa : Facts) (ok : k.Ok) (tk : ℕ → ℕ) : Ok k g (do
    let before ← down .look
    let said := l.deposits (← down (.step l r p))
    let now ← down .look
    modify fun s => { s with rounds := if l.fast ∧ l.runBelow.isRight ∧ l.party ∈ l.task.signers ∧ said matches .sent _ then l :: s.rounds else s.rounds }
    let at' := if before.1.length < now.1.length then .inr before.1.length else l.runBelow
    if before.2.length < now.2.length then
      modify fun s => { s with stored := (now.2.take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ s.stored }
    let live := match at'.getRight?.bind (now.1[·]?) with | some (.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l.live
    let picks := pickBytes (at'.getRight?.bind (now.1[·]?))
    let l := if before.1.length < now.1.length ∧ l.task.slots ≠ 0 then { l with task := l.task.afterCommit, n := 17 } else l
    Link.put { l with runBelow := at', live := live, taken := tk live, picks := picks } c said) s σ fun _ => Inv k g := by
  refine ok_bind (ok_down fun _ σ d x => ?_); obtain ⟨rfl, rfl⟩ := look_eq d
  refine ok_bind (ok_down fun y σ' d x' => ?_); obtain ⟨D, went, A⟩ := P.step fa ok x d
  refine ok_bind (ok_down fun _ σ' d _ => ?_); obtain ⟨rfl, rfl⟩ := look_eq d
  refine ok_modify ?_
  generalize (if l.fast ∧ l.runBelow.isRight ∧ l.party ∈ l.task.signers ∧ l.deposits y matches .sent _ then l :: s.rounds else s.rounds) = ro
  have turn (c : Prop) [Decidable c] : (if c then { l with task := l.task.afterCommit, n := 17 } else l) =
      { l with task := if c then l.task.afterCommit else l.task, n := if c then 17 else l.n } := by split_ifs <;> rfl
  simp only [List.length_map, turn]
  generalize hx : pickBytes _ = px
  have hp : px.length ≤ 8192 := hx ▸ pickBytes_le _
  let m : Link G := { moved l σ.1.1 σ'.1.1 with taken := tk (moved l σ.1.1 σ'.1.1).live, picks := px }
  change Ok k g (if (lt σ).stored.length < (lt σ').stored.length then modify _ >>= fun _ => m.put c (l.deposits y) else m.put c (l.deposits y)) { s with rounds := ro } σ' _
  split_ifs with u
  swap; · exact ok_deposit (new := []) P A fa ok hp nofun
  refine ok_modify (ok_deposit P A fa ok hp fun z m => ?_)
  rcases A.did.recs with e | ⟨e, f⟩
  · exact absurd u (by rw [show (lt σ').stored = (lt σ).stored from e]; exact lt_irrefl _)
  obtain ⟨e', h⟩ := Sum.isRight_iff.1 e; obtain ⟨w, ps, nh⟩ := moved_right A h
  rcases hr : (lt σ').stored with _ | ⟨a, rest⟩ <;> simp only [hr, List.map_nil, List.map_cons, List.take_succ_cons, List.take_zero,
    List.take_nil, List.mem_singleton, List.not_mem_nil] at m ⊢
  subst m
  exact ⟨⟨l, D, A.snap, A.digest, A.agreed w ((three_le _).trans ps) nh, rfl, rfl, rfl, f a (by rw [show σ'.1.1.s.stored = _ from hr]; rfl)⟩,
    fun _ u => u.symm⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
