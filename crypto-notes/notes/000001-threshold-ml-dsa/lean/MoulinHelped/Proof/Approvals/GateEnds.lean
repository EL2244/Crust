import MoulinHelped.Proof.Approvals.GateReply
noncomputable section
namespace MoulinHelped.Approvals
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {d : Hosts G} {z : St G}

theorem good_first (pk) : Good k o h { pk := pk } ({ pk := pk }, .init) :=
  ⟨⟨rfl, by simp⟩, ⟨rfl, by simp⟩, .nil, by simp, .nil, by simp, by simp, by simp [Began, GameState.init], by simp⟩
theorem reached_in {I : St G → Prop} (h0 : ∀ pk, I ({ pk := pk }, .init)) (hI : ∀ z, I z → WireFacts o h z)
    (hs : ∀ x z y z', I z → Makes k o h x z y z' → I z' ∧ Wrote o h x z y z') {z} (r : Reach k o h z) :
    I z.2 ∧ (¬ Clash h z.1.seen → Good k o h z.1 z.2) := by
  induction r with
  | first pk => exact ⟨h0 pk, fun _ => good_first pk⟩
  | @step x z y z' _ t ih =>
    obtain ⟨i, g⟩ := ih
    suffices I z'.2 ∧ Keeps k o h z.1 z.2 z'.1 z'.2 from ⟨this.1, fun n => this.2.2 n (g fun u => n (u.mono this.2.1))⟩
    have pass {x : ByteMove G} {y : x.Reply} (t : Path (Makes k o h) ((·, z.1) <$> call x) z.2 (y, z'.1) z'.2)
        (c : Wrote o h x z.2 y z'.2 → Calm z.2 z'.2 ∧ z'.2.1.links = z.2.1.links) : I z'.2 ∧ Keeps k o h z.1 z.2 z'.1 z'.2 := by
      obtain ⟨y', z₁, m, e, rfl⟩ := t
      obtain ⟨rfl, e'⟩ := Prod.mk.inj e
      obtain ⟨i', w⟩ := hs _ _ _ _ i m
      rw [e']; exact ⟨i', fun _ => id, fun _ g => g.calm (c w).1 (g.tied_same grows_refl rfl (c w).2 (c w).1.2)⟩
    rcases x with w | x
    · obtain ⟨e, u⟩ := word_keeps w _ _ _ t; rw [e]; exact ⟨i, u⟩
    cases x with
    | committee => exact roster_keeps hs i _ _ _ _ _ t
    | start => exact start_keeps hI hs i _ _ _ _ _ t
    | reply => exact reply_keeps hI hs i _ _ _ _ _ _ t
    | abort => exact stop_keeps hs i _ _ _ _ t
    | sign => exact wave_keeps hI hs i _ _ _ _ _ t
    | ora => exact pass t fun w => by rw [w.2]; exact ⟨⟨rfl, rfl⟩, rfl⟩
    | fn => exact pass t fun w => by rw [w.1]; exact ⟨⟨rfl, rfl⟩, rfl⟩
    | outside => exact pass t id
    | hedge => exact pass t id
    | refused => exact pass t id
theorem reached (W : Wired) (ok : k.Ok) {z} (r : Reach k o h z) : WireFacts o h z.2 ∧ (¬ Clash h z.1.seen → Good k o h z.1 z.2) :=
  let ⟨_, h0, hI, hs⟩ := W G k o h ok
  (reached_in h0 hI hs r).imp_left (hI _)
theorem ends_of (W : Wired) (ok : k.Ok) {α} {out : α → D G (Bool × Win)} {last win} (u : ∀ o h d z a, WireFacts o h z →
    Wp k o h (out a) d z fun r d' z' => z' = z ∧ ∃ l, d' = d.saw l ∧ (¬ Clash h d'.seen → Good k o h d' z → let b := r.getD (false, .shareModQ 0 0)
      true ∈ (fixed o (last (a, b, d') z.2.2)).support → win ∧ fixed o (adversaryWins false b.2 z.2.2) = pure true)) : Ends k out last win := by
  intro o h z r a b z' p
  obtain ⟨w, g⟩ := reached W ok r
  obtain ⟨e, l, e', v⟩ := u o h z.1 z.2 a w _ _ _ p
  intro b t
  rw [e] at t ⊢
  exact or_iff_not_imp_left.2 fun n => v n (e' ▸ (g fun c => n (e' ▸ c.mono (grows_saw l).seen)).saw l) t
theorem event_true {α} {p : LayerOutput G α → State G → Prop} {a s} (u : true ∈ (fixed o (event p a s)).support) : p a s :=
  of_decide_eq_true ((PMF.mem_support_pure_iff _ _).1 u).symm
theorem fixed_call {β : Type} (x : Ora) (f : x.Ans → X β) : fixed o (call x >>= f) = fixed o (f (o x)) := rfl
theorem fixed_verify {β : Type} (pk m σ) (f : Prop → X β) : fixed o (verify hash pk m σ >>= f) = fixed o (f (Verifies o pk m σ)) := rfl
theorem verdict_true {s : State G} {no y m σ} (e : s.stored[no]? = some y) (v : Verifies o (y.2.1.pk (o (.a y.2.1.rho))) m σ)
    (u : ∀ w ∈ s.sessions, w.1 = y.2.1.keyNo → s.Signed w.2.1 → w.2.2.1 ≠ m) : fixed o (adversaryWins false (.forged no m σ) s) = pure true := by
  simp only [adversaryWins, e, Option.elim]
  rw [fixed_call (.a _), fixed_verify]
  exact congrArg PMF.pure (decide_eq_true ⟨v, by simpa using u⟩)
theorem mem_pubs {z : GameState G} {p} : p ∈ pubs z ↔ ∃ y ∈ z.2.stored, y.1 = p.1 ∧ y.2.1 = p.2 := by simp [pubs, Prod.ext_iff]
variable (g : Good k o h d z) (w : WireFacts o h z)
include g w
theorem Good.truly {j r key} (m : (j, r) ∈ d.disk) (m' : (j, key) ∈ pubs z.2) : OnDisk d z.2.2 j key.keyNo r := by
  obtain ⟨e, me, a, b, c⟩ := g.of_pub m'
  obtain rfl := g.seat w me m a
  obtain ⟨y, my, y1, y2⟩ := mem_pubs.1 m'
  exact ⟨m, (g.filed _ m).home, y, my, y1, by rw [y2], by rw [y2]; exact b.symm, by rw [y2]; exact c.symm⟩
theorem Good.signed {y} (m : y ∈ z.2.2.sessions) (s : z.2.2.Signed y.2.1) {j} (hj : j ∈ y.2.1.task.signers \ G.corrupt) :
    (j, y.2.2.1) ∈ d.opened ∧ ∃ key, (j, key) ∈ pubs z.2 ∧ key.keyNo = y.1 := by
  obtain ⟨S, key, K, ts, past, b, e, ne, e', -⟩ := w.core.waves y m
  refine ⟨g.began _ _ ⟨y.2.1, (Finset.mem_sdiff.1 hj).1, s j hj, _, by rw [e]; rfl, ne, rfl⟩, key, ?_, e'⟩
  rcases s j hj with ⟨τ, mτ, rfl, a⟩ | mk
  · exact w.core.held τ mτ S key K (by rw [a, e])
  · obtain ⟨x, mx, ex⟩ := List.mem_map.1 mk
    have := w.core.marked x mx S key K (by rw [ex, e])
    rwa [ex] at this

omit g in
theorem honest_signer (ok : G.Ok) {x} (mx : x ∈ z.2.2.sessions) : (x.2.1.task.signers \ G.corrupt).Nonempty := by
  obtain ⟨S, key, K, ts, past, b, ex, -, -, tk⟩ := w.core.waves x mx
  rw [ex]; show ((Task.batch S key K : Task G).signers \ G.corrupt).Nonempty
  have h1 := tk.keepers_card ok
  obtain ⟨j, hj⟩ := tk.2.1
  have h2 : G.f key.committee < G.threshold key.committee := ((ok.2 key.committee).2.2.resolve_left (ne_empty_of_mem (tk.1 hj))).1.2
  have h3 := card_sdiff_add_card_inter (Task.batch S key K : Task G).signers G.corrupt
  have h4 : #((Task.batch S key K : Task G).signers ∩ G.corrupt) ≤ G.f key.committee :=
    (card_le_card (inter_subset_inter_right ((Task.keepers_old _).trans tk.1))).trans (ok.2 _).2.1
  exact card_pos.1 (by omega)

theorem Good.certified (ok : G.Ok) (n : ¬ Clash h d.seen) {f : File} (m : holdsIn f.1 ∈ d.seen) (t : Takes' o h f) {no y}
    (e : z.2.2.stored[no]? = some y) (a : y.2.1.rho = f.1.rho) (b : high y.2.1.t = high f.1.t)
    (u : ∀ j, (j, f.1) ∈ d.vouched → ¬ OnDisk d z.2.2 j y.2.1.keyNo f.1) :
    fixed o (adversaryWins false (.forged no (holdsOf h f.1) f.2) z.2.2) = pure true := by
  refine verdict_true e (by rw [KeyInfo.pk, a, b]; exact t.2) fun x mx of s em => ?_
  obtain ⟨j, hj⟩ := honest_signer w ok mx
  obtain ⟨op, key', pb, e'⟩ := g.signed w mx s hj
  obtain ⟨r, v1, v2, v3, v4, v5⟩ := g.opened _ op (by rw [em]; rfl)
  obtain rfl := holds_inj n v3 t.1 v4 m (v5.symm.trans em)
  exact u j v1 (of ▸ e' ▸ g.truly w v2 pb)
omit g w

variable (W : Wired) (ok : k.Ok)
include W ok
theorem filed_ends : Ends k (fun _ : Unit => pure (true, .shareModQ 0 0)) (event fun o s => let d := o.2.2
    ¬ ((s.stored.map (·.1)).Nodup ∧ d.disk.map (·.1) = s.stored.map (·.1) ∧ ∀ e ∈ d.disk, ∃ of, OnDisk d s e.1 of e.2)) False :=
  ends_of W ok fun o h d z _ w => (wp_pure _).2 ⟨rfl, [], rfl, fun _ g t => (event_true t <| by
    have e : d.disk.map (·.1) = z.2.2.stored.map (·.1) := by
      have := (g.disk.imp fun _ _ => And.left); rw [← List.forall₂_map_left_iff (R := fun a (p : _ × KeyInfo) => a = p.1),
        ← List.forall₂_map_right_iff (R := Eq) (f := Prod.fst), List.forall₂_eq_eq_eq] at this
      simpa [pubs, Function.comp_def] using this
    refine ⟨e ▸ List.pairwise_map.2 (g.apart.imp_of_mem fun m m' u v => u (g.seat w m m' v ▸ ⟨rfl, rfl⟩)), e, fun x m => ?_⟩
    obtain ⟨p, mp, a, -⟩ := g.of_disk m
    exact ⟨_, g.truly w m (key := p.2) (a ▸ mp)⟩).elim⟩
theorem approved_ends : Ends k (fun o : ℕ × Bytes × Sig => pure (true, .forged o.1 o.2.1 o.2.2)) unapproved True :=
  ends_of W ok fun o h d z a w => (wp_pure _).2 ⟨rfl, [], rfl, fun _ g t => ⟨trivial, by
    unfold unapproved at t
    rcases e : z.2.2.stored[a.1]? with _ | y <;> simp only [e, Option.elim] at t
    · cases (PMF.mem_support_pure_iff _ _).1 t
    rw [fixed_call (.a _), fixed_verify] at t
    obtain ⟨v, u⟩ := of_decide_eq_true ((PMF.mem_support_pure_iff _ _).1 t).symm
    exact verdict_true e v fun x mx of s em => let ⟨j, hj, n⟩ := u x mx of em; n (em ▸ (g.signed w mx s hj).1)⟩⟩

theorem certified_ends : Ends k (fun o : ℕ × File => do pure (← certified o.2, .forged o.1 (← holding o.2.1) o.2.2))
    (event fun o s => let r := o.1.2.1; o.2.1.1 ∧ ∃ y ∈ s.stored[o.1.1]?, y.2.1.rho = r.rho ∧ high y.2.1.t = high r.t ∧
      ∀ e ∈ o.2.2.vouched, ¬ (e.2 = r ∧ OnDisk o.2.2 s e.1 y.2.1.keyNo r)) True :=
  ends_of W ok fun o h d z a w => by
    simp only [wp_bind, wp_certified, wp_holding, wp_pure, saw_saw]
    refine ⟨trivial, _, rfl, fun n g t => ⟨trivial, ?_⟩⟩
    obtain ⟨t, y, e, b, c, u⟩ := event_true t
    exact g.certified w ok.1 n List.mem_cons_self (of_decide_eq_true t) e b c fun j m v => u _ m ⟨rfl, v⟩
theorem trusted_ends : Ends k (fun o : ℕ × Report × File => do
      let ok := (← certified o.2.2) ∧ o.2.2.1.origin = o.2.1.name ∧ (← o.2.2.1.keyHash) = (← o.2.1.keyHash)
      pure (decide ok, .forged o.1 (← holding o.2.2.1) o.2.2.2))
    (event fun o s => o.2.1.1 ∧ ∃ y ∈ s.stored[o.1.1]?, OnDisk o.2.2 s y.1 y.2.1.keyNo o.1.2.1 ∧ ∀ j, ¬ OnDisk o.2.2 s j y.2.1.keyNo o.1.2.2.1) True :=
  ends_of W ok fun o h d z a w => by
    simp only [wp_bind, wp_certified, wp_holding, wp_keyHash, wp_pure, saw_saw]
    refine ⟨trivial, _, rfl, fun n g t => ⟨trivial, ?_⟩⟩
    obtain ⟨t, y, e, v, u⟩ := event_true t
    obtain ⟨t, -, ke⟩ := of_decide_eq_true t
    obtain ⟨k1, k2⟩ := key_inj n (by simp [Hosts.saw]) (by simp [Hosts.saw]) ke
    obtain ⟨x, mx, x1, x2, x3⟩ := g.of_pub (mem_pubs.2 ⟨y, List.mem_of_getElem? e, rfl, rfl⟩ : (y.1, y.2.1) ∈ _)
    obtain rfl := g.seat w mx v.1 x1
    exact g.certified w ok.1 n List.mem_cons_self (of_decide_eq_true t) e (x2.symm.trans k1.symm) (congrArg _ (x3.symm.trans k2.symm))
      fun j _ => u j
theorem granted_ends : Ends k (fun _ : Unit => pure (true, .shareModQ 0 0)) (event fun o s => let d := o.2.2
    ∃ a ∈ s.runs, match a.transcript.task with
      | .keygen ρ => ∃ j ∈ G.members ρ \ G.corrupt, ∀ g ∈ d.spent, ¬ (g.1 = j ∧ g.2.r.name = [] ∧ (ρ, g.2.new) ∈ d.committees)
      | .reshare S key ρ => ∀ name, ∃ j ∈ (S ∪ G.members ρ) \ G.corrupt, ∀ g ∈ d.spent, ¬ (g.1 = j ∧ g.2.r.name = name ∧ (g.2.joins ↔ j ∉ S) ∧
          (ρ, g.2.new) ∈ d.committees ∧ (key.committee, g.2.r.committee) ∈ d.committees ∧ g.2.r.rho = key.rho ∧ g.2.r.t = key.t)
      | _ => False) False :=
  ends_of W ok fun o h d z _ w => (wp_pure _).2 ⟨rfl, [], rfl, fun n g t => False.elim <| by
    obtain ⟨a, ma, u⟩ := event_true t
    have tz : a.transcript.task.attempts = 0 := by
      revert u; cases a.transcript.task with
      | batch => exact False.elim
      | _ => exact fun _ => rfl
    obtain ⟨rid, v⟩ := w.passed (a.party, a.transcript) (List.mem_map_of_mem ma) tz
    have tr (j) (hj : j ∈ honest a.transcript.task) : ∃ τ l, l ∈ z.1.links ∧ Tied h d z τ l ∧ τ.party = j ∧ l.task = a.transcript.task ∧ l.n ≠ 0 ∧ l.sid = rid := by
      obtain ⟨l, m, e, e'⟩ := v j hj
      obtain ⟨c, lt, rfl⟩ := List.getElem_of_mem m
      have T := g.traces.2 c _ _ (List.getElem?_eq_getElem (g.traces.1 ▸ lt)) (List.getElem?_eq_getElem lt)
      exact ⟨_, _, m, T, T.seat.trans e, e'⟩
    generalize a.transcript.task = t at u tr
    cases t with
    | keygen ρ =>
      obtain ⟨j, hj, u⟩ := u
      obtain ⟨τ, l, -, T, rfl, e, -⟩ := tr j (by simpa [honest, Task.parties, Task.receivers] using hj)
      obtain ⟨-, -, -, -, x, m, b⟩ := e ▸ T.spent
      exact u _ m ⟨rfl, b⟩
    | batch => exact u
    | reshare S key ρ =>
      obtain ⟨j₀, h₀, -⟩ := u []
      obtain ⟨τ₀, l₀, m₀, T₀, -, e₀, n₀, r₀⟩ := tr j₀ h₀
      obtain ⟨j, hj, u⟩ := u (l₀.parts.getD 5 [])
      obtain ⟨τ, l, m, T, rfl, e, nl, r⟩ := tr j hj
      obtain ⟨-, -, -, -, -, -, x, mx, b, b'⟩ := e ▸ T.spent
      refine u _ mx ⟨rfl, b.trans ?_, b'⟩
      obtain ⟨nb, s, q⟩ := T.rid (e ▸ rfl) nl; obtain ⟨nb₀, s₀, q₀⟩ := T₀.rid (e₀ ▸ rfl) n₀
      obtain ⟨-, -, sh, _, _, _, _, _, p⟩ := w.links l m; obtain ⟨-, -, sh₀, _, _, _, _, _, p₀⟩ := w.links l₀ m₀
      have := rid_start sh sh₀ (same_input n s s₀ (q.symm.trans (r.trans (r₀.symm.trans q₀))))
      rw [e] at p; rw [e₀] at p₀
      obtain ⟨_, p, -⟩ := p; obtain ⟨_, p₀, -⟩ := p₀
      rw [T.parts, p, p₀]; rw [p, p₀] at this
      rcases this with a | a <;> simp only [List.cons_prefix_cons] at a
      exacts [a.2.2.2.2.2.1, a.2.2.2.2.2.1.symm]⟩
end MoulinHelped.Approvals
