import Refine.MoulinSealedBound.Keys.Inner.Turn
open Common MoulinMajority
/-! # Rounds past the commit point, and the last call -/
noncomputable section
namespace Refine.Moulin.ShutKey
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Key Refine.Moulin.Circ Refine.Moulin.Pts
open Refine.Moulin.Shut hiding bare Place InnerAt Shown Goes' InnerClaim Inner Turned EarlyGoes
variable {G : Setup} {X : Tables} {kem : Dig} {ρ : ℕ} {y v : Bytes} {e : Bool}
  {s s1 : keygen.KeyGen} {H : Here G} {a : Array U8 64#usize} {sid : Dig} {keep : OutputShares} {c : channel.Channel} {x : Cut G} {z t : Bytes} {d : wire.Landed}

/-- The share takes the real hash as its name. -/
theorem share_shut (E : moulin_majority.Ext) {Q} (q : keygen.KeyGen.share (put s a (alloc.vec.Vec.new U8) false) d ⦃ Q ⦄) : keygen.KeyGen.share s d ⦃ z =>
    Q (renamed a z.1, put z.2 a (alloc.vec.Vec.new U8) false) ∧ z.2.ch.view = s.ch.view ∧ renamed s.ch.view z.1 = z.1 ⦄ := by
  obtain ⟨z, ez, u⟩ := spec_imp_exists (transfer (share_put (E := E) s a _ false d) q)
  have k : (ok z : Result _) = ok (renamed s.ch.view z.1, put z.2 s.ch.view s.ch.tail s.task.sealed) :=
    ez.symm.trans ((share_put (E := E) s s.ch.view s.ch.tail s.task.sealed d).trans (by rw [ez, map_ok]))
  have k := Result.ok_injective k
  rw [ez]
  exact (spec_ok _).2 ⟨u, congrArg (·.2.ch.view) k, (congrArg (·.1) k).symm⟩
/-- Round 28. -/
theorem store_shut {s₀ k o} (h : LateAt X .live ρ y sid keep (viewed s s₀) H k) (hd : LandedIs .live H.l d x z)
    (hc : ChannelIs .live false 0 (viewCh c a) (H.afterAt X o x z)) (hn : H.l.n = 26) (st : H.l.start = 0) (cl : Closed c) :
    keygen.KeyGen.store (X := X.ext) { s with ch := c } d ⦃ LateGoes' X kem ρ y sid keep (rehash (H.afterAt X o x z) (bytes c.view.val))
      (answered X (k (H.landingAt X x z).r (H.landingAt X x z).lst)) ⦄ := by
  have af := after_of (X := X) h.past o x z
  have h1 := h.toLately.after af hc
  have st1 : (H.afterAt X o x z).l.start = 0 := (after_link (X := X) (H := H) o x z).2.2.2.2.1.trans st
  obtain ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, sp, D, ω, hD, hW, rfl⟩ := h.stage <;> try omega
  have sh := share_shut X.ext (a := a) (s := { s with ch := c }) (share_spec h.toLately hn hd hc hD hW)
  rw [show (H.landingAt X x z).lst = (H.landingAt X x z).r.list from if_neg (by simp [sp])]
  generalize (H.landingAt X x z).r = r at *
  generalize H.afterAt X o x z = H1 at *
  have wy := why_image h1.task h1.attempts (af.n.trans (by omega))
  rw [af.past] at wy
  rw [← af.t] at sh ⊢
  unfold keygen.KeyGen.store after27
  refine spec_bind sh fun ⟨z, s1⟩ ⟨⟨e1, hz⟩, kv, nm⟩ => ?_
  dsimp only at e1 hz kv nm
  have cl1 : Ended s1 := (congrArg (fun u : channel.Channel => u.fields.val) e1).trans (show (viewCh c a).fields.val = [] from cl)
  have stop (b : Abort) (u : renamed a z = .Err b) : z = .Err b := by cases z; exacts [(nomatch u), u]
  simp only [Std.uncurry_apply_pair]
  cases hfit : fit G.point H1.l.task.parties H1.l.task.f r.list with
  | none =>
    rw [hfit] at hz wy
    rw [stop _ hz, stops]
    simp only [residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨by show _ = core.result.Result.Err (faultOf H1.why); rw [wy]; rfl, cl1⟩
  | some cf =>
    rw [hfit] at hz wy
    simp only [Option.elim_some] at hz wy ⊢
    by_cases small : Small H1.l.task cf
    swap
    · rw [if_neg small] at hz wy ⊢
      rw [stop _ hz, stops]
      simp only [residual_eq, bind_tc_ok]
      exact (spec_ok _).2 ⟨by show _ = core.result.Result.Err (faultOf H1.why); rw [wy]; rfl, cl1⟩
    rw [if_pos small] at hz wy ⊢
    by_cases tied : Tied H1.l.task (X.ora (.tie sid ω)) D cf
    swap
    · rw [if_neg tied] at hz ⊢
      rw [stop _ hz, stops]
      simp only [residual_eq, bind_tc_ok]
      exact (spec_ok _).2 ⟨by show _ = core.result.Result.Err (faultOf H1.why); rw [wy]; rfl, cl1⟩
    rw [if_pos tied] at hz ⊢
    obtain ⟨sx', ex, hx⟩ := hz
    obtain ⟨sx, rfl⟩ : ∃ sx, z = .Ok sx := by cases z; exacts [⟨_, rfl⟩, (nomatch ex)]
    obtain rfl := core.result.Result.Ok.inj ex
    have nm : c.view = sx.public.name := congrArg (·.public.name) (core.result.Result.Ok.inj nm)
    have hx := hx.2 rfl
    have hx' : ShareIs X sx H1.l.party (keyMade H1.l.task ω cf) y (storedAt (rehash H1 (bytes c.view.val)) (keyMade H1.l.task ω cf) (shareOf D keep)) :=
      ⟨⟨by rw [nm]; rfl, hx.shared.2⟩, hx.key', hx.home, hx.index, hx.modP, hx.modQ, hx.rest, hx.keys, hx.sized⟩
    have eb : bareCh s1.ch = bareCh c := by
      have : viewCh (putCh s1.ch a (alloc.vec.Vec.new U8)) s1.ch.view = viewCh (viewCh c a) c.view := by rw [kv]; exact congrArg (viewCh · c.view) e1
      exact this
    have eg : s1.ch.group = c.group := congrArg (·.group) eb
    simp only [try_ok, bind_tc_ok, Std.lift, empty_eq]
    have h' := h1.sending {} H1.l.task.parties false false s.sums s.matrix s.weights s.own
    have hf := (fields_at h'.task h'.attempts).2.2.2.2 (af.n.trans (by omega))
    have fl := staged_rehash (h'.staged (X := X) hf rfl (.inr ⟨_, _, rfl⟩) (fun _ => rfl) (fun _ _ _ u => by cases u) fun _ => back_of_quiet X rfl) (bytes c.view.val)
    have hg : GroupIs s1.ch.group H1.l.task := by rw [eg]; exact hc.group
    have ce : ChannelIs .live false 0 (bareCh s1.ch) (rehash (H1.sending {} H1.l.task.parties false false .other) (bytes c.view.val)) := by
      rw [eb]; exact ChannelIs.rehash h'.ch rfl
    rcases ex : s1.extra with ⟨x1, x2⟩
    simp only [ex, secret.Secret.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.is_empty, forget_eq, bind_tc_ok, Std.uncurry_apply_pair]
    split
    all_goals
      simp only [bind_tc_ok]
      refine spec_bind (echo_spec (l := (H1.sending {} H1.l.task.parties false false .other).l) (w := "stored") (F := []) hg
        (by rfl) .nil) fun fc hfc => ?_
      rw [keepers_plain h'.plain.1] at hfc
      refine spec_bind (message_one X (role := .live) (b := {}) hf hfc (e := alloc.vec.Vec.new U8) fun _ _ => ?_) fun m hm => ?_
      · show _ = MoulinMajority.pack (Field.entry _ _ _) _
        rw [echo_entry]; rfl
      have hm := message_rehash hm (bytes c.view.val)
      refine spec_bind (send_shut ce hm fl) fun ⟨v, c1⟩ ⟨u1, u2⟩ => (spec_ok _).2
        ⟨rfl, by rw [keyMade, h1.plain.2.2], sx, v, rfl, hx', u1, fl.sized, ⟨?_, fl.flies, fl.back, st1⟩, ?_, af.n.trans (by omega), h1.task, h1.attempts⟩
      · show Waits X .live (bareCh c1) _
        rw [u2]; exact ⟨hm, fl.fields⟩
      · show ChannelIs _ _ _ (bareCh c1) _
        rw [u2]; exact ce.fields ..
/-- A round past the commit point. -/
theorem late_round {k} (h : InnerAt X kem ρ y s H (.late sid keep k)) (ht : s.ch.tail.val ≠ []) (inc : Slice U8) (seed : Array U8 64#usize)
    (p : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 = .ok x) (u : Dig) :
    keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r => Goes' X kem ρ y H u x (unframe (bytes inc.val)).1 (bytes s.ch.tail.val) r (.late sid keep k) ⦄ := by
  obtain ⟨w, h⟩ := h
  have L := land_shut h.ch w (fun n => absurd n h.past) ht inc
  replace h := late_viewed h
  simp only [Takes, p] at L
  generalize unframe (bytes inc.val) = z at p L ⊢
  obtain ⟨z, z'⟩ := z
  unfold keygen.KeyGen.round
  refine spec_bind L ?_
  rintro ⟨r, _⟩ ⟨c, rfl, cl, -, d, rfl, hd, ⟨a, hc⟩, ev⟩
  simp only [Goes', keyAfter]
  rw [← ev]
  generalize host kem u = o
  have rd : c.round.val = H.l.n + 2 := by have : c.round.val + H.l.start = H.l.n + 1 + 1 + 0 := hc.round; have := w.start; omega
  have st : (H.afterAt X o x z).l.start = 0 := (after_link (X := X) (H := H) o x z).2.2.2.2.1.trans w.start
  have hn : 23 ≤ H.l.n ∧ H.l.n ≤ 26 := by rcases h.stage with q | q | q | q <;> have := q.1 <;> omega
  have hc' := hc.afterAt h.past o
  have cl' : Closed (viewCh c a) := cl
  have rv := rows_val
  simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
  split
  · omega
  · omega
  · omega
  · omega
  · have n : H.l.n = 23 := by omega
    simp only [Std.lift, bind_tc_ok, secret_deref]
    exact spec_bind (sums_spec (X := X) h hd n).1 fun v hv => spec_bind (sums_spec (X := X) h hd n).2 fun v1 hv1 =>
      spec_bind (min_spec _ _) fun i hi => spec_bind (seeds_spec h (by rw [hi, rv]; simp; rfl)) fun q hq =>
      spec_bind (list_seeds_spec h hc' n rfl hq hv hv1 _) fun m u =>
        spec_bind (late_send (s1 := { s with ch := c, sums := (v, v1) }) u.answered st rfl) fun ⟨v, c2⟩ q => (spec_ok _).2 q
  · refine spec_bind (kept (f := (keygen.KeyGen.open_image (X := X.ext) · d)) (a := a) (T := alloc.vec.Vec.new U8) (b := false) (s := { s with ch := c })
      (fun a T b => opening_put (E := X.ext) _ a T b d) (open_image_spec h hd hc' (by omega))) ?_
    rintro ⟨_ | _, s1⟩ ⟨u, kv, -⟩
    · simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
      exact spec_bind (late_send (s1 := s1) u st (congrArg (bytes ·.val) kv)) fun ⟨v, c2⟩ q => (spec_ok _).2 q
    · simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]; exact (spec_ok _).2 (late_stop (s1 := s1) u cl')
  · have n : H.l.n = 25 := by omega
    refine spec_bind (list_image_spec h hd hc' n (lst := (H.landingAt X x z).lst) ((if_neg nofun).mpr rfl)) ?_
    rintro (_ | _) u
    · simp only [try_ok, bind_tc_ok]
      exact spec_bind (late_send (s1 := { s with ch := c }) u.answered st rfl) fun ⟨v, c2⟩ q => (spec_ok _).2 q
    · simp only [try_err, try_back, bind_tc_ok]; exact (spec_ok _).2 (late_stop (s1 := { s with ch := c }) u.answered cl')
  · exact store_shut (s := s) h hd hc' (by omega) w.start cl
  · have : c.round.val ≠ 25 ∧ c.round.val ≠ 26 ∧ c.round.val ≠ 27 ∧ c.round.val ≠ 28 := ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    omega
theorem stored_round (h : InnerAt X kem ρ y s H .stored) (ht : s.ch.tail.val ≠ []) (inc : Slice U8) (seed : Array U8 64#usize)
    (p : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 = .ok x) :
    keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r => r.1 = .Err .OutOfTurn ∧ Ended r.2 ⦄ := by
  obtain ⟨w, hc, hn, -⟩ := h
  have L := land_shut hc w (fun n => by omega) ht inc
  simp only [Takes, p] at L
  unfold keygen.KeyGen.round
  refine spec_bind L ?_
  rintro ⟨r, _⟩ ⟨c, rfl, cl, -, d, rfl, hd, ⟨a, hc⟩, -⟩
  have rd : c.round.val = 29 := by have : c.round.val + H.l.start = H.l.n + 1 + 1 + 0 := hc.round; have := w.start; omega
  simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
  split <;> try omega
  rw [if_pos (by scalar_tac), if_neg (by scalar_tac), if_pos (by scalar_tac), if_neg (by scalar_tac)]
  exact (spec_ok _).2 ⟨rfl, cl⟩
end Refine.Moulin.ShutKey
