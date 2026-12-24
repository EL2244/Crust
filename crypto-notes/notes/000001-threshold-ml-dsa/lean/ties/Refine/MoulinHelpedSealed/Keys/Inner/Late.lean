import Refine.MoulinHelpedSealed.Keys.Inner.Turn
open Common MoulinMajority MoulinHelped
/-! # Rounds past the commit point, up to the tag test -/
noncomputable section
namespace Refine.Helped.ShutKey
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Key Refine.Helped.Circ Refine.Helped.Pts
open Refine.Helped.Shut hiding bare Place InnerAt Shown Goes' InnerClaim Inner Turned EarlyGoes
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
variable (X ρ y) in
/-- Round 28 ends the session, or gives the share on which the tag test starts. -/
def StoreIn (sid : Dig) (keep : OutputShares) (H : Here G) (f : PostCommit G Unit) (r : Key.Turned) : Prop :=
  (f = .fail ∧ r.1 = .Err (faultOf H.why)) ∨ ∃ d key x v, f = Key.tagged H.l.task H.l.party d key ∧ key = ⟨0, 0, H.l.task.committee, key.rho, key.t⟩ ∧
    r.1 = .Ok (.Done x v) ∧ MadeShare X .live y H key x ∧ Key.Lately .live ρ y sid keep (bare r.2) H ∧ SumsAre r.2 d
/-- Round 28. -/
theorem store_shut {s₀ k o} (h : LateAt X .live ρ y sid keep (viewed s s₀) H k) (hd : LandedIs .live H.l d x z)
    (hc : ChannelIs .live false 0 (viewCh c a) (H.afterAt X o x z)) (hn : H.l.n = 26) :
    keygen.KeyGen.store (X := X.ext) { s with ch := c } d ⦃ StoreIn X ρ y sid keep (rehash (H.afterAt X o x z) (bytes c.view.val))
      (k (H.landingAt X x z).r (H.landingAt X x z).lst) ⦄ := by
  have af := after_of (X := X) h.past o x z
  have h1 := h.toLately.after af hc
  obtain ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, sp, D, ω, hD, hW, rfl⟩ := h.stage <;> try omega
  have sh := share_shut X.ext (a := a) (s := { s with ch := c }) (share_spec h.toLately hn hd hc hD hW)
  rw [show (H.landingAt X x z).lst = (H.landingAt X x z).r.list from if_neg (by simp [sp])]
  generalize (H.landingAt X x z).r = r at *
  generalize H.afterAt X o x z = H1 at *
  have wy := why_image h1.task h1.attempts (af.n.trans (by omega))
  rw [af.past] at wy
  rw [← af.t] at sh ⊢
  rw [← af.party]
  unfold keygen.KeyGen.store after27
  refine spec_bind sh fun ⟨z, s1⟩ ⟨⟨e1, hz⟩, kv, nm⟩ => ?_
  dsimp only at e1 hz kv nm
  have stop (b : Abort) (u : renamed a z = .Err b) : z = .Err b := by cases z; exacts [(nomatch u), u]
  simp only [Std.uncurry_apply_pair]
  cases hfit : fit G.point H1.l.task.parties H1.l.task.f r.list with
  | none =>
    rw [hfit] at hz wy
    rw [stop _ hz, stops]
    simp only [residual_eq, bind_tc_ok]
    exact (spec_ok _).2 (.inl ⟨rfl, by show _ = core.result.Result.Err (faultOf H1.why); rw [wy]; rfl⟩)
  | some cf =>
    rw [hfit] at hz wy
    simp only [Option.elim_some] at hz wy ⊢
    by_cases small : Key.Small H1.l.task cf
    swap
    · rw [if_neg small] at hz wy ⊢
      rw [stop _ hz, stops]
      simp only [residual_eq, bind_tc_ok]
      exact (spec_ok _).2 (.inl ⟨rfl, by show _ = core.result.Result.Err (faultOf H1.why); rw [wy]; rfl⟩)
    rw [if_pos small] at hz wy ⊢
    by_cases tied : Key.Tied H1.l.task (X.ora (.tie sid ω)) D cf
    swap
    · rw [if_neg tied] at hz ⊢
      rw [stop _ hz, stops]
      simp only [residual_eq, bind_tc_ok]
      exact (spec_ok _).2 (.inl ⟨rfl, by show _ = core.result.Result.Err (faultOf H1.why); rw [wy]; rfl⟩)
    rw [if_pos tied] at hz ⊢
    obtain ⟨sx', ex, hx, l1, d1⟩ := hz
    obtain ⟨sx, rfl⟩ : ∃ sx, z = .Ok sx := by cases z; exacts [⟨_, rfl⟩, (nomatch ex)]
    obtain rfl := core.result.Result.Ok.inj ex
    have hx' : MadeShare X .live y (rehash H1 (bytes c.view.val)) (keyMade H1.l.task ω cf) sx := hx
    have eb : bareCh s1.ch = bareCh c := by
      have : viewCh (putCh s1.ch a (alloc.vec.Vec.new U8)) s1.ch.view = viewCh (viewCh c a) c.view := by rw [kv]; exact congrArg (viewCh · c.view) e1
      exact this
    have eg : s1.ch.group = c.group := congrArg (·.group) eb
    simp only [try_ok, bind_tc_ok, Std.lift, empty_eq]
    have h' := (h1.last (af.n.trans (by omega))).sending {} H1.l.task.parties false false s.sums s.matrix s.weights s.own
    have hf := (fields_at h'.task h'.attempts).2.2.2.2 rfl
    have fl := staged_rehash (h'.staged (X := X) hf rfl (.inr ⟨_, _, rfl⟩) (fun _ => rfl) (fun _ _ _ u => by cases u) fun _ => back_of_quiet X rfl) (bytes c.view.val)
    have hg : GroupIs s1.ch.group H1.l.task := by rw [eg]; exact hc.group
    have ce : ChannelIs .live false 0 (bareCh s1.ch)
        (rehash (Here.sending { H1 with l := { H1.l with n := 31, start := H1.l.start + 4 } } {} H1.l.task.parties false false .other) (bytes c.view.val)) := by
      rw [eb]; exact ChannelIs.rehash h'.ch rfl
    have cv : ChannelIs .live false 0 (bareCh c) (rehash H1 (bytes c.view.val)) := ChannelIs.rehash hc rfl
    have full : s1.extra.1.val.isEmpty = false := by
      have := congrArg List.length ((if_neg (by decide)).mp l1.kept.extra.1)
      cases em : s1.extra.1.val.isEmpty; · rfl
      rw [show (put s1 a (alloc.vec.Vec.new U8) false).extra = s1.extra from rfl, List.isEmpty_iff.1 em] at this
      simp [nats] at this
    have stay := l1.kept
    rcases ex : s1.extra with ⟨x1, x2⟩
    simp only [ex] at full
    simp only [ex, secret.Secret.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.is_empty, full, Bool.false_eq_true, if_false, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (echo_spec (l := (Here.sending { H1 with l := { H1.l with n := 31, start := H1.l.start + 4 } } {} H1.l.task.parties false false .other).l) (w := "stored") (F := []) hg
      (by rfl) .nil) fun fc hfc => ?_
    rw [keepers_plain h'.plain.1] at hfc
    refine spec_bind (message_one X (role := .live) (b := {}) hf hfc (e := alloc.vec.Vec.new U8) fun _ _ => ?_) fun m hm => ?_
    · show _ = MoulinHelped.pack (Field.entry _ _ _) _
      rw [echo_entry]; rfl
    have hm := message_rehash hm (bytes c.view.val)
    refine spec_bind (send_shut ce hm fl) fun ⟨v, c1⟩ ⟨u1, u2⟩ => (spec_ok _).2
      (.inr ⟨D, _, sx, v, rfl, rfl, rfl, hx', ⟨l1.runs, l1.laid, ?_, l1.task, l1.attempts, l1.past, l1.named, l1.committee,
        stay.congr (f := ex.symm), l1.keys⟩, d1⟩)
    show ChannelIs _ _ _ (bareCh c1) _
    rw [u2, eb]; exact cv.fields ..
/-- A round past the commit point. -/
theorem late_round {k} (h : LateIn X ρ y sid keep s H k) (ht : s.ch.tail.val ≠ []) (inc : Slice U8) (seed : Array U8 64#usize)
    (p : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 = .ok x) (kem u : Dig) :
    keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r => let z := (unframe (bytes inc.val)).1
      let H' := keyAfter X H kem u x z (bytes s.ch.tail.val); let f := k (H.landingAt X x z).r (H.landingAt X x z).lst
      if H.l.n = 26 then StoreIn X ρ y sid keep H' f r else LateIn' X ρ y sid keep H' (answered X f) r ⦄ := by
  obtain ⟨w, h⟩ := h
  have L := land_shut h.ch w (fun n => absurd n h.past) ht inc
  replace h := late_viewed h
  simp only [Takes, p] at L
  generalize unframe (bytes inc.val) = z at p L ⊢
  obtain ⟨z, z'⟩ := z
  unfold keygen.KeyGen.round
  refine spec_bind L ?_
  rintro ⟨r, _⟩ ⟨c, rfl, cl, -, d, rfl, hd, ⟨a, hc⟩, ev⟩
  simp only [keyAfter]
  rw [← ev]
  generalize host kem u = o
  have rd : c.round.val = H.l.n + 2 := by have : c.round.val + H.l.start = H.l.n + 1 + 1 + 0 := hc.round; have := w.start; omega
  have st : (H.afterAt X o x z).l.start = 0 := (after_link (X := X) (H := H) o x z).2.2.2.2.1.trans w.start
  have hn : 23 ≤ H.l.n ∧ H.l.n ≤ 26 := by rcases h.stage with q | q | q | q <;> have := q.1 <;> omega
  have hc' := hc.afterAt h.past o
  have rv := rows_val
  simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
  split
  · omega
  · omega
  · omega
  · omega
  · have n : H.l.n = 23 := by omega
    simp only [Std.lift, bind_tc_ok, Moulin.secret_deref, if_neg (show H.l.n ≠ 26 by omega)]
    exact spec_bind (sums_spec (X := X) h hd n).1 fun v hv => spec_bind (sums_spec (X := X) h hd n).2 fun v1 hv1 =>
      spec_bind (min_spec _ _) fun i hi => spec_bind (seeds_spec h (by rw [hi, rv]; simp; try rfl)) fun q hq =>
      spec_bind (list_seeds_spec h hc' n rfl hq hv hv1 _) fun m u =>
        spec_bind (late_send (s1 := { s with ch := c, sums := (v, v1) }) u.answered st rfl) fun ⟨v, c2⟩ q => (spec_ok _).2 q
  · simp only [if_neg (show H.l.n ≠ 26 by omega)]
    refine spec_bind (kept (f := (keygen.KeyGen.open_image (X := X.ext) · d)) (a := a) (T := alloc.vec.Vec.new U8) (b := false) (s := { s with ch := c })
      (fun a T b => opening_put (E := X.ext) _ a T b d) (open_image_spec h hd hc' (by omega))) ?_
    rintro ⟨_ | _, s1⟩ ⟨u, kv, -⟩
    · simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
      exact spec_bind (late_send (s1 := s1) u st (congrArg (bytes ·.val) kv)) fun ⟨v, c2⟩ q => (spec_ok _).2 q
    · simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]; exact (spec_ok _).2 (late_stop (s1 := s1) u)
  · have n : H.l.n = 25 := by omega
    simp only [if_neg (show H.l.n ≠ 26 by omega)]
    refine spec_bind (list_image_spec h hd hc' n (lst := (H.landingAt X x z).lst) ((if_neg nofun).mpr rfl)) ?_
    rintro (_ | _) u
    · simp only [try_ok, bind_tc_ok]
      exact spec_bind (late_send (s1 := { s with ch := c }) u.answered st rfl) fun ⟨v, c2⟩ q => (spec_ok _).2 q
    · simp only [try_err, try_back, bind_tc_ok]; exact (spec_ok _).2 (late_stop (s1 := { s with ch := c }) u.answered)
  · exact spec_mono (store_shut (s := s) h hd hc' (by omega)) fun r q => (if_pos (by omega)).mpr q
  · have : c.round.val ≠ 25 ∧ c.round.val ≠ 26 ∧ c.round.val ≠ 27 ∧ c.round.val ≠ 28 := ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    omega
end Refine.Helped.ShutKey
