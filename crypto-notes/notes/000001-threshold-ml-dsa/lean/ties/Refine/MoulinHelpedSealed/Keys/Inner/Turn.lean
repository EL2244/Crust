import Refine.MoulinHelpedSealed.Keys.Inner.Send
open Common MoulinMajority MoulinHelped
/-! # One round of the inner key generation -/
noncomputable section
namespace Refine.Helped.ShutKey
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Key Refine.Helped.Circ Refine.Helped.Pts
open Refine.Helped.Shut hiding bare Place InnerAt Shown Goes' InnerClaim Inner Turned EarlyGoes
variable {G : Setup} {X : Tables} {kem : Dig} {C : engine.Engine → Here G → ℕ → CheckRest G → Prop} {ρ : ℕ} {y v : Bytes} {e : Bool}
  {s s1 : keygen.KeyGen} {H : Here G} {a : Array U8 64#usize} {sid : Dig} {keep : OutputShares} {c : channel.Channel} {x : Cut G} {z t : Bytes}

/-- The channel after the reply, under the hash of an unsealed session from any hash u. -/
theorem Landed.ghost (h : Landed X e H z t c x) (u : Bytes) : ∃ a, ChannelIs .live e 0 (viewCh c a) { rehash H u with l := (rehash H u).linkAt X x z } := by
  obtain ⟨⟨a, q⟩, -⟩ := h
  obtain ⟨b, eb⟩ := hashed_array (X := X) "view" [if H.l.n = 0 then H.ridAt X x else u, z]
  exact ⟨b, ChannelIs.rehash q eb⟩
theorem source_host (seed : Array U8 64#usize) : (host kem (_root_.Rust.fixed 64 seed.val)).source X = X.gOf "source" [bytes seed.val, [], le 8 3] := by
  rw [Host.source]; show X.gOf _ [List.ofFn (_root_.Rust.fixed 64 seed.val), _, _] = _; rw [ofFn_fixed _ _ (by simp)]; rfl
/-- Round 24, up to its message. -/
theorem move_forms {k} (h : EarlyAt X .live kem C ρ y s H k) (o : Host) (n22 : H.l.n = 22) (hc : ChannelIs .live false 0 c (H.afterAt X o x z))
    (seed : Array U8 64#usize) (ho : o.source X = X.gOf "source" [bytes seed.val, [], le 8 3])
    (hm : ∀ keep, KeptIs .live s keep → MoreIs s keep) (r lst) :
    keygen.KeyGen.move_key (X := X.ext) { s with ch := c } seed ⦃ m => let H' := H.afterAt X o x z
      ∃ κ, k r lst = .done κ ∧ H'.l.start = 0 ∧ LateGoes X .live ρ y (H'.reply 1).sid (keepAt κ H') { s with ch := c } (passed H')
        (.send (moveSent H') (after24 H'.l.task H'.l.party (H'.reply 1).sid)) (.Ok m, { s with ch := c }) ⦄ := by
  obtain ⟨e1, e2, e3, -⟩ := after_link (X := X) (H := H) o x z
  cases h.stage with
  | lock r3 out _ hK =>
    have E := h.toEarly.after o x z (by omega)
    have ow := after_own (X := X) o x z (by rw [h.task]; rfl) (by omega)
    have wd := wide_after (X := X) (x := x) (z := z) o h.task n22
    generalize H.afterAt X o x z = H' at *
    have kk := (hK.congr (s' := { s with ch := c }) e1 e2 ow rfl rfl rfl rfl rfl rfl).1
    rw [← e1]
    have z1 : (keptOf H'.l.task r3 out).out H'.l.party H'.own .pad = 0 := funext fun j => by simp only [keptOf, hK.2.1]; rfl
    have z2 : (keptOf H'.l.task r3 out).out H'.l.party H'.own .wideMask = 0 := funext fun j => by simp only [keptOf, hK.2.2]; rfl
    generalize keptOf H'.l.task r3 out = κ at *
    have o1 := @keepAt_of _ κ H'
    have La : Key.Lately .live ρ y (H'.reply 1).sid (keepAt κ H') { s with ch := c } (passed H') :=
      ⟨h.runs, h.laid, hc.congr rfl rfl rfl rfl rfl rfl rfl fun _ => rfl, E.task, E.attempts, by show H'.l.n ≠ 0; omega, E.rid (by omega), h.committee,
        ⟨by rw [@o1 .key nofun nofun, @o1 .quotient nofun nofun]; exact kk.tied, by rw [@o1 .key nofun nofun]; exact kk.gram,
          by rw [@o1 .testBits nofun nofun]; exact kk.bits, by rw [@o1 .tieMask nofun nofun, @o1 .seedCoin nofun nofun]; exact kk.masks,
          by rw [@o1 .tieMask nofun nofun]; exact kk.masksQ, by rw [@o1 .seedCoin nofun nofun]; exact kk.seeds,
          by rw [@o1 .macKeys nofun nofun, @o1 .tagTest nofun nofun]; exact kk.extra⟩, fun r => E.keys r (by omega)⟩
    have p1 : keepAt κ H' .pad = padOver H'.l.party H'.l.task.parties H'.own.streams .online := by simp [keepAt, z1]
    have p2 : keepAt κ H' .wideMask = H'.wide := by simp [keepAt, z2]
    exact spec_mono (move_key_spec La (show H'.l.n = 23 by omega) E.long h.weights seed (fun r =>
      ⟨(E.named (by omega) (by simp)).congr rfl rfl rfl rfl rfl rfl, p1, by rw [p2, wd, ho]⟩) fun _ => hm _ La.kept.congr) fun m u => ⟨κ, rfl, E.start, u⟩
  | «show» _ _ _ _ _ _ P => have := P.counts; omega
  | _ => omega
/-- A round up to the commit point. -/
theorem early_round {k} (h : EarlyIn X kem ρ y s H k) (ht : s.ch.tail.val ≠ []) (inc : Slice U8) (seed : Array U8 64#usize)
    (p : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 = .ok x) (hm : H.l.n = 22 → ∀ keep, KeptIs .live s keep → MoreIs s keep) :
    keygen.KeyGen.round (X := X.ext) s inc seed ⦃ let z := (unframe (bytes inc.val)).1
      EarlyIn' X kem ρ y (keyAfter X H kem (_root_.Rust.fixed 64 seed.val) x z (bytes s.ch.tail.val)) (k (H.landingAt X x z).r (H.landingAt X x z).lst) ⦄ := by
  obtain ⟨w, hch, C, a₀, K, h⟩ := h
  have L := land_shut hch w (fun _ => ⟨h.attempts, h.taskIs⟩) ht inc
  simp only [Takes, p] at L
  generalize unframe (bytes inc.val) = z at p L ⊢
  obtain ⟨z, z'⟩ := z
  unfold keygen.KeyGen.round
  refine spec_bind L ?_
  rintro ⟨r, _⟩ ⟨c, rfl, cl, -, d, rfl, hd, T⟩
  obtain ⟨a, hc⟩ := T.ghost (bytes a₀.val)
  have ev := T.2
  replace hd := LandedIs.rehash hd (bytes a₀.val)
  simp only [keyAfter]
  rw [← after_rehash H _ x z (bytes a₀.val), ← landing_rehash (bytes a₀.val), ← ev]
  have en : (rehash H (bytes a₀.val)).l.n = H.l.n := rfl
  rw [← en] at hc hm
  generalize rehash H (bytes a₀.val) = H₀ at *
  have ho := source_host (X := X) (kem := kem) seed
  have hk : (host kem (_root_.Rust.fixed 64 seed.val)).seed = kem := rfl
  generalize host kem (_root_.Rust.fixed 64 seed.val) = o at *
  have rd : c.round.val = H₀.l.n + 2 := by have : c.round.val + H₀.l.start = H₀.l.n + 1 + 1 + 0 := hc.round; have := h.start; omega
  have hn := h.le
  have n1 : (H₀.afterAt X o x z).l.n ≠ 0 := by rw [(after_link (X := X) (H := H₀) o x z).2.2.1]; omega
  have hc' : H₀.l.n ≠ 0 → H₀.l.n ≠ 22 → ChannelIs .live true 0 (viewCh c a) (H₀.afterAt X o x z) := fun a b => by
    rw [show keyed H₀.l.n = true from decide_eq_true ⟨a, b⟩] at hc; exact hc.afterAt a o
  simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
  split
  · have n0 : H₀.l.n = 0 := by omega
    rw [show keyed H₀.l.n = false by rw [n0]; rfl] at hc
    obtain ⟨g0, eg⟩ : ∃ g, pairs.Greeting.Insts.CoreDefaultDefault.default = ok g := ⟨_, by
      simp only [pairs.Greeting.Insts.CoreDefaultDefault.default, Moulin.secret_new, empty_eq, bind_tc_ok]; rfl⟩
    refine spec_bind (core.mem.take_spec _ _ _ eg) ?_
    rintro _ rfl
    have F := greeting_finish X h.runs h.taskIs (by rw [h.task]; rfl) n0 h.attempts (h := o) (fun r => hk ▸ h.greeting n0 r)
      (fun _ j a b u => absurd ((greeted_iff h j).2 ⟨a, b⟩) u) hc hd
    obtain ⟨⟨r1, c1⟩, e1, q0, q1, -⟩ := spec_imp_exists (transfer (finish_put (E := X.ext) c a (alloc.vec.Vec.new U8) false s.task s.greeting d) F)
    have kv : (ok (r1, c1) : Result _) = ok (r1, putCh c1 c.view c.tail) :=
      e1.symm.trans ((finish_put (E := X.ext) c c.view c.tail s.task.sealed s.task s.greeting d).trans (by rw [e1, map_ok]))
    have kw : c1.view = c.view := congrArg (·.2.view) (Result.ok_injective kv)
    obtain rfl : r1 = _ := q0
    simp only [Std.uncurry_apply_pair, e1, try_ok, bind_tc_ok]
    rw [← kw]
    exact spec_bind (deal_goes h hd o n0 q1 g0 _ _) fun ⟨m, g⟩ u =>
      spec_bind (early_send (s1 := { s with ch := c1, greeting := g0, engine := g }) K u n1 rfl) fun ⟨v, c2⟩ q => (spec_ok _).2 q
  · exact spec_bind (squares_goes h hd o (by omega) (hc' (by omega) (by omega)) (show c.round.val = 3 by omega) _ _) fun ⟨m, g⟩ u =>
      spec_bind (early_send (s1 := { s with ch := c, engine := g }) K u n1 rfl) fun ⟨v, c2⟩ q => (spec_ok _).2 q
  · refine spec_bind (kept (f := (keygen.KeyGen.keep · d)) (a := a) (T := alloc.vec.Vec.new U8) (b := false) (s := { s with ch := c }) (fun a T b => keep_put (E := X.ext) _ a T b d)
      (Key.keep_spec K h hd (hc' (by omega) (by omega)) (by omega) (H₀.landingAt X x z).lst)) fun ⟨m, s1⟩ ⟨u, kv, _⟩ => ?_
    exact spec_bind (early_send (s1 := s1) K u n1 (congrArg (bytes ·.val) kv)) fun ⟨v, c2⟩ q => (spec_ok _).2 q
  · have n22 : H₀.l.n = 22 := by omega
    rw [show keyed H₀.l.n = false by rw [n22]; rfl] at hc
    refine spec_bind (move_forms h o n22 (hc.afterAt (by omega) o) seed ho (fun kp hk => hm n22 kp hk.congr) (H₀.landingAt X x z).r (H₀.landingAt X x z).lst) fun m ⟨κ, ek, st, u⟩ => ?_
    rw [ek]
    exact spec_bind (late_send (s1 := { s with ch := c }) u st rfl) fun ⟨v, c2⟩ q => (spec_ok _).2 q.2
  · omega
  · omega
  · omega
  · omega
  · have : c.round.val ≠ 2 ∧ c.round.val ≠ 3 ∧ c.round.val ≠ 17 ∧ c.round.val ≠ 24 := ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    by_cases b : H₀.l.n ≤ 14
    · rw [if_pos (by scalar_tac), if_pos (by scalar_tac)]
      refine spec_bind (kept (f := (keygen.KeyGen.impl.program (X := X.ext) · d)) (a := a) (T := alloc.vec.Vec.new U8) (b := false) (s := { s with ch := c }) (fun a T b => program_put (E := X.ext) _ a T b d)
        (program_spec h hd (hc' (by omega) (by omega)) (by omega) b (H₀.landingAt X x z).lst)) ?_
      rintro ⟨_ | _, s1⟩ ⟨u, kv, -⟩
      · simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
        exact spec_bind (early_send (s1 := s1) K u n1 (congrArg (bytes ·.val) kv)) fun ⟨v, c2⟩ q => (spec_ok _).2 q
      · simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]; exact (spec_ok _).2 (early_stop (s1 := s1) u)
    · rw [if_pos (by scalar_tac), if_neg (by scalar_tac), if_pos (by scalar_tac), if_pos (by scalar_tac)]
      refine spec_bind (kept (f := (keygen.KeyGen.check (X := X.ext) · d)) (a := a) (T := alloc.vec.Vec.new U8) (b := false) (s := { s with ch := c }) (fun a T b => check_put (E := X.ext) _ a T b d)
        (Key.check_spec K h hd (hc' (by omega) (by omega)) (by omega) (by omega))) ?_
      rintro ⟨_ | _, s1⟩ ⟨u, kv, -⟩
      · simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
        exact spec_bind (early_send (s1 := s1) K u n1 (congrArg (bytes ·.val) kv)) fun ⟨v, c2⟩ q => (spec_ok _).2 q
      · simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]; exact (spec_ok _).2 (early_stop (s1 := s1) u)
end Refine.Helped.ShutKey
