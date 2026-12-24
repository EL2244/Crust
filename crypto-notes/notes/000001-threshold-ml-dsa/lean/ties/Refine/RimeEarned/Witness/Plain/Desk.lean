import Refine.RimeEarned.Witness.Plain.Late
/-! # The steps of the coordinator -/
noncomputable section
namespace Refine.RimeEarned.Plain
open Finset Fips204 Rust RimeCapped
set_option maxRecDepth 100000

abbrev all (g : Group) (b : Bytes) : List Bytes := List.replicate g.ρ.T b
def attempt (y : Option Challenge) : Attempt := ⟨0, RimeCappedLevers.File.lift 0 0, 0, places, zeros 287, y⟩
/-- The session is at the stage s. -/
structure Begun (g : Group) (set : ℕ) (s : Stage) (t : Desk) : Prop where
  (stage : t.stage = s) (fd : t.fd = Z 64) (set : t.set = set) (echoes : t.echoes = all g (Z 16)) (asks : t.asks = 0)
/-- The signers have committed. In At, all attempts are also in play with the picks y. -/
structure Listed (g : Group) (set : ℕ) (s : Stage) (t : Desk) : Prop extends Begun g set s t where
  (list : t.list = Z (128 * g.ρ.T)) (S : t.S = zeros 10240) (commits : t.commits = all g (rest g 0))
structure At (g : Group) (set : ℕ) (s : Stage) (y : ℕ → Option Challenge) (t : Desk) : Prop extends Listed g set s t where
  (attempts : ∀ j < 5, t.attempts j = some (attempt (y j)))
variable {g : Group} {set : ℕ} {t : Desk} {s : Stage} {y : ℕ → Option Challenge}
theorem all_at (b : Bytes) {a : ℕ} (h : a < g.ρ.T) : (all g b)[a]! = b := by simp [h]
theorem names_ok {p : ℕ → Prop} (h : ∀ a < g.ρ.T, p a) : t.names g p = .ok () := by
  rw [Desk.names, List.find?_eq_none.2 fun a ha => by simpa using h a (List.mem_range.1 ha)]
theorem reply_ne (k : ℕ) : [] ∉ all g (reply g k) := fun c => by
  have := congrArg List.length (List.eq_of_mem_replicate c); simp [reply] at this
theorem drop_echo (k : ℕ) : (all g (reply g k)).map (·.drop 16) = all g (rest g k) := by
  rw [List.map_replicate, reply, List.drop_left' (Z_length _)]
theorem Begun.takes (h : Begun g set s t) (k : ℕ) {fine : Bytes → Prop} (hb : fine (rest g k)) :
    t.takes g s (all g (reply g k)) fine = .ok (all g (rest g k)) :=
  Reaches.eq <| .need ⟨h.stage, List.length_replicate ..⟩ (.need (reply_ne k)
    (.need (fun a ha => by rw [Desk.Echoes, h.echoes, all_at _ ha, all_at _ ha]; exact List.take_left' (Z_length _))
    (.bind (names_ok fun a ha => by rw [drop_echo, all_at _ ha]; exact hb) (.pure (drop_echo k)))))
theorem sent (k : ℕ) {f : ℕ → Bytes} (x : Bytes) (hd : ∀ a < g.ρ.T, (if k + 1 = 1 then g.gid else part t.list (128 * a) 64) = Z 64)
    (hb : ∀ a < g.ρ.T, f a = body g k) : Desk.send toy g t (k + 1) f x =
      ({ t with rounds := t.rounds + 1, echoes := all g (Z 16) }, all g (ask g k)) := by
  unfold Desk.send
  extract_lets r
  have e : r = all g (ask g k) := by
    simp only [r]
    rw [List.map_congr_left (g := fun _ => ask g k) fun a ha => by
      rw [hd a (List.mem_range.1 ha), hb a (List.mem_range.1 ha), H_zero (by simp)]; rfl, List.map_const', List.length_range]
  rw [e, List.map_replicate, echo_zero]
theorem Reaches.sent {P} (k : ℕ) {f : ℕ → Bytes} (hd : ∀ a < g.ρ.T, (if k + 1 = 1 then g.gid else part t.list (128 * a) 64) = Z 64)
    (hb : ∀ a < g.ρ.T, f a = body g k) (hP : P ({ t with rounds := t.rounds + 1, echoes := all g (Z 16) }, all g (ask g k))) :
    Reaches (Pure.pure (Desk.send toy g t (k + 1) f)) P := .pure (Plain.sent k [] hd hb ▸ hP)
theorem digest (h : t.list = Z (128 * g.ρ.T)) (k : ℕ) : ∀ a < g.ρ.T, (if k + 1 + 1 = 1 then g.gid else part t.list (128 * a) 64) = Z 64 :=
  fun a ha => by rw [if_neg (by omega), h, part_Z (by omega)]
theorem sum_zeros {α : Type} (l : List α) {f : α → ℕ} (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 :=
  List.sum_eq_zero fun _ e => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 e; exact h a ha

theorem Bare.slice (h : Bare g) {j : ℕ} (hj : j < 5) : part (zeros 10240) (g.ρ.nP * j) g.ρ.nP = zeros 2048 := by
  rw [h.nP, part_zeros (by omega)]
namespace Bare
variable (h : Bare g)
include h
theorem begin (hs : g.ρ.Quorum set) (seed : Bytes) (hz : seed ≠ List.replicate 32 0) : Reaches (Desk.begin toy g file set seed) fun z =>
    Begun g set .commit z.1 ∧ z.2 = all g (ask g 0) :=
  .need ⟨hs, hz⟩ (.sent 0 (fun _ _ => h.gid) (fun _ _ => rfl) ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
theorem committed (ht : Begun g set .commit t) : Reaches (t.committed toy g (all g (reply g 0))) fun z =>
    Listed g set .open z.1 ∧ z.2 = all g (ask g 1) := by
  have d : (rest g 0).drop 128 = five (coarse g.ρ) := List.drop_left' (Z_length _)
  unfold Desk.committed
  extract_lets ρ
  refine .bind (ht.takes 0 (by simp [rest, five_length, h.lenA, h.K, ρ])) (.bind (names_ok fun a ha => by rw [all_at _ ha, d, h.sums]; rfl) ?_)
  extract_lets S list codes
  have eS : S = zeros 10240 := by
    simp only [S]
    rw [show ρ.K = 5 from h.K, show ρ.nP * 5 = 10240 from congrArg (· * 5) h.nP]
    exact map_zeros fun p _ => by
      rw [sum_zeros _ fun b hb => by rw [List.eq_of_mem_replicate hb, d, h.sums, Option.getD_some, at_zeros]]; rfl
  have eL : list = Z (128 * g.ρ.T) := by
    simp only [list, List.flatMap_replicate, show (rest g 0).take 128 = Z 128 from List.take_left' (Z_length _), Z_copies]
  have eT : codes = five (coarse ρ) := by
    simp only [codes]
    rw [show ρ.K = 5 from h.K]
    exact five_of fun j hj => by rw [eS, show ρ.nP = 2048 from h.nP, part_zeros (by omega)]; rfl
  exact .sent 1 (digest eL 0) (fun _ _ => by rw [ht.fd, show ρ.setLen = 0 from h.setLen, eL, eT, List.take_zero, List.append_nil]; rfl)
    ⟨⟨⟨rfl, ht.fd, ht.set, rfl, ht.asks⟩, eL, eS, rfl⟩, rfl⟩
theorem opened (hs : g.ρ.Quorum set) (ht : Listed g set .open t) : Reaches (t.opened toy g file (all g (reply g 1))) fun z =>
    At g set .refine (fun _ => none) z.1 ∧ z.2 = all g (ask g 2) := by
  unfold Desk.opened
  refine .bind (ht.takes 1 (Z_length 48)) ?_
  extract_lets low
  refine .bind (a := zeros 10240) (by rw [ht.list, ht.S, ht.set]; exact h.unpadded hs.2 _) ?_
  extract_lets named flags indices
  have e (j : ℕ) (hj : j < 5) : named j = some (attempt none) := by
    unfold named
    extract_lets base
    have eb : base = zeros 2048 := h.slice hj
    refine some_bind (a := 0) (by rw [eb]; exact h.steer) ?_
    extract_lets w
    have ew : w = (RimeCappedLevers.File.lift 0 0, 0) := h.off ..
    refine (if_neg (not_or.2 ⟨fun ⟨p, hp, c⟩ => by simp [ew, RimeCappedLevers.File.lift, hp] at c, ?_⟩)).trans
      (some_bind (a := Plain.places) (by rw [eb, ew]; exact h.places ..) (by rw [ew, h.nR]; rfl))
    rw [eb, ew, Group.hints, Finset.sum_eq_zero fun p _ => by rw [at_zeros]; simpa using h.centred]; norm_num
  have e1 : flags = [31] := by simp only [flags]; rw [h.K]; exact bits_of fun j hj => by rw [e j hj]; rfl
  have e2 : indices = five [0, 0] := by
    simp only [indices]; rw [h.K]; exact five_of fun j hj => by rw [e j hj]; show le 2 0 = _; decide +kernel
  exact .sent 2 (digest ht.list 1) (fun _ _ => by rw [e1, e2, show low = _ from Z_copies ..]; rfl)
    ⟨⟨⟨⟨rfl, ht.fd, ht.set, rfl, ht.asks⟩, ht.list, rfl, ht.commits⟩, e⟩, rfl⟩
theorem refined (ht : At g set .refine (fun _ => none) t) :
    Reaches (t.refined g (all g (reply g 2))) (At g set .ready fun _ => none) := by
  unfold Desk.refined
  extract_lets ρ head kept values
  have e1 : head = 1 := h.bits
  have e2 : kept (rest g 2) = some live := by simp only [kept, e1]; exact h.bit
  have e3 (j : ℕ) (hj : j < 5) : values (rest g 2) j = some (zeros 287) := by
    simp only [values, e1, e2, Option.getD_some, (live_at j hj).2]
    rw [show part (rest g 2) (1 + ρ.lenB * j) ρ.lenB = fine ρ by
      rw [← five_part h.lenB hj, part, ← List.drop_drop]; rfl]
    exact h.decB
  refine .bind (ht.takes 2 ⟨_, e2, by simp [e1, rest, five_length, h.lenB, ρ, live]; omega, fun j hj _ => ?_⟩)
    (.pure ⟨⟨⟨rfl, ht.fd, ht.set, ht.echoes, ht.asks⟩, ht.list, ht.S, ht.commits⟩, fun j hj =>
      (if_pos fun b hb => by rw [List.eq_of_mem_replicate hb, e2]; exact (live_at j hj).1).trans ?_⟩)
  · rw [ht.attempts j (h.K ▸ hj), e3 j (h.K ▸ hj)]; exact ⟨rfl, rfl⟩
  · rw [ht.attempts j hj, Option.map_some, show ρ.nR = 287 from h.nR, map_zeros fun p _ => by
      rw [sum_zeros _ fun b hb => by rw [List.eq_of_mem_replicate hb, e3 j hj, Option.getD_some, at_zeros]]; rfl]; rfl
theorem reveal (ht : At g set .ready (fun _ => none) t) : Reaches (t.reveal toy g [] []) fun z =>
    At g set .reveal (fun _ => none) z.1 ∧ z.2 = all g (ask g 3) := by
  refine .need ⟨ht.stage, by simp⟩ ?_
  extract_lets flags sums
  have e1 : flags = [31] := by
    simp only [flags]; rw [Desk.playing, h.K]; exact bits_of fun j hj => by rw [ht.attempts j hj]; rfl
  have e2 : sums = five (fine g.ρ) := by simp only [sums]; rw [h.K]; exact five_of fun j hj => by rw [ht.attempts j hj]; rfl
  exact .sent 3 (digest ht.list 2) (fun _ _ => by rw [e1, e2, List.append_nil, List.append_nil]; rfl)
    ⟨⟨⟨⟨rfl, ht.fd, ht.set, rfl, ht.asks⟩, ht.list, ht.S, ht.commits⟩, ht.attempts⟩, rfl⟩
theorem revealed (hs : g.ρ.Quorum set) (ht : At g set .reveal (fun _ => none) t) : Reaches (t.revealed toy g (all g (reply g 3))) fun z =>
    (∃ w : ℕ → ℕ → ℤ, At g set .sign (fun j => some ⟨w j, value, chal⟩) z.1) ∧ z.2 = all g (ask g 4) := by
  unfold Desk.revealed
  extract_lets T
  refine .bind (ht.takes 3 (by simp [rest, h.tagLen])) ?_
  extract_lets high
  refine .bind (a := (0, 0)) (by rw [ht.list, ht.set]; exact h.highs hs.2 _) ?_
  extract_lets next
  choose w hw using fun j => h.picks (g.mu toy t.ctx t.msg) t.vw high t.S (0, 0) j 0 Plain.places (zeros 287)
  have e (j : ℕ) (hj : j < 5) : next j = some (attempt (some ⟨w j, value, chal⟩)) := by
    simp only [next, ht.attempts j hj, Option.map_some, attempt, hw]
  have eh : high = Z (48 * g.ρ.T) := by
    simp only [high, List.flatMap_replicate, show (rest g 3).take 48 = Z 48 from Z_take le_rfl, Z_copies]
  refine .sent 4 (digest ht.list 3) (fun a ha => ?_) ⟨⟨w, ⟨⟨rfl, ht.fd, ht.set, rfl, ht.asks⟩, ht.list, ht.S, ht.commits⟩, e⟩, rfl⟩
  rw [eh, h.tagLen]; simp [part, body]
theorem flagged (ht : At g set .sign y t) : Reaches (t.flagged g (all g (reply g 4))) (At g set .ask y) :=
  .bind (ht.takes 4 ⟨_, h.bit, fun j hj _ => by rw [ht.attempts j (h.K ▸ hj)]; rfl⟩)
    (.pure ⟨⟨⟨rfl, ht.fd, ht.set, ht.echoes, ht.asks⟩, ht.list, ht.S, ht.commits⟩, fun j hj => (if_pos fun b hb => by
      rw [List.eq_of_mem_replicate hb, show takeBits g.ρ.K (rest g 4) = _ from h.bit]; exact (live_at j hj).1).trans (ht.attempts j hj)⟩)
end Bare

/-! ## The requests of Respond -/
/-- Attempt 0 is asked, and no response has come. -/
structure Asked (g : Group) (s : Stage) (t : Desk) : Prop where
  (stage : t.stage = s) (echoes : t.echoes = all g (Z 16)) (commits : t.commits = all g (rest g 0)) (asked : t.asked = 0)
  (attempt : ∃ w, t.attempts 0 = some (attempt (some ⟨w, value, chal⟩))) (last : t.last = all g (ask g 5))
  (waits : t.waits = all g (Z 16)) (given : t.given = all g [])
theorem Bare.asks (h : Bare g) {w : ℕ → ℕ → ℤ} (ht : At g set .ask (fun j => some ⟨w j, value, chal⟩) t) :
    ∃ u, t.ask toy g = some (u, all g (ask g 5)) ∧ Asked g .respond u := by
  unfold Desk.ask
  rw [if_neg (not_or.2 ⟨not_not.2 ht.stage, by rw [ht.asks]; omega⟩)]
  extract_lets usable
  have e : usable 0 = some ⟨w 0, value, chal⟩ :=
    some_bind (ht.attempts 0 (by omega)) (Option.filter_eq_some_iff.2 ⟨rfl, by simp only [decide_eq_true_eq]; exact h.admits⟩)
  have es := sent (t := { t with stage := .respond, asked := 0, asks := t.asks + 1 }) (f := fun _ => le 2 0) 5 (picked value chal)
    (digest ht.list 4) fun _ _ => show le 2 0 = [0, 0] by decide +kernel
  refine ⟨{ t with
      stage := .respond, asked := 0, asks := t.asks + 1, rounds := t.rounds + 1, echoes := all g (Z 16), last := all g (ask g 5)
      waits := (all g (ask g 5)).map (wait toy), given := all g [] }, some_bind (a := 0) ?_ (some_bind e (by dsimp only; rw [es]; rfl)),
    rfl, rfl, ht.commits, rfl, ⟨_, ht.attempts 0 (by omega)⟩, rfl, by rw [List.map_replicate, wait_zero], rfl⟩
  rw [h.K, List.range_succ_eq_map, List.find?_cons_of_pos (by rw [e]; rfl)]
theorem pending_all (h : t.given = all g []) : t.pending = List.range g.ρ.T := by
  rw [Desk.pending, h, List.length_replicate, List.filter_eq_self.2 fun a ha => by simp [List.mem_range.1 ha]]
open Classical in
theorem Asked.taken (ht : Asked g s t) (b : Bytes) : ((List.range t.given.length).map fun a =>
    if a ∈ t.pending ∧ ¬ t.Waits a (all g b)[t.pending.idxOf a]! then (all g b)[t.pending.idxOf a]! else t.given[a]!) =
      all g (if b = Z 16 then [] else b) := by
  rw [pending_all ht.given, ht.given, List.length_replicate, List.map_congr_left (g := fun _ => if b = Z 16 then [] else b) fun a ha => ?_,
    List.map_const', List.length_range]
  have l := List.mem_range.1 ha
  have i : (List.range g.ρ.T).idxOf a < g.ρ.T := (List.idxOf_lt_length_of_mem ha).trans_eq List.length_range
  simp only [all_at _ i, all_at _ l, Desk.Waits, ht.waits, List.length_replicate, l, ha, true_and, ite_not]
theorem Asked.waits_all (ht : Asked g .respond t) (hT : 0 < g.ρ.T) : Reaches (t.responded toy g (all g (reply g 5))) fun z =>
    Asked g .waiting z.1 ∧ z.2 = .waiting (List.range g.ρ.T) := by
  unfold Desk.responded
  refine .need ⟨.inl ht.stage, by rw [pending_all ht.given]; simp⟩ (.need (reply_ne 5) ?_)
  extract_lets t'
  have e : t'.given = all g [] := (ht.taken _).trans (by rw [if_pos (show reply g 5 = Z 16 from List.append_nil _)])
  refine .need (fun a ha => .inl (by rw [e, all_at _ ha])) ?_
  rw [if_pos (by rw [pending_all e]; simp; omega)]
  exact .need ht.stage (.pure ⟨⟨rfl, ht.echoes, ht.commits, ht.asked, ht.attempt, ht.last, ht.waits, e⟩, congrArg _ (pending_all e)⟩)
theorem Asked.again (ht : Asked g .waiting t) : Reaches t.again fun z => Asked g .again z.1 ∧ z.2 = all g (ask g 5) :=
  .need ht.stage (.pure ⟨⟨rfl, ht.echoes, ht.commits, ht.asked, ht.attempt, ht.last, ht.waits, ht.given⟩, by
    show t.pending.map (t.last[·]!) = _
    rw [pending_all ht.given, ht.last, List.map_congr_left (g := fun _ => ask g 5) fun a ha => all_at _ (List.mem_range.1 ha),
      List.map_const', List.length_range]⟩)
theorem Bare.near (h : Bare g) {a : ℕ} (ha : a < g.ρ.T) (sd sd' c b) : g.Near toy (rest g 0) sd sd' a 0 c b := by
  intro _ _
  refine ⟨zeros 2048, ?_, _, h.low_eq .., _, h.high_eq .., fun p _ => ?_⟩
  · rw [Option.mem_def, part, ← List.drop_drop, show (rest g 0).drop 128 = five (coarse g.ρ) from List.drop_left' (Z_length _), ← part,
      five_part h.lenA (by omega), h.decA]
  · have e : sub (zero g.ρ.k) ((zero g.ρ.k).map (ringProduct (toRq c))) = zero _ := by ext; simp [sub, product_O]
    dsimp only
    rw [h.times, h.images a ha, e, entries_zero, nth_zeros, nth_zeros]
    simp only [Pi.zero_apply, mul_zero, sub_zero, Int.zero_emod, zero_mul, Nat.cast_zero]
    rw [show modpm 0 q = 0 by decide, abs_zero]; positivity
theorem Bare.responded (h : Bare g) (ht : Asked g .again t) : Reaches (t.responded toy g (all g (reply g 6))) fun _ => True := by
  unfold Desk.responded
  refine .need ⟨.inr ht.stage, by rw [pending_all ht.given]; simp⟩ (.need (reply_ne 6) ?_)
  extract_lets t' v
  have e : t'.given = all g (reply g 6) := (ht.taken _).trans (by
    rw [if_neg fun c : reply g 6 = Z 16 => by have := congrArg List.length c; simp [reply, rest, answer_length] at this])
  have ev : v = all g answer := by simp only [v, e, drop_echo]; rfl
  refine .need (fun a ha => .inr (by rw [Desk.Echoes, e, ht.echoes, all_at _ ha, all_at _ ha]; exact List.take_left' (Z_length _))) ?_
  rw [if_neg (not_not.2 (show t'.pending = [] from List.filter_eq_nil_iff.2 fun a ha => by
    rw [e, List.length_replicate, List.mem_range] at ha
    rw [e, all_at _ ha, decide_eq_true_eq]; exact fun c => reply_ne (g := g) 6 (c ▸ List.mem_replicate.2 ⟨by omega, rfl⟩)))]
  obtain ⟨w, ew⟩ := ht.attempt
  refine .bind (names_ok fun a ha => ?_) ?_
  · rw [ev, all_at _ ha, Group.Framed]
    simp only [h.kind, h.l]
    exact .inl ⟨answer_length, rfl⟩
  rw [ht.asked, ew]
  exact .bind (names_ok fun a ha _ => by rw [ht.commits, all_at _ ha]; exact h.near ha _ _ _ _) (.pure trivial)
end Refine.RimeEarned.Plain
